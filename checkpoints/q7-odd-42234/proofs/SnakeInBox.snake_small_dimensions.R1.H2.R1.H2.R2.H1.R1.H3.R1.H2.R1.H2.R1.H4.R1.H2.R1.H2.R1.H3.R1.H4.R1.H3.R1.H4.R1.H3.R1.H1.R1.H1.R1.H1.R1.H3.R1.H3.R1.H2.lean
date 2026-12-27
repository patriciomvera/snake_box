import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2173071 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17114783959) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 12483338298) (lf 29140078370853) (lf 29140078370853)) (lf 33539064504365) (lf 6510272597)) (node (node (lf 1302673) (lf 17248952545) (lf 1302673) (lf 1302673)) (node (lf 96218878664867) (lf 12080021521) (lf 96218878664867) (lf 96218878664867)) (lf 11806208975238779568160) (lf 69825498701855)) (node (node (lf 118208171548823) (lf 3522857) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751766697) (lf 109963242962996) (lf 106114751766697) (lf 106114751766697)) (lf 56630687948871) (lf 128108474179749)) (node (node (lf 12684894365) (lf 3342687) (lf 12684894365) (lf 12684894365)) (node (lf 66524816023607) (lf 136353669906516) (lf 66524816023607) (lf 66524816023607)) (lf 15906480325) (lf 132507057823917))) (node (node (node (lf 172037) (lf 1040491) (lf 172037) (lf 172037)) (node (lf 8412490009117514285188) (lf 15704563818) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12953559221) (lf 8120967241)) (node (node (lf 1319057) (lf 3482023) (lf 1319057) (lf 1319057)) (node (lf 3288703013) (lf 15033171985) (lf 3288703013) (lf 3288703013)) (lf 141300197728433) (lf 140202699612375)) (node (node (lf 88520954929301) (lf 3522869) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824099) (lf 119858981978166) (lf 12550824099) (lf 12550824099)) (lf 4899512329) (lf 136904835899561)) (node (node (lf 86441664369572614550798358) (lf 3457383) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 101717107974297) (lf 139652607492186) (lf 101717107974297) (lf 101717107974297)) (lf 16040714443) (lf 69826438291535))) (node (node (node (lf 1122313) (lf 140753327849660) (lf 1122313) (lf 1122313)) (node (lf 783718705347707014) (lf 12214255623) (lf 783718705347707014) (lf 783718705347707014)) (lf 34638576148511) (lf 122060556427418)) (node (node (lf 29139004465171) (lf 3244303) (lf 29139004465171) (lf 29139004465171)) (node (lf 1433647) (lf 100065759117336) (lf 1433647) (lf 1433647)) (lf 15235326147) (lf 123710025212113)) (node (node (lf 1269787) (lf 3440961) (lf 1269787) (lf 1269787)) (node (lf 846777897163571364) (lf 128655343566906) (lf 846777897163571364) (lf 846777897163571364)) (lf 1663051) (lf 130307900334283)) (node (node (lf 53330676293661) (lf 3375481) (lf 53330676293661) (lf 53330676293661)) (node (lf 136902151184537) (lf 131957099724906) (lf 136902151184537) (lf 136902151184537)) (lf 132505178579145) (lf 62129856946225))) (node (node (node (lf 1286289) (lf 1153061708849987774) (lf 1286289) (lf 1286289)) (node (lf 101716168319113) (lf 15301640199) (lf 101716168319113) (lf 101716168319113)) (lf 140200551866527) (lf 14832853149)) (node (node (lf 7822122132367603810436) (lf 3244315) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 102265856147496) (lf 16040452263) (lf 16040452263)) (lf 125907840311491) (lf 15772442819)) (node (node (lf 981871590655615122) (lf 3440973) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 100617327796375) (lf 117661166649416) (lf 100617327796375) (lf 100617327796375)) (lf 1053962173398212802) (lf 59930565189709)) (node (node (lf 1335331) (lf 3441023) (lf 1335331) (lf 1335331)) (lf 103916399648939) (lf 120960574849172) (lf 141303419314385)))) (node (node (node (node (lf 1204357) (lf 2039929) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 14228168788) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11658630518499585654812) (lf 6510272585)) (node (node (lf 1433735) (lf 141303956250817) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 12482723857) (lf 129204227498147) (lf 129204227498147)) (lf 106115691421873) (lf 69825364418591)) (node (node (lf 118209782145171) (lf 3326251) (lf 118209782145171) (lf 118209782145171)) (node (lf 7084346957107568115856) (lf 123157382692916) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 118211393167559) (lf 1044961022799544484)) (node (node (lf 14832607389) (lf 3490145) (lf 14832607389) (lf 14832607389)) (node (lf 35737953542185) (lf 125358687682646) (lf 35737953542185) (lf 35737953542185)) (lf 5436465223) (lf 15906676909))) (node (node (node (lf 1220741) (lf 876603) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 16644087928) (lf 1368103) (lf 1368103)) (lf 12685058205) (lf 1794139)) (node (node (lf 1543675923) (lf 3178761) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 835601) (lf 7315365933) (lf 7315365933)) (lf 7121298999747529801888) (lf 140202699579599)) (node (node (lf 101715631349911) (lf 3473719) (lf 101715631349911) (lf 101715631349911)) (node (lf 1387141674337476644) (lf 128655075131446) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 114912455614601) (lf 132506789159081)) (node (node (lf 14966595743) (lf 3391851) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184567) (lf 131956428636256) (lf 136902151184567) (lf 136902151184567)) (lf 8781650092566125297862) (lf 132507192090799))) (node (node (node (lf 6198790635083801870468) (lf 1720444884026638398) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 12885426183) (lf 1384489) (lf 1384489)) (lf 106115691405487) (lf 1810525)) (node (node (lf 83418980732527781374738436) (lf 3358995) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154468903) (lf 116558433779736) (lf 3154468903) (lf 3154468903)) (lf 1017924579749298371) (lf 123710025113761)) (node (node (lf 10404368998033204142098) (lf 3359043) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 846777897163456660) (lf 109964048269376) (lf 846777897163456660) (lf 846777897163456660)) (lf 120410416455883) (lf 131407411962027)) (node (node (lf 106113677910169) (lf 3473785) (lf 106113677910169) (lf 106113677910169)) (node (lf 9150449853405433594008) (lf 139654083887216) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 8855378520966094717072) (lf 1657386792662171696))) (node (node (node (lf 1417349) (lf 17249067249) (lf 1417349) (lf 1417349)) (node (lf 128105521225897) (lf 15704342535) (lf 128105521225897) (lf 128105521225897)) (lf 9371810785588751548590) (lf 15101305037)) (node (node (lf 1237015) (lf 3211553) (lf 1237015) (lf 1237015)) (node (lf 35737416622121) (lf 117659019165736) (lf 35737416622121) (lf 35737416622121)) (lf 125908377215173) (lf 59930162274341)) (node (node (lf 1946378261) (lf 3244369) (lf 1946378261) (lf 1946378261)) (node (lf 9076653869361651925158) (lf 13422608456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241755205) (lf 13429720636300764741676)) (node (node (lf 11208532131) (lf 1089543) (lf 11208532131) (lf 11208532131)) (lf 105015911276699) (lf 5839052823) (lf 9445818464107210014896)))) (node (node (node (node (lf 1335431) (lf 136905775456441) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 14630821978) (lf 99517413499043) (lf 99517413499043)) (lf 12953559227) (lf 5839069209)) (node (node (lf 1695919) (lf 3162371) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 13422362641) (lf 129205167055019) (lf 129205167055019)) (lf 106115691389089) (lf 140202833862875)) (node (node (lf 7896026205551489900678) (lf 3260721) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8855301943827363070096) (lf 131953475846196) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 963883583311200390) (lf 196819964190758)) (node (node (lf 2214846487) (lf 3391845) (lf 2214846487) (lf 2214846487)) (node (lf 66524279119913) (lf 136353804124246) (lf 66524279119913) (lf 66524279119913)) (lf 7449862223) (lf 69826572574827))) (node (node (node (lf 73735) (lf 17248919741) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 1105937) (lf 56628540137507) (lf 56628540137507)) (lf 35738356244511) (lf 6376087579)) (node (node (lf 10403094675) (lf 3178765) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 16107044881) (lf 15906218155) (lf 15906218155)) (lf 9445602264933327044768) (lf 9371954918370892693662)) (node (node (lf 101715094446217) (lf 3178813) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363464596172608667668) (lf 105565599039546) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 128106595131529) (lf 1080992018976014504)) (node (node (lf 12819095703) (lf 3285391) (lf 12819095703) (lf 12819095703)) (node (lf 106115288703145) (lf 128658162139236) (lf 106115288703145) (lf 106115288703145)) (lf 62128917192777) (lf 140203773485231))) (node (node (node (lf 368657) (lf 141304358887647) (lf 368657) (lf 368657)) (node (lf 10920724719606218145800) (lf 14227767303) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115691372703) (lf 123709890978005)) (node (node (lf 99516339626131) (lf 3227925) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 125354526933016) (lf 11879702699) (lf 11879702699)) (lf 55530505183301) (lf 1013431976714698912)) (node (node (lf 102814874558611) (lf 3293509) (lf 102814874558611) (lf 102814874558611)) (node (lf 1396146674501730326) (lf 123158187999296) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 129207314784459) (lf 1071986469458690218)) (node (node (lf 123705863938201) (lf 3187075) (lf 123705863938201) (lf 123705863938201)) (lf 1531963) (lf 1744981) (lf 132507192107217))) (node (node (node (lf 1679533) (lf 141304358969569) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 16643981319) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9371806279240076607646) (lf 8265136760400524181660)) (node (node (lf 30238650327059) (lf 3162407) (lf 30238650327059) (lf 30238650327059)) (node (lf 62126769446953) (lf 11275124776) (lf 62126769446953) (lf 62126769446953)) (lf 8412670170696942895236) (lf 1603340847750348836)) (node (node (lf 4093878293) (lf 3359063) (lf 4093878293) (lf 4093878293)) (node (lf 9076653868811560468630) (lf 139651399532616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14027432139) (lf 132507057873069)) (node (node (lf 11476983971) (lf 1187973) (lf 11476983971) (lf 11476983971)) (lf 855787295844221082) (lf 122609976533143) (lf 9445818463007429755056)))) (node (node (node (node (lf 1597603) (lf 140754200477880) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 15301910628) (lf 125905692598437) (lf 125905692598437)) (lf 12685107373) (lf 6510256153)) (node (node (lf 270353) (lf 3227907) (lf 270353) (lf 270353)) (node (lf 1053944578930204834) (lf 14362001425) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115557171377) (lf 123710025162911)) (node (node (lf 13745439023113) (lf 3391797) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170899) (lf 105565330604086) (lf 12148170899) (lf 12148170899)) (lf 40136939708425) (lf 136905372803301)) (node (node (lf 6375596059) (lf 3539301) (lf 6375596059) (lf 6375596059)) (node (lf 66524816023577) (lf 14630568026) (lf 66524816023577) (lf 66524816023577)) (lf 14966989007) (lf 62129856897071))) (node (node (node (lf 1122439) (lf 17181802684) (lf 1122439) (lf 1122439)) (node (lf 100616656707747) (lf 11274616839) (lf 100616656707747) (lf 100616656707747)) (lf 69823350956087) (lf 121510733373595)) (node (node (lf 12013756563) (lf 3293453) (lf 12013756563) (lf 12013756563)) (node (lf 12684992677) (lf 17046683665) (lf 12684992677) (lf 12684992677)) (lf 5033746499) (lf 6510321745)) (node (node (lf 828750302635278484) (lf 3326271) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 99517816152213) (lf 119859250413626) (lf 99517816152213) (lf 99517816152213)) (lf 8560226109437932765320) (lf 13355938164705535279146)) (node (node (lf 1318945) (lf 3457393) (lf 1318945) (lf 1318945)) (node (lf 136901614280873) (lf 15704342630) (lf 136901614280873) (lf 136901614280873)) (lf 123709085573321) (lf 1144046262788145326))) (node (node (node (lf 368669) (lf 140204310257855) (lf 368669) (lf 368669)) (node (lf 128105521160359) (lf 14630469639) (lf 128105521160359) (lf 128105521160359)) (lf 105015911309487) (lf 121510733455565)) (node (node (lf 117108525703317) (lf 3277079) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 136349643374616) (lf 11745452199) (lf 11745452199)) (lf 112713432342723) (lf 1153045214430625952)) (node (node (lf 120407194820755) (lf 3227975) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107957927) (lf 131954281152576) (lf 101717107957927) (lf 101717107957927)) (lf 129207314768067) (lf 1071985919098699946)) (node (node (lf 8264866511433774596240) (lf 3342715) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11584834534455803985946) (lf 14765695172) (lf 141303419347177))) (node (node (node (lf 647185) (lf 141304358772929) (lf 647185) (lf 647185)) (node (lf 8560118009301034107016) (lf 10200743953) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738356228145) (lf 69825498701915)) (node (node (lf 84023517438318590189256710) (lf 3375401) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751783085) (lf 139649252048936) (lf 106114751783085) (lf 106114751783085)) (lf 56630151028807) (lf 130307497681093)) (node (node (lf 10537361557) (lf 3391835) (lf 10537361557) (lf 10537361557)) (node (lf 31339772813337) (lf 125358553464916) (lf 31339772813337) (lf 31339772813337)) (lf 14027432133) (lf 15906726093)) (node (node (lf 15235113123) (lf 12080685108) (lf 15235113123) (lf 15235113123)) (lf 1548349) (lf 135254830145686) (lf 16510632114))))) (node (node (node (node (node (lf 286739) (lf 17114783927) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 12885991488) (lf 55528357437477) (lf 55528357437477)) (lf 33539064504349) (lf 5839167561)) (node (node (lf 1433745) (lf 17248952513) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 12080783412) (lf 102816082665643) (lf 102816082665643)) (lf 11806208975238511067168) (lf 52232909938767)) (node (node (lf 118209782161559) (lf 3162411) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030833321) (lf 116560312827956) (lf 132503030833321) (lf 132503030833321)) (lf 98530627489893313900199942) (lf 130307497435301)) (node (node (lf 14832378013) (lf 3408225) (lf 14832378013) (lf 14832378013)) (node (lf 31339772715033) (lf 139652204838996) (lf 31339772715033) (lf 31339772715033)) (lf 15906611405) (lf 16175177933))) (node (node (node (lf 303109) (lf 1040475) (lf 303109) (lf 303109)) (node (lf 8412526037914533249156) (lf 16107044869) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12953559213) (lf 6510157849)) (node (node (lf 1450129) (lf 3514795) (lf 1450129) (lf 1450129)) (node (lf 4094042157) (lf 15033573472) (lf 4094042157) (lf 4094042157)) (lf 141300197728417) (lf 122610245099679)) (node (node (lf 84122774184073) (lf 3359031) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824083) (lf 123157516910646) (lf 12550824083) (lf 12550824083)) (lf 128106595147973) (lf 128108474212521)) (node (node (lf 10805829787) (lf 3506535) (lf 10805829787) (lf 10805829787)) (node (lf 136901614297269) (lf 125359358771296) (lf 136901614297269) (lf 136901614297269)) (lf 14966972615) (lf 69826438291503))) (node (node (node (lf 40134926082057) (lf 2089087) (lf 40134926082057) (lf 40134926082057)) (node (lf 819747502366670982) (lf 12214919222) (lf 819747502366670982) (lf 819747502366670982)) (lf 69823216705591) (lf 999920078253801626)) (node (node (lf 46732801122323) (lf 3260687) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 102264782405656) (lf 3288719399) (lf 3288719399)) (lf 13624729795) (lf 141302345490653)) (node (node (lf 50029725442067) (lf 3473729) (lf 50029725442067) (lf 50029725442067)) (node (lf 846777897163571348) (lf 131953878499386) (lf 846777897163571348) (lf 846777897163571348)) (lf 50032947060803) (lf 130307900334251)) (node (node (lf 53330676293657) (lf 3408249) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614182553) (lf 136355146301546) (lf 136901614182553) (lf 136901614182553)) (lf 132506252353741) (lf 62129856716849))) (node (node (node (lf 1417361) (lf 1153061708313116862) (lf 1417361) (lf 1417361)) (node (lf 128105521160357) (lf 15301927012) (lf 128105521160357) (lf 128105521160357)) (lf 140200551833775) (lf 123709890928845)) (node (node (lf 7822230218758660702340) (lf 3277083) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040583343) (lf 105564391079976) (lf 16040583343) (lf 16040583343)) (lf 125908377182403) (lf 15772442787)) (node (node (lf 981886983952629915) (lf 3359055) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015642742935) (lf 119860189937736) (lf 105015642742935) (lf 105015642742935)) (lf 1679437) (lf 62129722662989)) (node (node (lf 2617548835) (lf 3473791) (lf 2617548835) (lf 2617548835)) (lf 103916399648923) (lf 120960574849172) (lf 141303419314353)))) (node (node (node (node (lf 1335429) (lf 25233924152) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 14362001413) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187765) (lf 8120967255)) (node (node (lf 1695879) (lf 141303956119745) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 12483436602) (lf 129205167038635) (lf 129205167038635)) (lf 106115691421857) (lf 105784551419033653416149022)) (node (node (lf 118209782210711) (lf 3178801) (lf 118209782210711) (lf 118209782210711)) (node (lf 8855234388183685070992) (lf 125356405981236) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 118211393151171) (lf 1062975421309026468)) (node (node (lf 8117414157133615939732) (lf 3514795) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953542169) (lf 14362132566) (lf 35737953542169) (lf 35737953542169)) (lf 6376005711) (lf 8855504637150434525356))) (node (node (node (lf 1351813) (lf 745531) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 17046683653) (lf 56627600613411) (lf 56627600613411)) (lf 7084401006900703232156) (lf 6376104027)) (node (node (lf 1812111379) (lf 3211529) (lf 1812111379) (lf 1812111379)) (node (lf 11879686315) (lf 1187942) (lf 11879686315) (lf 11879686315)) (lf 9445602264933595545776) (lf 140202699579551)) (node (node (lf 101715094462601) (lf 3506487) (lf 101715094462601) (lf 101715094462601)) (node (lf 1387141674337476628) (lf 131953610063926) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 128106595147913) (lf 136904835670185)) (node (node (lf 10671579287) (lf 3178861) (lf 10671579287) (lf 10671579287)) (node (lf 101717107875993) (lf 136354475212896) (lf 101717107875993) (lf 101717107875993)) (lf 1712209) (lf 140203907735759))) (node (node (node (lf 7379382255801213173892) (lf 141304358953199) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 12886007872) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405471) (lf 53332555817045)) (node (node (lf 86321931657363) (lf 3391763) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 117657945423896) (lf 4228243495) (lf 4228243495)) (lf 1613893) (lf 141302345490593)) (node (node (lf 87421711769747) (lf 3391811) (lf 87421711769747) (lf 87421711769747)) (node (lf 1499191) (lf 116561118134336) (lf 1499191) (lf 1499191)) (lf 129206509478091) (lf 131407411765419)) (node (node (lf 123705863954585) (lf 3506553) (lf 123705863954585) (lf 123705863954585)) (node (lf 9150418326558640242840) (lf 139654620758136) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 8855446076609906966672) (lf 1657386792661942320))) (node (node (node (lf 1679493) (lf 17249067233) (lf 1679493) (lf 1679493)) (node (lf 128104984289417) (lf 15704580202) (lf 128104984289417) (lf 128104984289417)) (lf 9371810785588751548574) (lf 15101304989)) (node (node (lf 30238247673875) (lf 3195173) (lf 30238247673875) (lf 30238247673875)) (node (lf 62126769446959) (lf 119858042454056) (lf 62126769446959) (lf 62126769446959)) (lf 125908377247941) (lf 195720318328900)) (node (node (lf 4093878299) (lf 3342673) (lf 4093878299) (lf 4093878299)) (node (lf 9076653869361651925142) (lf 128656283091016) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7315497029) (lf 132507057873125)) (node (node (lf 11476967587) (lf 1106053) (lf 11476967587) (lf 11476967587)) (lf 105015911211163) (lf 52232641372183) (lf 8892402629997261095088)))) (node (node (node (node (lf 1597575) (lf 141303956185273) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 15033171973) (lf 125905692565667) (lf 125905692565667)) (lf 103916399665325) (lf 8120885273)) (node (node (lf 927837191354318982) (lf 3187075) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167022243) (lf 13422960712) (lf 129205167022243) (lf 129205167022243)) (lf 141300197744825) (lf 123710025195679)) (node (node (lf 7896026205551422750854) (lf 3309873) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282405043) (lf 136351522422836) (lf 12282405043) (lf 12282405043)) (lf 1646665) (lf 1612349146650951718)) (node (node (lf 4228128799) (lf 3424613) (lf 4228128799) (lf 4228128799)) (node (lf 66524279119897) (lf 139652339056726) (lf 66524279119897) (lf 66524279119897)) (lf 100949364644900102929465414) (lf 62129856929871))) (node (node (node (lf 188423) (lf 17248788669) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 1187975) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956091) (lf 12765570287955624935450)) (node (node (lf 12013707411) (lf 3195149) (lf 12013707411) (lf 12013707411)) (node (lf 11879686309) (lf 16107315312) (lf 11879686309) (lf 11879686309)) (lf 9445602263833815416992) (lf 9371950412022486253726)) (node (node (lf 101715631349897) (lf 3277117) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916265447603) (lf 109963645616186) (lf 103916265447603) (lf 103916265447603)) (lf 128107132035209) (lf 1117020815994978472)) (node (node (lf 14966579351) (lf 3375473) (lf 14966579351) (lf 14966579351)) (node (lf 106115288703129) (lf 131956697071716) (lf 106115288703129) (lf 106115288703129)) (lf 101553310987325458780586000) (lf 1144046262788374734))) (node (node (node (lf 630801) (lf 141304358887615) (lf 630801) (lf 630801)) (node (lf 10920724719606218129416) (lf 14228185172) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 140200686117047) (lf 123709890977997)) (node (node (lf 117108525670547) (lf 3162391) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 10201382936) (lf 11879702695) (lf 11879702695)) (lf 55531042054213) (lf 1153045214564941984)) (node (node (lf 120407060603027) (lf 3342661) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437260579666835849238) (lf 125357211287616) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 120410416439491) (lf 8781713157805590528170)) (node (node (lf 123708011454621) (lf 3195259) (lf 123708011454621) (lf 123708011454621)) (lf 4228358203) (lf 5704818709) (lf 132507192107185))) (node (node (node (lf 918828892453732484) (lf 141304358969537) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560081976655523119240) (lf 16644104312) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1581121) (lf 1826911)) (node (node (lf 47832446984211) (lf 3227943) (lf 47832446984211) (lf 47832446984211)) (node (lf 91880723694654925561987088) (lf 128654135607336) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8412670172895966150788) (lf 130307766132963)) (node (node (lf 6241361941) (lf 3473751) (lf 6241361941) (lf 6241361941)) (node (lf 1515577) (lf 117661971955796) (lf 1515577) (lf 1515577)) (lf 13758980293) (lf 15906726117)) (node (node (lf 12013854883) (lf 10201636888) (lf 12013854883) (lf 12013854883)) (lf 855787295844155546) (lf 135804653068439) (lf 2023651)))) (node (node (node (node (lf 873787397950718084) (lf 136905708339384) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229469349) (lf 835589) (lf 125906229469349) (lf 125906229469349)) (lf 12685107357) (lf 8120868937)) (node (node (lf 401425) (lf 3350935) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 14362484822) (lf 1417261) (lf 1417261)) (lf 106115557171361) (lf 140202833862863)) (node (node (lf 2214797333) (lf 3424565) (lf 2214797333) (lf 2214797333)) (node (lf 12550856883) (lf 109963377180726) (lf 12550856883) (lf 12550856883)) (lf 5436416071) (lf 132506789388489)) (node (node (lf 4228112407) (lf 3359079) (lf 4228112407) (lf 4228112407)) (node (lf 66524279021593) (lf 128657491050586) (lf 66524279021593) (lf 66524279021593)) (lf 16040730831) (lf 69826572574799))) (node (node (node (lf 1237127) (lf 17181671612) (lf 1237127) (lf 1237127)) (node (lf 100617059377319) (lf 11275395112) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956079) (lf 122610245001371)) (node (node (lf 801725406134829203) (lf 3326221) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 15906218149) (lf 17046839422) (lf 15906218149) (lf 15906218149)) (lf 1450199766641705027) (lf 6510321697)) (node (node (lf 828746454143238280) (lf 3350935) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103916265447573) (lf 123157785346106) (lf 103916265447573) (lf 103916265447573)) (lf 1044945627757707400) (lf 131407546245347)) (node (node (lf 35736342749209) (lf 3482023) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614280857) (lf 16107044966) (lf 136901614280857) (lf 136901614280857)) (lf 132505178595529) (lf 1144045712696787118))) (node (node (node (lf 630813) (lf 140203773386943) (lf 630813) (lf 630813)) (node (lf 128104447402121) (lf 14630838362) (lf 128104447402121) (lf 128104447402121)) (lf 105015911309471) (lf 14832853205)) (node (node (lf 117110136316053) (lf 3424537) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 139648178307096) (lf 12819226795) (lf 12819226795)) (lf 117111478853827) (lf 15772459235)) (node (node (lf 120409073901723) (lf 3293511) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107957911) (lf 136352327729216) (lf 101717107957911) (lf 101717107957911)) (lf 981897982156300482) (lf 1941613)) (node (node (lf 8265006124671624773776) (lf 3416479) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105016045559987) (lf 120960574849172) (lf 132507057856721))) (node (node (node (lf 385055) (lf 17249018097) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 10201735192) (lf 1400875) (lf 1400875)) (lf 35738356162593) (lf 53332690034719)) (node (node (lf 100615582834835) (lf 3408169) (lf 100615582834835) (lf 100615582834835)) (node (lf 106114751783081) (lf 100067638165556) (lf 106114751783081) (lf 106114751783081)) (lf 56630687899719) (lf 125909316706469)) (node (node (lf 12684861595) (lf 3342685) (lf 12684861595) (lf 12684861595)) (node (lf 66524279136309) (lf 14227914836) (lf 66524279136309) (lf 66524279136309)) (lf 14832771277) (lf 15906726061)) (node (node (lf 8338730055520019054755) (lf 12214255621) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738222026805) (lf 135254360244374) (lf 17114800375))))) (node (node (node (node (node (lf 548899) (lf 16577650871) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 13422862408) (lf 55528894308389) (lf 55528894308389)) (lf 35738221977645) (lf 8120885333)) (node (node (lf 1695889) (lf 17248821441) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 12214255633) (lf 129204361732267) (lf 129204361732267)) (lf 11806208974138999439392) (lf 69825364451415)) (node (node (lf 100615985488019) (lf 3244331) (lf 100615985488019) (lf 100615985488019)) (node (lf 132504104607917) (lf 117659824472116) (lf 132504104607917) (lf 132504104607917)) (lf 113812943986883) (lf 1062977070778040516)) (node (node (lf 12684861589) (lf 3440993) (lf 12684861589) (lf 12684861589)) (node (lf 66524279136297) (lf 119861129461846) (lf 66524279136297) (lf 66524279136297)) (lf 8707854109071898132676) (lf 16175177901))) (node (node (node (lf 565253) (lf 1040443) (lf 565253) (lf 565253)) (node (lf 8412526040113556504708) (lf 16107217008) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12953559197) (lf 8120967193)) (node (node (lf 1712273) (lf 3547567) (lf 1712273) (lf 1712273)) (node (lf 7315267629) (lf 15301640209) (lf 7315267629) (lf 7315267629)) (lf 141300197695665) (lf 140202699612367)) (node (node (lf 101715094462613) (lf 3408183) (lf 101715094462613) (lf 101715094462613)) (node (lf 6863008549520194945170) (lf 125356540198966) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 110514274869385) (lf 136905372803273)) (node (node (lf 10805829783) (lf 3539303) (lf 10805829783) (lf 10805829783)) (node (lf 106115288719529) (lf 15033221216) (lf 106115288719529) (lf 106115288719529)) (lf 16040714439) (lf 140203907735787))) (node (node (node (lf 79791760533807327459983364) (lf 8523735103) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 819750800968704134) (lf 12482723847) (lf 819750800968704134) (lf 819750800968704134)) (lf 96114251522628260181950494) (lf 120960977551514)) (node (node (lf 46732801155093) (lf 3293455) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 105563317338136) (lf 4228259887) (lf 4228259887)) (lf 15235342531) (lf 123710025212065)) (node (node (lf 50029859659795) (lf 3522881) (lf 50029859659795) (lf 50029859659795)) (node (lf 828761849185206420) (lf 136351925076026) (lf 828761849185206420) (lf 828761849185206420)) (lf 50033081278531) (lf 130307900137643)) (node (node (lf 87046200935750735069642768) (lf 3424633) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7084382990303170461848) (lf 139653681234026) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 132506252353737) (lf 62129722499121))) (node (node (node (lf 1679505) (lf 1148553160883421374) (lf 1679505) (lf 1679505)) (node (lf 128104447385737) (lf 835591) (lf 128104447385737) (lf 128104447385737)) (lf 140200551833759) (lf 15101305045)) (node (node (lf 7822230220957683957892) (lf 3490077) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8781505959783715651750) (lf 109962437656616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 117111747322053) (lf 1053967672365564066)) (node (node (lf 981886983818403986) (lf 3178833) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 135802505322647) (lf 123158724870216) (lf 135802505322647) (lf 135802505322647)) (lf 5436448837) (lf 62129722662957)) (node (node (lf 2885984291) (lf 3539327) (lf 2885984291) (lf 2885984291)) (lf 103916399583387) (lf 1761367) (lf 132506789224625)))) (node (node (node (node (lf 1597573) (lf 141303956300009) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 14362386518) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187757) (lf 6510272537)) (node (node (lf 1433759) (lf 141303419248833) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 12885426193) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744829) (lf 123710025195735)) (node (node (lf 6715326495144419672198) (lf 3211569) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8855301943827497320592) (lf 12080431156) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 927851487757353094) (lf 1062977070777794724)) (node (node (lf 1302559) (lf 3539297) (lf 1302559) (lf 1302559)) (node (lf 66524816023605) (lf 128657222615126) (lf 66524816023605) (lf 66524816023605)) (lf 6375989319) (lf 1957999))) (node (node (node (lf 1613957) (lf 1702429935492874298) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 17046741118) (lf 56628003282983) (lf 56628003282983)) (lf 1564735) (lf 6241869899)) (node (node (lf 1234000593027235859) (lf 3227913) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 11611234469) (lf 15704342545) (lf 11611234469) (lf 11611234469)) (lf 9445602264933595545760) (lf 8265145767599913156766)) (node (node (lf 88520954912905) (lf 3522871) (lf 88520954912905) (lf 88520954912905)) (node (lf 1387139475112755220) (lf 136351656640566) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 128107132035269) (lf 1117024664621449416)) (node (node (lf 12819095707) (lf 3309933) (lf 12819095707) (lf 12819095707)) (node (lf 136901614297257) (lf 139653010145376) (lf 136901614297257) (lf 136901614297257)) (lf 62128917192783) (lf 140203907735727))) (node (node (node (lf 7379454313395251101828) (lf 141304358953183) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920724719606218145828) (lf 13422362631) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 140200686117051) (lf 53332555816989)) (node (node (lf 99516071190675) (lf 3522835) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 119856968712216) (lf 7449468967) (lf 7449468967)) (lf 55530505150531) (lf 141302345474209)) (node (node (lf 102815008792731) (lf 3178821) (lf 102815008792731) (lf 102815008792731)) (node (lf 1396149973103861798) (lf 117660629778496) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 120410282221763) (lf 129207851638955)) (node (node (lf 123708011454623) (lf 3539321) (lf 123708011454623) (lf 123708011454623)) (lf 9150449853405433495704) (lf 8855446076609906933904) (lf 1657386792527724592))) (node (node (node (lf 1417373) (lf 17249067201) (lf 1417373) (lf 1417373)) (node (lf 128105521160329) (lf 16107044871) (lf 128105521160329) (lf 128105521160329)) (lf 9371810785588751483038) (lf 14832804045)) (node (node (lf 30238650343447) (lf 3227941) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737416605737) (lf 123156577386536) (lf 35737416605737) (lf 35737416605737)) (lf 7822338331541218279556) (lf 195720318328868)) (node (node (lf 2214830101) (lf 3391829) (lf 2214830101) (lf 2214830101)) (node (lf 9076626847213796245654) (lf 131954818023496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7315628109) (lf 16175177963)) (node (node (lf 12013838499) (lf 1187845) (lf 12013838499) (lf 12013838499)) (lf 102816351084699) (lf 1540282755446259734) (lf 9445818464107209818288)))) (node (node (node (node (lf 1335443) (lf 140754200477928) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 15033475168) (lf 125906229436579) (lf 125906229436579)) (lf 103916399665309) (lf 6510256201)) (node (node (lf 1187857) (lf 3195139) (lf 1187857) (lf 1187857)) (node (lf 837765199746654370) (lf 14227767313) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197744817) (lf 123710025162959)) (node (node (lf 1253401) (lf 3326257) (lf 1253401) (lf 1253401)) (node (lf 12550840499) (lf 139650057355316) (lf 12550840499) (lf 12550840499)) (lf 44535120453701) (lf 196819494158374)) (node (node (lf 6375612447) (lf 3457381) (lf 6375612447) (lf 6375612447)) (node (lf 35737953443865) (lf 123159932829786) (lf 35737953443865) (lf 35737953443865)) (lf 14027448523) (lf 69826572574823))) (node (node (node (lf 319495) (lf 15906611389) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 10200743943) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356211759) (lf 122610379350219)) (node (node (lf 10403111059) (lf 3244301) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 16643981329) (lf 12685025453) (lf 12685025453)) (lf 1597507) (lf 1843297)) (node (node (lf 6789122479188201341064) (lf 3309885) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101716973740197) (lf 116560715481146) (lf 101716973740197) (lf 101716973740197)) (lf 1044949476249747652) (lf 1117024664621220008)) (node (node (lf 14966841503) (lf 3408241) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184565) (lf 136354743648356) (lf 136902151184565) (lf 136902151184565)) (lf 114912858317001) (lf 1144046262788374702))) (node (node (node (lf 237573) (lf 141304358756543) (lf 237573) (lf 237573)) (node (lf 128104447402149) (lf 14362001415) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117039) (lf 15101305051)) (node (node (lf 117110136283283) (lf 3211543) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 128653061865496) (lf 12819243183) (lf 12819243183)) (lf 55531042086981) (lf 9445746397716005126304)) (node (node (lf 120409073885339) (lf 3162439) (lf 120409073885339) (lf 120409073885339)) (node (lf 1396149973036613654) (lf 12885737536) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 129206509461699) (lf 1071986469458493610)) (node (node (lf 123708011454617) (lf 3219847) (lf 123708011454617) (lf 123708011454617)) (lf 4228341803) (lf 1531274456545656852) (lf 141303419363561))) (node (node (node (lf 253969) (lf 141304358904033) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 17046683655) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356260913) (lf 53332690034775)) (node (node (lf 47832447049751) (lf 3309863) (lf 47832447049751) (lf 47832447049751)) (node (lf 91882494582086001678942224) (lf 131952670539816) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8412670172896167501956) (lf 128108474425541)) (node (node (lf 85837127663781805736280084) (lf 3490135) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35737953558581) (lf 119860995244116) (lf 35737953558581) (lf 35737953558581)) (lf 14832738507) (lf 130307900350669)) (node (node (lf 15235080355) (lf 11275378728) (lf 15235080355) (lf 15235080355)) (lf 846779546229620890) (lf 135254830145734) (lf 2023603)))) (node (node (node (node (lf 1089541) (lf 1153058410315186360) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 1089638) (lf 125906229502117) (lf 125906229502117)) (lf 106115557138605) (lf 5704851481)) (node (node (lf 663569) (lf 3416479) (lf 663569) (lf 663569)) (node (lf 3288703019) (lf 14630469649) (lf 3288703019) (lf 3288703019)) (lf 141300197728441) (lf 140202833862815)) (node (node (lf 2214797321) (lf 3473717) (lf 2214797321) (lf 2214797321)) (node (lf 12282388643) (lf 116560447045686) (lf 12282388643) (lf 12282388643)) (lf 4899528713) (lf 132506789388457)) (node (node (lf 6375596055) (lf 3408231) (lf 6375596055) (lf 6375596055)) (node (lf 106115288719541) (lf 131956025983066) (lf 106115288719541) (lf 106115288719541)) (lf 13893198023) (lf 69826438324327))) (node (node (node (lf 1368199) (lf 140753327849660) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 12080021511) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956063) (lf 122060556427466)) (node (node (lf 1220629) (lf 3162383) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 92369177608216) (lf 15906349229) (lf 15906349229)) (lf 13356277955) (lf 6510223393)) (node (node (lf 828750302635278472) (lf 3375425) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 101716973625493) (lf 125356808634426) (lf 101716973625493) (lf 101716973625493)) (lf 1044949476249747592) (lf 131407546245323)) (node (node (lf 53330676293663) (lf 3539313) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288604825) (lf 16643981414) (lf 106115288604825) (lf 106115288604825)) (lf 132506252353743) (lf 1974385))) (node (node (node (lf 630829) (lf 1153061708850118878) (lf 630829) (lf 630829)) (node (lf 101716705222821) (lf 15033171975) (lf 101716705222821) (lf 101716705222821)) (lf 140200551866551) (lf 121510733455517)) (node (node (lf 117110136348821) (lf 3162395) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 98967321215016) (lf 16040452267) (lf 16040452267)) (lf 125907571876035) (lf 15369789635)) (node (node (lf 120409073868947) (lf 3342663) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015777091735) (lf 139650862661696) (lf 105015777091735) (lf 105015777091735)) (lf 1053955576194228418) (lf 62129722712165)) (node (node (lf 8265006124671624741008) (lf 3359103) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 105016045559979) (lf 14765695124) (lf 132507057856689))) (node (node (node (lf 647215) (lf 17249018081) (lf 647215) (lf 647215)) (node (lf 10994520702001000833058) (lf 11274616849) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738221944865) (lf 69825498701911)) (node (node (lf 118207768879251) (lf 3424553) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849705) (lf 102266661453876) (lf 132503030849705) (lf 132503030849705)) (lf 56630151012419) (lf 130307766132933)) (node (node (lf 14832345243) (lf 3162463) (lf 14832345243) (lf 14832345243)) (node (lf 35737953558569) (lf 128657088397396) (lf 35737953558569) (lf 35737953558569)) (lf 15906513101) (lf 16175177957)) (node (node (lf 1351717) (lf 12214902838) (lf 1351717) (lf 1351717)) (lf 35738222026797) (lf 1108007568553853078) (lf 16712130775))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1144050661371592886) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 14227767301) (lf 55528894341157) (lf 55528894341157)) (lf 35738221977629) (lf 5839167513)) (node (node (lf 1302663) (lf 141303956250849) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 12215001142) (lf 102815948431523) (lf 102815948431523)) (lf 106115691421881) (lf 69825364418639)) (node (node (lf 118208171532435) (lf 3309867) (lf 118208171532435) (lf 118208171532435)) (node (lf 132504104607913) (lf 119858847760436) (lf 132504104607913) (lf 132504104607913)) (lf 118210990497987) (lf 1062977070778040484)) (node (node (lf 14832345237) (lf 3473761) (lf 14832345237) (lf 14832345237)) (node (lf 66524279136281) (lf 123159664394326) (lf 66524279136281) (lf 66524279136281)) (lf 1695823) (lf 15906676941))) (node (node (node (lf 1122437) (lf 876635) (lf 1122437) (lf 1122437)) (node (lf 8412526040113757855876) (lf 16643981317) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12685058221) (lf 8120770585)) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 4094009381) (lf 15302008932) (lf 4094009381) (lf 4094009381)) (lf 141300197630113) (lf 140202699612319)) (node (node (lf 88520954929289) (lf 3424567) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482805) (lf 12214648886) (lf 1482805) (lf 1482805)) (lf 128107132035271) (lf 136905372803241)) (node (node (lf 12819112095) (lf 3359083) (lf 12819112095) (lf 12819112095)) (node (lf 106115288719513) (lf 128657893703776) (lf 106115288719513) (lf 106115288719513)) (lf 16040845519) (lf 132507192090831))) (node (node (node (lf 110512261243017) (lf 8523604031) (lf 110512261243017) (lf 110512261243017)) (node (lf 819750800901554310) (lf 12483354682) (lf 819750800901554310) (lf 819750800901554310)) (lf 106115691405495) (lf 122060489179290)) (node (node (lf 46732801187861) (lf 3326223) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 109961363914776) (lf 7449485359) (lf 7449485359)) (lf 15235375299) (lf 141302345490641)) (node (node (lf 10404224882845128286226) (lf 3547567) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 846776247694688404) (lf 139650460008506) (lf 846776247694688404) (lf 846776247694688404)) (lf 12175256455500821782594) (lf 131407411962059)) (node (node (lf 88521357631641) (lf 3449251) (lf 88521357631641) (lf 88521357631641)) (node (lf 9150449853405433594024) (lf 136355548954736) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 8265082710607389065360) (lf 1657386792662171728))) (node (node (node (lf 1286277) (lf 17249067257) (lf 1286277) (lf 1286277)) (node (lf 101716705222793) (lf 1106022) (lf 101716705222793) (lf 101716705222793)) (lf 7084410014100092207262) (lf 123709890928797)) (node (node (lf 7822230220957885309060) (lf 3490079) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450033) (lf 116559507521576) (lf 1450033) (lf 1450033)) (lf 125907840344261) (lf 1876069)) (node (node (lf 1286173) (lf 3211601) (lf 1286173) (lf 1286173)) (node (lf 7010591510958326464662) (lf 125357748158536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7315529805) (lf 13429734148749316948012)) (node (node (lf 2886000675) (lf 1105925) (lf 2886000675) (lf 2886000675)) (lf 105015911276715) (lf 6376054855) (lf 9445818464107210014928)))) (node (node (node (node (lf 1204359) (lf 141303956299961) (lf 1204359) (lf 1204359)) (node (lf 125905424130211) (lf 14630469637) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187741) (lf 8120885321)) (node (node (lf 1695903) (lf 9482770504547611443392) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 12886089792) (lf 129204361715875) (lf 129204361715875)) (lf 106115691389105) (lf 123710025195727)) (node (node (lf 7895918115861830975622) (lf 3244337) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497287824) (lf 128654940913716) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 963883583378350214) (lf 196819964190790)) (node (node (lf 2214846491) (lf 3375461) (lf 2214846491) (lf 2214846491)) (node (lf 31339638497305) (lf 131955757547606) (lf 31339638497305) (lf 31339638497305)) (lf 7449731143) (lf 62129856929895))) (node (node (node (lf 1105927) (lf 17248919773) (lf 1105927) (lf 1105927)) (node (lf 56628540153895) (lf 1187847) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244535) (lf 6241869851)) (node (node (lf 10134659219) (lf 3326217) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 15704662122) (lf 12684992683) (lf 12684992683)) (lf 9445602264933595480224) (lf 9371954918371161129118)) (node (node (lf 101715631349909) (lf 3391803) (lf 101715631349909) (lf 101715631349909)) (node (lf 1387141674136010772) (lf 139650191573046) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 114912455598217) (lf 1117024664621449384)) (node (node (lf 14966579355) (lf 3342701) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297241) (lf 15301656676) (lf 136901614297241) (lf 136901614297241)) (lf 62128917192781) (lf 140203773485263))) (node (node (node (lf 237585) (lf 141304358953151) (lf 237585) (lf 237585)) (node (lf 10920724715757726105608) (lf 13422878792) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691372719) (lf 12839366271999406604316)) (node (node (lf 117108257235091) (lf 3195157) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 123155503644696) (lf 7449600047) (lf 7449600047)) (lf 55531042021443) (lf 1153045214564942032)) (node (node (lf 120407194837147) (lf 3227973) (lf 120407194837147) (lf 120407194837147)) (node (lf 1396149973103861782) (lf 119859653066816) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 129206375243971) (lf 1071986469458690250)) (node (node (lf 106113677893785) (lf 3162491) (lf 106113677893785) (lf 106113677893785)) (lf 9150449853405299277976) (lf 8855446076609772716176) (lf 132507192107241))) (node (node (node (lf 1679517) (lf 141304358969585) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 16107233392) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371810785588483047582) (lf 14832803997)) (node (node (lf 47832447000599) (lf 3309861) (lf 47832447000599) (lf 47832447000599)) (node (lf 62126769446957) (lf 125355600674856) (lf 62126769446957) (lf 62126769446957)) (lf 8412634141899923931268) (lf 195719848296484)) (node (node (lf 4093911069) (lf 3490133) (lf 4093911069) (lf 4093911069)) (node (lf 9076653869361651826838) (lf 136352864600136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 100344827939109294114947140) (lf 132507057873101)) (node (node (lf 15235063971) (lf 1089553) (lf 15235063971) (lf 15235063971)) (lf 855787295844221098) (lf 135804653068487) (lf 9445818464106941382832)))) (node (node (node (node (lf 1597587) (lf 1153058410315186360) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 15301640197) (lf 99517413531813) (lf 99517413531813)) (lf 12685107381) (lf 8120967253)) (node (node (lf 139273) (lf 3219847) (lf 139273) (lf 139273)) (node (lf 1053937981860438178) (lf 14228267092) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197744801) (lf 140202833862871)) (node (node (lf 18143619768341) (lf 3375413) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148170915) (lf 102266795671606) (lf 12148170915) (lf 12148170915)) (lf 4899528773) (lf 1612349146650951718)) (node (node (lf 2080595991) (lf 3506533) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023593) (lf 125358956118106) (lf 66524816023593) (lf 66524816023593)) (lf 14027448519) (lf 62129856897103))) (node (node (node (lf 581639) (lf 17181802716) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 10201653272) (lf 96218610196643) (lf 96218610196643)) (lf 35738356211743) (lf 122610379350171)) (node (node (lf 12013723795) (lf 3260685) (lf 12013723795) (lf 12013723795)) (node (lf 15906250925) (lf 16644186232) (lf 15906250925) (lf 15906250925)) (lf 4765294659) (lf 53332689952801)) (node (node (lf 720660063086346376) (lf 3309887) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103915996995733) (lf 117660227125306) (lf 103915996995733) (lf 103915996995733)) (lf 936859236700815496) (lf 1925227)) (node (node (lf 8191210140627843104918) (lf 3441009) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101716973658265) (lf 139653278580836) (lf 101716973658265) (lf 101716973658265)) (lf 123709085573325) (lf 1080995317913600174))) (node (node (node (lf 368645) (lf 140204310388959) (lf 368645) (lf 368645)) (node (lf 128104984289447) (lf 14362402902) (lf 128104984289447) (lf 128104984289447)) (lf 140200686117023) (lf 123709890977949)) (node (node (lf 99516339658901) (lf 3227927) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 131951596797976) (lf 16040468655) (lf 16040468655)) (lf 97926090784102505085681668) (lf 1153045214564843680)) (node (node (lf 102815008776339) (lf 3211591) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091763) (lf 128655746220096) (lf 105015777091763) (lf 105015777091763)) (lf 129207314800843) (lf 1062978719843958954)) (node (node (lf 7084274890716363292816) (lf 3277179) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4228341787) (lf 121510330671253) (lf 132507192074417))) (node (node (node (lf 385041) (lf 141304358904001) (lf 385041) (lf 385041)) (node (lf 8560118009301034123400) (lf 17046757502) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356260897) (lf 53332690034767)) (node (node (lf 84022336846697872777953286) (lf 3326247) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318524526761) (lf 136350717116456) (lf 97318524526761) (lf 97318524526761)) (lf 1630279) (lf 128108474425509)) (node (node (lf 10805813403) (lf 3359067) (lf 10805813403) (lf 10805813403)) (node (lf 31339772813353) (lf 123159530176596) (lf 31339772813353) (lf 31339772813353)) (lf 15906480331) (lf 130307900350637)) (node (node (lf 12013887651) (lf 12080021509) (lf 12013887651) (lf 12013887651)) (lf 855786745484361882) (lf 122060220711062) (lf 1859763)))) (node (node (node (node (lf 73733) (lf 140754200363192) (lf 73733) (lf 73733)) (node (lf 6641602578041397330052) (lf 15704342533) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557138589) (lf 8120868889)) (node (node (lf 1187977) (lf 3449251) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 14630920282) (lf 3020251173) (lf 3020251173)) (lf 106115557105825) (lf 122610245099727)) (node (node (lf 84626873552489231146975240) (lf 3506485) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12282388627) (lf 117659958689846) (lf 12282388627) (lf 12282388627)) (lf 44535120437257) (lf 136904835899593)) (node (node (lf 6375858207) (lf 3424615) (lf 6375858207) (lf 6375858207)) (node (lf 101717107974313) (lf 136354072559706) (lf 101717107974313) (lf 101717107974313)) (lf 14966972619) (lf 61030076833839))) (node (node (node (lf 1630343) (lf 15839494332) (lf 1630343) (lf 1630343)) (node (lf 6715398561535624495238) (lf 12080701492) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 34638576148527) (lf 999920078253801626)) (node (node (lf 29138736029715) (lf 3211535) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 98966247473176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13624713411) (lf 12986944728738600452128)) (node (node (lf 828750302635262088) (lf 3408193) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 103915996881045) (lf 12483084346) (lf 103915996881045) (lf 103915996881045)) (lf 1044949476249731208) (lf 131407546245291)) (node (node (lf 35736342732825) (lf 3252619) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184553) (lf 17046683750) (lf 136902151184553) (lf 136902151184553)) (lf 123709085556937) (lf 62129856946257))) (node (node (node (lf 9887797121271134814212) (lf 1153061708850118846) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289445) (lf 15033491552) (lf 128104984289445) (lf 128104984289445)) (lf 140200551866543) (lf 14832853197)) (node (node (lf 6641530511650192507012) (lf 3195163) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 100066832859176) (lf 12819226791) (lf 12819226791)) (lf 117111747289283) (lf 15369789603)) (node (node (lf 837756402579759250) (lf 3162443) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015642841239) (lf 116561655005256) (lf 105015642841239) (lf 105015642841239)) (lf 1053962173398221003) (lf 62129722712109)) (node (node (lf 8265006124671490523280) (lf 3383707) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 105016045559963) (lf 14295793812) (lf 141303419347153))) (node (node (node (lf 9961593105864873607174) (lf 17249018049) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 11275477032) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208975238779568176) (lf 69825498701903)) (node (node (lf 100615985504407) (lf 3457321) (lf 100615985504407) (lf 100615985504407)) (node (lf 132504104607919) (lf 105565196386356) (lf 132504104607919) (lf 132504104607919)) (lf 56630687883331) (lf 130307766132901)) (node (node (lf 10805813397) (lf 3318163) (lf 10805813397) (lf 10805813397)) (node (lf 35737953558553) (lf 131955623329876) (lf 35737953558553) (lf 35737953558553)) (lf 14832738501) (lf 132507057823949)) (node (node (lf 55528894275619) (lf 12482723845) (lf 55528894275619) (lf 55528894275619)) (lf 35738222026781) (lf 1108007568553853078) (lf 16712130743))))))
set_option maxRecDepth 524288 in
private def p2173071 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x132c2f08b7709aa134c02f8b651162224c4488007018602b407480f3170e314628385fa8d072e544118bad188e2eac50a8a5f185a05045518aa114ba284c0c6814d08c206bc0d58c1107de30d43a887f506360c8418a85410f1a20fc591801b16122e943248575096a12fc261837b0ce217fc4058b871382229c4648977133618cc388870f0d0617ac118823300fe22fc44b8895000e02b4627c0bd0bbd311e50a8a5f18a21fd419083e90036314c5ca8c4f104606bc6238bac98a72a8c50a8155182230ba628ca1514be30b455183ef035a312c3a887590aee313400d8c4f02aa155c039809305760b7c0fd4c4f972a0584411817d175a219c41d4c4d9546297c2ac8555172a024c411845f1759312e0d68aa314be285417180930f5e16845d68c3510462e540aa8c1091672e544118bad186a2a8c52f8a1507f20f7c0bd83e30822106420b8b5100e62c242a785750a9622cc0ab81af00361b8c3a8878d174a31145d58c498ff6311e4338860988b0e3440589c11386229c44e899b12321c441948c43845207f40fd48b3972a208c5d68aa314be024c3d887510db620dc5d1886910ce2ea45d5838d101627044e189c5114e227444f8923133624644a083290656081410388b315d931065518a1510462e5420c855100e530d65518a5f142a1d5c3aa86e10dc6006c0ae8157172a208c61f8bac916728545518b95104e2e9c6088823175a297c0b080b5186a22cc3aa8c3f8f621ebc04948b3817a158c5518a5f1542284c2ba854b0ae6024c3d8875105ca1fcc17385e106e211fc2428b77164610dc0b680c500be071445989d511d130d605e85631546297c5508a5d142608a461a85750a9615cc04982c104762e945918711069a17843cb843716ee01fc0638c3d917e30ee02f8c39912e22ca61ac7550f1a1c445d24c2787ca05ec0ad815d184e2a8c52f8a15186a006c6178ba70eba104420c841716a201cc584865f0a9a0e3440589c3138a227444f8991136e1bac26585850b561f1c61bc78f174930d65518a5f0a2a07ec61a8ba70ea21d5c2d082e1012530d61148411082e2d44584838d10162704453899b174a30ce3c787108a2b07841fc8aa3142a2a8452e8a130dc62e945d3878f0eba104420c841716a201cc58485630cbe0e3440589c113862714453889d113e266c48c8991136e1c3c19586eb0f8e12dc28a80bd099616242d985e112ca2ddc44980c3186322440034c2f8dc215643ab4c2d8dc21b8c00d4c2782f62a8c50a82bd00e615dc2c085830822105c5a88b09071a202c4e1889d184d30ae0038c2980be22444e888b0984f2854551815518222e9c4108bad10122464484863d07f2104420b86a116a22c241c68c25865602f42f08bcc98470d3460fc9c11807277c491490998062ddc4108bad02aa05740ad875b1546297c50a89090126161c352863d0b3a154c2d08549003601cc19082870f120aec3c283ef17462ea4216845d089a2c8c5a88c1f175630863fd886710b9307e5508a5d0702202c4e089c3138a229c44e889f124626444db834d069e1bac11480e909aa134c0fd87f30bfe2e945c3878f046603d43e3807f0b66306e60d88bc9213300c5bb8821175a05541e8875b1546285455082c108be307c2a085770c7601cc14d82b10f121e141f78ba317521fd418d883b10ca2c8c43688670f1a2d445d58ba50702202c4e089c3138a229c44e889f1336269c4c889b70e221c3c39c86ed0dd61f1c0f1827d09aa134c2c48908983f20845d68c030c7a1a8441d8c1d90ce2f3260bc7fb182b219c42f4c0390422eb40aa815d02b61cdc5518a5f142a300c049883b08be21b44338b511756305431e86a110a22e1c5f389c11386229c44e899b1322305c141828d00e6306400d4c1b93a2259260bcaa314be28541f787f70642006c60b80731833137c2ec4c178eb61e2415b8ba305ca1bac11484cb099213dc38a8ba4982b15dc2ae84bf0bb1304e4cd870e98072a8c52f8a151542161c60985410aae167c2a98549174e19044108829175a2cec0ae8155003601cc0f08321050e0a6c20c83ef107620fc216845d10d2219c3ad878905762c8c5d48bab1746300c4058ba51382270c4e2878f114e227444f89231336269c4c889b7069a1c3c39c86eb0f8e08cc13e85650a2a242648485b3113625aa609caa3142a191431e86a50b4e2eb4412882116762e9c0aa8c11107e0f943aa4c118ef61de40394c0f8aae3036352863c98170c5420583f09813202c5d54c0789a62d92602c5050aa61322601c37306f630061a08b0897ff1aa45e64bfd846208cc5fdc00700fe22544ea88be97f322fc03f4bf797562ddc5518a5f179a186c30f8b65159e03f42fd85f90a121a843558b9501260a445fac82b16752fce26084bf0e9d2fc61d5813c97df040c2fd4bed81aa177a5f5c21506320ce400d84e30bbd2fa6106834497cf1794405837307020e641c68b23159e2c241898bcd01b61774419834297cb036c2ef4bd797ae2f525efc38d16312f5e5eb8bdf04362f8e58c8be1872e2b7a5efcbd7070a0e0410d8ae297bb2f342ec84e917b72f6c5c3862116c12f6e305860f16c92f6658d860f163d2f5e1b9834117ab2f4c58c838d15f52f4e1bd838115fd2f465c4860b17452f365e68bcf979e2dcc3058b76979f185c3028b86979b2e045c886011755) (ReplayFast.packedGroup 6 0x25945c3889301ea22f403f494990a6219c4348bab17521fe41c084c50dba202c2d48ba3174a27142d5875d0f1e227c4db87c6912f0fac3234683836e2e9c4138b950cbe2a8c50a866100e6106432d8821175a297c31a863907ea0fc41588283085a1134230845d18e22d440498b230b42167442e886717560e0440589c1114e248c1a780e90bfe2f320dbc949175a30740db8683112e31e463b4c7383fa1c2a60ec949175a2a8c52f8683052230740498461112e1d2c0db8c7918e530760db8949175a1a0c44b8c790e8a0a2c5518a150a9601cc20d8c1d107131e63a5874d05220a4c5518a5f142a20040ef80930b3a15542cf85ff0036310e05b87f883bf200423086ab10c906de44b868305162a8c50a81b70aea19bc03941b792922eb434188970e9a1d14148829305162a8c52f8a15107e20dc62183e107ca0f74208841b003601cc2a585730ff2024c2f0884d015e033c0ef81b69293225c341829105260a2c5518a5f142a208c4a48b950ab2155c2a8801b012601cc0ae83230cc231ba63bc7fb179931d605e832c98e7307442f4c718fea20e442783f098df0fc4636c1b50c8131ae0ae864098d3180c5b24c6393921bac603c8a113292ffe077834e916708bc1a648978d060a441458aa314be28544598897175a208c5ca815b02ba05540498c2d182201cc3a7865f0b4e18f244bc68311660fb444b829105262a8c52f8a1517fe20fc41d875b18221d0c3b9886d10ce05440bc814d0ff22e8c5a88bab0036024c4018b230702202c4e1889d13221bac26584c90bc214146038b7697ff1a0c45983ed112e2a8c50a817d18222ffc3a48c5b9072212c3fc4bff8d060a2c5518a1502fa01cc33683eb1822225c1488a5f0e9e1fcc616883910ca055c4338bff01252fde27d8b649167318c5518683112e22cc3238b9510462eb462d8a1517ee3044417866f10ba319e3fd8c6590022f325fbcc6314be2a8c34188971166191c5ca8823175a316c1458a150e9e20e43f987f7185a21b4433886516a22eac216845d16460e0440589c1114e248c1a780e90176061c039866d17ed318e52f8aa30d06225c4598647172a208c5d68c5b05260a2c50a878d0e921cfc61f8461174a0fc43fa831b062a0c8c41c8b231612006c436886716a22eac1ba880b1382229c4cd870f09ee13242bf80730cde31762fa8bcc98b7316c1f887f5107e1cfc4324c5b87ce20ec427883f0e861fe2459c8970d060a2c4598b9510462eb462e8c5f18b6318c42a883a98c71a0c1458293052222cc5ca889710462eb462e8c5f0e9e1dcc5d1875b18b62a8c52f8a1507e2316418d8315064621b44338b231612006c5a88bab06ea202c4e1889d13221bac26584c90b46024c3558c618bb22f3262fc73f10a220e262ec7f70e8620e442a83f098b71d3c4178c5907ce21643fc4c5987e21fd442f48b39546285432288b30cc201ca620c6a70d4a024a44bcc41175a1a0c1ee83e507c20a441458aa3142a106c2088417188e01cc5a88897161125c644e89190655225e5d288970ff6219c3fc874910bd22fe3f9874e912f2eac1c683f91546297c50a880b1382270c453889d12e2266c48c8329065602f444b878d0e9e1fcc6168c5910ca02ec33980e9036617b404986a9170d225e05e8aa314be2a8452e8a130e221c3c0f18c590fe62004401874f170e2c8c61f884b0a0213fc119818d106e01fc33688bf16ee225c0618895000d31665518a5f142a1fe43a48c2d10ca217c05d88330366024c2cc86a90b0a2e1c27d8b6518af13945e64c558e562052629c70b0e0a1c8410f4c4b914e304a614c007040e30a2620c68307ca0a2c5518a1510462e5420d8c529167197c32246839546285434188b30fee0fd46208c4b175a208c5ca841b0832314e3228c4d8cbe01ca625cc410d0622cc3fb83f507ee2a8c52f8a1508c230fc623875498831a0c45987f707ea0fdc5518a5f142a25245d6846108be024c2a58c4091671a0c5518a5f142a22cc5d68c4b187e1d6462983f507e60c841918c4d0035314e52f8aa311662eb46258c3f0ea228546234c4b91662eb43418aa314be285423083f307ee0c84191801b18861d5c623c41b1821310e5518a150a9e310620d841900e522ce3418aa314be28544118b95116615644a483f5186b0c84191801a9293106c62048b38eae304433086448d072a8c52f8a150d0605ec459815b02ba30b44648c3f175a31046088c3491931d443ac82bd0aee01ca459c68302f62a8c50a8c1111651a0e0a08aa314be28545508a5d14261a0c053815d016a0c8c0a880b102ae2e541f78823085a312c5d6845d08be11346088b2301262d4461a87510b0e152c2ce859f0a821fcc2ff883f10722e945c386490ce2219c5d5838117ce27044538923129225dc1a6834f0c6608c411980f50bd601fc45f8897112a001c25d88918996177a341caa314be2854616868302aa314c00d832107de312c60887508d07311c5d58a1514be30b45ca8823175a1a0c00d832107de10b4625845d089a1d445918b510eb61dcc1c08ba3101627044e188a7113a248c4c8834d18861bb2341c68302c205f40bc8167188e2eac50a8a5f185a050444883ef189631343ac4891896a2a8452e8a130fea0c6c18a883f16462c243ad877306f62e8c40589c11386229c44e88c913221bb437581ff040e)) (q (ReplayFast.packedGroup 6 0x32e61dc881a996f301c48e4cb58cca1762659c9c11963277c4ee4caf8e1e32b662089c099571f2c654c9c5138e26da653c6a10bfd13e627c870e994b26ec4e44ca3863e0c7400d48f3937e23ca650c3a9102d27de64e89f6993f21b441b4c9d804600841964c9b8e363266274853e992f1dcc41c4959937e256264ac4f70e1d30266048918991310842594c8586261ffc1d1836c9907221c40a4c7b86ee08bc1968715188b245c620c9df1335309e2bf8072984b134c3774c138ff621c440c4bf78aea32225f3c7090e0e16043c08072934f16944d34a1385261d624d3c2e3012525263fd886f10b924260aa815d02b6242400d8287051a01cc2a48092921305540ad854d0aa601cc14180928d071564149801a8a2b15dc1588072836f06dc5d38827172a1a0c28a8909036e2e9c4d38683104e19045ca4515934e1a0c0db8ba7104e2e5432081b7174e106c5518a15083201cc2088b511292269c28a868310422eb44138b9514be0f7c0ae886510c61fcc3fd88690c7a2eac5d28ba90a9a1e3c622801a9293269c34181b7174e209c5ca8c871291269e4d38be707c6284a5f3c1b7174e209c5ca89a702aa20845d68a5f1546310422f85150d0628545098417083201cc5f3841110be20dc5a887f30ff61e0c3c38bab174a2ea45d1878f188a08946134be7836e2e9c509841716120fe44138b95134e05744108bad0d422e1c52f8a1510da219c434884d16a22eac5d487f917ce270c44e8919071a0ca40fe8c2717461b746414a13836e2e9c4138b95134e1a0c484c909107d269e0db8ba710422eb450a8aa3104e2e54341851514be310422f8a1310ce21b45a886a1170e2eac5f389c3113a246432289a7107e0fe420d841708322c24039838d0ae630924d3c541036e2e9c4108bad10d22ea4433886d16a2209c5ca86a1170e2eac5f389c1114e269c52f8aa31882117c3ad883107e609ec61b87389427316441b841b083201cc2bb86448a2b1a0c0db8ba710422eb44138b951546285450988511076106c20c8073106e15dc28a83e30c8914560db8ba710422eb452f8aa3104e2e545098c41174a1eb45d4868310a2216c16e883b0836285420c8073106e1e1c5d185810eb6105c584841116a20fe43508b8705c21a9c42b878d07ee057428a8bab190a2c8c1ba8c9315da31ec4538c1318aa2fda63dc917065602f42f08c7b16ed324e1ba82f1045e08143888c91849a323e4cd8c8d93be23e2642c37106d20ebc0874515836e2e9c4108bad1426215c4138b9510b6297c5518c4105ba0fdc3fc868310a220ec20d8a15083201cc41b87871746105c3d68ba9184e14541124a138d0606dc5d38821175a209c5ca8aa314be284c4298c670b42190c1ef883a988b0fe420b83e5188a2c22509c683036e2e9c4108bad104e2e545518a151426252420d8073190e32144258c8b8c7a32262bb8836990f0f8c3204c85836e2e9c4108bad10c221b45a88867175625244348ba914262a8c50a841b00e61a0c4138b950c82105c584838d07f2202c4e1889d12320ca40fe81b7174e209c5ca815d0d06297c50a863d0ff2309c2a68ba319071b7c00d4a138832252634181b7174e209c5ca883f12121902341c1b7174e20845d68827172a2a8c52f8a150cbe198403984190d061fd44a48c671906218450988649907310431b8c8185060fca633c46108be024a509c1b7174e209c5ca868310422eb44338bab06362c8c18a8b0910da2d441ba880b1382229c4d38869175220bc1918a5f142a0c8400d87f70cbe2a8c330807308321e34429885114260fcc323827b055a150425f87390e161d745d14a138f1a06dc5d38827172a1a0c4108bad10ce2eac18d8b23062a2c244368b5106ea202c4e1889d13222704453899b105e25241918a5f142a0c8400d87f70cbe2a8c330807308320fb431c815b01260b5c15f8ba503fa1c3c38884f7045e132457684cb04321bbc5d149498d060c8c52f8a150642006c3fa81b7174e209c5ca865b10422eb435285530c8e0fa443288610b4a219c62e4683836e2e9c4138b950cbe2a8c50a866100e6106432d8821175a297c34183ef07e20ac4141815b0c6e024c41c886718ca21942d28c5c8d071a0c0db8ba7104e2e5432f8aa3142a198403984190cb620845d68a5f089a118422e845f16a2024c5918c41112e0fd40ae8c67085a297c50a894900362e9463f8a13174531fe36f87f8942720845d68c0117521d745094c018f5621a442e4a13904e2e5432f8aa3142a19840398821175a284c417886710d22eac5d487f90702202c3c781ef138a0afc44f82e7136e1f22509c587104e2e5432f8aa3142a1984039865b16ee20845d6885d0f1a16943d58ba91072284c15d84cf18021bac4c788a71246266c1a7870f01d213fc2ff8b869293161c2168827172a197c5518a150cc201cc32d8b7710422eb425a894910ba1e342d287ab174a284c5d44c1d932230264ed89c2942720e43ad878905762e8c60e8c0114263022600c37306ea3002509caa114ba284c63c822f15da31ec4538923069e03a42ff8b8718fb03d40798bfc98f7263c37584d318aa2d9263cc34d0e2231de4948c719376268260ec9c113862714453889d113e248c4cd8991136e1c443758233045e134c26a8aed16ca307462a8baa983b2a8452e8381069e1f1c07485b30bfe) (ReplayFast.packedGroup 6 0x263c72dc75b0dd53966062832c9caf1cac53f8e55845e1c42729cabb11461a34728c823153d393e4f08927938e249a726c7111c972784724c9c7133d391e1028329196e3092722c32d1c87174c3774e4182060e9c09e4e3f8142027c1b983931c7538f63ca8aaa9c7729ec71cc103027938be11887109c57018c4f881ed043d389600a80170dc914e626284c10a713886050809f06e60e6409e8a7a91472a5c54d8e21010a020445186c310ce1ac2451c8a31032021404087fb0d62195435948a391462a6c54b80a50142027c0428a3300c227c4712860714f604dc07280171c5e144429e8e2a9c5f2a5c54d80a5013e0214519806513e238e427986031c5e2a4a71cc71f1c5538de10283309c6b08143774e2587763892719c71915562acc1178e2d85e209426ecc4f70a6d228e54d8a97114624ae3008aa291472a5c54d8e21152e19cc3618e2d15363894050809f00c227c445180fb075e039409f48a381d22a5c54d80a50142027c0408a3300ca27c45438113002e02bc09f8373078629fc6ec892b114625d42f6860309ee2a4c29e871f09e614da716c0a1013e02045198e2d1c622adc68e8111077604fa718c605153538be28885369c5b2a6c0408a33015e044c7108d1d8ffe3472715c603152538a60fe875b0ee61bb45534e2787f62a2a712c60714f5388e1d18a869c43181455b4e1d8106018c3fd885f10ba20e441b8e1d07ba0a540fb8e1f83f21fe270ec08500ca1d543a88635098e156a70dc819090e020c04084171a3a119a70cc0a501461e943b687ec9c2f0ee41da8a7f151e385617887c89c270fe41944e118f1a1c3a707c3a9150d38364ef89169c170fe441f4e098772205a703cc1d0dd9381632a883a9c0736d45574e018aba191a6ffc8691071329e4008ca69bfb21a441b49458dca1fe2452c8a5128937ee3ce870e9bf3227c4c986ec9bef028c05080830102205c25887ff0ff611c26fac5b10f8d37ce2d887cc9be310b422184af08222a2a6f7c79d0e2137b626886ea9bd703bc6f4c42f069d379e4408836908322044204de58c9220fa6f1c4cb0bc137863ad883e9bbf08bc38a4ddd862e0c6400d47618ec2376e26a86ea9bb30d446ebc22f1555375643388369ba70294051875b1ba3220c3f84dcf8eba1baa44ac9d5112930f661e807e9b9b0a9c15084849b971f1c62589b29b9310dc07a834e8e271e343894dc7837a10dc2414dad814602841c6837b1b5a2a3a6e2c3fb0901370e11487109b830e346dfc3fb065136f63ad86ec9b7720845574db98eba36ba458c8b100bd36de1028c249b6b208455d4c318ce619e46184db38fd62aca6d8c44d095d36be26986ea986318f454f4893912630c26d6ca871b57114c2584da9818a0caa6d3ccb70dd9257e4e8895e9b4b12fc2b984f299b7220c6d18cc70f06336a6d1c83b107219bc6944d2b8b8634aa6d0c0b70219331e2128cc69b3f15f42bc87049b3b0e941b44d979b2e366e3348787106d365e66e8d969b33074c33586d29b2f20dc41c866b198d36565fb855a9b2721744308457134d36462c18d8f8cd601ca6c6c57f09d9362e2bf84f29b1300ec01f85ff14ad36166c087870f1236126c3cd810f0a1e0c6c2cc4d00e6360e212883a9b0320dc41c8423189b19846264d7f8f5616ec3f74d7d88a621826bdc3bd03aa04f26bcc4210685355e6ab89189aef093c47fc8ff114235d64e4880a999b07546664d118306160c6884d73860e12aa6b8c2e104ed35be11b82749adb08e41b64d6b8d2a14242fe4d679ace24626b4c2b900e5359e44e8d659386202a6b1c83b107219846084d6186e6206a6afc83b10720d0c0c38c109abb0eec40c4d5b8776205a6acc7a51291355e4ed88fa9aab277c4c74d5385720d126a8cc41131d353e2d586d49a9b1fcc10d871d0e0d350e21484271a85352e27d870e9a931b6c3fc4d478cb620fa6a2c3b119e1350e3c1807292fb27444be498185f612a2463c31508160d0244dc98100fe226c4634d418fee1d4269fc3a3103534f625e850c9a77105c41f4d3982ba0fda69bc77f00e534d6210883a920322944804d33938e23f2698c67f109134be49188a711f2093a696c02500461bba695c77f0fe134a63c18d1099a3200c2298cd09a4f1e543874d258f2a1c42676c44719d9348e18d845d07e1348668988fa9993217c66488609a3f0b7c0494d1d8746206268dcd17127d24c649884089a330ed440c4cc5998a202a68bc9db1231345634685f89a27276c4c84d118f0a01ca687c7fd0bf1343639288149a17198c684c4e50bb1341e49189df1279341644f89c491bb274446e4d0393ba340645389c1101533fe4e289c7128133f64a08cfb913e27144054cf98e5632e267bc1b508dd33d6354809291bf275446f4cf3863610441f84cf1860e12c2677c41707e133b618d836a99d731c438a4ce99392339e638871099cb13ac0394ce3914223fa670c69f0aae191a66fc68d0c8133763c48072999f20046674cdb8cda20da66cccb1122d335e48c889d11f6093a66acc03122d334e4c88711113a2672668c313073a0daa667c6970bf1329665288fe999b0c1c2594ccb8ca21902490c8a51241332635587ad0125331e2118072998b270c661c9db12320cb2660c313073e0db24b7c8a312dd32fe43f8818997b21f440c4cbb89ee17ea4b6c9db12d9))) (q (q (ReplayFast.packedGroup 6 0x219c3fd8839103221842438e1b08560f6c3fc4eb78106021475b4beb9d7a3aec04180851d6e2faa75dc083010a3aea28fc51f04a52fae75e851d014a02840418061010a01943dc8beb0ce23b1643586d697d7021475e80830f7219945f58aa29d8720042fa4e2b86321fe25f5c9f11466182c3108a9b1526200427487f90e0a1c2c5f587231c553af654f8ebd0f4a3aba760c77d014a028c43d8ebf8e321fc275ec77d0a3a029405180a1010602143dd88690dae1fc455187190e362adc3108a929d771b6c3db4eb990022172644c0a301420ed46444eb78ee61eda75ac34f18fa0d32460c8c100fd3ace05e80e902693ac63be8dfe9d5f208c55d4ead9c6638ec5438a8f1d5721b46be4ea981460284216842f09622a3a4c4c98b1311229e5438381085a147440589c1114e248c3058a9b1d373a6c2fc4ea7810228cc06d80d502193a9600b815d1c013a8e29b8a92913f227c05e891b06553a8632d8bcc9d3f1d743764e9782ba3a5c3fc4e9d89b61cb274dc0e9069d0fb62ac8c2f07da191a74cc605152d3a5e0428083146627c461687b69d2b20042fc4e938c162a6a748c0a1013e0eec44e4e8f83fa1bb2675cceb12e53a363ad87069d1721cc05180a108a60ea42584e89871a202a743c60b156d3a1622e885e9147182c551451d8a3a228c04280810cb619943564e838ffa206273fc08114660494057810c93bb277473cc9df1365398e18a83f09cbb10b41fc84a89c67028404f837306f60e1c5418a7b113b036c09f451d8a3a227270ec103075e04f244ec8a3010a020432d86650d5d147672e86971546228c324851d156e1884549889d1426228c05280a1013e04f409f85f11977175c29b4c8d814602844368daa913b228c324869715463974350851d156e18845498801014a027c1b98c8d113a202c4e088a7133632ec70e853709d21cba70ecab3010a019427b85070ab62aac3978e63155e36fe3c7870e99770eac5094c8d8d2e2a8c72e86491146147455b80a50142027c29f853d0bae17c409b8a12913b192434b8aa31cba228c28e8ab7113a284e3128a7a913b192434b8aa31cba2acc45180650d42147455b83731016188454989c3113a26444e088a712462a1c40080a50146028404f8085146627c450985fb0a6e03a407e84cb09d2136c00d8aa70ab6373c55786e30ff230d40fb834f15161d5c216842f105e20d42578a8e94272adc1b9880b1386227448c89c1114e266c4918a870d42028c050809f010a28cc03289f109ee17c428381370ab62aac05e80db019e2a0c00d832b07f2284c3918a7f1ce208bc43684af085a0d32509caab15661cbc1de870f151e1e343c783fb155e2a2c4cac6e3142514764008085146601844f888671032205428e8a7f07861cac39083b9075a26542fd8d3d0a1a177c00b80de932b0204519806513e2043400b80af11fb13bc2ef451d90ce200440a881915661a5c551867315562654553871f1526147454783c11ced22860748cba8a3b1c7c54985b106e6219c1788e7f136626dc4dc88a7113e2284491899b11fa261c35f81c314f60ebc543822f1c660d3428e842d1cf21c5a4cacaab0492219c40a881906e62acc3738731132a387454182051d06217c6aa8a8f05e23234543845d1b7e2a2a6aac37310ce0ea42438a87107208bc3ad8e7d1aaa39b2741ca8315560dcc4338ab301460284042808310b61edc7418a8f1c2612ba741c24906e6219c1788e8314f60ebc5438c8d845e09346468e7c9d0711cc5418373022a0f1419483f907f620e4545873f06360fba70ec6e710ce20641b98ab31aba0e8c68c8a7b150e2a3c0e1822f05e2387442f878d0e22266c453893d1366121470b8e7b87f238a63ad88389c3b219c68c8a8f10320e8c1b98083010228cc032806313e210b470d8467090620e418a893f0f161fe444e8c2d132238a473a499586e6219c48b8919114e22744cd893f132a2a0c6ae83a31a3229ec5438a8f0386395c1788e7b0905265648e88a1132a245c453899b10ce029404f82051cda1bbc3ad875d09962abc29b8e1d1c2313dc7084891817a2242740c42d1cf21f2273fc8670f9a1f2c3ad878d0f1e38745574e7d9246266c1a687111cf710b473cc78d10bd39de3118a7a9ceb03541a34e3b8142027c1b98381073238ec5434e7381b629ea738c3c701b60f32737ce250ff139b610286ec9cd726844508929069939a61178205069a1bb4732cd55124539763508a9f10d2386670c8e53904e2aba451c06500c2228c72986970d4219c2729ca971ca62a8c72e8ab31c06399430b8ab71cc31c947304e658eda029405187f110f6399a72ec8a31ca62a8c03280610ce218d472e8a87152e18545498e651ccf185c55b4e65900a2aec3de8673014a027c0428083146601944f88aab0f721e544108aaf1cc63994279853709ee17c4387899f113e27844248825085a2a2c18d87f906d60dc437183ad04813996041806300321b843ac87f906360a52731c08300c61dcc36d87570ff20c6c18e82949cbb2a5c30b8ab71cba398630a8a929cbf1ee43a74e5d8ffa2aec4128a8b10422abc3de8a970142027c0428083146627c455587b90f2a186453d8e5d0be2141c09e8c3507820eec1e187f9151e2a0c53f86db19262a9a72ec0a5013e01944f885370a7a132c72b871f13362a9c27988a717e6) (ReplayFast.packedGroup 6 0x29aa78dc86f1e5a3c846ff877d0eda1d6c70d87fd102a1c9c3e78eb910be1a8434b86a90d563cc478d8093149e3c9c52f4f1b88aa118c78d8f1c9e63368c797c029005a177a78dcf1b1e5e0fec5a58b510c2a2d22797cb351666185459d4f1d967a2d4c1fd8f1c9e5b1ff46864f2b89861572790c86f1c363c4c3d587ad1e421ff404986ab10c23ca60d885f89e431ff47904f278c2a294a792c7190e193c8e39388149e2721bc3fe8f1310293c7e3f487ef0f06171a789c86f1c361ff442f8eb90d521aac78986970d421c6439287271e2e3c7c23180931e4300ec01f85fa9e3f0fe423382d50fda1d6c3b68f1d9e362ec44138b969e373c64785838906ee2c6278ccaeb104e2bca78bc7db0b8e3c562bd88369e27115421184250912024c4f58d2900e620dc2bd87ec9c3721bc3fe85e500c2018c05180a519463b046fe883b154e1d6c1fc8f131e2a217c3f7872714fe386c541842b1d163c2c1bb8a869c371794651883b0ffa386a78ac86f0ffa3c52789c86f0bca328c41d83f91bfa1d6c3fe8411082e2a3c5418f131e2b1f3c40a4f139d822a9c05280a310de217c3f7845d0e4e2a1c53f83751e153c3e0498c671e1d3c462328f0f8d562182786c82917193c2e1028efd1cd93c2653980929e0f1fec4008b909c1f383c2ff4f05802e00647064d219a42093a781c827174d3c064138b9e917b274445e4eff904e2daa77eccb706513bee27d8ef69df312fc2ae4ef78e1e35443754ef5805206146944d439bfa20ec6a18ef11a523bce014802d0bc13bc60c285dc9a872c0c5048d429ddf19545e64e6b9cd61c5a776c7650dd93b76453865b152e328c32a892a9db31c9470c4ec98eb63b1e17887cc9d47029404f84f709f63a8a75bc31b06e137764f88a331bb93a5e4e389929947385c55b88a715361ff428e8083010227c4519808500ca17e42fa8ca310ce218475c88191dda0d742338e970ff20fa476c8c349d2f020c70b8ab71946219c4538a9b0ffa147443085f910320d740408065010a28cc75c8eed08ce17d440a87f7098a14343928e970f6e1d1c3234ca393e228cc54d851d1c2e2adc3fe88a70bf23adc08485f519461fe46168e0291b7271c46d4ca39d8e3b646514eb7957614744538a9b1c2e2adc3fe85f509ee17e432d8a9701060204777846f1d6e20bc43d8ec89db3130c3234ec995761ff4041806313e228cc0428edd0f723b246dd4eb7950e14744538a9b1c2e2adc3fe865b152e17e42fa84f71dde2a3c21c8819102a0dcc54384f701d202045198aab1de204341e18a7f045e0d3c49489bb13421c5c76c8eb69de32aac27b80e91466021400b850d0e4a2acc1a78c771a4d3bbe543808114660214032887f1912206454183c1077e29ec0868da114fe031477087f90db62a9c555820518f53bb61ae83c1090e04346d088391dc21cec3fc4eeb90e62062774c4811a0e0d3a773c74d0c8d3b963ce8e549a0334044914ee3904a2a2a496c94712593b263fc874f0ea215640fb8ec89dc3005c05a8e009dbf29ec0818a869dbb1fdc4f88a33104a20845458aaf185a05743238edb8e9a0fda754c4431d5210bc55d886d151d3b5e04080611da302e40af4ca393e228cc6514ec78102018418d831f02bd3b1618987f89d5f0c6c3fc4ead8eb61e343a84e77877a12a2729c10d1b42394605a83f09c2f229c32a8aa30cb623f630b8a96914f147405280a100c2019454f88a70ce23b1475748a78cca2a8c47e8ab71d262aac28e8a9f0cca2a8c47e8ab71c2e2acc4118abb1d8613dc40085f91d5a27c4519880b139226ec4d0870f0f1a1e3c432885d155e21b454788a706be042461687f89c33029404f8a33010a14f429f84db0a21385e54f8e171046386455d4e179ca62a7a707c50d002e00642628e0d864a1fe26aac0a501461e343ce87ed0eda2aba5f5c41708cd23f63328aa317d62a9c28e806300c23b447288abb0ff6218440c881510ba0dcc47e87270f9e2aac53f883907f2121c70d842b150611741028a87045e0ca47068e7c91fb020c04287fb10ba218440c88150f6e2aac559878d06e610b4031806113e201946aa875b10723b1c1fc84871c361b84547842b15063b5c22e8941150e271c48d899f0656395c05e88fc9aab2aac55987fb102a20645538e0f0e5629fc73b89c7136e1f2470b82f1150635545474e778e5629fc4c9899f1cda2a0c68e8e57150d383e5498731078639da6f8c0a3014210b46f88e0f09613b6605280a30f1a1fb43b68aab0f3a2aba6f8c0a3014237c276bc373090211fc0e182f114f60f0c53f4ed594fe3b4e395853c9da32a7c4338eae9d9f29ec7488a829d9b13dc6938aaa9c7f10e41a74e339c6638fc5434ecb8e3e326275bc7951565394e4348eae97d72a7c75b8a931d5e2fac4178e53156e147405280a1013e01844f88a3300ca3b14551867109d214dc74984e91002141c2fc85df015e006c36f8c7f03da1c2a75bce53156e147405280a11d6e3b1475ec62115453ade7578a9e97d7394c55b8beb153e147475b4c99814a027c64c4eb79d5e029405086d715463ae47494e5397d62a7c75b8e529d7726ec4dc4eb78106018c4f8808500ca1dcc36d87510e9e156c00c84bf052a1c146298315082e1fe4406883897d7147404180851d7a3aec5f58ab71d6e3b1c3dc4ec9986a0a52763c06300c2)) (q (ReplayFast.packedGroup 6 0x294c54a8a07152e2dfc4368b83121e202c1bd8b03062a302c06683ef02c2231c0f582ad189a006c039883f0a0e13642be8536921f1e542898249138627247b689db13761d8c3b28991137226846928d27045208cc27b826f03fa1bbc26584b709ae14dc4a785ab137e1f2c48782f298eb1ff43a9c72b1035049e12b8b1d16e6294c54b8a0901d21d4c3918f7916063e045c0812706f6202c4e089df12460d441148f7d0e46040402380fd04ee09d417d820f0126006c2848f48824f1c8c7c08b81024e2e0c12b8b1d1ef22c0c0748c7515920de440589c3139227044ed89bb13be24644dc892306a208a47298e5116fe22343128b769ca3294c50487951ca2266c254810d05ce06ac3e483f10eb61fdc7bf4c759ef22c0c39180471f022e041bd880b138627044ed89df1232248c1a8822904ee09d425381fd18ea04fa7c0c7fd1035049e3918a53152e2004436885f10c21aac34b86a91e1e0bec17084ab096209dc207812703b13dfe61a84dd0e09394e1fc84a11ca53de610d88c68ea7095c52987531ef23df620884ad133606940864f798ea62dcc080881d808e294c54b8a09082212ac25682fb0602073c04980730a1216d429b84d91b16160441e47539ef22dcc3a9881c9ca70ca40fe82709ca306942518e52903b2e0c2088257103a266e1918e50903b208c5ba8a53021a1a8c0d5868307e51d4e5bc8f791706095c5b98a531412011c07e881d16fe0c1c394827904ee07f411481e90036091c28382d905c214ec29e84cb1b4a13043ef86ef0ea6263c5be89df0f3a266c388481d96e603f47bc8b83103a1fd42f9841107de1a0e5298a97141220844118b7d16ea0a2c62686830c7920767bc8b8316e620745c080fd008e04045bc8257185a2c727bdc5070be930b63ca8a53152e2824410882316fa2dd461687f9062a30d4581850706f617d4405869f1eda024c3ad8291185d3de65b9880114a62a5c4368c3f90be218435586a1187e3dde5ba8f75904e2df27b6c9c31392276c4dd89911372268437687c90e2207f47b64f738d4221927b6c2e7045209ba40ecb730ffa1cac40e4f5f89ee3d7a7b3c1a302ee076212bc2570ffe2e044028b731eda095c7b387ff100a3dc65c08b73179a184c5648f6f808e35ea7b3c2570ffe2e044028b731ed63d9c7b6c60f16bd3dae5b9861315913d9e7b383a504ae1ffc4028a0901f6011c5e681d5095a3d4c09f4f6991062dfa7b3c2570ffe20147b04f65910a2dda7b1c8c716053d864428bcc9ebf16ac29b4f518e42205a12bc3a51ea22e0443f8817074a0c6c1b482571ebb10442554f5b8f8e39e673c899a9eb31a7c7abc82316e9207643f881c9eab1cac40e4f51874a0c6c1b48239047633b45298a97141220247a88b73179a183c3098b5f159203ec0238d8903aa006c09f80930a0a16e429e825709523d4e205840f01c93d465298a971412040c08581091592024c00d86250a162ddc7a7c6950be93d362aa84c89e9722342e287ee9e93137429d4f4789ce1c127a2c3f707de05ec4644d378eb61f323c0c7811a6d3d0e1c6837b1696111c58e490b8a06242c4aac9d112a93d063ca8b7a9e7f271c4cf87109e7b01bc036878a9e6f196c41d846b8c8218f415e817b17ee01ca234c1b1036a17e21b7c46b011a11a21b3c36f0fea0d9a79ac66f0cda01ca6c7c6691b1d098613182610a7d3c7e037807108553c760da846c9e371fec43788149e33202c707ccad0e2938261a28341030a03826c4c45101fe0daa664c02d0e11319e7078d8918ce00ec01e8087011228fc6428cc917d637fc3b68f1c97d710845f54cc998ce299c01d803d1c1e28fc6428a430ffa21bc6648a3b045e217c3c68711134226ec4948e090f9e37fc21084171496291c78bc37d1c3710bc1a64e0990de350e3fe881499931c9c7044c678ffa3cd470d886f19921ff479a886f1e5a386c78d87ad05aa3ae434b8f1f0e4e3c6c16a87ad10de386c75c86970ffa3cd47968f1f1e2e1fb47078c67143a2c345d28b691a5210a46d1861516f5319e4378e1b1e5a1ff479a8d891e361eb416a84631d721a5c78f8f170fda1db46338b29104e2c82633c86f1c363cb43fe8f351b12319c78d87ad05aa3ae434b8f1f1e6e3c5c3f6876d1e322d046a18ae09e3321bc70d8f2d0ffa3cd46c48c671e361eb416a8eb90d2e3c7c79b8f170fda1db478c8d431e7720ac5cd4f198eda3c626a1c86f0ffa350c73ec3731031350e1178f1b05aa1eb44378e1b1d721a5c3fe8f351e5a3c7c78b87ed0eb6118c046842d1b12383c1a68e7d1252277c4dd898f13421c5479d8d43106a3cc4504875b1a52062427b8f2d0ffa20ec6d1818716062d7c28b86f103fa0d241a383bb1b4217ea79dc8270dd6134c5b14f378e322e5c4158b3c9e37386c3fe8f351e36024a795c20f0e0d3c6e3fe86ab1e513c4e1178e6a9b131ff479a8e1b10de1794350886110ba35646c487ad012606b40d886410c8e17fc32f8f2a9c1f1ff479a886f1e5a386c2f283271e261a84430885d1b12319c3d6809308ca06c47074f139e263c6a68fc03d1a3d3c4e3fe8f351c3621bc3b687a51bfe217c78983dd18ce1d540098d949e371ff479a886f1c363c6c79c8f369d6f117475b4f398f5a117c42f4f379e3a3c3a79ac6a918013cce59a8f2790562dd2790c2fd0f5a1fba78eca5b104e) (ReplayFast.packedGroup 6 0x2dca616cb7b10fe2e040938493091a12542238b1d089a2e0c2258473152a281c18a88c706860994487880b070e3d8456480cd18593ea61bc8bfe9f4f0efc40b4fa3808e04fa7cbc7450c89246e4e3891a9353276c4d44f8d82ee12b27c5c4dd09913d663ba874f0ae61c12688c1af07e124262e186d48edf20e4688883a84af1dbc3b88072824f24245c0812716be3d6412b4f698eb61f227aecc1110713a3614583ee84af3a347c68f6916ee24245c08e8d04ae2c7454b8a091f162c0c1bd880b139226ec4dc8fa71eba0b9c18087c90eb63e5a7aece8d1eb93e2e7b48b7712122e047d18e8d081612b40ea8f8b16f522f645e807e9f4f3d047d14fa585620a5a7d1cb831d1a24245c0812716be3da45bb8f891f43183c5b94f958afe1c2a7c4c8010d2e21827b4c9091702049c3108b5e859f0b3c166834c9eb30ef43138ac89d1b24245c08127186b2d7c4428c349173017c4bf88b8987f2d7c61ac62116ed25464dc89bb130d24265048a97077e21fc2088839107612ac25682b70b06060c03946839e822dfa093c127077e0ef45c08ac90c262dec09383bd0d0624243fa895116fe0c1c3948a97141210447b48c3e92a31fd47ac824904ae2c74289812706e60efc5c083bd15920ec45818683186a2e0c54b880b138627244ed89bb132226e44d0841112a22de43918e8d095e3e2461f4e8d8fe60b9c12e8e8c9f132a5c50481d31b2d25466938d251f3e08cc37584b712a1242609383bf17020ef4341890916fe2b2461a8f7f9706208c5ba8a971412361a7b4c5c50fe2104469481d3095d24265b98f590492095c58e8513024e0dcc1df8b81077a2b241d88b030d0630d45c1880b139226ec4d084111ed211cc5648c3517062ddc4118b751016270c4ed89c9137626844dc8991152e28244848d8516f124265b98a9514a224244854f698e1e13dc4118b750d1a17d27acc127077e2e041de8ac90d0630d45c18b7b0f1a1e743ca8b7d16fe0c1c394876d0fd130d63098c34912b22540034c3f9f1212ba4a8c473152a281c7cf86ed0dd6081c3e487c705e6159448984d712fe254261aca53152e2dcc4008c3e8d07049c1df8b81077a2b243098127093a2dcc61a87f510020fc41f78b8310462dd40ae88210d062df41488f58986b30d45bc872310da2e0c5bc8a5314123e3c36d87731efe352261ccce9101530d609383bf17020ef4564861318692436179805f1872243261acc351ed135066a083ee929f26fc4a74c3596e6049c1b983bf1702095c58e83b11606202c4e489bb134226e44e189db13221274289847304922a54528886d17063d044428b7712122dec485cd250466242c693490990462dd45298a9714121d6c3ae8b7d186a0a441458f59189a18f44848640986b0fbc6178c34858b0b14161834c9ee30a441f7490b8dda1bac3e487c7040e12dc17985ad121520761fc83ee83bf0fe405e832a824f049c40e8ac91f2a077c7cc481d83be049c2f28f99008e28245e6881d1ee13e7e3ad8f9d882220e27cdc1d517993e66395881e9f2f10446c7883c9f2b184c5c04f938eba2df240ec1d5027e20742564f918e562f32746ce8d0f913e1e058817901c93e160f582249efb011c09a4f538b5613dc29e4f0f83e607c41f74e29808e04f26b8c047159124660778ac8903b02bc7a944a7855a0fba0efc12710fe22142f28bcc824f2dec5b98257163a294c54b8127103a1c8c7bc8f8116062e041bd81df094e2e0c40589c9137626e420884ab05ce0c1c5bf87951c51129e400885f10c23e1c35480471e1e0bec6b841df8e463e045c08257163a3de4581837b152e282440589c9137626e425382e7060e0c042508b7f03be2e0c3ca8f8483bf0bec5298a971002077c42885f883bf20040ef44a78e463de45818257163a3e045c0837b1016270c4ed8919094e21b45c18a53152e282420888851efa12a43fb8c351ece137428384c907e61c143a28f8f90422df2728c5bf0da1129e023813b027a02f4253832d03fa09e240ecb7314a62a5c40e8e511e922e047c38b831f163e365bf83071eb93e2e5648257163a0e1c3ca880b139226ec4dc841109560b9c714ce290f913e267b383f09f0f200442f88610b4e1aac34b8f0f05f612ac258840f03b1394640e812716e621fc5c08e5110da2e0c7c38f689837306c03f4f8784ae2c745648387101627244dd89a11372270c4ed8991152e28243ca8d2504523e1c173830109423e163e4875b1f093e1e5bc8a97141209c40fe86ed0eba2df420888851efa12a418a83211ece089467ac28b07e5077e0ef8cf510c939465c08257163a2b241c3880b139226ec4d0872916fe21b45c187951a4e13dc7284f85907e31347ab4f5994a62a5c7ac882301261a8c5ba4f8385260fba728c72916fe2e045648257163a0e1c40589c9137626e45bc8a53152e282420888851ca23df41f882e705f609ac3e487cb0eb61d742d58b7d0a6e36942fd85f70fe606bc3a785a7012539463fa8e509efb0fc47b384a89ca3314461a481d96f2049c5b98047027a0724728881c9e931ff47aa4e51808e04f412b8b1d14a6129c2518c7517023944394827704f208a40f4824703fa0b647a4837b16063db618a83ee9e93202c78c89c309ee276c29d89911ca7132c3774e519412011c09d813d02fe128c63a8b81094e072412b8b1d08e6)))) (q (q (q (ReplayFast.packedGroup 6 0x27f44ea49d3942a274a4e8ca2913a1273e51689ce937f28844df49b1940a26c24c5c9f9131525fe4f9897e92f328744bc4977943225da4bac9f512e9258e500896292c328444b049e7888e33ca049c9f10125256e4f8895a929727bc4a54039804e00e2017c9e9005d24ee00e893a93bf00ac6c6492385a2248a026c0270099012601380488097009c025401f812e00c400f409393d6024a009c013012500460088092801f003c049401b94de006a4edca5700352766529801a93af292c00d49d59486006a4e9ca5f00352746539801a939f29dc00d49bf94d6006a4d8ca4f0035262e51f801a92ff28dc00d497994ce006a4bbca63003525d651d801a92c7291c00d496194b6006a4adca330035252e518801a8113022400d4087810e006a01fc03f003500f601e801a807300e400d402f805e006a49dc9e70035022e045801a807700ec00d405f9276017a49cc93b1271245649d891491ef24ec47b48af927622ba03fc97f00fd251e4bf895a916f26c445b489993622262488c9b11221001e4df800691db26fc47648d7937e235a468c9bf11a122b64df88ac9197275446548eb93aa23aa467c9d5119d23164e888c49207274448148f193a223c2469c9d111a512ee4ed84ba815b276c056492f93b625e2473c9db125d164e4ef859291cb277c4bb48bb928e22ea0d0c98b034105d64c58174919b262c4ba482d93ae20b2465c9d3105923164e7882c91872764416459392c6164a2b7c9610add12ee4a584ba8343239c0d0417591ca05d2056c8cb015922ee46680ac80ff231403f48b7918601fa02fc8bb00bd22d645a805e913322dc02f40079132001a63ec03318f92ff601a8bfc8edf02843b74e6f817239ba6c9c03f1b25361e4418d8697bb20245ee4f598db63d6277cc78f1a953aae1e18f989b5b1c847d34da5878638a26c4c3a71b1133be18a8cee9b3322146cc45b386e636b207cc03301f10bd604d82f4838b02640e240c980420322179c09b05e50826011820881ef00cc07b4235806a08d2281c0370a05135e01284d6808b02742d9401f803e01126d0c71f1f0136361568f8488d31ff42344d8b90fe3e726b1c3b5118d248e0518922991321fc6444d3d807e34f26afc02d1b1930d64018eaa938f00b46c549c5807636822e6c0a50b99144601f85108a1f00fc287450d807e1432278c02d09e1013601c804c8b9f02942e745c7814a171a2e5c0a50b95172605285c881bf00a406f40e38052038a070c02901c1039601480e48617028c185430981460c22187c0a3061d0c46051831083af02840eb41dd81420772024c0390091012e01c804a83b302840ec49a7807e269a086c03b0219043e01d810e822300ec0884245807a091211fc03d047d044e01d811289db00b427640e78052039a186c0a30619089e015822683b702840ed4243807a090a123c03d048d090601e824089e700b427944ef805a13ba27ac02d09e908960158224844300ac11042238056088a10fc02b043d26ee0508f66937300a47c349a18ae63be24c9c02d1b492646390881a92470aac186490b83860e2c2404127824e11345c18a971412242c49184931f59248e4858307152e28244418f789217358c5c08127088e2c742268b8314a62a5c224844b012610b448589b906e60ef42438ac910721d6c5bf8587152a281c5288b7b186a1e544058b79138627244e289c113b626ec4e389df132226844f089230dd6349c6928849069e12dc4c949b99216358c5c08127088e2c742268b83152e28242088d5f107620e4581837b0eb62dfc5bd8795101634147d5490f8aae18f2485cf65024e11346b18b81091a2dfc48787f3088e2c745c18a53152e1124225809308e6092454a8a5116f6201c7b087950bca2de43108fb316060dec40589c31392276c4dd89911372268448588210eb6208c7d78b7d16ea0a2c7dac5570ead3ece5298a97024e11242258093089a2e0c24988c7042e3eba7d8c5b50a6d3ebe54b8a091042208c5be8b750aae313434f863c9ef310443b784b29ac7049c2268b831ef22ddc4458d629eff10447024f7990fe243c3fe8b73077e18247cc8b5e9abf10447bc8d5f107220ec4638f3d0b06085c0394d5f862a357a4c9c19d01d62ff2487c993121e049c2268f7e9f5b208c6c38b749f3f1db441c4f638aae1d3a7a1c1cf09653a3e3f4859b0fe1358e2088d629ae33a3c4634d63904638145ba4993824e11345c1890f152e28244c9848710462dd44108d6316f9264e5bd8b7f1ae22e04093844d17061e5448784111ec22de47cf883910763eac4e38993138a1bb440581fd1e863d8a7d5ca97141226dc3e4882105ce2df4259818318213d86093844d1706294c54b8449089630d40494d71921e0efc40c490f824e12342268b8314a62a5c224844b0126243c5bc8c35952e2824410882316fa2dd436d87730aae1d5c41f828b1899243e441890e933f011c29e490f90fe2e0461a8b7b024e11345c18b7f0f2a124c43f8b81092a111c58e8a53152e11242258093085a22145bb890f133e271c4f08f60933f267c4e28d25101608a41c38d7104ed3d8642486730cfa2dcc616c5090be9243e4428b7716f6049c2268b830f2a21fc5c08493092a111c58e842d08e62a545038c2d16060dec40589c51382243c4e389df0a5627844918849069e19cc33e80e90bfa) (ReplayFast.packedGroup 6 0x34924abc9570a0544362d887caa21710cc81ec3fb207944262cb85caa20f3f5c32251058bba43ac32051038b3a1572877d0ef0c79234646880c8a2031c2c87fca370ead43f651b8706a1f70c7c3fc50f9886643de1fd890aa1eb0c74879c6e30ff137861c8907320de0fe46f050f1a1d61912877c1af0c8943b611e8368a1d705e405880dea1d31e545cc50e78ee620fa872c4c30b3a1432871c7730e1543864e48c710e2d437e30b8bcd213e2b6286ec22f21b7308c40550d98ae2171a86bca83001e004c008898aa1ab182c5c950d3830604fa868c103100a0daa867cd67065543360088974a19700444e8502fa05e0322650c71919414326402810306d617ec1b3831d063e176425e803ca18f0ea481b50c590162ad2861c4e90e194306081813aa17f13a42ec50bd89c6176282ac7ff20a9409681290bb904a2c52834c65b106e20ec834846aa173135461e50b787f220ea85acb110f2a2c32859c83b10721e246265025a04a42c64128baca03f1ffc80f50af8db61c1a856c1f1052941fe47d824ca04b41fc80e8825204a428e30c8adaa04b20944148bc515f22aec5168617179642a45ae8389145a2aec8548b5d0c022e4c81890a3204942ae64b87730db61c7c41b870705723132854d09118223602853c3fb211540968129031176e2cbc529891718060d341178bbea14b2d74851c42f165d40c63fe9030a1430c7418f89ce859b025c04d8252858f0b1c166824ca02f0d3c167901701f1427e4029054a13b134c378509b96b21e545aa509994321dcc3be8a210f22289284bcbb30f222ec284acb570f222d62849c71f102942463308d82a11f28344f9908d87823a0a845c0c51216422668d832aa10f1b8c1448750a10b0fec0de8480a107100c840c0c7065541fe80e83d1104a2aec79b8b82a0fb06a4257507b8026003c01e50798452093283bc6db0eee1c2a83ac7630b5e1f1a839c20520e3359c194506f840a1bc2834c425198e2fdc2c0864520d21782836c0bd0bb911ae41d846b106d41ae2cf89a09e6f196c41d8837057a3bcc79b9067030a01cc5fb864520d302c47eb50678cb61772812c7fd102a206438c83af07822efc8128bc888030e442004cd599aa294a832c4f71a4d418e65b832ca0c308bc586505f8ece017c4d7505da022202a5f7c80517dd416e5548a65187941661028890a0af28ec5258adb075e2cba448cd131a2e1bbc448832ca0ab040c2fc50538e121c1415d821ea0a30bc423f504f82060daa200c40104030804194504d85e228ea823c773208e3cd441b5025965e40945ae504b85e21f2a824cbc10b622daa823c7890db620e415c82af0e161d443ab84e30b423652822c6db0ee620dc41c87050afe410e0c4867098d3410c6348b76a0871804820c60916bd40fe36d87730e0e20dc41c82b91e6940f6178838908fd32863ff8ca0a077110c1a7503989c6132281bc7ff103140d65148ab720522f0a819c7ff20630ebc40c502f91a222d2816ca2d15762f148148b5ca05710bc5ae5029a03219bc3368c11204f331c41c4a9f953e004c007801112c140961fd902385e228ca810c3c11031407e1d78816a03b209480dc82b1741406641b883b084a304280bc8d71181405618e8240a0272fdc26485810afe20da673c9c9045e339a808d011072e0e3456e501195c60e4457f500f90164036806838507222bea806cadd06f62b7a529c3fb14a5402e412882316714026804900b172a1a145c3500b8cf219f45c25009975a2e4c33a8ba0a00f0a143aa50058d521aac00950038b32168c29e50019fc213142fd4fff85263d127fec5af0b5a30f27fdc0dd083e0d0a7fccff915be0e6c5604ff9870e0e1455e4ff7835e05827fac1a903b13fce3c080731fe313ac3854fef85ba0b840fd4fed8526095c3a84feb84ae1d3a7f4c0910b3e3f9e3ac8a3f05293f962d1859f09913f8e043808b0d593f8601f803b0bf53f7e2cc85cc9fbb168c2884fdb811e168c08685fa9fb310cc2218b189faf06bc0af4fd5810a02043584cc9805633227e9caf9177e377c5974fd18b4e1abc7e7c08d0f713f362d387b91f9702343584fc9805600a41a24fc78dc63f1618b87f89f87022c04386b09f831f543ec874e9f7f1b843fc4fbd9f7a3efc3108627159d3efe5b28625158d3ef65d58ad90c462dba7ddc4e50a6d3ee626d853694ef363453b4fb78366044a61bcc37174d3ece18b87f903de0d027d7c34306920c5c110404d813e01327d6cfad15be0dfc55e4fad872a0df45604fab8bba176406e89a11f4f057c3224f998012002c1924f8797463e163128ad09ef32b340778b209b1b36345c38613159d3d9e00c81f70ab61d627b2c6e10dc6006a7b0c5df030e1762531c51d0cb2298a6cbc10906d536363058625159533ce4e9860b13b5297e00a831914bd29de5d58b910c1a2b62539cb09160a182c5894a6f864a00ec01e836694d701bc0af4a67805600a41a44a3783d628da531c6350cba28fc0394a5f81aa296e1a283430572088252bc4ef0bb1294e1c48a4f840a0ca2525c42f06fa11fa523c5590991290e38f881a947f1d3c15887589477070c1ca8484946f0ab410f4a33885e0df4117834d1463341c23f4a1197e61b6c275855b0e9d254635f89510f9927ae4428d968037289400d49db941a276a4ecca0913b1275e50189d693ab)) (q (ReplayFast.packedGroup 6 0x2fea6d1c427085201ca613c839106e109c2148c2699a71ffc3fe8b931022203c3f98373157628b466984cb23722b6c1e1903f1b462edc8e48b7109ce42ac5e28d6919ba209c5d090b31052106c5a34d69907220dc38381891ad142ae8558773192e411441b87070572363a81fc4cb157628b48e78ba11b462edc81f91d2a373334c3fe8b93101e46e455d8a2d239e2e8480e8b4723a220e441d8f350ef6474e4138bc4a3a3106420d8f3500e6160441b51cf9e6e196c41d88370832106c2c08072a39b055432251c98c062e0a8e1c61115b547063038adaa37f171429e51bb897a1442815c5c50db1368e5df8b2f157229d457c822f040a1bbc4c789991882300c4808fd30e220d4412784fb0a020b3c07a80ef2291334e3ff8b2f177e1ff45c98811101e1fcc1b991bb15f208bc8df8cd3168e368c3ad902b23822edc7858e6d07f6263c5ae8c0307820d440778adaa3832aec51690b3203940ae3ad822f157628b41fc83291e16245c5db8c0319ba0d34212902a9b472be48df8bbf165e08bc41c83f9065224746718c71049e470c7e94cd38ffa2e4c4078abb145a334c41c88370832363c79a8bad0c022e0a669d1bb15f20dcc55d8a2d0eb6334c1fc841b1e1633745db4cd3a3761fcc4088327177e1ff45c9880f0ffe1fd41b98abb145a20ec8e091c917062edc7b08da3239a3d745e48cd3178946ee3ff8b2f0ffa2e4c40787f506e60efc1e191bb16b947063ad8b2f064e2efc55d8a2d15f208bc8df91c9176e39b44c78999188224047e98603049e13dc8e051c98e12337451b91c582fa0fd28dfc1fd040a47128ddc327157628b456d80ef237647245a391cf124a0d3c21691bf2371473e56d91bb064e2aec5168d1706560fe441c883b237247362ef8f3521d6472e15883f4a39310bc1fd91c7869e25c64b88924a38b1c245db51c389ee13ec8e0c0410a762dc28dfc5df0bb243ac79a91bd87e20abc1fb51bb817a03142ef8b82a373181c5c151b78f8e46d6654880a99a71e3c1dd83c3075e2c5457c8b2f1d3e08bc66942c998821c4213ec1a30da1079e16481e704f946ce73183f505b63e928d8c21b0e0d46be8c186eaa35b38548d5cd131369464e1a79193086e22f28d3c665106e20ec15e91a700e615f436786d9093646a60d481d6a34f06148a951a587460e8453b51a388ba0fba5fac1b717e946860db8b3aa33f2a8c008800f13a530a60ff8c28a33b0e8c1b4519b9cf21f228ccc3b3118d465e43c8f88a32b06ac086419f8b1a067c5fc5193869e0b2c1a84ca191123282672c5dd0bbe062467251918e46463e023853aa31b1bfc38085849fcf1fdc7f3518b8022004c01d4c9b83aa04fa3c0c71b193613a401385e30e1a199c3c051898bf6168c69e51878c4e18445c851858b4a34f28c1c4cb0bb146062f08b7ca2ff170c36c517d815e037a8a7c0bd219d326e2e28c9a98131a348a7429f910220ea13fcc09065507960f2829f04fd45ee346909ea2f3030c00351779116431a8bac1d50da536a61c58da8a2e706048b8c2bd085545be2ee85df0cc645b629184bd09dd45ae32885dca2d324746038e9e9137226c34551678cd620ea74fc2051d3d4596445914b0e3e20543f98cc913d619ac6c1514da03219ac8a651638d321a5483d5161806200d4530915f840a093a889c09d2225457605080a519461b5266ec78719b9456e16682051549455636d8773005600b4385514ba2aa452a8acc029005a28248abc6650bc5455605080a50a3a1b628a9c6650bb945460ea8e40a29f1954235514da0323d742118d8ea297028405286d6a29322f4454801ea28f195434686d2a28b011402f896aa28713543b1906ea2830e441c48b5aa27f0fec828513d94a62e5a89dc651217d43b618e90eca27313a438246bd8d7a42ea89bc3950386120a89ac22b0e2143f687e8750a267176488cc4bf20af15cc2774de1a1d6178235ec825175a40946f08af910fe2d7443d8bc905e20e241fd8ab9145644645db820514a6247468b8ebb19c624fc1298a4b1476121482b8041165e2b6c0dc81c11c722e4c35e86090f9a007c3b18765115a22d288ccaf910fe2d7443d8bc905e20fec8998b832232345c49f8a4b20ae2cbc3ff8a430c2a2dc288cd13317062be443f8b5d10f62f2417883fb22322b6c300861517262dc46d083af165e28cc5df513395f221fc5ae887b17920bc41c483fb2266345c49f8a4b1476121482b8b2f15b606e43ff8a43009a2dc409e860902062e4a899caf910fe2d741c483fb22630cac05e9067203937864128bad17963784839c61717053e5636d8f9520e544be2d7856b0f8d41ce36d870b0e0e1f5438d8bf309d937864128af9179640946f0888316ba40741c883fb20e62edc895cbad22424492893c829178937864128bcb15f20e4440589c31a2e344c812888f224e37844128adb15f240741c8880b1386345c55d8a2d0cb644ac41f87870f1201cc896c0d920cd44ae32d83f9198e0cac2759129817a17826f0cbb7040a0cb405e8de12039449e4128bad0c4a2f2a892c62116e1378e05480f89bc3196c6f18de0a24718945d651218cb642fa88fc0d90bb944762b98644a2371c1c385871f09d944661c78da8a22f13a42ef5115a13e2a62889c09b0f95416e04e8ffc9437286c82d50a78716429a888c13b027a05fc0ed510f8452) (ReplayFast.packedGroup 6 0x91a3eec00b001200348ee898b1dd248cc4e18d170fee00b401589750fba0fe41948205247f2864385876b2457208451047dd8016002400682c913a248ac774800b001200348ee898b2466270c66489750fba12ac259842d1382300c421923e8fbb345c3fb802d00561f743858a19040a409619483f9107133260058009001a47744c58ee92466270460189c919c6270c68b87f70052009c6648a1923c225d41028329065a0fe406289f324820b9c1268c9b001a002c0048975108640944b1831b247627f2920c00d001600248f089751086477425584b3085a48fe0ea902512c60c6c4fe923d869a48ee1178a1ca3c3009c01591e0a4670034005800905922744919880aa473171429f5233801a002c00482c913a200a4013802b07220dec1c989f513aa27cc183826f06c204ea774c5d1001a002c00491dd1316280c77483f907f6258c41c876d144248cc4108a2ca46f0814703ce07101548d60da9234a46720e43b6883b0fea01a40058f39052e48cc049846110c248d60d783f2a467019c0358c0124621a9433852318d363002915c61f12fd3ba60058009001a47744c58a031dd24816516800d0016002416489d10fea27c40168029004e186c30f86050c2e26c44f989db142a171409f8f890d2e14dc0e589a710b93ba6006800b00120b244e8838d0c3e27cc77491efa3de27528fad21513b53ba621c8029004e04fc09d81b901d23ba28f0c30704f147768ee91f1145947763fa91dd23ea1aa434b86ab142a024c3d6885f08aa478491789f2a3fb18944e851f5a3ba1fd4430885d0f5a1eac7948092a3bb0c5450087f523ea477442e51f5941a0c4c014802700123edc8f2813b13e547b63d687ab01254796006800b00120b2430989d0a3bb1e948fe46c191163462164c2c913f20c4c3608a67062a47747edd1ed14591b0616489f9001a002c00483bb12fe3cbc50491f5240a204c16489f9001a002c00483bb1fb6006c50e82c913f20ed4501800d001600241dc8975240a204c18989fd062a280421783bb12fe0dcc36087f5045e0d344948c711a4a1c44516878d23ca21727edc2c913f20c4c36087f5001a3cb47ed52058fea205443e8f2f14120b244fc800d001600241dd897f23eb186450a42c98d820b2443d887f10fa48ac4f9922f102648148fa8a04a45f019c0148027027e04ec916c10103b547d63608f2f14120024005800d059221f450a887b003616c4289922b13e6219c516887f140617943fa87f713de27a4664881b14320dcc1e183af12ea27f4178843923ea030c6db898f1332344c60188a5136a0d3c24187cb03221e6c80b51f5840a418c8fa522b8592488e43e91e2a42701a4013802b04ea09e4169830ca11f0cac1fc8e5b107d0b263fa88150012002c00686c11e5e28243fb806b0056423c50282c91432446c39087190ee61d6c4bc8975003628843c792131406466c4ea861d206227ca8cdc2f1045e466c38852138d821794797908f140a488c50451f390522802164d08f140a1b047978a090bca488c8478a050d823cbc50484d30012002c0068a03242647cc5128c6723d21c9c51683f907f625e44ba883912c608143b6831b0dde28844fe898f0f3a08bc16452138fea39f28f9d08f140a3cbc5048009001600348f992130fea48a61e18818a3e71ef484786e70e61423e004800b001a1fd438f872b0e4a206450c897512f2006c1b98205211e2664736875b10720fe48f9832913fa477c48e822f1406338c913c2f10499423e1b986c11e5e28242f2890112420cb406289f3211e0ebc50189fd05e24896117824ca44718748475221a0c61bc27edcfdb0bf217d44e2808f0a193f6e3fa800d00123f6c34c850d243f27142fd521d90be1aac35484550125485601480272181484e30e897ea3eb36dc5024df39d7637ca8f4c71923ea2862525c2f114951b068f487f510fa1b0440c5211840a0bc46fc894108fd47ce199806900ce0c6c1d4842a8d830dcc0058009001a47a443e86c110760ccc4c583f91de628245069213143247cc4ba88370eb63c2a8f9c00d001600241e1860712fd1b068f48a0d001a002c00486650caa28244b09211242a26c4360800b0012181c4f983af07760c948f992188d8300b4013800d0d823f7429b521b8636485a90cc8231459485e4158a00a42b28348f486650c062822909ca090fee00b401587090e3e180c5025211a3d221f48eb520f904e2882906c13f027606940ed520b8eda1d3a904c65b240f208c4b05205805a009c03591098a76442429f520393aa0c4c4fc51e9941a285479791e8a4033cbc33851ff845e25d28fec829144147ee35291f9905625828f9c7f510ce21848f98a0318420b8c216878d0fee01a4016800d001601ac004802b062a0c6c23083db131627f4049883906ea1eac3d789790f161c2438f8721140a25d427d8f12a3e711342298f9923ba47ca8fbca150c0228328fac00d00160024393872512ea391c5024c2b89aa133c61551f3876a299a8f8c31523d947be18d91ed904a28028f5c59f0c8947a63008a08a3bb3e6419991dca3cf0c544b151df801600248ef51e58d2e478e50a91e19e5e186450451df8842104419251dd90ce475a8edc867103147660d481daa3af1fd440c51d5840e1bb23bac7770eea01ca8e4c3bb2373036c1a150ab8e4a14fa81fc4ff0a02))) (q (q (ReplayFast.packedGroup 6 0xa4006800b001218141ac521b88ae003400580090ff621cc430869d0d5606cc0d48a15141a486c91dc60d12fd486e0148027078204d28f7c61713a135d66388d74a10b47bc16e87b12109480e1178385187147be034800b01261ebc14b9085944201ac8f791f298f308bc8428c78a3df11348f2c41107dd477e0358029005610841a351dd8c3618848ac8a14a10b01ac1b983771de73f244fc4d3186e609ba035c06b23b92fee16b830a859310c4842406b80120034005806b13aa34c48ab8a0906360c4c006800b00120b244e8806900ce00a401392030c0a27cc4ed915102062fec21581370d9620ea698c009001a002c03589d50caa486c4b04a6790da364a3cdc79b1a611f763cd8687109105be241816f08fd03ae435885c80d701ac006800b0012299c92089c1180603ac1a780e90fea4794006800b00120b244e887dd142a455c3028a0897f71fd42fc40eb80d61fd421680eb145a48ec4304333801a002c00491ef1bde25e2075c00d0016002416489d1069610e44eb91df104625849258ef31076491c504406b801a002c00483330fee48fc5168821137e03ac5fd882f00d61d3c3ab85a705ba1ee25fdc00b0012003416489d117f6275c7798a0901d6491e44292098c2e28525fdc0eb247e28b4006800b00120b2453392411382300c1998029004e11cc21c888f069e1b2c923813f241103ae006800b001219cc199801b14ce49044e08cb1247e28b441089bf139a229460189c91d76270c689834b01d627bc4f4801d24921d6c3b98a19249a3bcc41d8a0907f2477c501843924320d3c1a6884909021bb4375879b0322078c2678bfaa49b00340058009247e28b44118961249719548ee5249801a002c004867314ce49044e08cb1247e28b441089bf06961fdc41c883723be01ac501874f08721e34424524387c20a52035c00d00d6167c31a855a94cf0d2c006800b00120b2453389d0a47f4774006800b00120b244e891570d2e28243028a0ca47721ac8ee521985d60b3c3e452178d222182075d1dd001a002c00480eb241325fc901c00d0016002416489d11d5b00b4014861f06b103ae756800d0016002416489d101d62754189898b0636280401680292406280c1fd85df1412030c8675203801a002c00480eb13aa00a401383a71935480611d844f06cd3ab6004800d001603ac4ea83731d5a275c16489d10626262c1c989f30052009c09f921523ff075467940eb801a002c00482c913a20d2c0758a6786e60e041bd89d713f2477c53340eb81d60024006800b01e6276c074800d001600243fa91dd0bf2345434b921912c103ae3ee8a1501d64904006800b00120b244e887dd142a455c5048029004e2704601834f06a210b430f860513e6276c7c48a2d0872275c0ea813f077a47c691d8974a2af00b40149156a3df003400580090e4647fc4bc40eb81d621ac51640eb8fba28548f78a031d5a10e407591f1069d03ae3fa8029004e0034005800901d203cc07589db13e617e43658136a3e324b44e69240a3df1f744428a14a3cb17e44ed4333866622048eec7dd14293e664ea84330636258a756c00d0016002416489d1071a0e0490147dd801a002c00482c913a200b4014861706b3177c4ec435785221d42199c7dd23ba1fd41ac8a2d10be0d5c42e81b500ce01ac75686970d421aa40498f391f320ccc900883a9d5b003400580090592274467991dd0fea0d64516885f10ba06d4006800b001248c4348809312c23ce490b43598fee00b4015923f0fba3ab450192431386345c1ac91ef23e23ab43ee800d0016002416489d1078e482439491e4a3df0034005800905922744189831b131628049048a53141227d430f83ab13e50d66006800b001247bc006800900161f747568a0324862704601835912f227344528373004e00ac21c8821069a26fc11789f504e60b9c23f83f91f3d491e074834b059200a4013813723e20f221acc37304520d644fe924588720d32921c7dd06e64906006800b00120b24919c80b13a147763ee8373001a002c00482c913a2202c7568a03001a002c00491dd145a1e343ee837313922704638882512c60c6c4fe92330f1a003400580090e1e25e2919c4f7180632c4006800b00121fd421c834f109203a433985eb0bfe276a8eec78d0fba0dcc006800b00120b244e887f513de27a400e87ad0f561e944bc80931442063440589c9138231c460187110e1e13dc8ee8861085a0d5c0d889fd0bfe38bc119834f141a03cc81f51dd801a002c00491dca3cb282430d8a049d5b1f74006800b00121fd49198a2d1d5a1eb43d587a50126288422b91dd10c13ab63fa800d0016002442e885f036a3ab422a83b3012625fc35491e5141948ce006800b0012208441289bf12c61db47ce5209801a002c0049205805a00a490485e08fbb0024006800b0fba478679789d8a3bb1a9c774c82712c13ab622684531f311f763ee92049993075425847dd801a002c00482c913a23ba48ee898b0fee01a4013802b2466270c4e48d1318e21f741c8837b13ea275418391e10e520c6c137871d140a25e4114823b1432134c6f78711052a1bac75689be8fbb002c004800d23ba262c7749233139231c44e18d130fee01a4013802b19921f7438e83070e5228641378a0512f208a42698def0e221bac4df878d0eb61d4416c82950636) (ReplayFast.packedGroup 6 0x484c39189b0837f1df49024069859601a20ddc1e3065101a6161847e80cf1b6c871401d80ce27e40348a0313fa01ac014800d00160024015801d085e258c08dc417068d007600e806713f201ac1b98fc8803b019c4fc8069140601ac014800d001600240158d15124a24a4493892d1a2625b46388941139a202c5148345068e0ee41dd83f912ea25fc240847f05d20bc417681bb038606fc5128a151ac6221c4bc910d143247844f789e9003a1c54388858f17f230ec26a86eb0ada046c2ea510d805a00ac38c924e9a2b27f4006800b00120d3468a89d100ce27e44fe806b00520034005800900560d1488689f3076e47c2886c00d001600247564d1593fa0d340338d1513f1358e03389f913fa34560358029001a002c004802b068a0ee48f84c7985e24432100c4050401309622f83ee917710141948359854211fa049c0c31175019e004800d001647840338d1523ed019e034835913e63454049810100ce009c014813723b217e468a8f2f14122854006800b00121ff48f74093801a002c00491e100d2280c4fe8093145a10e468a806703b60d644f9837500d600a4013800d0016002441089bf1ac61ff46a4922f026e28641e180e912f225d41a78205124a31e46898795184a28944d8887b1e59358e68a8a15001a002c00491ee812701ac40087f9001200340058d630d422584354809300ce3fdc03591fd1056258c92b86e4a40f0a441fb51fd801200340058d630d42258436d920ea13317c429b4d63900227c46b18a2910ce308443089a70be9358e7978a0924123456004800d0016358c4ed9099145a345434692069a2b01a450189fd213228b421c8009001a002c6b189db06ea345443e888113a2006c40589c9138231c4601834f01d2003400580090bee13dc69389789a2b01a450189fd213228b421c835913e60024006800b1ac6276c1ba8029004e34543fe89d112f2202c4e489c1139a31c460188a510420d3c4df80e9026e17dc0dc84f709020fe441c876d1a4e006a68ac069140627f484c8a2d08720d644f98009001a002c6b189db06ea3454074834f125224b463889cd0bea13dc4bc9233001a002c00488190786377c4ba51e985b21d4268ad099145a0024006800b1ac6276c68a9206a2af0b8c237509986b227cc004800d0016358c4ed89fd10021a5c435885d10c24874171909913a2455c8f48129020247f436b51e993e200a401381370bfa072c4d3515793fa0d644f9806914060dd40148027027634060748d01069d4266006800b0012304c1e1923d12e9358e1ac89f313fa003400580090bca494c92883c312ea426451687fb10e2487491e89fd06b227cc929800d0012179492883c3213228b443887fb102a455c504806914060dd4035802d0052009c7db81370ff21b143648fdd1ac620dc29b91e90de61cc290ec069140627f40358067001a002c004842d085e218442f89630d361a74348921ca4af0a4422f83f6a47b21c43fd885d0f1a31e450e5099801a002c004920724a601a450189fd08720034005800906b227cc2f29251078625d41ba923d10fa195441b875b1ac600340058009124a24a468b8ebb0652081450c90990efa385400d5255852e0fd2929d1571412003400580090c0a27426e4c3751b91420620390809b8b0dd42178dc4a47300b40138729247149460148027001204ec09f91e3834a044a1acc009001600341ac89d123c6187c50451e3a3c6455c50a51fd8b36024a8f1c00d001600248fe835986b2478a90ecff701260b741fb435986b2283430391589fb7206440a87210789358e1fc887d10750d663fe811500d20c9c43e9159103220541e2872b0c3a2812034c00d001600241ac8a2d1fb601a4514841110fe358c70292069ac73f6c004800b001a01a4514887f1b1600ac6b1898b13fa00b4014921d12fe177c1bc8a150eb601ac006800b00122824062860113b61ff440c88150ff20efc3798975143208146d3832ca49f1c24915c7f310290cce4448725103d01a603491df13f101a64fe8359145a3f6c034837b001a002c0048975249e202440589c918e2286420892512456220c199522b94321dcc9154333805a00ac386870b0db628841998734a4a3286464b922aa49f0f44102837b1016270c6898d17246e0cb4194817108e627bc00e82a9081224d445c856b0ddd493616c8296a4970ef464d5205805a00ac38e870c80d30d64516800d00160024034897f0012002c006861f240a2762924c65b0bc101a64fe837b10160ef4014802700d204ea6b9c8831ae501a64e08c03077a326c50a8fdb082227f41bd806b00d2019c013800b001200ac074834f06a210b411483f107de09bc0d582d10226058414b80930d3e155c31e865b0c2e282290ec029004e00241e0908d027e04ec0e48112993700a40138c9a9fb70d647ed5085868a121c1a34a01925a0d421acd08524920024006800b14020d644e84a019402283443687fb10be115422b80930d362854306902113e547ee245883a940321b4400921c86b34924842800b00120034436835910be113422a8457140247ec049435990020d62924d085001a002c004886d18423ae44e8835986b22832923c5010e1d486e6018350a10b00340058009210a115c90d89db10021aac920c86d10c148fe353863ca4374214006800b0012486c4e88359805a)) (q (ReplayFast.packedGroup 6 0x27244e08ebb180648641a780ed0f1a3f9c432855b0d4233ca076c0090702202c4e48ebb02ce00ec01c802f127646dc3e48e1505de25d482d80ed12fe0edc06b813a942b00244b1895b0ef631348fc49f38012256c60884290ee61dec4f98867107631340c3896114120c54506c82b12c528261a18347077208824f9c009007600f464289d512b63044214876d0ef21dec3b9875b010e02244e7868908de275c21c89f314120d0c0bc8cef13e928260048429003600fc01c808b07760ee44bf897504420bc41a380dd030e13cc41d887d13a6172c29b9137136237cc4a149f3939e0c544fa4689801210a44e78087007a00ec044868913a232141da887f1076060c0c384ad06860c54238468992b600a44f9800913a61a24501ccf313f31fd47f049f39386344c4f989f5904a258a4f9c429062a27cc1d88221068e061c0bc883b092633ba4f9cd7112ed1a26405861706e63fec4ec4029801200a2174c00912b620944b18315082e0b2c3b9877b18220ba442488230ce625840aa83f50e8a313432142e98012105c18a803d007610b421c8cef13aa05e41b38347073e0882165c821137d0b1e344843d10910476435883680d713542678c28805708b41638710805322148a64027840a0cb200ec1ff065900361d28366801727f41b54009803a00340058009004e27e401483a307420b2c4e84029804e01ac4fc4027801a002c004802b06e6009c514802913e63cbc504910d197a26c450a8c9b14060e244fa92390e56484a014c029141a009c514801d001a002c004838b0c1a275c8bb8a148053009c5148373001a002c0048f2f143a28244bf910d197a0e3c1c589b1142a27d44eb888b1e91009e1b9801d0052009c006800b00120e341c8839313ae27d44f990c105d100ae0158a19001a002c004811d13a2438c30f89f3003a18144ed9215075625d4102880b1386344c7218ef2823b438c00e800d0016002465e8a15023a27d41d6910d136248e4395921310fe207a65ec01d001a002c00486190c0227cc4ed83af1439047608e8cbca21b0074006800b0012187430191f513e532f600e87ff197904760158a19040a438c00e800d001600241d783a912fe280c30e8607018a26c44ed8ef311f624fc8318e6d0eb6443443e8f2d00360bc4129811d090944361fc887d1071438e006800b0012478281bc86910bd3f260d5810e85db1014103833084070bb4101824c9de700ac50c8cc3840a330a709c75b204935f6170885e9a2b34541204d6388a6465a68ac2e123d1305627b8f18945b195441b4a2590d22182510c8031af9287690a801c940b155c3d3874e80d701ac7e449ef8c7a169c3a749e985aa0c3228dc79512f106fe1d3810319d900b622e8864805700b401581bf1452146c512877d1e49146e0068009001606fc514897922aa288400e87ff005a00ac3de878f13d21c343ad89ef102e21fc50192130a3625d24f7c02b005a27a4386875b22aa28840068009001606fc51489790f1e00741d683a912ea280c28dc2f10a361f224f4c1bf14524554510800d0012002c4bc878f003a1c8438f8975140a27a41d783a912fe280c178851b0f9616c450a861d22b127a600581bf14521c8438f8a05001a00244ba9155144225e43c7801d0ffe32f450a85b113de21fc50182f10f96146e0058009001a06fc514851b13160e244f4842d003a26f4452913f12c6117468a49fd85be09024f4c9e914061ef48aa8a21037e28a400e802d005627f4386875b143a28b41d69212945b08a40068009001625e43c7801d0ffe25d412082f105c21f244db8e491bde30545164a1d80160024006801d0ffe01ac1b483af12fe488c40a49fda2aa28840068009001625e44f481bf145200743ff806b0e421c7c4ba8a0513fa09041b483af001a00240058a1c93fb280c0058009001a281400e87ff00d627f41b483af143b25fc797861d141127f60058009001a146c4c5838905e200743ff822905c227f44f783af12fe010c12888f9188237bc42f8a2c93fb1e3c43e8867142a28b42d88def13e339e43e549efa06e00724f4c01d037e28a43c0c7ff075232fa28dc01d00d600a401583a3068906fe50e800d001600240df897513fa202401680270056146c501878100360bc440589c91d7631c44f4875b0e161c3436d873514421e3c3e58f5f0e1d27a628d8a03001a002c00481bf12ea1e0400d82f113fa202c4e491551d7627ba3c0c02d005627c40df86db144200744f48a2d0f0221a43f9801d00d6002c42f886123da1eb40d9824106e11e0622e91f28a37146c3c08a2493e31df4385478193e200a4006800b001200ac6b18a0d19e6183c30289b10f0227626b1c01d1e5e282430f89f3074e485228dc00d001600240df897513fa202c4e48c71005a009c4f48d63145a384c38785ab09ee146c29b89b09ac700744f48a2d08a6358c3c68ead90da217a709c00d001600240df897513fa477c4c5880b139231c475d89c31a2e46dc3e5875b10da1c4441c824b1c25358e00e88031a2b27a451649fd80d60dcc1c88ef293d300340058009104245544df41bf801a002c00481bf13d2275a4f7ca210f1e1f224f4c01d074a0034005800905d2485416542e9801a002c0048a0d19e6184c92589f2837f002c004800d003a06fc1d582cb9d5a25fa0dfc473001a002c00481bf23ba) (q (ReplayFast.packedGroup 6 0x1c1c38481850b0247be15e8072a3db0c8419189d4a3d71fd41f883f703120abc03951e987720eec02451e782aa062a8f0c2f1101632a43e451df8b06062403951dd862a46e28e8c17702c1473e8cb866b1b0e336c8d3c4191071465e41d88370836336a8c5cc11085220ea8b1c5e10e060d1a8acc5c50d9d455622b8860a29b115442f513f950e0044007801313a9443636e86df13a9438e44183070fe143262e2888d0db1430601280230de142de4058c1d1b9d42ce8f5864092ff29ec0088013001e25fa854c375069941ee0c280dea0e31e3c587506995ba2c3457d8b1115fe408c57e4c2785de30f2004c009184d411e00491cea05300248e84da38012368a813c00922c54066004918a99bb002466e477580121dd27aec0091eb940060049028981300246044d69801235a2672c00919c93ffe00491a688d700242354ff3801242ca7f6c00921913fae00490a89b0300246c04fe7801241ea7f1c00920d13f860048ff29f87002480c4f998012411a7a2c0091fd93cd60048ffe811300240444ee980123f0a721c0091fd5298e0048a62810f0024043403b801200ea537c00914dd022e004808a807b002401e4e0980123f8201fc009007d364600490008edf00243b74d8f80123cd26c3c0091b1d36160048f4484af002412b4d6580123822694c0091b21336e0048d28998f002466d4cbd801236124f5c00913d532ee0048cc6993700246c34c4d8012313228ac0090a292f9e0048be698a700246294073801201ca464c009119130460048c10988f00246234a03a16e0caa4fcc18902fa0fca49dc58109dd1f7e0048d65127627e401f803912b617742ec858109de32ec6948c11193620ec3ef853d197a280c4e84cbd8012021c01d803910fe219c43e881303b6273c09e882523ce037a65dc00913f224ec2ec85811aca13bc26587f51fc2276c2ee89770eb600fc01c80d9030a25fc41d87df0a7a1f6400d86eb1332229430989d110fe219c43e872b13ae273c4e9897505e232f489b47df801235944bb89f901161f7c00d85cb10fa1b1c65d89d09acb3594004808b13f21dcc3c3855d12b6337449d87f5010e3f842ee8179030a191441d8fe310d61aca6b2c009127627e43c3808b0ee615744df863d1dd132ee373893b13f232ec6b2877914ad3596004808b137e209c4b0863d19b315dc2ae4cbb99763364501c2cb139e21ac5014cd9801200ec3fa803f0bfe276c49d89f912b630442ee80d90c2625fa65dc0090dce1ef449d89f912b620ec64d90291aca275a64dc2bd141b34243c5493b801227e44ad882f106a196c3378f5d127625824fccc9b0cca390c4fc8a0d13b527e600489f8941b002464d866f010e19944ad866d19b2076c4e9808b141a172c32d803b007e00e465d89b1145204dc91d4cd9801221fc8134cbb9936199430489d2993720dc66c89611936219c65d4c9b907e20dc64d89d71aca2742797c5730ab53bce15792429be70ad41864d658bba0cdc797898b1a2e0e346b24cd9801220dc41f8c9b13ae283400d80871be619cc779811d10fa273c4e8916b0a3632f47978cd910913bce0048087107e37cc41b8ef310ce390a797c3f9017a0cdc4c5838d06553bce00487f5010e022c7f086b099370024210848d093a10445374a0d9936283441b887b1c87280c4e84df38c82321c6b8c17b02bd32f621c8f98941b196c4b08cbd0012196c4b0895b1e6a10645064cbd9bfe32ee41189ce993719946f34a038012280a514c187197619c250ec2ad052927ce180826e85d327cc43689cf10fe274444289d308420ba441f882312c2196c30b89d893e7002450e8421011227cc51483b106160adc41c4a29801227cc50e84210112256c69a883901da0adc2c1830b00e61e2c0c3821b069127ce004842112b627cc7ae89bf145220e417489cf089a20a44b149f3884242444f98960985310846144a29884212ac25783b3145230a60c1883a9453002450e8421010e0224045895b1eba076416589cf1a6a1b143db8862943b00244ad8d8712c2220c21089f393e620e250cc18303b128560be816093e703b449dc827137d1a261bd907085d30b2c076c00912b61dcc3bd8c11085227cc4e88a1501da0ba46c7818713a60d0c1a3862504420edc4bf40ed801228543b989f313a2256c60884290ef61d6c49d883b0d12275c50e80ed101524ee00489f313a2256c608877b127503b600489f313a2256c608877b01da24ee3378d8f13b2185c4e940ed8012273445289c11806272475d8a150ee625dc3b6801b13e627444ad8c110852059c3bd875b005e252c49d883b0d1221ac4eb89d31452275450c91b70f9241d42d682eb05de22c407691929453002401e803b100633041b8836d12ea10b41d082f1226e25fa174c00912b6304421489f313a228543ad87730ef61db400d883b0d12275c50e89cf1016146c1744a1d86e60e641a180d712fd0ba600489cf0eb61dcc3bd895b182210a441d868913ae270465882e88d1321b43444a19801228544f989d10ee625dc4ad8c110eb628641c0880b1386344c214883b10d6274c37681fd068e035c312897e94331db400d851b139d285600489f313a2256c60884290eda006c3bc875b062a258c50a883b143220944e74a1980120c4c4ea831512c61fd40438089011621ac43689d313ae119c21783811016) (ReplayFast.packedGroup 6 0x894931c24704dd498676e873b00c233e4395881b0786177406f80b30ff1497e05e832b01b62a0a929c8051d5d48e6050809f00c204fc09e80af01c948761d7881a984f0bac613501586d640541b3514b990a11ba76bc8010ff1164605c8ed70642256a2c5c58b0b221f1a710d14b10fa21ac7108ab6a2bb10e45ff4fab8ab218f2740ce8108fd3b7e17884849d9b1ee43a84e219c422aea718ce3d1091388676e80a50142020c04080850da23a6454d8d318d1a483a3ddc3811c420e6476f8a9a8e7738c43dd80651a62488c76e8fab0e762a8c8a5869711022aec5598ecd24a5423e1a280af1ac91cee39d8ab71a6223f27d5c73b156e34c454b8edd014a02847d5508b8c2e2a8a7d5c61724393a1e262850c9c631cec55b8d311c622a5a739c4c50a210a96152847e9bf721ac41d4dd38eb61f046dac83f07f211fa698c73b156e1eec5538edd010602040428db5099613042ee80bd1a621b8c4ad80cf01aa29ec86b83931016270c6898d17211d35461b8825906d534c655780650f7636d491d84cb154e029404f8d51153634c429e84f71556374c559878f1bcf1d7477b4dd38f762a9c39d8ab700ca36d491d80a5013e14f455584f70996379c4ce8c711a262724375880b1ba638ec5474de7814a028c6fd870f15761e3443487ee9a63354454d8aaf0f763b742ee80651b6a48ec26084cb0e762adc3f985230bf617d4057895b03de07d4698872914fe379c60389c910160e441cd8e731505379e6da84cb0f762a9c76e8081010a1bac377875b040a20dc41f8dfd1506220435784171f5535465578db50982132c39d8ab70f763a6455d8de70dca07bc0fa8d511a631eec553873b156e028c04f8ab30e5e34c485b4de78bca01943dd8db51c3248ea60ecc1d0ddd36d676e85d89b671db46f348a78cb6229a3ddcdb313c21b6c92f87bb15663a1c6da8aa30e762adc3108a93193223f26dac6db155e36d4651915d2472422a743ce871546452c36d8aaf1b6b21ac6da4e878e763a1a3ddc0a50146020c042877d0fd61fc443487baa4bf36cc4f086f50de61cec55b80a50142385c2ec9253106e2a5c38d861715662a8c368886b211719cc8458aba9b671cec55b8aab0db62abc052809f1c9236cc37a8e1724a61c6c29b8ab309ee36fa6d9ce490e762adc55586db155e0294051809f1c2e494c29f853d0df213dc387878d0f1e36ca92dc15d07e9494e549873b156e019430d8627152e29ec2ec85dd019e130491d86df12b53af675e8ab69dab188455b4d51914621d48a54c3187f20cc239dc0651dba494c54b85d9098235442778aa724b62acc2ee84cb0e76029404f808301020214555925f0dc6256c06a90d710ce2aec618908b13c23a5c72486ef1a4e081476a525f8e764976557882124853b5627b8ed4a4b721ec39d52598d5e17e2929c73b24a621ec55952538e76494c549861510fa2a8a929c0650ba23544911873b1dba3b34921c86715753b366188ecd18e2278c8455223898213ca766c0a5013e3b3429b508b9c7a2084557882521162a2a618c7f3014a02840418081010a019433992230da22a6c55185f50bf219e461884c5153e157432086e3016a256a845c6e30dc2256c3fb8083010202144248823085a2a7c0ae8edb0c8938de0ae86449aa31cec4338abb0db636ea39dcedd0fe6205439d86f3106d1cee39d8abb0fe620641b988151dba020c0408063010a01945539243156638f441d883707f21d6c3c586e12116435c6a88a970bb217748d784ef017a266439589211c6e29fa6a8caa7010a020c04087f3102a20649218ab31dba20dc3ad873b157638f403180650f16422c86b8aab0dc2452c55180a5013e1744279925115261cac29b8a7f09ee39b46a88d26a4a316c4269924f8f8e492e8d586eaa4871cec55d8edd106e1db46dd473ba2962a8c3f988151dba019439d8ab30e321c94549923b0bb2185454b523b898213ba6d8c0a3014236c2845caab0f7a0ed41dc83a3151e29fc3988a871c2a39e472b473b8f7a1fcc40c88151dba020c040806300ca20ec41b86f30f161cec42f908b07462faa845cedd10761fcc40c883700c61ef403288150de61e2c39d885f090e2a3c2168aa70eb60fe48a58aa306e6020c040808521ae484453f83c30e5629ec91e908b247548f6260893aa477176454b523995361a5c8ae423f9e1e08fa919c0a1013e0e8409e522f827e04f405781129d333a645555223814a0284339867d243b1b445514e999086179405280a101020214302860b0c1e2a5c5518a931d322a9c89d86b3114e1b4274cce992295483e4118a9e9d47036c2ee4e999d46483c74c4ea390123a8a90ac53d237614fa909c511098a130c3a74ea3938232c44e48c711386344c4428a8f014a028404f8edd11021b4455986730f2a3494693884909ee13ec75184391526132c29e86ef03c6270465889c918e21b9c51780a50142025476e88810da22acc39786730f2a3494693824910920b1c280843b00fe23d411a520f8142027c0418081010a202c1b9860b1546452c3098a7b110a04fc54780db071a435a904c3070fd148162128c109b4f08146d38a52a3fb1ffc39383ad102d47e620b8f6ca0af2fcc82b400b80160db28fbc01701c147d61498756a3df0d141a0818523dd47ce18a8341082b104c20a8072a3e30c5c36f83450682)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38ce06d85e09c2f0a4c3a84ddd84b2280e53d8e211546185c70b8ea3152d1f3e06d83468b672adc52b8a9303be2aec042808301021f3c86b85b31dba202c4e18d171406422c7304a0383be2aec04280830102435c2d98edd017a280a5f5c23906d11f3e3e78ab303be2aec76e825914f6386441b883b151e1d6c1fc841715162fac6ee8a7e9c470edc06d8fa29bbb0edc7108aa30142185c7d180db152d2fae0ef8abb072e202c17889c9139a3aec4528e811496397252bce211d791f3e0ef8abb1dba3884551873b0106020404286170c16188454b8a9b1526200472b883b1a5e1fe42ee899907f2377405e892121ae16cc195425983be2aec76e8a5704b226644528e211546189455b87fb106e20ec1fc8e331c962a3c0e18481085a217c7338beb082e2acc54587cf085e388c40b4e6794ae077c55d8e211546189455b8edd107638cc1fc80830102021486b82591332248419580bd018a39862ee8a969c97077c55d8a571dba20dc41d8e3307f21d6c0418081010a108486b8f0b14fe0efc7254a5783be2aec7108aa310ce295a72ec803150d096693082591566395e76e81df157621a441b875b235d295e3128ab68bb70ee440c425983be2aec76e85db156e219c41b82591c322fac54742598eb604540ef8abb0106020404290d71cda1bb43758a7f03fa392c12c86e70146027c030806504e61cac54984d3152e177452b80de84b3077c55d87fb04b22052725c7fb10312fae7108aa30386077c55d8edd10ce20dc41d8e3307f21d6c3fd80830102105c5458d1d150e2fac217885f09021e344a08943124e3aec5ff8e150f8e2a6c53f85b107723d245494e3390ce1fec73e4e1990da34d2697c4db0bb1340e1fc8d22991338843118aa29427340c32048a383c61bb20efc8a3156e077c53d85db9c42189455141df9912270460189c31a2e344c04280830102284c86b88a3156e077c5478e211546028404f86170c16385c54b8a9b1c8238cc5438d2f077a29fc102832d017a394c2ed4d2f8146028404f813d027e03a492f8e5d069d322604280830102284c86b88a3156e388455186171016182c54b8e331535284e5098a971c422a8c4518e669427077c54784211086028c05080830102284c1d991b923ba12a418984709427388455188a314262ada622cd2f06a1228e6228a9311462a5c0ef8a8f0dce38845518c891c32499252bc01714ad386676e806100ca1ff42ee85d9211a34642778df1802e037a644c1df10fe2a3a622c8a3152e3b740ef8a8f15563114559879510fe37c48638a8719121ff46a185dd0bb2206473f85230bf532265558e2115462a6c70c867d1cae392c4244c4591123cb476c48a39556077c5478083010202144518c8921ae39841b983a9077e0f045438a7f14f608bc1028c449cc3077c547887f0146028425984111dc5311672c8c450e21228e0ef8a8f1c422a8c05280a30f1a1e5455988891cc21fba0efc8a303be35545554e3b9a2e0cc20efc8a303be38845518ab715561e543ce860b0c4a2a6c53d8e3b02061eec4e18d171a26028404f8095010602044f68085026e04f491980bd0756435c1768a7f040a48dc377833121b715ac203905e92570a8c17a48a383be24ac55b90db1c42228a495c92b08662a2c0ef831b0e7648e63ff87f8a1b748e454d4ecf8e761fe2495ce2115462aac86d8ab724ce2a6c33e884913c2279474b8e49114a352c38784f71526388454d8aa3014a027c4958a971db22acc70c85370e56132c53f86ef05e2081489b8ece925738844955267a472077a8cec313233948e639d882524a62a2a86dc1df1c422a8c39d87bb138232c442488250cfa2a2c9298a9aa15b20143fc47bb9c422a8c405860b0f7516461cb880a83bf2a1c0ef8a7f0b223a9c5554ed38eca22c2753c37d1c6308bc3888dc3934a24b49224d558f2a2acc43d8d548b232aac54381df14fe0df421c8795045e2acc6aa887b21b62ada0efc0a5014638c455985910f1a077c55b872710f61fba0efca871c622acc2c8878d0702202c4e08c031386345c555879d155e02040418085150e208c54f8439108611cc237873b0eda1d3c3a885591a0620941a78a8b01d20a4c677895b21ae0c8c05d81df07e1340e04080611a060054149815e9a07020c031895b02ba0a522c8ca871d4e2adc1c08d03150e0e0421c808310860204239846f0e7602144248821104a208c3398aaf15162a7c76e863d0c8215640ae859112b60a4c8fc83ef21ae0fe4555880b0d1227240fe8c711b8607ea753ce3115663b744108aaf10f638f63b688369c632a1c21c8e211546029404f8e311c7a3a9c55b87fd15362aac33e884913c239246a58d27152613dc7694ea78f7a10e47108aa308e6210c40483811016223c4e089cd196222944248edd106e20ec3ad83f9236e1adc2404e31950e3a9c55b838108722adc40589c11962388455190ad153619f471850ad901627046018cb11c7a0d3c42480e90ce617e2845ce2121153a9e3de8e211546210c373873b0146028404f808300c6021476e8ea7152e499c53d83c3027e48e467c8a9315561ee43ca92510eb61d745578751107e0cfc20b90ad04dd499e3738ea724c32a5c710861915453a9e7108aa324c22a4c75392658c122a6a753cedd0146027c041806300ca17642ee84ef003212f42fd8e7f1d4e) (ReplayFast.packedGroup 6 0x2d47e4409580c2347a040c0111fcd01867108aa3012a2a9c0308a9301021c7c55b8e931c422a8c04a8aa700c22a4c040871f156e284c47e4083843e1c2a040c095154e018454980a1156e3b2c54b8e211546020c040408585e2345c04240a180c22a4c04a851d154d027e40187f8810b24fc51d40838e7627b2040c081012a2a9c0308a9319322a0a040ca871c422a8c0508095154e01845498ecb152e02140418081114e435c1ba80a5013e180430c853d153629ec27b87fd1b422aac84983c310ce29fc55d822f08723554735473b80c22a4c04a8aa707971ffc1d78a4281430254553806115260f2c55b8ecb152e2a3c7108aa301420f044f640a3882220ea050c095154e018454983cb156e1c7c54780a3014221fc6fb841109650f2e0308a93012a2a9c1e58a7f0e4614768458c99152d0f2e1e58a8f14ae2acc28e8a8b0e7639fc4148aae8e770254553806115263884551873b0e0a13a447e4a57814a028c7138dd08a3b2a3c69b87bd15760f2c12488a7012a2a9c39d8083010a1ee44108aaf1cfe43f21e5c8a704922a3c04a8aa71c420f2c55d86bd1516104474c8ca31d650f2e52b80850106020445390d707222aac40589c11806270c68b824910122a3c05180a1013e147454383cb045e0d441a680e9085a21b425783f91ccd14764018453012a2a9c0308a930e36020c0428c3510da147441b885f1cfe1eda52bca8f14ae36ec6468a869b772a3c52b80850106020445390d707222aac40589c11806028c050822f069a10b443684b094af0254553806115261c6c55988a7155638841248abb0d7a1e545458dbb088e295a6ddc0a3014210442544a57a4062a1a509c5e5194601845498095217e2a9a501c4430699256e084800a914f01845498095154e388455188a7156e3b2c54b86010c322a6c53d83bb1b41229e7108aa30c4a280a032c375065101860308095154e38845518ec11da9018e1fc868880c3295c7108065142636f44538837111e20fc04a8aa71bba138c0328e2115461cec03180610c4618242ee8a7b1536033c74887fd12b610ac644c3210ff1295e5098e2115463b5476e8dd49427295c73f925d012a2a9c6ee86fd1c0628463fd881480cb32247018a57012a2a9c05280a300ca1c6444487f080cb322455d8dbb1d7e322439d808300c602143dc80650ea207dc4ad8323052901966ee8a5719123afc032851309da021404187b91d9e3b7404a8aa71c421cec04287fd0ea228447ea8a129dc721fc41b4ebf9d7e3224701ce7f1c053afe52b887f1912295c6ee8083010a3afc77187b917e53b8e6448e029d7f025455380a501463afa644ca5703be322453d4ed990e61fec68c4ebd910620e2759d0e71b753aa643388149d1716c43c78f5b1df137767108aa31bba499273fc0950ee62a9a73ec803063611741b44e618626201408183a106d9395e00a80de9c4f02543be8aa699af010c66b8e589bbb179465185d91b79375e1898d65211e00540054dbd952e388430a8aa29b63005c0af4d3790da10446d84a839cc22a5a4f6c61914f5207606d87bb876e0d122d9c5dd015e343a176c4392151096615382a30499077e3fd88732041025604a81df157609643fd8ece84b30bb40ef8abb012a1fec12c8a7b10ce3572176c1df157602543fd825914f6219c1769021151d0bb604a8edd03be2aec433883b07f220dc3ad80850106020486b82ed150e1b9c031806108e60dd42158321044a16cc7858a7e8b67025412c8a7b0146027c04183c324c50bb604a8edd03be2aec03180611d160c4c18d842b107602540ef9242812b395c12c8a7b0142027c09f81df157616cc4368a8f156e0214041808105da435c1c68095150e200c3dd89c31a2e1cec05e87f90636389c19540959cae077c55d85b310da2a3c3738063012a2074216842f151627b4541841723f20c541a08a2f83d608824f6c1df157616cc4368a8f10d22acc04a8a7f05e22adc1c087bb1392338c1028dd70499207604a8a7f03be2aec2d9886d151e2adc1c08e570f76270460189c31a2e096453d80a1013e020c040808505da435c102834f1d660cb2176cddd156d02560ef8abb0b6621b45478ab707021eec4e08c03103a08a41a68e7d1516395c04a8a83082e0c546de8340812b077c55d85b310da2a3c21b8435103a08a455b83811cae1eec4e08c0313923aec4e18d1710d22acc76e825914f638845518a2f0142027c04a89ed06a203a409a80bd05da0cac1fc840708ea3ff469b883e903b39f45458e57156e1b9c051809f01060204031808504de07f473f842d1b7a435c11289df0d120c8440e4dbd83fa2adc0ef8abb0b6621b454787bb1386344c76e8dbc9cff027c0518e5704de07f473e8a8b03be2aec2d9886d151e2adc1c087bb1382300c4e18d171a263b7412c8a7b01420d3c0748135017a0cb45418dbd882e36f273ec1df157616cc4368a8f156e0e0472b87bb1382300c4e18d171a263b7412c8a7b0146028404f8ea9069a0d3c11480e904de04d40fe8dc115060cfc6decdbd107d399e19580bd026d395e55b8e5721162a5a64acc950a6d39868458ab69caf077c55d85b310da0dcc55b8a8f0f76270c68b8edd04b229ec72b83f924be177272bc1df157616cc4368ab7151e1eec4e18d131cad397682d87cc9caf3b7441f875b1dba46ba725c10319a1)) (q (ReplayFast.packedGroup 6 0x1772030c0612409477e03091dea3d301848f451eb80c247aa8f7c06123dd47ce03091f2a31701848c551cf80c2473a8cbc061232d47c603091f094cf0184533402980c200a2004c0610011411e0309046a05301848144da380c2368a813c061204d4066030901899bb018466e477580c21dd27aec0611eb940060309000981301846044d6980c235a2672c06119c93ffe0308ffe88d701842354ff380c23fca79bc0611e6d3fae0308fea9b0301846c04fe380c23f8a7f0c0611fc13f0e0308fc29f3301847cc4f4580c23d1279ac0611e69390e0308e4280230184008400f80c2003a009c0610025401603090049b0f01846c34d8580c2361212bc06104ad3bd60308ef49e6301847984d2980c234a266dc06119b5331e0308cc6997b018465e49eb80c227aa6c9c0611b2532ee0308cba9937018464d4c4d80c2313228ac0610a292f9e0308be680930184024404b80c2012a4d3c061134d01ce0308072919301844644c1180c23042623c061188d28561fa83ef035a2852961c86d1f394b06194832d0dde05c42b588b4a57f081c37682a9065138e61d58e38a57b1db43aa52bb80c2197432c8072a573036c95bc1830bb94ad615c8224a5670eac82752b190ea3e22957c6dd0dbe2742956c0611b4620e4955c2bb068d432e030801321953c2603086a50d4e3c22954c85f155e0dc26c7c0611b1d4a9e030821b23621c242c091eea54b0e0440552a3979210e45ac52a18fe6497294fc6d30dae15ec2e4529d9b7e31dc1a745fd8d2e3e2475c82e308ce38840d385fd0a4e1b5a20ac06108294a6e15e82bb06914a6606b83b31f5d4a5e46788e8a52b1fdc3f98c7f0dba25d2949c06118221d42948c06100e631342a6863ca51f018420d841907be01cc62685510c854336030801321994a362d0928b8c8e329c31e928982fa37da943cb230c2e2cb2942c5f9250702bc086528188be0fbc16e88649a2306d468852699a421bba498c377045e0814377898f13323104601890112421c4438a834d06a200ac1268329065a163c0cd82a308ea05c445e8930a4c30184331866700e5393672688489f0b10e44244c6580c2499493392810eb61dcc41a8c110ef605f40c3866f0cd649a418a92611cc60fd40db834706e60b6c14981fd044228241db8c651f0a381c5cf882317953196230927d18ca35545e64f859f0a2ed293ec061001e004c076526980c249949408c110cd619bc934926724f94a06030926924ca499c41c8427082e363c6c3927da0162cd459d927d168d49fe3ab874f05ba0a5293ec6170c0218645a28f071aba2b0a93dd20315c149be30c8ac2a4d70184008800f0026258a934c06124ca499c415926f084e363c6c38b75172a49a493552738e9e49cc3aa5277885e49d61c08eb4a4d30184932926707a24074415926f084e062441a84211b4615d46c38b951b1e2dd43fd927524d249dc430885f0b4e1ec454f86ab24f318045c2527780c21fec5a783f907a227a493b87570e9e0b7493887af00222e642328b212046176c575527780c21fec1fc83d10fee1b8c3708961173249c43aa82e30f5e003c23281b1035a2c8412380bb20460cfc19d80cd15d6205c137872b009549d603087a51c861d5442f92738dc649c616d8294a4df0184415926524ce3d743358b950cde2dd480e8617173e1fec40c882b077649b630c8acca4d7185c5cf5269968620ac5ce526780c2197c3308da31eb94996030918b106d498603084171eba20ec0c38342a4bf018443f8feaa4bb018427490bf0e0a1c247b08583057601ca775c7fb1dd5490e382870d0a7e1b7c023821ea47b1674261855aa46f00642aa8296a46704241b84df7835637da908c17f03ad48064108b14a3eb06d48ca51a390462c528cac1ad0c8145760aa83f4a1fb208458750df8d2a30b2559c729156543666cb813ca1170e1c57d507190462c1a81fc827161d40e64158afc9ffb16b43e34fe990522c3a7f3c22f046208227eac8b1243222f27e4c1d50dad3e563d5885c9ecf1ca43f84f5b808e14da7a4c45708aa435a779c30509653b76083808684cf018413380489dab165486c4ecf88860d52765c5c90d9d367611d8d9c9d8306f482d4ebf89a63bda759c5a301293a663ce8ea69d27134c77d4e918aea157273fc3751bd1399e59e820515c1389e1ba838915bd38860d884669c07191c31e817d02bd37de05a815e957701844308abb10b93776030800f20312a9e5538ba49bab2c448388b0c8a53149429485849ba316542b885ca9b7b04042fc4dbb84760da26cbc1db03ba05fc023813a9b23118c68f4d558d5234de3d7885c9a3f1ec442f4cd385c61eda4b8c97117fd328e049802299331444646c53b0a7a15e42794abb8362269a55bc04704f12ace0238276955f0b840404aab821617e2040c06101012a9e30c8ad2952717445494aa386fe457254dc7f31b212a0e18f8a828f6b01840bc80728f671ecc04887b480d70e249084023804601aa54bc037207d1dae3b58f949527186486f4a8f872248da545c7f71ecd08061c48200950f169c7f4419f806e067a541c8051b2d29fe37191f494f70e949004a578636468a50ec7fb19a5284e36e90388df31be491e49ed83ee3bca47ec1eb1439229e05a91948e7714ec2cb853e8a3b0184008800f002625e2052c0610022003c00989d68143) (ReplayFast.packedGroup 6 0x1e4475353ab95d216445a6510795f216445ae4fa7803200547d386f509e6264c03791070c793e9e31f94090a5a148ca07871f1f4e2684a0a8011275606d4a0a8011283306c42fb8bcca82f2d1459a861f1585505617182db0ea13e9e7d38645282705ec41f541195f22f2c58a839115f22efc5e590dd165d503e00c84f3132601bc7d3444188822e0aa06d3d71795502e42a8836a8130064276806f0ae63e9e7d39407836a06b43214fa7802a3e9aa02c17902bd500e35e940196662cdc3048b3aa7ff2f6c5b78b910c122eaa9e0c20d03f518fe31f93c1011e005485993fb82be05e42ee53e18ff207ec40182448c7f4f04048808f00324f8436f87010c7e15242ce85950b3e446c9fd847108da4ff45e686cf092e1b429fec8050be94fee761811d17994fe65788b3f16aa40f45864f0d9e1a2cda9fbcb4527eb20a45e153f3827604f40bf80e4a7e3429c58953ef96862d645888ba9214e2b5a9dec78f240518fe9e08091011e30342368ee32782023c0488c0d08e24ef431f53ed997620fa9f5d31f27d30e741a0463f811e006400a863f0c86057c037817709da14b49f3c6d1179918fe00c8015100a18fc0af806f09da4f9629185f4a7c34f04048808f00320054279899300de057c9f0847108da1e049e0808f1326005400c84f300de057c9de8642a7c720fc2468836a7c31a9432153df8c122eb29eec3b323714f6e5e593d9a73a2e0a9ebc82117854f564e688a5104206dc5ab8b0f12162b5297bc3b925ed4f4e1dc8340a7a308bc72653cf97922e3c33e8ba8a387470c5c953cd977e4f2e4108bb8a387470c5b853c793264f1a9e4c82117614f1e9d78644a78b2eb45c1860117254f0e18082bea7834ebc8594bd197a22ed286acbad21aa2f2a9dfc83f106e104444753bd8d3e1a3c5e653bb86820d1c1db80e0a7733e3c5c153b79d3e2b9a6e7cb89171e373c5c653b5a76a4edc564860d16ed4ede3008607159d4ed65c38b732767186456553b196262bec5888b0f16162f4c85b53af87be20fa9d6c41b00e54eae34981a70da14ea65fe834ca2bb10548ae53a7836206ac1fb53a5835602d408953a3827e264402653a1840a0e24127539f911a3f229cec61717594e6e38d91388883185c3028bad0d1a2e4a21fc43f08822fe28b3c21b07620d224f5c88522ce27aa9ccc5fb0bf2168c743479f845a1e7c38853978d321a549a6c011269945fe446917ea72b15e42bf86d8a7270bec9c8c44f09614e3e21387851071046e18a811aa71b42cc4d08644a7174cb41a353898cb63fcc41b877319ba05ec0c29387a16619144d085e0a70b01cc98f904ea707023404787b6a70315fc98f537f8b8a1b5a9bec7f706894dee5f280db0bba15fc6c78da326f3085c1a453778202377249bc93708893b067608482a6eb0e5c828537390d24c221e7c0fb079d4dc674f875d23594dbe0d7831b07ee34441578296a6db0c74043536b820617dc7c48eb908ca269a9b4c40709094d9e64f883b084a33729b2c103074e0d9a81bc7ad206d4d8e231846500254d862ef8f6101bd4d7e11d8366a6bb1b0c2ec535b8d3603aa9acc1f91f494d5e07f8366a6ab187c30d8ac6a6a7172436c5351997620f29a7c2d50fd94bce41b92f3053d4d360078013139d4d2e2d381b505c600429a4c451012a0c4c1ce844f1bba0db2476c8ed11694d1e2ac927ea68b004c007801113b54d0e20f81d8a68309dc13a82b306194cfe3d78864a67b0c4c1cf8dbaa67701cc99cc4eb0bb14cde159830aa66b49842ee533388c60da2998c5090bed4cbe0f981ed04e54cb618c8317139d4cae2c1887f265612bc2558183078201cc15883f307de26ec0d183230caa0582995c583056e01cc0be89f907e20b44190830b0eda0a5a994c3bf095612b4180818300e54c9e3aa874f03f20a52992c3a719d94c8e79c885f0f5637726c4c8351b11413e06b83429b130d0c06b8cda9ad70c4c4028e610206413c6c48d6b01294c863f187d9057d4c7e20f841d00e54c762c08072a637190431e81550aa201ca98cc47f1a360ca298bc3af075a012298ac7fd0be93a3620c8e8c9bf719946fd531390d63e22988c72b261f0eb440d530da61a2b141c08ac0a61b0e641c38b18a3531b648d486cea61720a44138b38a6133cc49799304a60f1c9478d5305907220dc3368da2a60710843fa8341107234d415d85830f154c061078708a5ff21fc80052fd8eba2e3297dc2f1226d4be61fc92f7841a0d0297ac83b106e4bce3c18da2a5e3012429b52ef851e0042976c6650239359e1c68d671b814bae4158b36a5d308e439a52e799ba20fa972c3f5035a0582971c7b710c9103e207840d00e54b8641f92df88364b7620c8072a5b720ec41b841b19b93fc666e8ff0a5b3208c5c952d7811e3f3a96ac869259e3cc4969c4191b1d4b464138b8ca59f21a48cb52cd868239c41a352cb971e1e3c5c551cf9102473a1acc44706d10aa6574839716990a9615482a4854f0a9c1ac52c58bb213942ee87b5240a136c4c580d915fa05946fb815f1fae11ac047808d0c7a26843718c1105121d4496292cb162621ec43387b8a59720244128b15109617e453952c982c201cc0d692c788320a1c1f752c58cca48142ec85dd09ca03643da92c5083220fc41d8c1110d648069008b0ea58b2bf47eb816508d621ac85d5205819e))) (q (q (ReplayFast.packedGroup 6 0x47cc0048493111d4a3e223888f210b313420c8ff29f6b18fc4fac9f51ddd298e626928f05160afa1edc3e707b60afa4fac6a129b1216631f857f293e1bd43808859282a536ca088a630e421c7c88d86510bae4aec4fa836f08e211a4842940293eb1c64a0a87ff297a1fe47da90a1063e27d2a08c019275e2a1c0da801294c718fca6d8859293e1bd4a0a94110ca24aeca0c81b514c611c47da85a728be1ac2a08c63f29b62164a4f86f5282a10b46af85230e461c6ca7194e908e206c42fb880729ba5044a64948128ef1814a3b54e9a7fa539ea6494810c0a51dc5c954e38c6a1d3c2d387b8a833536c42c949f0dea505431f865b28314216a6e87f5210950666af852329c6506423854e3a7fa2f32a6dc859293e1bd4380863f0afe538c9d794db29cb196c88d54e38c6a216c3a754db8c7e1954a6d54e186820d2418c80e0a9b7536ca4f94e109d24ffaa70d4db1799537e1c290dca9bb1fe47e38319010d536e42c949f0dea505431f88010ff24ebca6c92bb0bf206c405b8fb500754ebe00b8559275d53666af85231d85530e43f8cbca9172eb49b1d0a317052166893949f2916006400b94c30dea215442c86a50ff24d8c0048324a91718fc32d94c30c7e527c38086f50afe446ca459126a9af1a7c00854d58fea0c5c18c8e08a90f0224a4354c38c7e530c00b84bf275d534e4128b32a9a30d1c1a083a101c1533e0c38189068d53361cf9466a9970b8c42e54c38c7e196ca4f87010dea18fc6af85232986449a248c49109261b5a9f5c31327d5532659a94c7904a2e0aa62c61f0c0a2b2aa61c57f22363b0c77754c190da32f27e4c8791f9152fe1d09466a973169c009549fa93e18fca5c8635278e06d432d857f138e488c00c8a87002552f6047808d297a1ee48434fb5851200443718fb4a97b06c40d68087063e02eaa5cc63f0cb652e2a5dc0bb010d52e64c989c7002e4ebaa5bc8010d4217d2a5ac8050bf552ce98f8342a69f0b8c9a754b1903252be1d68730a95b17dc6fb8646a93f18fc32d949ea9570ee439854a9826e0f12a53cf090026518e0089462a94b0c7418f808aa75f4ebc32354a3811e06b44d08646a93f18fc2bf8993138e488c00b93af293e191aa50c87f2119527ea4f9126a87b0c14a1e549f8032005c42a88590d4a4d8c41c949d9b4638329d7c17d035a057a88ec415068d18fe88e863e94d72e4c3098ada921f1d541f586448c7f4ebc53586f5282a18fc8fa84eb293a5054320890f2827504c0af463fa75e29ac37a94150c7e527c0da8a870026415c273949d906e4fb4a4e5487801e432c3509486a93f4ebc53586f5282a18fc7d590570a461c7c8ca890f007617dca4f490f921e003aa4fc9d913a2525e30289daa0af51f4a4b84ec94d74ebc31f8a6b23ea415c41f883728161234a4ec85508d9518e0078cf2a817518c32050578c7e4ebc53591f501220b8c16d82d5282a4f1c5f990570fe61fdc2a880890a4614b490285dd280a035405780d30c8217ec039940b0d6252743958223057e122c43e91a88917222c245549d8bba02bc06a80bd05be20fc9f683f906de0db4a4dc37329025266a03880b1386345c412832b15f9501e8678b1494d7264ca0393c714d618f454385a7244601c49394a6b932629ac322549780e249fa9e3c2e3200e49ca9d7d3af278d447641f83df0832106c88e8072a92b0b2c4e7549398d651a431e5491801e167c71b548f93a252364ed860f1361522e34893e38d422f329e3d3e3278d52265b8860f172539d618c8e74a90f2f343478013001e52169a294838c0a2762a40cb4528ff20945e54fa1a8863e845af5475a8ea2e0aa3ec573097e13b2a2dc5f928b64ff2a3dcba9174a2e9c591944915d951e698f8346a78f4f1c8935477904a2cdaa3acb710c062e4a9e3d40b278d51ce5b98b5f0c222b22a38cb370c262b0aa37c6bd168d51b64108b56a78f4f1c320863d035a2684a35c09108cd4f1e9e386f50c7e200c3fc86410c7a02e4a3453c7a75e4f1aa34c9a1097e022a9e3d3c723ea4e34a029066a8cf0c4c1a24e679cce2bf2a32cb2f06f62c52a31d4050bb9518677d8bbea8bf1a7c4028013001e3822a2ec8050bf217d46ee945b8212142c01f5459967a20945db5457934218f2087c0b5021d51565b38b890c222b42a29cb41167a2d1485b8b42a8a30edc1a1543b8a5a15e42e353c7a78e50eaa27c00f0035513630a8b86a897003c1655449845e30caa23d08120bd2f7e5ef8b2d06ea2d6a5efcbd317bd511630b8bcaa887181430d8b60a88320343fc543f862635e2535c013001e29ac279448b89161b62a1ec8830fd950ee4c9863d2816449aa1cc17b1bed449e8939437904a50d64108b40a24f449c5a354339796508c58a540581625012a18c5fb0d6150be5c1942d96e218545d6542b96d6186c5be53fb8a5a15e427a4fa78c0a2df231fc63f23ea00449fd8fa7275f4ebc9c64fa78c7e47d47d38010a8472edc5e28bc9165e0dec85b4fa79f4e4fee37194149f4f02347d3801527f64e327d3c63f00323e9ca1186df0e025094a14801102b606d432189a10aa20a4c27687510e361ee2a14c32105be509e14681faa84b117c2308010a8474f1c7d354218c0e2b62a0fd30d101550765e5941b976e2f145ae8bc9165e0e0485b540f90422f02a04cb7d163a2d2c5bf8b7b15ce) (ReplayFast.packedGroup 6 0x190432286a51341521e13e811d290e1a84a4cd3ff09d22f32a43cc0f04fa20fc41b811d0dea190431e817b0ae637dc03982af2526212ca43850d194e4ffaa43c4e927ca2f32a38cb5b20462cb2a2bc829174d508659d8b51164610bc1ec4f3f9e7e2502826cac915ce41345a54f6ba84253147b553278d4e023ca2b523f8d4e023c91f86410ae626843d29500a473003c0a9951b00e532be27d8cae9f1b05ec7c6504196e641045bb4a6b8d4a521a476c8ed041109feaa08b1c84fb1f5c993827f011e43bc4d08551223220fc65d852d106e29ac447869304fa1902535c7d704fe43bc4c9911920ce02f404789a10aa220fc1fc85311976368c8b6818d264e1a9ca5b86412a061cbc0d181ab02b243ac3c68087258a04f40f083730756433c5138ab5168a2ef45c88b2d16b60cac48e891718e2300c388870f1cfe08cc0798a9684ff1f5c99383eb2a7a54a491c8a6b107e502c01483f90d1e45ac05e9505030a154488c80731b4614c415a82b9055e1cbca3895112526550c3f987f71aa2520413f9205261a5262a38caaf293609ba535d52924721f5c27984f1132601bc298863d0c8a54146fb868d106e1b2c09b8a6b28432e44a108b8094d751c44128a6aaa5354f43eb932707d61cb439785232a5220fc2729067106e502c1fc93ed1b4602f4a028185111e10ac85986a1109a2144157951125261fdcaa18d512a8e55144e8554784fe55169028a7684ff275c4ea898b1d120e0413f5543815e00eaa94c7d7132618f49f19528aa8310bc5a5553f879a296aa9ec7d729ee53ec279899300de1914893815f106e2134737553b90422ca2977c15f25de169c32155398c262afaa9bc74f05ba1d5aa9ac37b07262b02a72c825167948e691c869129ca18f4320852d13261b440d1940aaa6754bc3ca9531904a2d0aa97c825167d54b6105826eaa570a14a918088aa53271c279899300de01c432290ef1bee3f5c00a927f0fe617ec7e686b12a4f1d540488294aa4b1ec48035523846e07eaa90c20b03f5547e09b813b077a076aa8ec08d0f7254027e7c63d0aae1774a058fcf2a05546e3d882850ea14db60ac808683e70c040fb820b03e60afc24e826ea0330c7c9b6410fa03208ec1b483710756043aa8cc2170681298ea7d8a62aa2f16844d053278fae4c9ca5d87290ae613c4a5cd50520cd4c9ea5c87330a461f5c6fe8e3d193620fc3ea8881264e13948338da32a0606142159087055e4a4c3f995131dd2033c53b5431966210e458b53278fae13cc4c9806f00e218f432290ef0e9e4c9c7eb80b50fe60244a185515904a2d12a89c5fb015e3822a88c6e325de1d42a87c6e305121d5aa80c14f02b25404039550d9d4e44fa1e7c37106d20f3c01d550b845e30e2a84cc1d1015541e40294b50ff20424371803aaa0b18f4a7c8644aa071904a0587b5016254068438086a9ff1a4435093fea97352e489354fd88862c72a7dd38d20ce53e60d79404a9ef18f45318992a9eb2b2c3078ac6a033003c80c808106e143b634f86a3100a52d45418ddd21da3822a79cbab15b218645c04bd397a62f7c57d51e39666188459d4a5f827e297c8f1813aa9e314b4367429984860a6417254e99cce1bbaa72d11909de15fc31e54b98fae37f2a53c6a50d4e529aa4fc00f02bd48e632889c694c718f4a05808f134121665be863f8c2e2e9a1f5c63f10b20fac53184bf098252e4a4f94e50e023a7491c8c4d29d2362c23754eba9d61e543c88bb8a9d72eec3ce8bc0a9d31064a0854e58c7e196c42c8a632972527c26084bf07d618fc2bf84f50e5648e46268e9d1b16106423788392822088ca205239a9d61feca744a638c7e15fc1f58a630dea1c04a724e9d863648e2531c63f0faf15fc32d84f284470c5411143eb90b218fc2bf8a63097e12f426094b9293e3a7438084dd189a195420c8ff32822004c3eb85cf29e2223c2238495057e0f6c1f587f90c8e1a7c40354f1a9d6214c2d447d794c62164a5c949f1d3a1c0431f8c4d08325044009865509ba12f425f87d729df1a7c9ff541185b60b5415f47e596fa187c56a47d78c8e0fac1ef82bf0fca1f5a92ac4590636495274ec85914c652e4a088e9d29dd52e626084bf0eae50545f983eb0c8e06d4a5c54ef8c7e4feca088a63097a12fc42c949f0caa53b43d98bcd29de1124009869f0b5153be62684190caa223c41c54eda96e2f32a75c45f0d4a004aa74c64707d21fe2a6dcb2506f62c2aa08c63f0cb6298c26084bf10b218fc6269411297b0a2c3ab541190b218fc62686550afe13d439493fb14c612f425f84cb19361064a5e94db28222f32a6dc2db05aa116415f81fd29b62f2c5e18af7177a2cb474c8b5aa9b74f649e486ef180e27249dc946d0b224d3e30b8aec8faf4c8415f934f0fae53662d48012a97b117c23080130d4a1eac2d44a638c7e196c53154bb8e3a1ca427754a388de527e0da94a2a1bb2ee457990dd1651088e1908222a8331fdc37194baa823504423781b1036a17daa08c45b27fa1a7c88ec01128bd3ed618a911c94c718fc42c89c71abe1bd438085230e461c6c7da865514c5500ea0a828b0ea21d5c947c5570f71298e4e39403251e5054a718a632822155c44b8756a82350543dc875107ce352440385f703623772531c447061e298a947d28f281a403c4e48c7128f6185c9dc54038afe)) (q (ReplayFast.packedGroup 6 0x19141f287550faa20da963c83f07d609f408787e5294e4b1c253949aa94f29fc31d884ca9370fe453587f30fee3b6c71b89d1131600f401d897512ee0dc4102943b8d12275276dc7f70c763b6a7c1c3211f050f8619183e101123b32963c10f21ce1bd4087827d14d729ac2b992de94d719141f2875694c7139c96f484d8642298a3f2d5a3021f043c42687e504fa0fac535906b0c8a43bc963872909e220fc81483e5239e1f543f193e129de00429f0c23705c94b1e13e8a6b20d619140aa92c70fca129c399883f09961064208807309ca4f849eb905d1386344c4108bb1161e38d457953e188822f2a535c27d109a0c841f58a6a9fc307d4a7a410f907e0fac13e87e5109a4b1c7f0906b21de19143d9872f06420f9408787f3277e1a3c3468011100e08dcacb958c821f09f41f584a70fca21349638fe120d619140aa872d21de106403984e507ca14c43d9872f06424efc00a868f0d1a00440878237274a0b9413493f31ed54b1e6fe827d293605540ad884d06421f941f5872d0a4652dc7f086a50d22004414683ef0832315e62b80729fc30c84535d2c72b55213613e949320d638dc4df959f04fa524c8358e3701121a8434894a68fcb09f425386f50e0229ac00a83212b4e1c7438d804d109a326c8e7883f07f2106420d8fe12b564764a3e80e50c8a43bc1f281fb045253bc190958d078e04fc9f093d7201e27249ea8c712b2237bc3f253e197964ef65c1923f8c3e2b6a426c27d06421fe491f93e10d4a1a44426943b27794f86190863d2b562684143809127c1569e13e86f514d60c843fc87012b4e4efc41f84192b561a3c34686932b1a201aad5c63d0c8215cc0aa8072ab532ca421c8b56ab4f09f437a8a6b06421fe41f595a70c7a213441b55a7a93605541908573258e01ca535c27d292641ac71b89bf2b3e09f4a49949b0d4e1a840ae89db13a2183c4d884e914d55696ad08072ab4709f498d95a1883220faacfc821139d567614381faab372ae453a8bb715f22c544988b2eab330954172559784be0b92acad2a3165556465aa8439164d3b7e5e08b571dbe2bca531c29307ed129e13e83eb062a298cac8857f0bae4aec20a84a71f69564e18a840b27b9298e13e83eb2b2215fc4e38d5f082a1c7c38d8e6302ba298aac8cd3b04f9563e3c78e14a77b00449de8fef05a61fb2ac6c011047a4ef2ac5cbc316ae1644579558996f655be3028b8aa84f18145c453bda84e00427e7ca7f01163f363a795370f71298e38083150e46139c20a8fb507de398c0aa87b529a20a2c14389d112ea26fc4bc801b277a275213ec3eb099609f4aba8ee30fae20dc41f880d102621ec43e887f07f255bc78f916d09e613bc8338a630e5654140c28fcf0b3e01cc7e690690d7a29145448b3d15c22cfc4988b169f9b43b47e686b1210e40640d9800aaadf3b8c3eb883f1b4615cca5c8ee30fae09f441f84291b4615cc7688837102613c439594412a0a55bc9be4fcb81223f2aa93c63d0c8a43bc7e68fd70d620054a938e6eaa071e547535057aa86002a771d57504fa1bd438c872120ae196c9c4883f09d6510477183f91b461774abf8185016627bc03987df2a060c74843864120d256143c68673104a2b8459f8b31162e08bc7c284391c9f393c854558796562b7c81e8b18a0af09f438f87190dea55d46af9057224d56165a38bbf17922be45ae9023165d560e3ca8716ab032b7472a8afaaaff54149c689a12afb023ca02557b9e2e2beaabccb5716522ee48118af2aaef54dc4f78e5eaaeb09f44338f37106e20e42bf89c7189a0ae437a911aaae72ebc5788b5514a62c32ab8c3130746519c3fc956f83de296aab6cb6b28922b923a5c63510ca545c3d8874b061e0afaab5cb372ad318445615479922e300c78b544d96762cd43008b36a64f31a45b0944d16e5485e1a3834107760382768c64521de3b424fac7fb10e2485a13ec27d0dea1c04993865b1abe148c391871b13ea520432a865b28f2559ea6486bd2acb185c59d54798caa1984626865b0afe0024213888f179a5354a3c83410766038405785f70d3e1a8c31a800f2a6e449a4fad3270cb627d2ab1c82916f951e6a6a9478aac3557459a54e790160e5ca734f17845e3c5aa73cae90c0a2b9a993d32729ce449aaafd0112a62202c4e688a5104a2b845988b1708724dd2a73c27d264e20dc41f94e70dea557c38e905709d6520441b883f1976223c4f7850d2872368ca448caf904a2ccc59f8b4315fa2cc459b8795195e3a22aafc837107e539c38086f50e6a1f547e0875128fa0abc7f0818520cd539e29184e909ce1c6c65d888f2872539aaaec605166d556e3028b92aab31a3431e54f586d204941b85187a9ea461c3098b60a91b003ca465557810237741b355558b461432aa9cdf70c8155465e48bcb178a2efc57c93bd165d553e05a803aaa9b1af459d50a5a14a2d1aaa5cb3f08662d52aa4c4391661551e4128b34aa8352245e549ef8aae27baa9ec2852a530be415f400d807600f4006551d962a0e345ae5503aa3a5012a62c313073e0d02977c37b219d415ea3e84ed20ae1d3c3ab953700de0054977808f0f7150e63469438a8e32d1457b8bbd28e22f1aa1cc641287217daa4cd4870d26547432054878aae1a3c31e532784fa1bd441f811d290e4c9ca4d817b1da21fe44009498a937) (q (ReplayFast.packedGroup 6 0x5692abac6510bb153b622c800ea9b346f495d54d185724aeaa53c5530025523e0ae83f099af1b7436f948e98931fcc13e85fe8b53398c1fa82db052d13b61bb822f19ad0fae15c83f284fb1b7436f803a847f0ed452d42238026056c323410f84fa0fac1118c49044609f4a53810f0afe08fc27995751326191c3308017244616a42765485a7922eda2d4c27d294e043c2bf823f09ea088c3b586552b8e264c3238661189a14c4911841902b63a7441c81db274a204c09e93b48447529c11f810f0afe19548b694ed294e08fc4c9810f0afe09f432a866122da088ca568bcc8447529c11f8993021e15fc279827d0c8e31349fd922322da0fac20c94bd02b6088c39787b30b52004c17b8be28447529c11f8993021e15fc279827d0c8e056c626841909ea4fec8b683eb0e52088c41c4ee394e22ad45de8af72b7e2ed2111c7d529b2088a3b5c7fd27c908fe13e83eb047e31243b544ed82be023c276423f847e3b8c25e84bf294e09f408786550ed64a2c5e6476b847e3b8c00b810f0cc212fc13e864702be023c37a84ed294e043c11f8ee30e023134893876b185e0abc41c53219b465342774cfd921491d2e5a08821168d13b67e69126847f09f41f58ee918923ba499087010dea043c1f58c4d298210642768723047e3a34a5e87f50e9508fe1f5810f189a09f4add86391dd213b426e9321294e09f41f5864702ba08fc3fa832110ca022c04487b6847f14b4291810f189a106437a827d0afe0fac62d83ef0b520a0c11f44ed821e3ba432a94a70afe13b425e94eca3872ddc2d88b5e9dd31c0437a94a704fa043c2bf94850e421c7c88d804d28fa12f474e864702fa056c03994bd0caa571c20c81db1fe6203440985f5245e3ba48e15529882a0c5490b5485a6421c0437a94a704fa043c2bf83eb189a198432a84191fe6223ca9495cd0a4614b426e83e10f66572c11fc4dd1d4a521439184dd0e021bd49f292532b861fd411f959cab9b51f427685cf297a12f43d986470b52056c00955cb8b5218e4add5485a90a056c9258086a90b432c0089484a6431c04a53827d021e15fc38d947d09da12f4323817d02b601cc20c8ff30fc21f54a6c9320ab932b9c1178b1cab233ed418a82ad2b210f86a5e828b0c72155c92591bd07c20fcaae2cb6b0c422e9aa6cc28329b1570e01f803b0bed56ee323924b237a0c8ca3455758e321c9427a5497855e1d5a13ed497021e18dc31a857f07d656ec13e87fd0d421a7c35194a72b86148c38f85fb244655d46ee55c3a94e09f4351869f0d4256ec08786370c6a15fc1f584f509da1bd400995759f9a570c62654e3977e2be45e28b5d165e2d1ca248c771e2d27d620783f284fb525c087857f07d609f43fd89f5189a196c4338839083255d400b80190982527481993b4a9772b9c5be8b7916964dc4581427dab76525c08786370afe0fac62686610caa196c13e8fcb002e1304a5d84f50a62538cae29126ab8f21fc6c055c5883246f4677831b107203947db881302764ed2a5dc10f0cb656eca4b871f0caa313413e84c11f96538ca3a8ee9904252ea13ec10f0c6e0fac13e924b237a0c8c77455bba92e043c2bf87190e4a196c27a55b596662b945b48b1b1e2e2d22a4bd5b52b761a841f5810f0c6e3134ae29496ab77043c32a95baab8b56dcae1d1271903106464055c186265342adfc931165956f64028ec4ab6b525c260810f0c6a54dcada95b72b772f34a53c65b021d525e08786370afe0fac13e91eb0fae313432d94a724960c8c4ec89d11c12525a925c321050e0fda087c10f002e12fc260924b2b7320fc41b864521de51041f18d70ab6f1a7c3518012a33b1ffc8ce55b58d1e1a4c00955b3862a1fe2ad8c72b264d56be5bf8b8f0c0e2b5aad6c3ef05a212aaacbcb8d2b2e2df2a94c40f2a5201caad2c2ff095d3e367c68fd6ab2f180ca09c607158d492e08784bf0c7a043c25f80172b2e19148779412987f492c61f55999702180c5c85597821e12fc32281552b2e43bc1f595990d4a004c967872d0e5e1364039841905ee20f44288be2ab33043c25f864502aa565cacc84d92b4a1cb2ad3cb03040a2b9a96ec83f09be4b72ad2c10f097e1304278959909b2137c8e7940d27b2568e410942aab3f5034a1588212911566608784bf0c8a0554ad2559789c25692111c2232641564620a83ee8447088c1f75529850654a2a04cb2d08722d6a925c6170c362d925f1c2832b320afa535cbe307020e1457149dd8b32169c3f644f1a1de27bca9b8012894f1fec430410f84fa20fc08784192b55043e41f8a6b021e09f425383eb099619cc8358e370c8a43bc0aa83e307ca362c20c883710ce2034409887b10fa5104a5387e503ea1ecc1b484f10d3e004417282e706221cac0db89dd10422efc9258b7093bb2f14594904917822d5ca7587cb13ba3e12925cbb7179216c43ae878f24961f2a278c41900e60f4426581132b2213c407285310e5604ec9e6959b28122084963559189ca52ec41081b716e256363048b92a9772dac5c68609174d529e37a87f8a9371fec4378f38a58f2e343038ad494d7568c41f810f04fa0faca53841b083220dc0398867101a21f42b98e370fcb3824774410f821e09f41f587e5294e4b1c41f8a6b1db638dc322808901160f943aa87b910a220da963c27d021e20fc96394bb0ae6) (ReplayFast.packedGroup 6 0xf3c5e48af905e22f2c5df8bc50f1e2c5474489c91d761f243ad95be99bf579caf44caf99be54548c695e50ee61b6c38583cf19be557c391821b041e086493f8c4d0aa2439c41b93ed111e1544039817b189a19043468caeaabf4634af287730db61c2c1e78cdf0e6a557cab384212bd3087462690e6aacf00a43b986db146e1d5c2a893ed0cb6559aaafc7730db653b41fc82b9189a20dc447913b2bce087ca64955f063a42b4a3b55e785721dcc36d82151b46154493f55e599be449aaf1c313073a10841a086ff2bc30874aefcc4d107d4a564058373252a539caeecb4b0c0a2d32824cbc1174e41243e354ed907e3fcc32a888ea8530dcca768ff88e9720943a54cdf879e463403187730de633743c386ff0f120554330841b1fe6337c18a811b287647cc67791b301ae124ca14888f2bba11bcade8f6aabbb1a4c3204cdf80c6337420d866102aa0f3c3b987890eb657743918cdf06360fd41f882db08b6495485980109f4f20847d34cdfa7ae4f2ca75882117822dac5878b2906f6202c8db89c90b6231c40db8d4b19be2e32aeec06319ba05541e787730eb64f5ca7595dd13ce404440589c91d762084a368bc11c2a2bcaaeed4eb2baf403c4e48c71104257465798b291caa2ee21e7d18d0efa018c1e795d10db61c2c10e8215189a49fc87385511b4557463be95bf80c6449a1e7c77d00c64634893877d0db61c2c1e788371fe60ae462655a38d1a17daacfc0fb007556665c7860516fd53be5e68be514ed3e9e7d38b8ca0af0c4c38583450fe61b7436f9056a9db035c1a45491a9be2eeaa47cb0106f62c6aa25cb0306f62c72a1dc0dd2ba150261c8839b157d4f56639832ca55f194475152958626201476286dd0dbe1bdc82b937ca49b2b841c28b16a31b1bf4087510d8f2a480a206c40d05620fba86ed4091795421695d86409f9f52446354ee5924e42a2624c6a51f2930163d587ec80c7043c03186db0e16576413183cf2ba60f8462690e7083601cc2a88e371f9d0f8636d82b928060f8487343cf8db61c743ea83c7946e1d42131d085106d018e08783c704c6018c36e86df139e0f3c3918c05106e4efc635868d26ba51d2602cb711796196c3f1c61b17050f3e03186df04c61b744e7815d0fee1fcc1e38c05106e4efc69d883f18d6221420c868f0d2655443f183ce980b313432a84191fe6223c4f3955080c7098c5e5810f0e1607f4aec8b15180a1c8c10c9541189a494c41f8063165d30161318bcb021e1c2caec83c70e6a28dcaa8831b24a62e4c60293bf189a0ae47f983ef088e223a602d13b07d718145c14263a7ae0f1c1f5872304c657549df426387d6098c0878655106e1c8c6028c6b0d1a4d74acf4c058dbe1b7416543eb84c61bdc36f86dd0fee0f1c087873507d64efc62684191fe6223c60282e9118e057424991bc980b53ac602842d088e4034adf4c058fee523c95743eb8dbe1b743fb87f329d6195441b8d3b107e221420d841920ba01cc4e085bf196216141f586730c763b94424842d079d0fae635864107be4aba131c3c7021e1c2c13183eb0e46083c10c8b6f189a20dc9df883f083601cc62489d118d64d74346959887d7098c5e18bbd021e1c2caec83c70f661cd451b8c05277e313415c82131fe6496c44783eb13a1301657b95d9146e2c4c32a8837107e221420d841906222d6c8a08073043e17cc2df81e9165a16142a495db1317116c22c801084c7043c38595d903fa0f1c6028723041e086412a8263189a20dc9df883f07f2106c0398c4913160f7c320935d2b45262e4c5832318d64d743fc868d100e0d9c07d8f6a99af20845c6498b8116021c044898b2aae50ea624d5cd0a9a1b1c8c64c05821e1c2caec83c70f661cd451b8c05042607a46268837277e20fc44283f9083640441888073101616fc4e68585114a1524aed842d104251b45e0937515e5301638595d9146e1ecc10f82b9107e3fcc92d8655111e0b2c1f5ca37043e0ae492d8c0507d6112c2248012878f1c6c8e783c71b862f2a1e3d3d7239e1c6c1e395d51a750f1e1e386f70dbe1b743fb87f3239e326c38d871d021e3124a778cd7106e20fc3f0841b083201cc2c2863b05963b941e7845b29d90f3e1fb924d079d3b9680888212b52437266bcc4d0c6e10648de8d112822512a624d0110dbe1b743fb87f31dca3124635883f0c8209f494a89bf12f200f44eb83df0be60dc48864c499d0e197c7528c4919ad3b9604595d518d50f1e1e391cf17961c6c6e1cb710c422eb23f1c45926990f1e1e393d68be708bc6e18ee4878f1c74087870b2bb228dc8e78c9b0e360134aeb80150642084c0f48c4d106e20fc3f087d50fc60fe420d80730b0a1524aed842d07be19040da86b118fe42b42f983c70bb24fcc9ea941eabb70c841fb82e502b60042aebc10f0e165764aeb525b8646496aaeccd3b043a3132aebc10f0e16473c38d871d043e0ae441f95d58cb630faadfc82121b90fae10f82b9056628dc1f783eb0636056cadf55d38ab213243a785a51f99574695d85e0ab9f141c26455cd8c8218f40aa854d00e54abe95786df0dba1fdc3f9827d12f200f44ba837124064432ae5d2bb0bb156fe12182e500253016602808a87d728dc1f5821ea70b0ecc9c250cb801e432aa46c011002652328f6c31b23d90d5e3d48356ab7750547b855a58892))))) (q (q (q (ReplayFast.packedGroup 6 0x58561bd834eac270a4c0fd56118ca24abc8b585d901ba14b48d4560d8d9e149c9fe555182fe06041a1552b8fea3deca6a528f904a2b0a8f7c21721b65354aa891ef002a1b8ca8790872a564a3ab04c62515b50d5e64d8356ac0f104489355cba536043a502c61b16e11f8611081ef03d628121abc35700c62edcb0495cb2c1a0fe45e587e1162a547440590cf138602f46898c310bc2581a3f0d60906ae018c5db95cb2c1a1f84893560d9796196c32f8da32c0d572e1ab960d2c12106496f8783021e572ab06d60d239e2eb2b07d60f1075581e5c18b4716ba2c541fd9606ac13582c1ab8bad2c125834798960f8fb220fab06d0731795582e4408e04ac130d5c5e5865b0caa4f62acec3212b39581e58a951d1016270c68b861b06522dc4102872915f1437619083f48fb71f6c86e8cdaabd70554322859f2bd541f60da907cabd757ac1f8560585b60fc29c3c28307dd3bd632d8f311c7a20dc66d8ef502f64e1a978c1d525e1467e3c28423107938ee71d89c2a00f004c8cf425784ae1ea48035603802a0382200c3b1042e09ba1abc35708024f5aaeace2506461fe2200c3570802575489387292c06196c8cb87d92bc9580e61f868d1f4157561ab912700c6100439495d52c0644cc31e56038e52473c61f513590422daa1abd13506ae580ca8a47e18eda043ca7692650fc218fab01c76d021e5804b01863f0fc220dab01c76d2c024b821abc401226a54541ab9166ac03313431a86372bfd575632a95d4abff106414594bd0fee0fd21abc3030eda0d5c20c95faa26b10043b6810f0e5244d461f95fd8cb617625f5c31d17d5517e53d945eabf70a2c92d95f113a157e60e59404abef104c10b8315068157d60dd8234a68f00643709346abe7134c5a555f184160a2415f55e7877a07542595551ab8653548aec0cd0f7543760c086d49dc7154453f4a05912e15443ab43578dc2156450283570445225e18a915d00e5100620088970eda4f5a487cda31075225e20093d7021e100403187332aa2225c32d883f0bc20614412807308322d1244bcc9b0802545403187330802043caa883d12bce2c4c44b8ee306364eb40da84592196155c3d392bd121e0a2c62648978802018c399810f2aa2579c58983d11dc60c6c44b93ac9dc72bdc8a08bb5040a2d6c5c08bbd165a4374771822f21522494af7cd170ba60cb2af3cda329da20e462687d50516421c61795e6912f116c22c90cb0aae1e9c44b8754abdb1a8c148800e9e6b1b8c1908f34a48f1e8492355eb8892112c86555e988b6116486555e7a4b62742ae7d2bb2635436e37085592b9d100620090db0cb61db4af2c10f0bb1578e95d95bf81ba17720dfc805037d56f600f8252aabf189453c537f8132026c24150db80c6100439990db16f244d430b8ba2a69f1af459e50dba26a436c9a78ae6a19b003c86650dba26a1db408795510e6e1ef441292f3152a281c59a955f1606569c9bf8a8f072e16444e18d131a2e0ca410090db0ddd557e3b68da329da0c546328c4d0faa0a2caaf92bcaacf1624387555f8c720fd2aa8c76d0aa2170432f8584a75b511c74693aca9db368c41f5355a6aa2a52a23c3f107de055494a543b904a2b829bfcc9b16954d5630b8aa0a5e7185c8d0c82523414b06591909f159d291e3708a468adb15b43755295851601ca8bcc037006a1c528b3cc4d263544d632a8db28c7f15442c244018802208431f865b26121f644128d3b168130c62658e5b021d18fe5be8c310c7d28be1568a2e9acf03a42fb4c318caa220497945478972151a4d5c581021d1d9e44681d526fd100603187bd10422ab45348a1f17622ee45878af3151e08141c8875b1016043c4e18d131a2e1bbc618856b16fa26ac5ab88830ece0a6c2008c4d1682104441e476787221d9c4d688b9018e0cb24d5c2050722202c4e18d130dde2a3c2b589c918e2338c01589cd114a345c6b387a1135610f4152944693570e4445e89ab257e1d9a6b3c2050722202c4e18d130dde133c4e48c711a2e2a3c89a8201258245e41964c318cb6178441f80bd186132f60638407066132be0d18c1b82ee075a5ebc1090a0e00fa3f1d3551592189c5af479d9666186c59a46ff872e0e6455e43cf967e1e745a04063995e46341e78cbd110a1bfc36d877300c61c2c66f946f0432083c626927f0aa24fb237fccaf079e2f2c8c686ff08422f5c39191670762086c5b883410fee1c2c66e80dd0fc52f5e65783cf0dfe578c64d95508dff449c6578bcb079e326c5e48bbf178a1e3c65e8885175a018c3ad8cdd02aa279caa894650e4646dc2d88b70879f32bc5e5918d16ba0f3c36d877300c61c2c5a381fd19be359c58a43cf879e449a218c0d50bc10f3e2188c1b043632bc3918b71079e2f245df8bc50f1e2f2c20b8315298a2f5c37f9488983732bc218872316e22efc5e283cf17921e3c5e5951d2912449c37fccaf1796018c3ad8cdd236e19840aa85b10c821a345d64431995e0f3c5e48bc517964634aaf86ff29c610c43798cdd0f1256f4a1d83eb87d62e4a218ccaf079e2f245df878f16ba2be437f8b470e6a144c5e58a75157253b41fc8da30ac6197c41b888f0d6a44ec94a89c9139a3aec63888a520961e7c6df93750b1201142188c1a8dff32bc5e5918d00c633743c386ff0f1250ec7da8b8301ae48faaafccaf16ba) (ReplayFast.packedGroup 6 0x503c41288370cbe592c96f875d168158ee63e93cb00c60d5c39694e10e5e034463e940f008e58f408795752c761d745ab8b0f1d12270c4e48d1318e2325441285bf25be2d02a70cc7d2796018c1ab872f0e5a034463e940f29c2223c41c875b008e20ecb25c65b21fa5914b24d6331d1159165a596438c2e2d42a70cc7d29c24f2cb1ec75b00c60d5c39686550e5e034463e940f008e58ecb1992052aea202c27284db06e62f4c3c5949505760adcac4c23904dd31f603183570e5a31f4ac4963d111e545462392df2c7f197c41b563dac7a311ca8a563d8caa043cb139635a5be5452ac4c35718fa562444788391822198441d55898caa5384608877b2b125452b18c9e113c63a5c7248ebb2c6156260e881552636062c34786930196432c14883f5064219142ac8088a9c3195441f4c7da9c25624b218c7d0eb630446238181030a1774a97806306ae1cb4397804701a258f440596351c722f4ab1ec0472c6531f61ab8c7d111e538441b563985720ad413754398cfa3e1263ed6432b1231f43ad8c11188e58f263ec06306ae1cb4b21958929c21cbc02380d1021e589c96f95752a5e31f421581d1030a04fc09b8373075603a440589c1180620945988afd2c7e2c5a63ed6390f2a0ad415c89c3139227046898ebb18e2300c69691131a4a349c11484f704de50e41d5882516622bf459b8b17248e13fc21c8c7d2c29590eac494e101a2018c1ab872d16b22c441c6880b1386344c6189643111e591441b56478aa24b7ab21d6432c8b311ca985643ac4e590696f9530ab1353841ab9589111e20eab1fc4392c29588e30b8b7aab13538403183570e5a1cbcb119611107e1d6cac4963daa5e58dcb1dc06306ae1cb4397804701a258ccb1cc80b2c6a45ec5e9563781b245aab1ad6351d125772b1acb030c0a2c12b19c795138627246898ebb18e258c63e385ab192956260e8806d00de011c0aa931b03161a34347869301b220ec363962f06e6202c4e189c91a2631c4ac48c958f2a30c464a562f827a48bc6ee831b08b2511ab16c3fb219d588eb08953103a201b40aa931b03161a3406c9598ac23304441f54e18cb6313432a961108325382b08c3570caa223c3308f5ca9c32094a6acb3b0c2e2cd29f5c77b12460bdc94987570b421ee2068c06306ae1cbc06893eb29aa49f49eb8421107e1dec6088779263a5452a6ac0d127ae03441ab80630e5a47bc4479629135654529f5c0d106ae018c396872f27d635949eb53eb80c60d5c396872f01a24faaa34d5590d1a15dca9595190f154fae9eb874ba3de223cb15962881a3018c1ab872d0e5e1d2c21083b10f76034490f927d1da320fc79e8ed12c22231c8934ed187624fac463834106920c64768831701c251a42ec53eb84ca4faa90fc4210f760ec4023921f107e3cf4a6a961123320d041a483191da20c5c06d94e105d1584610b80730b0253baa6acf3d008e0ec475193eb23320d0476894d529c337444c984c30a6d4fae10b820d00e615f42c085770a6e191431e85070bde39bc3f2521f8762108432f8c4d042e0c0420093eb06820c5c12382df05b212ac41782be81a31d2c21087bb00c60d5c397872d1aca49f441f8c110ef6578c5e68d6524fa0ec490f842106820d2418b80d0a43f49f41d8820d01a235e4a1f87f529aa54ac28386a3243d0346210883f0ef230443bd931d01a254142ac82e8a63b05547cb8896a4fb0ec4210865b189a198410b94e09acb0ec421080471aca20fc60880d7039e04fa6b2d1ef0842197c626882f042e0c04200953d27d657c412347bb910a38123a5c06306ae1cbc3dd888f0e9647bcb11474ba3de0edc3a5927d10751d2e32f8c4d042e47cc3a547bb80c60d5c396872f0f764abcb08916b2aea037408784e52c5220c43c582171862531460389c9283d1eee6b2806306ae1cb439787bb1ed549f620b9126a0cb4eec00a815d236526ae32a806f29da01b418a93ad112e4c6c16d82930d1e1a4c93e47bb876e011cb159629263a368c4d58da30b7e105cb1580470caa14dcb1685850eb6419476895050f7558b62a4854d0a214c7632a883f0eb658b410b931d20c958b61a083150e9541960fe82170dda01cc4c785bf188214dcacc90652b1158a632a8c11021e58a441f562b876e035c0e88fa2ac5319549328da31062589e2df863eac43588441f5625882e34ecb10d45101ae30426b2c06306ae1cb43978d6506ae223c8f796212c4720848d0862515a958861ab888f23de018c396872f076e011cb10865f189a085c8f99126ac4347bc235883710761a8c79e84171b46076c5fb9505027d499e2e58536a3df499c9324d658caa1a343208d650d1a4abcaba8523215b568c9fe88a69acb1a34a9586550c8255644c991ef2c3e58846b2941f114e2724ad1882118e213dc6938bb89acb42b41cf93fd1c4a131437281ef1ac95886346952b0caa1904aac90db0aa2368ca76877b18221ed40a98347041a570ab0fcb7f0c3e2b5a8f7c68d2a5619543209559076e47bc89384171a7605541a08577042e01ca8f7c3b70d1a54ac32a86412ab215446d191ef0f6a51427e7c32302ba496c1f882db0516112c95d8fceac3b28fcae7561ba5364aeab0ccba50c162e2aae5cea301b62f94ae592baa7032f944bd84db29a925ee5f28ea327024f72327c05f12f6193ab0bc9df04dd)) (q (ReplayFast.packedGroup 6 0x148e5d98baf01a22c2c32a8795008e4e4c5a98e89138232c44128b3d09461de4608877b188e074498d86730d1a1a3c3498f852c5e0eac59244a38caa043cb1392e081a358a44d594e480ab01549eb805506ae128c56c80d11756148c608877b1b1a018430c8b812a2a198498d81551f9e57ac32283210ab21f7a6c6c88f2a2a34b660886611997311c41d4915a7da1544a82452380aa0d5c0688523213118fe37680230dd5148e02a810f06ae018c3978523221e5452291c0d106ae015444789d32a29034602a8bbd06ae2f1c3ca80d10946018c39685230eb630443bd863f1ed645acaba90eb01a614c426d8ccb13a258c4339882510922d14216884c8c7f1a348b395148a47195402a835700c61cb408796272c6a20fa02ac0550c7e034425192c1161a2b4c1c9880b1386344c3ad861f235e2dea02ac0d1094618fc960852300aa517c2ee8d2d0bb10bce87585dc80ab0d5c031872d01a2128c39785130c7e4b0429194eb21fa1d6c12486b5281e01544058e892a6a0e4c562888505e636347b542f38d1a583202ac9c3139227048a28d131d7631c46018059009e015402d86ed0dd61f243e391791a4e34940ff82c30b12011425b896512d623c44aa88bd122a08d428182f3070210dc75a4d8da2d655d4051957e9a5b43ac9c6452380c60d5c396851301a2128c31f92c10eb630440b394ad1b32549c696880b1b1a0dcca9a880528be176426d852327ca43b4a5a835f2a0d34b63ca89c3139245146898ebb18e234b437686eb22261f1c8978d27040e16b402f84b712a6257426b86010a05549e6cc835709462b5c3128ba89b330d5c031872d01a2128c31f875b1822059ca5685130d6a549c8a2880b1d120e4c5628d99110a1a348008f6aa28b1e544e189c91a263aec6388d2d0dda1bac88987c71a4e081c2b29144aa4f2b5c1c9880b1386344c61895752bf552b65888abf2c32187c5819575005214c457f963329330e6440551458b124512960c65b189a1dec960463f89460d5c087863f293252b49df9126a8bf306ca2f8ac8a95b55d496054998c7e128c32d92c0a8bf185c56752c18fca187c7c74c1b8c4a187c5bb47e590422b5231fc10f0946018c1ab872d0fca4b0460d949928be01bc03885510c7d5266b13945fa5c254ba60dc06306ae1cb425187e52582306c41293bf167d306ea4c8c1aa5832b4c32d861f16f51f96087806306ae1cb43f2945f258201bc03885512c4e18fe31f85b51f9a1fcc9df9526a583018c1ab872d0946043c3f293ed2582589c85652c1a15a55d441f92df2581517e3f2810f0946018c1ab872d21b6517c9f685510c7e55dc32285270fe61fdc2fd9507114d52664428c08a8bf018c1ab872d0fca128c60d90ad911e20da64ac6410bf202d46b84c1b821e436cb13868d2932190460d86d10a4e42b23f2c4a30caa1f946c64a939ba2172c2cd874e8fcb197ca2f8cbb00c60d5c3978c4d060257c4396810f21b6196c06884a30cc2039c32a8a930d3e18dc31a86a30b963f343f987f70fca02ec00785f12a7a099429b4a938cbe517c65d806306ae1cbc62683012be21cb408790db0caa198432d84a301a2570cb0f96071526325429582650bee52b4a9e81070aae3772549c80b2c320e4ca9a8ac915262b3ab0ccb090c4a2afab03c28b24b557ee30f8b7ea8bf0d5c32d8655111e274c25192c1904a505a4e9c65f25be20e2251c4a313a64f5a943cc4d105e0c042554c7d85b207c412349d398fa128c4e992871822073c03183570e5e1cb49c983bd008e04fc06c8bcca50f018c1ab872f0e5a4e4c0878825168a4efc887c411189a0c04afd86e12ba542669df951493a7018c1ab872f0e5a31f49c983bd008e426403183570e5a128c3978c7d077a011c08789d3221e0d5c031872f0e5a31f4251810f107e274e86d865f189a32ec18095fb2a29128e03183570e5e1cb463e84a327964e4cb0c9393077a011c4e990998ef2304433081cf027e04f406c81792131274e9c98ba5077a011c4e9883f221f104465d84250aa21914a828df70275274e32d96228947018c1ab872f0e5a31f425189d325824e4c1de80471c824a1c30b8f8f0bb21394618878b131e0c0415d8c41221e09ba960c35700c61cbc3968c7d13a64e4c72092872c0e20fa943c65b0c2e3e3a720c821174d274e03183570e5e1cb463e939313a6104465d8423084a018432f8551021e161429385b51f9a1fcca9386451bee17ea4e9c06306ae1cbc3968c7d27260ef402389d31c821de460881cf027e04f406c8179179a426667085cb0c8a19044c990989c8320fc4e9c06306ae1cbc3968c7d2726196c32f8c4d0cc21dec18095f1021e2f34251806306ae1cbc3968c7d2726011c06890db192a202c4e9944b1c82040ca2f909e93a70ef402381150c2e274c58480fd06f604f494392c128bf0724a2f4c95938627246898c711a4e325427b8dd10b96166432394ad2c77057404544a380c60d5c397872d18fa503c1de963b082232ec030865f0aa220dca8284a31f4558ee9c98ba9077a011cb1d883f1822073c09f80d929c158ee32d94e18c2e2dfa9c9c3bd008e195444281d51af61b4c8a3868f0d2648bc9c98ddc98fb31f49eb8c7d27960d5c031872f0e5a034463e940f008e53843ad90fd2c9251b2a70c3572c76223ca7080630e5e1cb40688c7d008e) (ReplayFast.packedGroup 6 0x1864560521380aa484c2b6c86d1fd515a62b4856ca78347bc401965b10ca303c2318465012a3774660521380aa3b9c39692132ca6202ca2f8bcd213e597c5e9521380aa594c773872d2caa5974b2f8a470c823eac607863d0aa253b460887410e8a053c0a980ed002208dc9e04a47a3de0154626865f0cc220bc4198217021e421cb31808f0b96484c523808706320d041368536acc7085cb3088650fe61fd4a8d9629001e4eeab30d41108cd597e8f7880127ca436c2fc8f731f8e388401d8319016a1fe432086470e8231344198217282159764e08c031386345c68980552ca63b9c39694d517a62f3440093e521b617e47b98fe301d238842168091069e2c8c5928b1d14822a1457d8b19214e42041fd8ac1219e0d5c06195110eb618fab2ac0552ca63b9c396880310ca118c23296551799596e62688332cb3085ca62565796b20fec5885655a7ca436c2fc81091bba0d7c879808aaca7196c320940b1f5618f40a7855118225402b28c8e90389593e43c91549ec71ebc7b1564d83a21b42946c5a525193b8605a8ee12c97191c2ba8640ac931b74743855d251548965709225162d58f61568c2eac6b58cc95d90850bc218f42a887b4ac67086483b56318a1252dab17c7f70dee0d02a03c6db280d48e6a889239011158a62ab8a3eac4f2004430962385c63f8c2fc89a7251a3772b0fd5dd254a2c743028b1eac3b44fc95280a4aaaf555c07f83131aa158360d381b1027957ee32081ab0bf14dde9bb85f8a7830c5c9e054b3876252caaf5cddd0bf138062fc94b71bee141c70055e5860212a27adcf5b1ed537660238dd8abc72004616557b8b0618f2a9ecb2d29b22ef2a93c8691de953963d6845510c5536e27d94d99e2e31dc6ef54adaaf62b72a4fc1a708cd51a62ba8646a84757241a68b1ca0c3418456e54078ea223f438553db989a1e148d353d78646487a9c9c5572c394d4616d92bd0c6a38f26ccc8690f4a1db46cc885ca63720047b952c18022004c4bb521f8c6e53628d7c801225f18f487285f4805b200c0164ee780aa3b9c897914f8d22451632a846aa25f01547738ef520c9443e6008803011e02443d5846710c543b6a4f80131c014266231885ea0cb2f34a5b86a110022aec2fc4fe38d4206c474a4fcf83a61b527cbc3bd09613e1e22f8f35011136464018d909d6b3ad43204ee790d2015275ad4050bc136666cc8eb489e31b842ac84f09da30574773925a9d6b31346fe4d9980da1e943f99293055e37fa6b2c7f5068524561ab8bcc91871184a128013001e27623a5c265027d128e07e803a86af1a84031d5c301fa17e202ac35700aa018c5e584a3175a1d2c46194451706196c48a8b151aca17742ec84cb0b0255fca11878b0636111c2064d6580aa128c5d694451706302632d95e4922b015403183570e5e128c5d6874b118651145c1865b0e5a10841d8921f1da1230e02a84a3175a2f2c4618c110cc2185c5c1911f2c110b0e6388ebb0f321c4416187c891871d2c2518357021e230c32d85e1277e2452461c4a300aa4f6a3a5c05509462eb40318bb706ae2f245e5888f11862f14604951d216e132c30b874a98132f2c291907291872d745db91ef162a3a244e18d131862230a011c0c30045230e9ce874babfa2e0a251c06300aa0d5c5e5872d0e5e128c9c9888515b630243098b9289471ad40318055176e2efc1ab8bc9179629d455c872d0a261cbc1248b5d09462f143ae878f0e96359458a951d1d12381c85b8c39236e27244e081ff0aca3aec6388c030f9236fc17584b7118535965e28b5d0caa2f245db8bcb1aca55d475184cb15b60e6485b4d6596ba2f2c8938b831e7a2edc5e48bc50eba195420b83151aca2b6c1cc8e0703fa41926b2c3b728d2556a3a5cbc50f1e1d745ae86b514ea2ae4289810f2aea2e0c3a58b152a3a3a2470390b7187246dc4e489c103fe13542678ebb18e2300c3e48dbf05d6230e2c4804512ca23c44aa88bd046a3724281474b8caa34ec89344a380aa2d740318bb706ae2f2c53a8a2b15721cb4314873709461d6c60881670e962c54a8e8e891c0e270c1038d1318621bacaba8b830c7e1354061805f219e0fec461474b80c60d5c39680551796128c3bd8c110e5e1d2caf193bc89472d7432a810f2aea589c5c194ed162a54746b28adb094603146c6cb4707f6501a6b2cbc916ba1954087962729da2c5474489cd114a270460189c31a2e344ca8e957517061ad45db8a7514562ae408a84a3168e0fec84192bf280e030c31f8763187623a43028b9322f62cbc6e28e7f17a306440e249ab81463f8a291c65b107620dc20b8da30b0215dc068d5050bc1015603180552792015403183570e5e1cb45da80d11f0e015403183570e5e1cb45da80d117462ebc5d98795008e148c4d58d651b1a30440e78d9913c234144058bd11c72536a6cccc110ef61de46cc8849104a10b459e81551f2e27d26ccc67322ce53926c6c06306ae1cbc3968055176a03445d18d65104a4efc59e4d658cb6185c5bc49ab911e209459e8d2d13a64efa291c06306ae1cb43978d650e9503469e480d11616148c5688393101627244e08ebb196226ac5a988851b1a34b4a724d8d910a1954087962726a126ae56883930caa2ebc5d98795104a2cf4251875b18221dec6238d2d0f92055498d86730d9621240c58475229d))) (q (q (ReplayFast.packedGroup 6 0x1424a9585f90ed640647e387f9152e0f5c12195430e8e1d3411f836f05ca0c4415982b5068d4db62328aaf1bba3212960c5510ca618f2946c00f25814a263008b3aa38f54bc5df4a01934a0e0c0778a00a32b341c78b4a5f81b60eec52f50878ffa3cfa80cc7ff1fc5391e5748b4d160a0e247234f3f9e7e17e27f1c3a31f8e0c4cab887f900161b84aa14f7d802e04327b1d4fd16693cfe2fa90e5152d3bbe5a58b5f163a536c5734eb58cb611aa6a8c7872c7d303e60090ca86af0ddc58940b981720d5c9fb4a978c7a4a24323474187060d4225dcc7728910d5e1ab918d01722d147738bc7177a015436d877329823d8c3858b5b19be2c4c1fd84bb15ee28dc8118c2f0ea22cb43d88803219640643fc44bb8db61dcc3859633041e313493f855124490d5e05c93f706ae15b402a435781724fdc05c835700aa1ec43d790cb1dce1cb425d91ef10963f1c7b9882f1e7d12ee25d80b906ae01543d887af21962d6c5de8bb51dce1cbc5a28bc71626303c5c88eb516b62c4c1fd87b10f5e432c0c6878d156a29c45138fab0c8218f48fa8f73029e06ac2a8873d03c23544039810f165a2f7c14d85d9085e3bbc5c08741152e3bdc38784cf09aa26740038d17210622d225dc3571dce1cb43ad8f3f09753dce7d5936d0c813cfe02a91ef10d6043c3d7884b0f623f1c1eb94ee897702e41ab80550f621ebc8658b5b177a3b9c3978bc71626303c5c88b4516b62c4c1fd8bb50eb6043c3b187650f621ebc865818d0f1a2ad45388a271d6a3eac320863d23ea05640d5854113a207846a88b2d17be10bc2ec8b810e823bbc54b870f133a345c03290830dd222d425d80069ddf0bac1198f3f08fd24f6620893c9aa3200c80c8d509d6b196c7774c0f86ae02e45a280551002588cafd85f902024c4c32d810b15b22eac5c08b2d148f10bc853435781722d141ab93f4922b20a45a24023818e008a1abc0550ada0d5a3a0c0f30186471a1abc055122a18f42a88641181e3eac773872f017211ac3a08eb5182220c40a989d106ae05e418b820d068d0d5e05c8055122a303c3208b5b168a0f4c5238b2d085e3eacb298b8117562ed455a8a7116262f7c1fd90a715b20d5c5e64eb5aa0248e4865435790023f8c2fc83572a2203a46fb875b069e059c4928d131a2e325637586ed00460caa3a0c05507a6594c3f9874110ca465441f8c951799291ea52963521952456626877b01720154b2983d3122a58a4a8d94ad21952456626877b210e198405c8b5b00aa594c5c083d317563b9c396872f168a1fcc370886513a210b475a8a471626429c48a8ad8948f0154b2983d30e5a1cbcb2f8a469d6b2d6c1e98bab168a4f04a5296351626432c0ed90a70aae2b6432383ab01f650147be4e018f12084c3854bd3989a20bc10e870a81733b9c05c8e012706015494683d317a63dcc39a918d1d6a2f3431e85a12cb61902946cee71ee61cd402a80b907a62f4c8c68e0127063ad4946564996962bfc72c8ac49ee7015477380b907a62f4c8c68e0127063ad47b954a78b421572a35cbbb1d432d645958f1715e90a6600c8299294d380602a8ea11dce02e41e98bd31c022f72a2dcba703862b52a05c21b29993a8602a8ee701720f4c5e98e011d413dce3918c3e9c030154a6088011ee63f8c70086410c7a3a54a2d8d812cb64394a5b4e0180aa3f8c4008f732982197c330940b0e6a17e46fb864728b63604700545b90023dccb1a810906be529c63f803aa8173ae4419882f0cbe313440094c1231a1c8c10c870b28d61b7ca2d96489d6b196c75a4bd39dce02e45e993830e5a0154b3086410c7a1684b2d940b1799596e400965aacc33b9c05c8bd30e5a015432d928d8cbe19845e6928d1c0159762139658acb717e46fb806f0bea141c2ae54f796ae0e04594546b989a200475c8f731fc620bcb304bd39dce02e402a8bd329ee17645e68641100217e47f18df7192a419679e883e97a7015432d8bd3105e41926c0c08f28d52f4e02a8bd310da36025e9c6610cbe196c77380b90e5a01545e98091179a38064008e00ac6b200c231886497a7198432f865b017201545e990ed295b2f347f1c8011fc63dcaa52c80308ca21925e9c6610cb60154047942117a6119c98d8bcca843023c00b855302be191a5e9cee701721cbc02a880310ba20cc047810f0cc2313439694a50ff23894372815f03f207bc32382bf1ba21674135853681733b9c05c872f0ee61b6c8c6870b19be28dc3ab855117a6489687386410572484e0bd807297a73b9c05c872f00aa530436d87731ec6463438581fd19be28dc3a887b120ba270c68b8bd3139231c4671878d185e404462682b918b64064630921316aa2b8c72a8b18a427270460189c31a2e3704a568b0c98c32cfc5a18ae116620bc49124bd3a1ae02946e0926a8173015405c918d0ee61c8cb1a9633189a047461f40b980aa02e41e9c65510d611aa05cc0550ada015490983d308d6190431e884b0e8e1cf43fc810f107e02e46b895fb18c10f4e02a92130f621ebc773872d0cb631343bd810f07a647bc4258fc7179a0f5e2fc83d7020e37721e9c65b00aa0f4c83243d7a1b60f5601d85f887a7196c5e6921300aa212c32d87b10f5e17e40748ddd021604045e9941f1386270447394d51806596c1a7827f07a60f5c1ea86172841596e5918b1d2cab) (ReplayFast.packedGroup 6 0x310ab38c7fd0db61dcc88d87f9016e0d6c0f68324a89f1b6c3b98705289e1c1ab29d6532ce15a0e5bd8ba50c022e2a710ce21168559c6b3893c4ad031b6c3b98cdf0e0d498e1e1881b0fe6498c3b987050e0e139c10c8c4d2449498e1e1881b0ffe1fcc0238eab24be465432f8661189a20cc41793eb2be22a4c931853f13261d5ab3fcbaf16f62e94b3ecbbb17723a3c5b451958c7a37448ca567b96e62d2c5648deb163959e62bb878a97af1ffc2fc8bd70be959de5a88b571d1e2d22710cb5908663882b30cb930c022eb2a11cb4b1606389ca11525195b62c548538b5ca383186456b4e8f8eba49423ebd671017221ecb2f96731c7a1954b3a8f2d0fae09148fe96608faf1b6cb3742458eda21ec41c8e3d189a0abc61786552cea3cb415a8e8f0a221fa43d482b90fae47047558245102a207c29d87f30fea04ac098875703f618e405d8038a38321ec71e86552cea3cb4a268825238159d632f8661189a336c41c82b50fe23a3c2e35673a24e59c605c87fb1d5159be6a8877d1ad1246648c8b72acd347c410d827904ea0bec123566396463c5c576565ba1462eb2b13c21b29893b1636d8ec4a3e308548f853c18f2a4f024b8c0c506f225c2ad8c3bb103d55ce1e1881ea94b20945c9544fa8fa4fe6a9b88fd0ead4fbe1dd8a42a75f1b74382527d8786290a508c871142137ae1bf8deaa32b264c29a84c30b3a1442843d19525f541a615c80729d3302c40bc80e09b330f0c40d4d93975a2bb45a88ba71d322c8a39ece411759119e2c1857b0fe108fe20f81871ac902e605c865b0bba19042ec8179021e3044abf40b9817208fc39e865508cd1cf6433846a88cf02e4233871f289e08fa233c23f07a602e411f84670e56513a321c8291771119e05c823f1b32364c433927d294a129c61082e308ce06b48348867184220dc39e8642a0d302e411f88670ff620641b990871b32364c93e8c210e62589c66a84a71b025294216878d0cbe19849d785cb1eba14443eb83f90a6e41a402093ef15c2399cb2d8b30a7df41a466a93ef27f2346cab953efa7de529c57394a995da180457454a7a0460bc45929421840a4c629f7cb5316322b8c1178205049e323c72a4cd595ea2d0c5dd8bb316222d6466a8ea0a4fb08fc05c8867184240ccb1393b4a2e72cf45708afd16624dc45a050ed97122c145a68ae926e22e327f5cb0b0eba2c3a710d3ef16fd364e6cc8731047e02e443384a718421fec6c990911fd6334c2d0859b0c7a20641e080490a6e50844e34d99a10e02e411f8c2110ce129c17187fb0e4a366464d8c01009a11ac32f866121da119c71081a7035a45cc07294a9103145ce00b94a70c8d43b623290eca10f08fc05c8867094e3084b2f91ef19a6168431e865f1c56368c843927d298a5292843c0b9047e219cb2f91ef1842129c66985a10c7a38ac3fd8d5d253652947ecc3a31bad38ae32f8c4d1b460aec41c423f817208fc715887d0caa381441b8cdd02f61902715c0b9047e1c7c84394c30e321c8438f8e2b2ba6598ca3787950d7a2cdc5708b3316762cc427d85b105e2312e62589b30f9538ae38c918d0ed620348938c8b8ee638aa5e9c76b17a620ccb17476b9fe635446d146f3a31a1ffc379423f817208fc3b5887d0caa381441b82bd191610ac0c086d29917381432a8c8b19751dae05c8fd90ffa1dac8b9530396fe56549f751739fb202e43fe9173047e4c0c39285f9152e17d4261859d2b6251bcb05c6bd15c22c5c59896632a06574aad8d5c710fe3fac66c53038172421c7ecc0b92b6245cc11f80b926061c94b059663224e497c7ec51738172451405c91730e561ffc79f9668acdb2d4c59e8b0b176e2de45d18ad10866429ab35cc4d0cc2197c1d695c719760c0494384b308a20762b34c0b92b6245cab33c87f1fd6449ab32c60916ed45ce11f80b92cca598443e86551c0a1b4c8639173106d59963ff85f902122a5c2fa84c30b3a00fc18e87f90dc6554ab31c6bd167d5986a6486bd25134a2459b514590fa4512b05c0b926061c94ae9530381721cc443d93272c1619543ed8836847f02e4981823f0e565984993423f847e471aabdc825177d4c0e43e86551c0a20dc6d185772af549f61dc965f10fe34d493e93031ab9598605c872b210d594e412944caaa71574037865f2aa54a6eb2f95c710fe0ed484884211a6a4c0c6268d5d05764a6cb298340847f08fc89351ab978a1d7470a91ab0dd908fe05c965f047e47bc92f887d2ba640647eccfd9168e2b8458b950316613f667ec93d1975a2bb4591950316a13f667ec93d1104a2be29e8d09b045e3c5c4948c711a4a4f1284dc825165d3f665ae8b4d16322b8c84d8fd90cfa4f42b2fc87b271e313497a46f38e420e8c3798ec4acb70bc498c565381660382b1fc1a7253d28c651890a8a89f513c99356299bba003c9f9562398ee3ea2afdc6151665574ea988bc8a9fb180c5b654c185be091a931c9df050a248c93151c1970647045c94fc58dbe3f12a56c3171f661fe40fa9638a94b1fec253885d1b02334a82bc03f0116499a37bd4eb0f1e2f12379c6f70de6415aa27c0b90ff63cfa9fac011289d044608880ba9c571b6c38595d3043a085493f855727ea38ac04453f58f72501a9e0ce491a962dca3b5c72b1e7d0f5e4128bc88487134c5b8423f8e6202e43fe85f50a0e)) (q (ReplayFast.packedGroup 6 0x1ec41488f870dc242c62ac87589187117c461502b901209fc7f4c87b27b6465a7c6c72510353d567aa8f8d15f93d567aa8f8d82561a4432a887d24ca449a7aac12b0d2242ea749c21b23e20f4a712c77319be5a046ebd18d0e15190e626864087a709e413a82d3048d09fe5e683d304fe190ca61925f2535190e57e90bb02562bf43fd86a50d4e21cc7a490d710be1ec47f4427f87a609fc59f957b167e2c3443391ef0c8509fe13f944c9ab71d748cd427f87a609fc6ad94a507a609fc6ad90b10c0209fa6adcd5b02561fec4338e931eaa3e343b591ef06260e8c6ae8dd71c561fe49d1883b1c4a06140704f8d90ce1fecb274f558ff61a9435388671d26435c6c88fe89d273a4c5828b87169a2e3c58f91ef0ed62e345c4878f1d1e1d745b0919b1afa2ba2749c601161247bca2b4d7d87723d526adcd5b2cbe42ea6adc12b0ff61a94353886f2cbe435ca0387ad26a23fa213fc3d31606531c5bb812b0ff61a9435394792cbe219c5bf91ef0ed62df45bc878f0eba356c13f84631afa467213fcb4b163a09fc8cd872b15cd356e5b98b5f238613ecb39427f84fe2d2c6ad8817159259ec1dc892715ce250497d43d387a60f3c5a28e930d2251fa749c3cf179939be1d5935e8d931c7c777449b976e1dcc5e2448b82a6062a1e7c3d31cde1a448e383d31cde1a44347869309362cdc59a8b4724d61b2444586552986497cae38c9b0f762cf41e7875b057a32ec74996790b0215f42458b328d930b0459a83271662195443e883710760af4215816703021b244d9c60316651b263ad887d168e2a244ff8a4520561b645a185ab0f2a449c3b98b3d0f8e26dc4d98e971c9232c437591d5248e0b1c85c449b87a639bc348868f2cce50d2245c68f0db2122c24d881f0e561b243228511002e3e32a1ac87d0caa20dc41d82bd064e3c7c2158181286a4d4c43e875b104a449c5ae8773176e369c57c872b1ddf3bbc40a5563902a207c3ff83c4a86b21f432a883721231db48934eef943a207a737d68307a639bc7774ff5968e497ca1a4e6facce1a94353956303be39ba68fc4551a3d39be43986a70d4a42447fa8e6f2cc24d12737d5c724be530c43987fb08aa217c16b84af1976477c2bb86451cde35c2b30c60712fd558e43987fb166a51e422a885f0f62558a199c3c1066556b63fd8455280d51e600780132ce9501e43787ad10bd3bbe777944c9ea351e45294eefab5a3bbc7a89406aaf3011c39590030d6206cc0d48da4a80f2094b304f5187a656b477786a50d4e4ed47a88b8f169a219ca039033163d501e1fd88672046501c5744e8f8f1e3a3a7a8cf5129fb18045a84f519ea21fec4339093264d3d467a894a790ce40ca4d8c00f002600444d84f5187f61fec4338f51280e529c811860115d9529e1fd913f164a2b7ca538da7085a1d7442f87b12af1501e7559326a03f344c4528dd30dd53d461938cd51d5653f2777cb7f298e2dcc5a587fb10ce4ed4b37909323862d7c27d8f5115ce3bbc178901f231a312c3c6878f10be2df42318773280d3d461e18f50acdf4ed4433966f264d59d600889d8ace71e3c6e5c75d1b9559be5a590331d5609fca538ae6acd71e3c5be564f875a2062affcb4b07f62b9c8268d1b14a556b6a2695ad064e55c435e887b23fa1c9c1229126ab5b4c1c9934e4796c20fec723557190f61c64915966eaaaf005c00c8324aa2b15f42e547a38602086455b43d38f4604aca8a83d31795267e2e2899ea3ab1d948ea54a787f6529a2fec8010bf9547e023951ea8331954aab52c9a67a4b22990c31326414e8e3ff957082cb00540b251e1872e47827ffc87d1ffd256e00a895a8fb71f643ed536f8cb64e8a94cc1b526dd20d641a8d8a883f107c94c53a98ef657fa9c4c6e128314dee1db937a8def1ef437b4d5590023552919c31f24653e669c48f989b3722049c78d8725e927ae44289eb1b3632ea07ac34f01ea03cc9d44fd5a1823f52a53c389294d527696f949ca63b4c74039555790fe59aa518c3751461415e01c9056a5930edcaab4165a5920592962cea325894aa640192a8a5e31954b3a495b863e256a364c6c925e11f6e8ef87daa50f477c94345f3871217caa7dc4492b5916a618a85a8a74753ecafe536f811a4dba995ca43274520d641a932aa55b01c4956529980da4a628d9c3152365443e434910ea6db0b8c9b65429a8524032ac8c0712b2155fe2eb957e9ad70e846b5528b8d424a2a822cf992089095e03682569f0f1ec47c354e58d3a593a200c301080150f63c2943ca5ef0c5c97b53998fe64e629b5c69726d54ace40292b2a46720149194c29892e30a27a2c6e31e893ba61e88ee8a33f220c8cf543f90ee5392700c6df1c010f4e34883d297bf0c9c5ef439d873a50fa8c3c809230d4e5e34b9396ace31ffc9885237812248da8e8c1a323a13cbe25f8f2ea3bf0af48ef4ab7877a2adab29c6b709054c5e04c809b090942be3b990aea28b200c5f5823908c64d02621c79900d21c423ebc79717f11e8e0958bcc84cf10ec3d1884884c308cc388412b81721f5cb3991452ca61ff409596811e7e1ff42fc881b152e47a46e889930a7d04ae05c87d72ce64514b2987fd1e7e1ff48a2925f0bf217d440d8815152e141c6e885512ce2264c29f931702560f14453826704c219046268833105e57c415f95c30e9a) (q (ReplayFast.packedGroup 6 0x38e13186f301c51386382883f09c24b7a071c7210ffa1fe4191832124a6264440a8e090786038c28d86a303ba04342fd84bd0e0a3374418882f23cd146e2fa85f90986229c32343ed84c60fb45bd8b4b16fe2e0c3ca8e4115ce146c7539253163933863fe922893af040c6b644f58b0213d21f6c2631c820fb24bcc31b0ffa415408183af21a21a7c4c5800a87db0fb428dcd2d0fee146c0ae930f19c20fd4af68ed08a371b8c370927c87db486c69687fd0ff2494c9b491c121460fb4191832123da25d44eb89790a363a9a90dcd2d0ffa225c3fc8fbf0dc6382407e815d261e17e467095ed24b539067208d2d9a5a274a720c2631c821ff490d87f70dc21b8c704815d261e496c76883f105221a8c237530f90664b7c2a88e36a4fb1ff4704521b8ffa225c3fc4e418ffa0c6c92983ad1f7e1b8c66b8a8302ba042422d8ce1012a0db266bc03b007a0db244bc321064638241f6c55907da304441791cc87db13c4b0083ec8e7b1ff482a810324a61a7c74385fa84ff49f4a5e4263901209fc13188970e7a2e4c131925f19ad26b6259844b14311cf6131880904fe1cf444bc44d10e61044051865f0fc34ca441a473d8fc21cf43f0860127711f8692f8263901209fc1318e410fc226b444b930f278126b63fd89ac8fc339045c987e119ad452e10d93d28fc3098c404827f2cbe276c3f0921b0dc241023f0c9db2cbe1b8c3f04e4184c6597c131914b112e202413f8e4127830c5420b8867107220ec79e8c4d1c560ac492d9216a7671bdc8cd4e41a2964ee43008e4127894da65d293d117514d46a758848a63b0c542d483f500e201b45179528a297098cb2f826322964c3e43391eea297202413f8263261e1b843719041862a105c82096071d1a00f404480870076452a987c80904fe098c44b930f0fc30a4c00a8315082e47e497b83f502aa304490b94030fc14c3e404827f04c6486e18a841723de486c1a0929b901e1fe290dc3152436088415d94031d19486e10b9041989a34ec3bc931c8b8317043f8477f8efe3d1a636d21b11f1273e71b89ce9893512473c8e14912f202413f82630de70c543b584172082276c3798897105e197c3308c4d2bb2485c8f9815d24b6204c677828329461c3244bc4171a7633743c3878902aa225c67791b3051a31b423746f393b6105c18a83a30de647c41a095d919ba05548d949db8db61dccaec894d8e16043c3834263901209fc4a6904104c526b6a4d886f189232f49a24263935a2e4c4a6880904fe55c466b86db0ee6276c1318833189a0a2ca5e940324fb18e41f949db8ee6439c27889db25bd498e202905a87c31e34ab8904124c62f24a7586db0ee60f82931d0412ae21e34373878f0f2a1bdc24d86db07c30f843a7875128fa0a2c1498c5287c31dcc36d90410e3e42bc38284dd09ce0f8496f95dea48746f414b51c3a4861c14386853f05720ab470086dd24b600e28a4c43505d6120a876c7ff06360da2826c601036d3be627f870e935b202413f81b70c0226b265ec6a718d3118443049ad929a202413f8b7b197a31a44a089b713c226b43ca8ef8935b2d2c5bb8cbd21da2b9c17887cb238626b41e58b1d208250e45c149ad96ee2d2c57382f10f9616bc70a8b030dce41348208405080e26b45c150ed96ee498c77cd041170531a64a68cbd160634cc49390ed16f61e5c3cc8b4b1df22b9c1788c69276a0454573838914a22a5428983cb163a57246e4914904a13be65bd879517061fec77c8c68a4c719f4410929b16f946565738389163a572492250ed929a202413f8b7b197a41045c193c116be2d2c87693b4935b2a5450388b9135a1da439b8f8ea1db2e0c724892716f62c0c54a8a0707962c74923870f09fe4b2a820c86720573fcc6a8cd5125bd3be693e93b4997b55c45bf494da33a253492b894d217225349318b870c2a40ac9318b8f17163be45c98795170e2534404827f197a25044db89e1208243b4574838905e23a9c8d687cb163e1d6c3ff831b1f7e465421696531091465674693ad189a276e2a88ee313b541065b08b8720824eca4edce3713b532f65c78a9914163a5c699891b23aa46545748389040a0bc48a18253197a30ec4558e59003d46565c58b93171e3924692822916c21cac9da8047078655e413a8277232a0acc62650419726410466b5263901209fc0db860112994106395957924c525368158ef9101209fc5b98b7b140e2a545288b7716962de45c18b7f0cfa1e548208513261e2b9cad3838905e246b43b2802b128226dc4f087cb058e099c82d81c126d100ae3ca91ad0eca1d8c17883891d2e34cc72486ef0056349c92384b709ae25344a988bd00be10f42039318a35b46b4736530f96fe1e5433e8b4b152a281c395882116fa4a6c4f089271c92349c92384ff25962c743ff930ea59710e41ba80f4a5373e144248b1d085a1ffc18d83ad1d1a4eb47df836b17d631342a88e3700753be677c8b7924af2e243008ba2a33b2c14581860116113be6404827f10ce274c696875b205606dc77c886724ae2e2c5c78b8d1d1e4b2c5b0919d21d9495e3008ef89dbf2bcc1c48ede9df3219c5bd8b7f16fa1e3c77c94bb136e1f1c8ce91c293a7274c41b4ef99c922dcc5be8ef90f1e2d7ca5d919d9d564ed27c3cf870646057492b50b9a9fa2d326ccc72b1b31088e2ac82229f0f) (ReplayFast.packedGroup 6 0x1ff41f680e302561a8c4bc9311007a1a7c49e8fe30d7a49ba01ec7fd02060ebc2fd8d5b12b6141c11e803c927b1b6c3b987f921f63f3418e85591c110fb607182630ffa0fb449e8fe30e6239041d78f809c831af46ddcb3b1666188c5614d5b86da0d9c3fb831d063e11b416d82e32162022249ec26301c604ac34f87fd12f224f4a458aa7aa8e2a9c8d04be3aa962b4c58690a7167d2a9e41295fa927b040c73785fb05b60b8c8728e870eb10fb6095869f0ffa3b1436d8773289e1fe47e6918d063a18d43858c530572439a073c18701cd07e63238e910c81038e1f682630ffa038caea81f887b72f8c5c141f987da098c3fe83db03f2146c33986a3021a17ec27b893c953753ac27089e113c6392475d870f16aa39045dc493da91613844f08e49127a2dec6938b7e927b2a9c69391c117511bce3878bae8a3717e428d88a7021a191c320808f1d2107e61ed80e307da1ecc13187fd0636494c37981f912f2116454d85f1127a2efc5ae8bb717922be45e286f726e246ac58a81fd1fb124f613189790d3e01249298d5b127a36ec40989d32a2a14dc2c0922295372a6c0fa83709b7714ec2608c8c927b116418d90ed04520b648fc83ef07f251b441094eb17722c3ca2d8711127a3b7a6adc82106232e9c5b5862315a907e6929831b0ffa4ff42628e0903ea07e46ad85091316576c1f782b50621356e3fe85f906361cc48978815103620cc1ae83ee8de7098c07183ed0ffa0eb440d872b27721bcc5f149798d3e1a8c88e473d863611646dd46f390422e9c30a8b6a87b70fb49dc83ed01c6098c1ed8979290a1bcc39e8fad177e2d745e48b2f15f22f1437b8d5a9f5b25e43fe8feb0e960c5420b8fad06824c741108637057634ea7f5c3bb0e971d2ca364e4197762bc4450c75d1c291d2ea4294eb0e9620845dc8ea715e51cf63fe85f50a0e38247208fad0e7a22827d6c4171f651cf6a75873d0e9651b4770c37506fa2b72720c7fd06e60eec39e88a1962a2efc5ae8bc915f22f1437b93708e7b53ac3a5873d28d91d2e57d8b2916322cac9b88ade8de74da4a4287fd0e622f8c40d94eb06e60eec72086f308721cf433984e113c2249c724967d2b021c3c4508d6c8e7b10e42fa85f909ee03a439e8d6d20c20d4a39ed4eb125231c438793ca8de73b8459443db87da038c13187fd07863e04395873d17c60f6c18a84171f6651449e98e0901ae085c62692911a7619cc3a543db87da038c13183c31f021cac5f194eb1c821cf43fe92290f660f6c3fb86f30032131c26084c5153617d407486732b6e3f7c27089e113c6249c75d8feb19021d6c8248ee108723eb27f5cc4d0c6e20cc14183f4990320fc2c292de8de71fdc5f194eb1c821ecc37281ef03f23204339869f0d4613840088e8713c2278c2fd89271d7603a43798feb189a18dc419882f282246f27f5ce410c8a26e40aa81db027e09ac9f0842d07be20fc3ad90491dc23eb66b68b0d16122c445808e8f16153b865928b2716462cac7478b1a8de719cc27089e1124e18ec37983f719b238fc768c42d1ad939065ac967716a538fe7f58b109adb0dd41a74cd9964a2ca43ae8b2a990317d42fc912f0a1a0404419809109db11bc1f743db84c60f0c7c0872b0e7a1ff491487f90642382427686730d4656dc1ed874b8eb61bca1edc3c31c821984626863701ca076c64082f70e960f6a5f1cbbf176e2eb45e48b711d1e2f12379d4eb09c2278c75d8821209113b61908e090bea17e489784c30a1604046ee865f189a5274417864705ee0fa45f140e387da038c9dc43e184321c32071c0e30dbe1b743fb86f307da098c3fe8e0902ba0f84339869f0d46003c2768cd91ada0f14521939901d250b427089e1124e3124a3684391f5a0d3a6b6c7fd0dba1b7c704815d07c21a7c351800f0fee03f49cc80bb1b421c7c84981311ada38dc4d08dd10a7d33660ae89790212116405d83f1030a039a276c2630ffa0fb407186dd0dbe38240ae83e10d3e1a8c00786730fee1bcc3908991102a0dcc1d683c31ada38dc66c84ec9adb3134419828324b513b60ae8e37107e268420d870d01ce07f405d80e92cb6138427689e09893595459144edaa76246c4938e3f2c9113869a888212b510f862fa85f91dc2167432340e387da4ee4071826324a61ff43fc832306421bcc1f68e091ada19ccadb83e10cc2313431b8cdd1902138421682d507b60f140fe8a4318922c545df8b2f15f22dc42768ada98934d444f0891b1c9251ec624946d20aa1854ab68b6898932bec58c8ac11c4e3962270c26307da038c37992530ffa1fe419083231ada19cc34f83e10cc2337432f85cb1c123b4438f84dd23850f863fe87f906460c8470492530de61b9c270875b19ba055432284c30bf603a47f98bbf16ba2f245978af909360f8462451e79cf251227f9d4eb2a7651b47f9905597762c4457a85f317813fce7c2843913c2278c4938ebb069e38541ba8adc9da3038c02682630ffa1fe419183211c121bcc9298d6d2b6e19cc1f6865f0cc23134a4e863701ca476414183f3265604dc216837301d206dc3798ed126a22efc5ae8bc9165e2be45b883e1069e31e475d89289da32784493834f0c2a2c6a270c4e11c8356e441f854d25bd35b63fe8e090bea17e428d84bd09860404829863d0c8e197c330949d1372076c7f988132655))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4972828d08525760bca192c01700320c947df50478c122cca81dc0cf0bbd404e75180db0776586c1dd8be5021e206a7f9cb370c1a2b0a7f5d3450c1a401a7f4cd2d1e6d312e27d85b118953f8e88c875522321be43ac4fdf877257da73cce7918f13f6682395fc940313ec6ef822f14013f1643e88149f6f15647014fadaaa2076a7d4c57b0b953b7e2378ede9ec70aac14b4f55945e0fd276fd24307ed3afe5c98b15165e3ea456d4ea7826601223b8c28b0ee21d42752d097176d39060ae8e4118d53a4614383f49c8351a47524e2596ba414457c4d5190fe028a643cb8316e226b630e8ada84ff197c96f8c4d0cc23044145827e879f1fe48b38c870ef620fa095c3cf04c61a44095488b8776304a1f4c64702ba0fa46a887f88e97165c36b473d910e1c9cab943cf84c609ac346812b8e7a04aa135c26310120f3c131826b11163dfa135c263239e098c135887d0caa105c41d426b9c4a39044d6826304d621f432a883b106e34b475583f90eb61d2c5ae8bb7165e2c5457c8ee11e1538961318e2504d53906131826b1c1a389643e86551076106c96f85bf2351383643e9032935b26b41314e058dba1b7c0444d518dba1b7c0454d39864634e24d6c655135909ae1318809079e09ac8e782628be7435c86680a50026147489f85f3137d322e15d8224986347ac3204a1f943a2c524e9cc6b051a0a0cae6808884d7098c404826b079f0f3c7aa426b84c61954131826b1116028a4bcc3c103aa48ba135c2630caa09aa287c6db05161dd43ab426b92f219cc50f94751862274c131868f0a1e1a4c43e883b106e106c20b92df0aee38dc7db80e5191632243f990130c8a0f7c1f287b3292a00443a583c327c2207c135813a9917515464589e109c1322ea398e97258e56bc6dc941316c132269148c3d8e622052618ca1f04c621f481994751042565a50fc26310fa34b24e9c263135b21f46a8883a932348a439847098e121c142bb80728e131c2415d870492f31cf41314223811a023c11148358786264239ec87d0caa38144e992df0aa715f4367451b889a2182131c263001a1a8409586a10ffa219c6108861197a269c98a400d801a449c92f803c87b7287c5348aad18790b2e50b8a61154a30f2006c553001a00f413187fd10fe497ca618299211a57542258449059625e4a6b851a85970034131803d10fe42342a9829908961ff4a61925f2baa043422483db09ee17fc34f95b700220b2c9a643db807a497c9dc803d1936571c3ad94c324be0f6ca7593c92cfe3afc89a4553807a154c13145c786f239622a9c3bf10fe571c20880a3211a313494383011359003601e8447001a0a6643f883501450036131803d0ffa0ea4676810b088e2a0c876831b21a20a6439e8beb010200342a994190c79095e11d8276848b2cecb318b50807b00f4b2f8263186204ac34f803d0ffa322443d82451e5a095c32f8661189a4bc42e38cdb0e4e20e415a87ed0f1a51bc35e8aa7167d095e41d88371e3e336c0bd86450aba005c00c84c71c1909166448263186204ac351869f007a55c443d82451c7a1c9c626863504ae1af49354c89991230c48934c8984c630c409586a30d3e00f43fe887b0eda38f441c8c4d0c6a0abc12b875708da02046ee87f706e1314636f8c88989358141fa427d8bf217d407e850704fa32247044c319fd200f23f3c7f10fce0b5c1844ad38cc2336a4bcce09021a314249ec32121e50a663fe83ad0e7a25e2071c0e316be186456340e38c2a188c564403d81c600f449e829926d22b4c5a390a5177e2d745e48b2f15f2421c56d4ad3927a00f414c80e3025619cc71089e113ca249c4528d6119162b4a578c53d0a7615e42e54ad3974a2d54aa58af125f62b4a14cc93d007a038c13187fd053231245a3946f177e2d745e48b2f15f25614a7183bb27de3c5c1be82f1045e0fe47e3881b176e24944948d1319c631c46188715049a436c27b81fd2a264e2a624c29904c624f401e80e3025619cc3fe8e2113c2249cb0583bb103631246b0d46b1685312671089e5114a27844938c4919171e544128aa698932d54aa58af1164e2cfc1be82f12076120c07481b90bf614ac09e4aa796622b847538b168533098c49e803d01c61ff414c946f1792538c1dd881b0e621b6c7124299927a00f4071812b0ce6098c14c8731154e2f4e1dd8f80954f38844f089272b6a3a5c553934f09a61af4a744299807a038c49e812b0ce638844f089272b6a278c75d8e49009a3f7c131836f0d461ff462483bb1f0246347e28c8b17a6574c3d994eb28f616c43e387cb0eb60b9c41f94ed0852109c2c281db053204fcaa1813c989300f4071893d025619cc71089e1124e56d4aa68615154f2dec7b19422927b00f4071812b0ce6098c3fe893d0e5633e46ad93031d2238844f089e51236249c72488a51d0e35847208aa71a4e13dc2fd80e918923b161a7903b2a913a465a390a5170649445d64e8796762ddc5a88acf16120fec6d44e419ec62d2c5648b0321ee2cd2710d533104a50c44244d5b8e562f8e1e18f80954f2f8c5aa493d81c62a9ca1743ed81024d0201ec0e3224e098c071812b0d3e1ff41f69311127a3f8ca3782630ffa0fb498880e302561a7c49e8fe32a9a038c13187fd07da4c44095869f127a3f8c3518979007a3884b368d5b160657fc59a4d5b84c6) (ReplayFast.packedGroup 6 0x3b43218b8120a22b4c589846b1e0e274c5ad8f871722024472083fd17562f7c64a891d210207e462889d11ef6328e30a8b6e83f32cb40768b81178e2ef47c38bc30f1e02447208ab514e202345da875d1d1e2dbc7bd85f503f2022427b814124b636fc77b85f907f226940748ca300c93256321846b177a2e446388ee693ef2d2c9528b1c921b02448d5814f0111190e82883fd1e1a1ec42b69635211a4c6c216921f0c86185c5d44643a47241447ac8f0d0ada1ec4b1a908d263610b490f88010c863edc30f86170bf203f45674643a0a21ec498d82db05aa10b440080b90c8658d42b6808d012203b4371951125261d6c0b387f91f8e2f5440589c31382345c601924b121a0914743932f008e30fa486cbd51016270c68b89f71382300c4e48ebb1a260b0464a8a49151a2c645a98aff069e537c37591d50c7e135448680f11cb9325640589c31a2e273445289c11806344c9bf8e9b14822bec59283fb19293a6e4008e9aa4973a6c5935239a0a23d64786856d0f6258d4846931b085a559490fc80101da2d2c58e8381243e4a927dbc08d1f6e022290fc9c118063a6a786d05101223d64786880101da30fca5b85f90a0e46aa786cf5908d63c327accf590c2e06da773c45f26361e3482888011dcd48161fc90ce9eb303b48288ad307fa274c7c3846b16e62dec5be8b0316962dfc4008e890f1e27246388ee78e1e13dc2fa4be797ce08640394be187022f824e9c45f10da104443087f513a50ff63d68ee707f9190e04680910f621b6c3b98f592a364d1c91c864295a70c5420b89d288d7179484643fd90d20ff416a87e915a611aa4e9c9d3142e31321fec7ad10d2218a14ec3fd08fe0a741ec51ed87fa30ea8e0c2f12b7946be1b9935f2021375e3b98dd7215d42664019098a2b720a45984e479c8e2c12828c0ed0256414287dce9f16a542c65928afb22d22b7a846c0ed1799414607693e29ee70fe40324f09974e2e8c5848e9f15d91a9e41d9251106d1a96257812f095503b6a9380ec8d23011c09b448b808e09ca0afc45f2495053e4018463047a0c741b840f59502456c53e40ed8d2203d48d795fd09ca053c24580ed002a196c7b9815e81db46bcafe848b029e139426d80f521f6196c97894ed1b463a8c60880ed01ba0c5c8588347068608341e6448b829e46bcafe84e501ea1a9c352815f81aa196c98e94ed1b4648140ee848b1821053e0af814f0cb6190405890668d43202c4e189c11a26300c37583511649057e87d86a1029e196caa2414f81ea1a940a7908d1e11053e87d91af2bfa1a9427284db01ea196c75a864125e2057c0ad814f010e06ac60890b1107e54041fc884b05e602e432d86410bba4b142fc80bd17be43cc867804728e1057e352865b0c8257f48d784e501ea057c036912d20a1057e039932b02bd1a9687d86a12bfa29dc32d91af01ea136c35386a50d4244b46088837021e21448799511007143b68ef92aaa163200c87a508b900236f2784c08f0aae380a714c3c904e138165ef8bd5162535c63919300984b54d48458abe97bb02cc3ef40f581ea1a4634891ec81eb57f407a957f20cd24569c181ad10c918de1de8e2881eb03d48d795fd09ca136c31b90fb0cb618f475189150ab9285e22f938693a7274c6124a138fe6218207ad1af224203d232cc70b03fa331207ac6370cb243ec5da8b1317862f1c3ae8ab5144e46bc32d864125e257f431e8c6b1a12055426584db1342545c98192df2376161caf1802d07de2e445968bdf085a2ef4375878f131e3bdc60184ff01e9196632d8658922b578c53b46598c6e18f48d785d92a2e524c4d08321005a578c2c395ab050e132c68492f125be2f541f7883f101610b43ad89c3139227046898c7118061bac6e78bb11766285c5528a61164a2ebc5a992750f1e3be231bd0fb17ba2f0c48a90fb0d4246bc6b884e929de43ec5ee8f0908be46bc6b884e921624aec32c86371c0a487c141832313ea284c9b050b1a35e42fc6b84bdd8cb62f72702c45d21d9284e8d784e90bbe033c31a86a70d4243ec22f8e052162497450987230a5639c488e4bdd9ae21a845ee4d718cb657f483591af09ca136c87d8d711786245435386a51c6e274496f925aa16318dc95d924b238135c632d8d70a0cb53b46d192aa98c7318c4054d718d4243ecaa28d709faf3c7c41f4d71a1621a9c2ec938d1fae35c483250b18d4e1a9435093712162518a9b8c6a70d4a46bc9b8938b0aba4b7c71b925b01114e2e27295fca6e3136cafe5369843a41da0acc1590c8d42363d78557132a42329a7c62113614cae32d877b2b414c764369000a4870e841b551afa48647b432d91aea58f1b7c1098706a35f490c8d792c6a61f3374039883f05721c1a981c3e50a2a20fa978c86d1d694b1e87d93fea50f036c1a447eb860609e415d87eaa4b70c84008828d284a0fba928cf3d22e1490e87d94fea44740a441d521ba022433a8f6c86b1d69470e06a8412a383117c9eb8088a3770c843ef4e77839239da8b4d16914a546aeaa98a96a25f07042404413862a3ed420982ad07e94476830922ea1f7219c7ec50f3a3762bc2876c31b243d31fe18e8c7ea1b71fdc26450b18d4a1a9c00950a7a00e18244d8509795aa18345c6508d8d4a1ebc2ab93930c8e1b84b1d5087801e004c01c506183b605fc95b50558db6)) (q (ReplayFast.packedGroup 6 0x35be06d85df296615fc7514c5798ae388c06d81c90bbe3a8c089857f063252ca62bc3630e560ef40238c571f3648ba64cc0b900a9315e1b1872b077a011c0d881c91f46035c773807118ae149c64c8d87179932660d993e698af06c4773872b18ae550c26c85370b7e2f3262bc1b11dce06cc395872300322f342df8537138e1b421eac20d062e10849dd4363877a011c1b1808f020203fc0e496691c460f5400c8c9887ab0ef41b181c91f46035c08080ff008e023c90a83d3042e0cfc039857b0afa20fa1b1c3bd008e0d8c7d18e871d8207540e78cf907aa377428485050b2e3a6c29f801501f60f4c10b8c5687ab3b0474383bd008e0bec55b8277041a08ec74980fd0a0e17c41ea4363877a011c06d80cd01ae04846b7954306c614ec28285071bba044c12bc2fb04ad35be00c820d23e235bc0088e9b0a1232321b1d54309b24c7c039830106c53b9e98f95e500e50d8e773827709520d8c1234ee78122023417d8277012a12a2760c3bd008e3e8c29e853b039e15e4752d31f26f201ca749c247012202347494e9b8076044c106823904e93a4e2888e8f802e044a743c3bd0fea35e273cc1fd0ddd39762cd85a70dad39060c485dc9c071c7c9504dbd81ba0eec95c813e99230df41178c911ca934e6210887f107134b643e8839106e32f63348da299670ee458a8a1d07864d8c7e28bac995b0c541a191f301ba0aec0394a8b9d8617ec35486ab016e00ec6ee87b11515329e3d7850c99471b6c3ba870b043a085493f857500e532566fd811d18c3061466e4a9791024562463d63d268d1e463c88af9177e1bdc9014791a9d6209493d8b3e8d97048c2fb44ed8882196c31e8eb50c8213b44d58dd1017257f483384cb134244642b984db2afe56ac058859d27da46ec15d840d092647cc875943310422e9c3058b8d0bee0154091853c89db02e444784ed223257f2276c65b017255d483389a10ae6136cabf81790162023c04892df23764c0c27644418d961e4422089eb152e231a606c0470e463a4a569c6f7177d06460c98191069d2a5e3c88a97234218848909134952f1e4405c912a8f2302e4a068441181a1e44463cad30f67208442c479181722a5c3c894eb01721ecc4108ba716522ee49018af30c162e34351869f0ebe0bec63083270762231a630c65b01722c3c1bd880b1872272411491271d7611249df82e50eb60ac4824938b0f151e4632d80b9165e2f143c88bb6981b11044d58ad3110a3dfca1b49ab910a19544d548c78cb602e4afe906726de4e349df85810f6a0aec46390fc8f231e44a32838714cf3a8c56d4791a16e1dae26595fc88831104365c0b9281911063c88c0d0d261a34339844109c22784682941f10162f54957876b0d96299a220c68d0172522489d8440981b02e4447902b224d1e4605c940d01721e4454bd40f17911e463398a970d1a1e4456984e113c23414b0f479181722a5c32a86732bfa132c3c84a97952e3034618cb23181f185c58e4c0d8ce62b4c27089e11a0a27dc952964295a702e42204a978172223c32d936f244657f2533c80b283e0dcc91795dd0702539c0238bd884872e0c1218bb68f235074a9d879110422f0c5ab8a47a54a32cc7c24791a83a54ec75290950f2210e45e194f7254a270c80f89cc86ff0dfc56c49d3856e0af425749d1843a1c1a4dfc01327e9213e401845d10c11d7e009800f002226fa35bcae307362b122b6cf8905c63ae205cc56d229e02e22b6c86b01710fa63878cad2549088e0e48f9681db1eb484c40b981da04ac05c4159a99e485a05cc6b7044603b45c08bab211a0fa405c85572516142465140b987d2088c35b8bab211a200405c905121962aac8658b4501da2e044008b2d0ebe329c94581010362156456c931b0ada05645ad8a4716251d7e5968b451002299c5ad842f219603b45c0875f0c2a2dbc6de850715b205649f8475f9002432c794931a87d31adc9fb82238d6e2eac8468801017241443af884f044620041f444359cf23952111d08d1002414405c86b70ebe088c21a475f90d21d7a427cbb5100217d45e38223178603b45c08bbd086a3a3c2848b6e87d317d440085a50b3a0fa498d47478b4a17d235bc747211a58c435b4747a0a202e484688012bd603b4845945e82b353747e3874702b20f5235bc0ed187d09161228ba484c31e64130446b845e09421e7c6b70f9509fe7338c608447213c1e790cb0446118413f846a879f213c3d789d110b909fe0ad884d04fe021c3a48d3884ff09fc1e7484f8fea34b48b3884f1d1927462ab8c0d22ce20bc1458754928f2adc0f48246921b05bc76048ef855a0a5a3afccbd181d10d63db846b219508ce11984350699190e4a388ee85df0bbc3af87c888d7056c23088652c9630c21fec31301fe490a0fcc60514a902e6076812b08d6190c78390510172115492040b98c8607e4828846b17223c1c0468091017258d423187b1155e48cc701890d098617d205cc46b0c862e444e987b1263602e436d8773282902e623586431722414478385f515a641441fe8643175611ac5c88f0703f22d6c5a280b901da2e0427b85f9152e37444c9853f2a7a2bdc02389d095a7190c828846b17223c1c0fc8f3e93a7190c9fb81f98c8641442358b9101da2e047838bab011a024422f8865155e07e418d83710206274630c8ad883f3) (ReplayFast.packedGroup 6 0x16c498a8525016e01b433785dd0b6641ecaa19283011a0c34997866f107e1fe43718f3c816f096c27285b1262a48f43fe8c2d114e136c43f886700e6037c2d98107016e003c270883318920dba06fc8a710ce1ff470480df0bba20cc417950f1d22449a270c7fd01d2219c43e887f016e46f480584e08b6303a4433887d10fe1ff433981b32506043435785dd012220cc237899b09c238844f089e5124e229484a8ec50a2f2bec5608b1921f22c5a270cbc916ba2eb458a8b2f168e429473f8d071e19096e7ac8f971f3508967d8887d10fe219c7bf87210e56204c112937b09c2040c84f8bef1f36168c7b095fd23b21abc70e846904b60d9a270c87d10fe219c3fe84e11b1e17642ee84cb01b2033c039858109be043c704851721162f245d68bb716e22efc5e285b10dee1d749274517927a3f5a270c86710fa21fc3fe8dcb0bf617d407480fd020219cc5f9851729d613844f089e3124e3aec8468ff7212a37d45a98b0b20a22c9284acb0916a241445914ff7ab2a2d645888d6d165537d67fb8df4a11b2c045a48b1b20a310e46b64ff79c7e1d7466c95a91ada2d5a28bcbc9175a2edc5b88517177d2fce0368c11181201b46088ff70d5e167c9d48bf28a2f16c45e286f70eba1f1c4db8e971c921bac28b870e9b9701c4433887d0ffa13dc872916d20761764afe882f20a242348458bc9175a2edc5b88bbf178a16c437b8dcaa11b543ca5e84c51c11422e410882317353a461908e90a0a301c48b695fd10ce41268058360a0371314a204bf3864a543c7044361a0362d1a112cfb110261cac43e88671efe1ff411285d91eb257f46c78833105e3f7ca8c87f706c2343c2fd8fd121ca1d3c8934361844a17646c7872b1eb23ec440988332a321fdc10b94c50ffa012ca568fdf1ec221fc4338f7f138a0234123826f27d6449a112cfb110261cac3908f9b1f2e089418983611b1e20cca8c43618ffa3ec4433887f0e421cac4098f9b0212042c1b085f5062621f42ee80dd17e6368c80fd51900e52fce189858109be043c69d8cd70d5e2fac0488f1c86c345b425e8d3d007e19b42c0809117d634ec23642258e563e6c3908f970212089498a916d00de19b406f85dc844b1c8439591191f6e3e6c7cb810b1f62204c43e887f10ce3dfc3fe8fd10d5e024411285dd0cda20bc277923b17e6494c89342258212012c06f806f00da13bc91d830d0032089413783610ff13ede833865b21e13e6e3fe8f9a9f631ff462a8d43103248a439083b9075a3d647cb8f9ba312343a7cbcf871f23023c0d98d3d26293e1e941810d0bba005c33684ee9eff1c9c43d8d429eb31ff42ef9361015e005c68795550bf53b4e3b18ed29e7f20ec3bd8d869e53087403948cf89b61fe49968b1521422cbc5a384e9176e132c28985d11e521cac57c8bbf040a0ddc11786ef24d204644488999003e249449088ab06a20ca419688cf0152100c0644f2989b61fe49968b1521422d1c7778fc5103621fc43d8bad06e62d748528bc907f63c344a0891b22613c365ae83fb21ee38946cc8ada9d370c8c8dd48ed8af642fa08cc98f1332300c480892106a2093c08c832c896f12dc28142a18dda1f2445182a1049623b2533cbad0c4a299a70ccbf517292b3e4118b9c81c7038c5b2861d159d14ae295804c9adf1a549984c5790fa251e41c88370832361a358d1b91d461ab68ef93048c6f472406d883309b3368c200c4e50bc50f56433836590462f221b1c1b300a90ce60398cdd1e8d0ba61de8047128e09da006c3630c6e072402383bd0276033406d8e9b1af610841ea82e9001a0ce41b28073042e0c0455b93210e56100464c80551c321aba19cc5070a0a015635680b90d61003602383bd06c604ec06680db1d360f541748637039235ec26c8505002629ec19c80b9001a4a4402a821707a50ce61b18047077a04ec06680db1d360f5417486370392141400984210672115424b84490d4b3d74893433986c618dc02383bd0276033406d8e9b07aa0ba40e48505002629ec17d84c50a0e1084352886d10fe201c62b83390ff1315e02383bd06c604ec06680db1d360f5417486370392141400982fb08421a9443691d119de1314261826f05c20b643ac912689b3011c1de83630276033406d8e9b07aa0ba42108d7b0bee0d94039821706023e4455b436589b214ec29b87290b6a54542bd883e86c70ef402383630e461cac64c8365270203f474d842107aa00ec2838f0d2a5617d46bc83410fe6048410b825f00e612a426c8c571ade14da786c3630e5632641b293811d3603f41ea803b0a0e386421081010206011c2008ddd0d5e0bec44295e6880302442cc82470a6e100426c80729c3310844368e191d8620e434b8ee78b0619c262bc365020203f41b1872b19323a6c0b08103077a011c7738f0d05f60b7c1378401041a01cc01d84d90a9e141c62b84c89e1b3774238850908160c541fa828b052601cc01d84d91f613b9e22a8ddd1d8314243548ec29d370ef406b8e87839e3e8a6b7d3fb099215c42ca855e98af0d94283810106c61cac64c80470fe61fdc2608f7b0a6e16646ee809508aa100435785bf27090d9602383bd06c6315c07d83131ade3a1c06b812108420f54ae09543042e097c03984a909b20d949a485051f613a4e28285369d0f315c1898d6f06c61cac1de8f9b1f45))) (q (q (ReplayFast.packedGroup 6 0x304c9a692450872249c4a08482803712940088013001e00e44ec8db5268a1804303900712fe006cb14812b111644c454f401b8022003c0098039007e12944ec8db5268a180480386031362394c00d860712fe0dcc1e083af07760f0c052913f21ae433417886c90e3e25dc28e8205045e093447d8c8d9a26345c72246c9894a0044009800f13b236d49a2860712fe0eec86b8039007e18048038603136232340958a9f10464d3443886c89ca71c948df4db58026003c008927d094934c606c81d1026d33ce6fd8665057a04724b0c5bf1f7512968658d310022003c00984a5003633ccae18e090ce61474400934d0f721e540098011001e202c4e0882510462084658896312c21d7c6da884899e7432c6988011001e004c252801b007e00e46ee9345291a33cc302861313b225fc82b90d71ca6202c8a781d513862724866813d026e344c68b8c71074e02f406c913f22c614dc19685bf03fa0814039928d20ee1474a24875ea0af19947514e539ca6029486593450c2625fc0088013001e18144ec8cf31a62454c05e80d9219e0fe41fd89630fbe19946fd883f08de30447d283ee9ca7029486593450c2625fc0088013001e18144ec948d1a62129401f803922b20eac1d090cd21ae202c4e18d1320ae25dc102872f1ca614ea82bc0130022003c82b5163899613a471a8976a2b3432c9a2861312fe0044009800f0c0a2764679948d1a62129400d80391bba020409e836703720744216880b139a2294240848307f20b9c17890570cca25d42ec883f04de139460882bb0f1534c60088013001e00fc01c8ddd06e634c40528381071a0e644ea90d712fe52d409d934501b6520a698c3730022004c007803f007237746988975229e52d489f838706f625fc86b813b1af6003406d8c3ea29f004c008800f007237749a28cf30c2635ec4bf4d3186e60044009800f007e00e46ee839b070a25fc4ea813d296a47fa252d0cb0022004c007803f1bba12944ec86170c0a401c9a295a32b8634c454f44a5894a432c0098011001e32648a78cf32b86382440086aea29f2a7c0088013001e00fc01c915922c6453ca4651638b8a14da8acca9f0022004c007915912fe184c8a79344a2b319942658a9f002600440078ea321ae4564a46871b0e5225dc8668391040a54228acc0110026003c8a7d5c31a63208c9cb44a5a19612940098011001e26c43109007291a570c6989396894b432c0088013001e00fc01c8ddd0a7614f42e2900719e6185c31295c313b225fc27485fb17de200425251358efa37f282bc4e9010e022c04490572276199454f85e3192a44c6411934ca0af13a401f803920ae1c6c29d505789d217643369056a257199485f508780da0a2c9494f9f91063e7a6dac7f50fe610b46c2828b1b6a01cc2a887790e9d36d63fa842d00de4eb2252d007269a432c357934f2196004c008800f227e1294405961d070a0dec1c3897521ae00344bf44a58026004400789770996270c4e68d13114a1bac3778821104a1d6c3af896303fa44fc00890872196004c040800f2c0234ec86b837b040a25d4139827505ce129405284391b69129620884a5107944166e3914924c6121287ec439069e2124074867307d213dc2fb50f993be248c1374e518cc63942878ccdb214b03748a950a186264a9a84acf3d1dcd42363fe8d5ca1130eec6de80db027604fc43f922c9f5b0eec1898e1d21a2069c7d644158fee10547da87b507ea31243a19358a0f71fd406e91629d7b10843be8ebca0a315fc1a394cf0bae19c27fbc6cf0dae3f5e0c181d69a7f1ffc69f4fb79742419cabf95fc9f2f477c0c486e10e1615fc25f949700e53e4627185e123be1c2a4e7c4f1139d3e1e54e80b915713dfe59780b9164105ae0e0816b09093de658d8ac10c462c8a7aac823165d3c3665d88389dbf160465d4df587fe47b26e5cf571705341e18a887b232e105c41c8cdb299e05f47aa4bf387ea0fbc0d6915697c74294774943096173de45c249e5964210e45a7499b9dd20d32467cf9b1a7a023c94148978cca488a2d9c1810346076a1f0c41509ca2f92112c62315b5041e2fd85f503663e1a05bc7fd044a206c1d68be31f6221fc43380b707c213a42718f9b020e17747c89282820f229c6c78833105e08649638707215e38243fb8107224e312476f43e1844a3ec42ec8d8f105e0f8205bc7fd044a206c1d6837319722f8c7d8887d10fe219c7bf80b70bb2177cafe93610cda363c05e90eb002a005c05780b32a26343c3fc84f7247a19cc37293a90b662d745d68adb162a2cbc5a381c301bf0fec8448dc4816f08945f187fd1972206c1d6825b1f62219c1b9887d1efe136c27280b70bf6343c27b850901be1abc23481af112e227c893489784b61ff42fd850910ce343c43e84f701be1abc0d7846909ca136c43f8897113f4b7c74d83f0912f343c339825b0ffa17ec27b85b31a1e06bc3fe8bc916ba2eb458a8b47214a233c1fd8f0d2712227c4a040df8ce6096c272887d10fe219c3fe90671f6e1a8c05e90eb20d6037c2d98bc916ba2eb458a8b47214a0fec8448f0c8b6738844f08e490b63209428bcb431a4e2cfa270c5171645037e44b92df288e312423740b78ffa089440d83ad19722f8c05b90670cb644140d99282816f08945f187fd1972206c1d6825b09b60dcc7d8887f1efe) (ReplayFast.packedGroup 6 0x105c06a8e75016e11a49d18a2f08de0fd404880b524b126fe4118b8492f30e8c1a144318112105c06a8e75043a10566c785dc82b3022400b80150a56219c43f812b12c631ac71b8431208241aa070c089002a0c5420b8cef0162564450440898a5621ec433887f10fa022c18a8417011234ec0ac8979082a0d0c0708e991e7a0fd46248e630e863a742378d110362343c9da497f90462c8220ac52b12f2056409580891a7621ec433887f062a105c1dc83a3101e25fc90b806f00da10543fc49b19092208c3ca8b9c92ff0c5420b82bb145e08848fc83f517e61f7c00c81ef035a01bc79e846f0eb202442ad4979811234ec3b98159025614ac4338977a116474c5d0494b90462e620acc0891a76056466e80dd02361c0c2f1415982b202242958d3b10f6252c3c589758b0217624a5d5bf182117ce06e8c10862317642ee85810f6905660448d3b0eb614ac43d886710fe21f40458315082e01c4036877b05621e247ef8cad23f20fd43ef85f300920e8c409880f02b6229cafe846f0ff248ec04890f315e2521468784f70ce62a6c5978bc915f24ecc5df40898a5621ec433887f10fa022c18a8417105e258c50a81591b1e19bc7ef866d05160ab414380490682414404383a31026203c044870d0ff2023c68884c50b964c5429b9485279a0c446c9908b17922e4c5b8875d1d1505660ac81eb055a021c4a58187110e0d0c36e929a9297021c0708073068628242bf8813275d14ae20b883b129614ac4b1c65b0255252e20b88391076160c28e8315002a221c7ae8073236602c4956488780da061c504452b882e20e441d85830a3a0c5450a82b11b1e01cc0ac818703d62822045c315082e0eec8ee8341068604ac06b80cd0fbe0ab4039808b1072160c41d408b862a105c1dd834301ae477409580cd0fbe0d040f582ad10fe219c2958089011a0a5c60880870dc201cc047887b0a9e397a044c31502c231242378e62810f022c0448087001d1f7e18a84170fbd14ae433887f10fa0c5420b83bb23ba0d0429593c510fa46841dd841723ba04ac43e887f062a0d0429588230d9349e45ba452b97a63eb408182650a5652d22f9c87f10ce2d7436485f28fbf4b948fc46c990fe219c5ae86c90cb634ec43f886716ba419c06e8c1128d91d7e8018af08d9304ac2f9c823169d148651783408a3b0c5420b88391076325c66e878902fa533c10a85a888db2b344158ac287db1ff44398d1f1aaa003c22b86ab094d05fe007832102fe496a199c6970ad90c362138838851b2d9c3ae8b6a82ff02e4146845f083605841fb40a59f262de2040c86b023a32f441c403f8ee61b6c8804039856e0c32009c013128d00be2e287290a79006e18387291e95004e6238f3e802313ec94e400f9bba004c0088081001e12941f689bf0d9225fc00d87ff20660ebc66b836710de222418d846c80371b244bf83ed137e003c0088013094a49f49a2913f005e029400d934d0ff64c1c4378f1b2452357428e89b10e32433486b822f09f625dc38a8205133a269468989010dde14849d0402f8d9225fc1f689bf001e004400984a524fa4d1401c833312f2429a00dc00f0022004c252801b24fa4d1489f86c912fe0fb44df803f007205fc1dd83c321ae43342f990070c1226c4392853b099613a44bb882500260044007894b005e24c428e45f3894a05fc364897f07760f0c007801100360fb44df88870be61cf63328e3c82ff1b244bf83ed137e129400d80130022003c01c8ddd027a04ec06d817f03b62204332873d1c7a17ca364c3ed137e003c0088013094a49f49a2803f0072184430689b11ca6401a1f6c00f0022004c252927d268a0fb44d886c90c1221f480346c98d920fb44d887bd094a006c0098011001e00e46ee8081103e20643f987f50ffe1fec3fe913f0a3a4d343dc934509f61e543048611200e25fc09e813b12f2036c0dc80bd014a11bc86b843906ea39ac410822f0ebe037c4ba89630e4243e46c246c987da26c43de84a500361b244ea87fd268a182430890070fbe25fa4eac6c907da26c400d80130022003c01c8ddd1c124d143048611200e25fc6988fd90cca2a7c41b8c11104e1d7a3efc66522a61764097939526a51b261f689b1094a004c008800f101e38249a28609200e21f425243ed8f7a12940088013001e00fc01c83ed0d921f7c4098fc515e11f7e1f684a500360044009800f007e00e46ee87df13aa25846fd8cf31ffe4b7c6d18cbb1a6210aa4eac7df094a14740098011001e1ef41f686c9212625dc62a90cd1bba00fc2fd9345200e01543068c2112fe1e3481090330776029489f8c9321ad1f7e00d84a51fb214743de83ed0d92315486680130022003c40a8ddd007e17ec9a2934d0d661e543ef90070c1a25fc81090332a1a02923efc6650da653c42f1812f1ffd1b2600d84a50022004c007803f007220443fd87fd101e2bc47ec866522a63ffc359812f0da50fb6252801b07da0294775934d10fe3f6490743ed8026004400784a5003614743de847307da43344ec86c913aa1f7c66b49d98ffe1fec609913e87db004c008800f00721cac1f646c9894a147440d872b219a0df4178822f0d9225fc4ec8c13aa064d32521ce031485276625280110026003c01f8ddd0ff6304c2fd8fea8d9311cc25280130022003c01c8ddd027a04ec0dc817f03b6)) (q (ReplayFast.packedGroup 6 0x23c0ac51ab976e2efc5978af923130ddc7345171912a133461d516d862a0fd28b3c7510b421d5a8b1c7510eb215dc2ad4f2d836a003a071c0e31e5a4ed28acd0eb07e1453e22c92069c830364720514ba5be21ec3369196a27f0eec06d813aa27b0f0465f51318c2a2e0a7d4cb93015e4f7c5b84cb3aaee15cc9879118815f1cac0578b15226232cc5c180b72ce23bbc43d887f227a44fc023911d011e3ea487985d8a27f32cc5c1872b015e2c5405b8b9322622eb43068adaa27b02bc58a8cb317061cac05b913107862b6c5d6860d172532ce2e8872b015e2c548988cb2815f1cac1dc881f077231d443e887b227a2e0c67c96711c062efc3fa80af106634246d1513d81122d1c2e8812b203944c643e8eee99671cac9e28cb318e90a868ea8765054143769328cbd0b5143364158b32918704ac70c90dd0256433480d88c321ba433443388232145440692a83f0a19b437483b88c310ce356c09590cca1bb04ac46188671b95435e8d18b06a19b1854865d0cb16c511be1fa83ef035a11ba7d4cfa92429432e4118b70a0ef04ac46188671b9604ac70c907724f1429e4d88b98a0ef230c43392d90256180470c4fdf9eaa2c82461c8c31d56338499348c391863f7c9da50719b7e2e6a62fcc5f2469410679e8838a03749b45ca4f7788c2117c00748c3a0363ddc99387fd02562dd44118b831aaa230c253885f205f1ec466b4f7782563dda80dceab1f9e4ed2803cb9d1fd7209c5e04fdf9f9e1ff491480e29faf20845cd4fcf8ffa31523f0c823177d103e207887f0fc13eee1f8840d02fa01ca14cc4111aa2362c43f82990ef24ca27c9ce8b0bba42f4069c0d3010d3d7e2ec85dd09ca43ac20783f098d73eac63580869ea72efc5ae8b2f15f23c5c5a34f4b8526437279fc88d1f9d3b6622b8455001d3afe26d853495af2b5c3098b8e97db13bc5f680869d43461c5c88ad90c222dba745d261267539d60d888649cd7361c3679265106e15f43c54e5fa8be53ca72cc2bb04411f8e3f18ad9170218745b74e4588960fba71cd27105b638de225800e84bf097c2594e2980e619c418095e69c3f2c843258b229bbb0ec47fd931f203d36de2c085e093bf277c1394db5840a0ddc72c8cb71b6d36a63ad8d8a9b2f221465d84ac96c320944158b9301722e12565cacb16c218745b9448b891638a26c9c3a121a100be023802e9b0b3f5c367401da5763a8a001c1ff000600741948171205d34de1cf95f71b1e34ea698c82510562d7405c8b4e981b0edc6064cf1808e427c0818e390352365a66bc6ab0d52003a068d2bb01a132b6019803506a22902642c6651075304e1de8cf097a71c8c89c4af18ff653944388d1f153f003c54dc69b1a6d285622682989413209458b456d93b24c4c34b856d13d63604a4f929e93b3251c66e866b083620ea4eac6db0ee6245e41b87050afe35a2408c80310bd131e2e8887d002600a440884c702562cc44158b4e902321f400985d102561874407cb33101b20ac5b144c790fa16a41fc80131b52245c601891d19c60e2c014880d10fa004c014880f0e562054263881e901f045419383c510321fec3fe8be3104a3afa406c5d102561b9c193900b1dde1c94395827e8d4b119400745a9907619ac7ae452b969e44f457544c790fa004c295812b098e402c50e452b90fa004c01486651ffe454c751883b106e03648b844c790fa1fec095852b24ca131a295c12b10fa1fec3358d871eba109c263d071143d11a68058a1e88631d5446487ed098e16f42ad430f823a1d443aa86690dc2156a12ad66b16fd02be8e48089015e1fec4338ed919f220e441d80490b06363c95685d70ff204442e58e730a6d04466c0885f0b4e2182070c3b5197d02be04480af01c2023ca02811081c302bc06e825500e203548e485cb061e021c07083412a320aec0248839242a406c7dc40e1815e035406e825500e2172c187808723d2038490a84c510221fe2187d1c900324bdc108851100920d0429b853d0bae204c41d4111815e037412a80d5239202240488111010e4bdc024821106820ed4187852b0cb6175c804843110720afc4078e1e88631d6c3bd948508d22a6c7af84308a5720ec41f90b310261d6c3bd9009290a11a454d8f53086111a6a718bc888633884a7589e113c62a9c4938ebb0f8e3a8212acd8f00e625d441f4111811202bc06e91c909b614142ec8d8f01c20d04a8c82bb009220e429d880d1f7e449a070c4db011247a429d88130d4902be8e4808906860d1c83385dd0bbe47a46c7866f09b64ab41088813010e43cc04781630221022620b83150a5621f443f886710f6022400a80170862038405780d508d20d0c50483a323d2204c03885df238613bc0ab90f302b3024423740af88620384295808910ce21fc43e808b062a105c4ea8e99015e31244ec93b502b211bc68885f882b3105c045852b10fa02240ac843113aa02bc00a8e990b520c544ec83a3190a40641a08255197127663fe93b4886310c44ec852b10fa022c9da49d98116105c18a914b009210c40ac8089002a14ac43e87fd0ff235242d48151016a02c466e8343023634ec40986fb0ce215ec29f93988b530c5420b83f50b5201b403882b10ce234ea4eac15901120054295887d062a105c504807100da19c4832446981c202243fe81590a56219c43f887d062a) (q (ReplayFast.packedGroup 6 0x119c3b69272901b36d412e880d18ce2da45cb8ddf90462eda218c2af056a10c25b4c80d18ce2da45df8db512952da643d825d007a1c9c392880d18ce2da46ef8e691c4e29245468ae3163208bc1bb899b166224c44a495f29c4f20346338ddf1cd221ec12e803d0e4e1c945b48e27165e39ec84d8b169cf700f439391cf12922c8c30a91949c4f00f43938e27101a319c392825d1cf62be47a98f171292090cacd4e7b9b6a00f439384391166208c5754e699b6a435a6efc80d18ce36d486b887b04ba00f43938725101a319c5b48e690a3324a46388ce3124a344c5718b19045e377c10283770a32093a734c9251a2e344c43d825d007a1c9c392880d18ce2da47138e6915be293c73d8e6c9cd3319c6da803d0e4e4abc71cc92918e2338c4928d13045e377c10293a10a3314643774b6996ce2c045728b4916362da45b8820506ee08bc21c92451cd224943ad8d17204920366da803d0e4a20344a4880f101a252401e872704ba38e45778b3d17122c945a994db175d38e64068949007a1c9c71c8b37160a2d3458f8ae91ea22e2a71cc80d129236d471c8f25167d38e640689491b6a38e478dcb1710562c8271cc87b007a1c9c6da880d129238e427d8ddf1c8f3eec5754e39934a24b430482450cca3c6a406c80d007a1c944d9d1cf264d20366da803d0e4a1c9c12e880d166a26cc59b480d9e4e203471c86031c8e2d32792c82b17313c6e71e84669c732de45c4860316cd36d643d8ef50255245e41189171641367e08884991ad313d43d28466929321ec8a58f30922f2e5c5b18aeb160e2b346da8b748fcf1f9c893448fa462123c07686a486c32d3c2198b38817702ec043403d807a21ec1b091971e364242270c4e1165d1f9e05c8466891f40dc34e8a2486c300f43c2887b1a52363c1b087d30fce1fec633885f10ba13d440b848f05aa015418488c323fa04423f3c03d0eda1e14626897689eb217c0da885c8933003c02a87ad12910d861b08916820b2e648c48aea8077041401d4467a6163cec5a04361807a336c0c387851b1e097469491df0f061fd43fe83610932221c8278467264e006402484f32155126601e87851b1e313412e876d1a521fec66d817d23be1d6c24c84f48a5f13cc29a4361807a1e146c78c4d0ffa09743b68d2919b61e0c43d8361264e00f43c28d8f189a1ff412e876d1a521fec3fa8cdb02fa477c3ad85bb093213d4443904f00320124288853a89eb1fec3ff87f5224e0fc4216908b23562c5224cc8c3224d119e1dc834286c31ff469487fb0ffe1fd40c3818302fa477c27a89c70b7614bc00b8019103e221c50f846706c2230c8054467895e38e41fa912686c30f1409b8113036247ac893403d922e1fec43d8837107200f403884670cd2197c336857b093202241b0808910f620dc32f900a893321ec3f38499103d1f9e0c487e7118610aa01ec9170ff621ec41b88391b4632ec96f803d0caa35a201ec87b0ff600f46b4c469103d293e57d8b25149e2b7a01ec7fb10f63bd401e491790f6205212ec87b0e321df46b489170fe6205c41b883903120ad424c80730afe15ec792825d0fcd245e3be871910f6245a6b4c77d0e3221ec3f88d690e3221ec9154d699b3e35a23f4c2e105a61fa20bcc315082e046c1fa80b102f21f7a765d29f00de060c76552d988ae003a962c1d5111a12ca3bfc71b0efd4ae60768a20a5570adc6c342ff85fe1154258528d9d7a107c66d4fbb90562b825fdc58323be3eea55ec82115e529be5fd8373201a404456e8393157a4aac576928d020620148688a83264a0c74537862123862b92946caed0c162ba25fdcadd072640448068373110a2af40ea928d255612c425692ab056a2fec95c881115f14ae6412841115c14aae229844728762be2946cabd03aa4a34779cef31b0d4a360ea928d2556003c2de86d50d1e1a6c957caeb255b208c57c4ef388463bca955c1d508a2365c3348783106d4a3617f93909443200c51094e525194a9e0ea86d890831994420529d8ee61b6c0338dd719454a6e442883ca52352f484385a11e5d3b9e41d8ee7107141062149040847f21fc2108fc31a723d743bd823ea51b1a6c007520fa4ca16a48ef8d2c9e2335546c88f11001d15b643387fd1f8a483c38f856ca3ff47fc88d528b8ff649f64339092a1a7035c869527b967220945d052759e2e2e62938c1b500a9498e43e8d2d246610a466e52598eda34e2821c837208620e292ac6df043d494618b8319010d492e925842708523374921524f808214da925c86b246548e606b9238a487361c08e524185e2324291cc3a10685328e828883e801314743b99265192e00240c48ca2a46720e441d87891b0d27463c489d08d3b1a6c34e522d9d320d0a90fc867094e217c9c192178b4e0152907c8710ffe3e2434b8465103203ac1ae89a70bed3ca67948340a09f0eec827430b895a12cc16a830a847f061c1da823f1afa3eba88dc6db0ee6325c41b818900e60ae47cb911a878f481c36d812b0ab6168446183c6a40f1b6c3ab93f9118628da8ffc779106e47c65fb857f007d1a7634e800ea3db0c8c04351dd87564d5a37dc6fb0bc1474636d87050e0e4fe451b91c99e5e16843a850538db624f46a490530646138c04347a78f4e1ea40074cc38712330a8e1c50717dd46fe43e8836a3771e5cab387c682b3) (ReplayFast.packedGroup 6 0x219c01e87fb24523ec40084baf88ce25dc5188827169e1fec01e8867188a2c845cc900716ea2f7463388c30ff600f44338a3118ae372c79e8acd175e4c4c3038b84975f219c3fd832388c2117c0eb800f1cba4d6a0bfc75b08ce0224587803d12ee219c6228b2914622d5c1ba8bb9155a29a419184a710be169c3c69383001e05fc16e8087175e4b6c41d8bb11e7a0fe496f816117ee16041fb90db09ee1c3c77b899d1a26345c376832b004602f48c04bafa3be27e40b083f29463219c0518d8b089a160c207432392ee119c1918d69175e209c5188b56975f00f4233897710ce31148038b9b17322c843c78bae9463119c4bb88671b0a00f4622882717722ca46438a309b9736646444db5a09a119a518c46701122c3c1ba803d200e25dc4338af3045e0bc45188bb11b3f0814649824d0f1a23e442f8c03085a22ca518c46712ee0c8c00a886725b628c43c48cdd23be05441fa8c49052d28c6233897710ce27640db92db007a401c57982f1045e0224587883920860fe420c857f1462087c216870d10be1c7c3c6843516d53616aea8d07a5b6363c3c491a6975f119c4bb83231ad2219c0449007104e2e645838b4f1a0e2ebc5754d6990ce028c6c5844d17f5341e2338089104e2c1c5cc897710ce311480383751a0e2dd49148fb101c6004662a8b0b170a487c5b1842d0021341e233897710ce1744643d5d518cf0c244ec9076988b0c6c22e884f10be169c9c187b7016b4aa416e8a5707ee106c05a816097bb209c575878f01122c1c5d7cc93172e27640db909315952da601e812b08ce422c8038b6916fa2dac5e28867102a1cc44ec86151c312da609588270f1e2b2c5838aeb192638645778b9696cb00f48034aef90fa2762565c8270f1e2d8c57591e718f12b264118b62958f20548ff8730942b1a5c75c49b388724c624a4ce5d0b363612445d63f1115246648c838f07162b8a48ccaff072a2b72445d29f1d96075a43dc6a90f563ae2406c7af0f62003a308c6a7212a1262269c873218d0d6e1ad87730db6439401f91850e9d0d6e2fa85fb03663f44357859f0e9d0cd63b983090ffa3f14857835b09a6206c6a4833503da2f7474d906723a1134e36d87730e0a42bca27947d011243fa1adc6db0ee61c1485784e3097e513c044920686131c841ad80b702560c24a278466861302dc184812b20150d6e05b87fd0e423f1446143099f9e219c057425d974e186456a425ba4de2cd2071cfff103100f643d8db5007a1844071900108cd038e3088308807b096c43d8d1d0c2221ec12d84d320621ffc0718db5007a1c9412e8f3310323d647cd835b1cf518462698c6701c636d44a48dca89a700f439284d3239e252499344d384b621ec2698611166e40ccab4461189a6096c6da887b206620ac5c2846d8c222b3212dc88b04b611b401e425b9116203412d80e3007a1c94393825d10f62de45af8ae7163a2d2c48c8b7318ce42345c18b031c72465248cc4fb29b22cd48e796649117096c0718db5007a1c94a508cc716be2dcc304888b16ed20360718b7b198e038c01e8b7b08db1c9412e825b0e4e01342368e6904b511b652f880c84b7096c43d930904b60224184c0e31b6a3cca12dc0e31b6a00f439287270612096c4a48b5f16ea2b9c5bd8b1d15922c0cad395c9071e010c622891918ce377a12dc0e3007a1c9412e846d16f6096c4d9446d81c636d42368f32901f20ac59a446d9b6a3c6c01e8db50e4e391c01e87251b6a203c01e872504ba096c6da846d1402245e5b08b368613038c01e87250e4e09745778b67175e2de45928ad104b628045c440e39b6a038c184888ba39e389a184c03d01c61744392830929424c9a184c25d007a1c9c3928a1506121744643888b1b6a245a50ac0e31b6a022492c8466933719a465d488b81c621ec86343fd801e03fc2289014861300f439380e3142a36d43fd887b2b5a0c2400787ab10be17449188f251802167c5b44309807a1c9c0718a150ff636d443d8d6881c7038c18483fd18ce174401e87250c062b2a184c0e3007a1c9c12e887b0612341c40687fb158d0c2643d83092066203224cc8391e3e410a184c0e318ce1fec2e88db510f6222c1848d9e87fb038c6da803d0e4a2d8c4cd8b6521990c2643d938f25ea0eec4458c670ff636d401e8727062603b46c48309208615ec3f687ab09324db41fe4b65807a1fec393825d10f6341c4068ac7909e0ebc18d845d06d606cc991499b807a1c9456384d3239e18645b244d3807a1c946da880e81c700f43928db52196134c6cd899b0ba221ec071499b89a600f4392887b211a366c2e8932689a721ec269899b206236d479d8f518c3a2b3279dc03d0e4a174443d84d3133640c46efc823190d266e26985d11b6a00f4392887b1336208ca3a499b8c3a1f868198acc8a3318245ca44d384ba00f43938db51e761f8401e872704ba377c5a98a49151a2b8c58c8aff09a608bc1bb8519133624c26efc25d007a1c9c6da8f3b1bbe3d548d1803d0e4e134c12e92ad1dc208bc71c8f17248a566a79dcb9715d62c845cc8ba1169e2c1c117837d1c724912798c76d0ea13c96038806d0ce2467a73dcf310ff23c7c91d4e6990f6423440641078bea17ec08381b32506177a4d9c80d198e26ca713c02908cd26ce01e8725136600f44068db50e4a119c014932696d3))))) (q (q (q (ReplayFast.packedGroup 6 0xc4c6c940e5a4be004206ac31d01c9021e06a808682a30544043414b8296021a0abc157010d042608480868197032c04340cf819e021a066c0cd010d05760ae8086816702cc04340b18162021a072c31f010d029e0538086802f005c0724161802e058200ac01502c1043600a810c82270054089494990d625240754ddf90562d126dac8010bf536164e688a513923aec1788ec7090616ac0dc86d0944321e46c88a208ccf036433384e90bc52fc60238bf09ad32b3c6a44d6196c6188c5664d21904a2ce25eecbdd15f532e680285f499670a441724ca799ae31a6634800e98ff21cc3fd8d1f10ba21843d792d8953f36442328a9e987b34c45984bed8ff621c45e0846108be2a7a5e0c8710ff6129c42f87b10d392eee3ca8e5486cb12cc1b284ac950720145418beb010d054e0a980869767083ca914b658ffe31fa567c32123d92b1e0ea86d08fbf061c6c7865b01aa0ab43ef4a5f888e10440518a5f10712a6e2108d351072061c71582bb0b0634a46c7867094bf160c25684ab03060adc039495b8fe61fdc1b681f500150d9616a93368633004407ecc6523fd022e07e812b173a0d9407e812b01161fec43392291aba2b1c5b2426582060ebc026895b1f5a4fca07ec31901fa2e748968265021e3044008426581fa2e7489680b90632022c83380110cb630440678f65196503f607e82651622208c5e488671ddd03f64118bc90ff603f450ec867245103f64118bc90ff618a418c808b16da1cc427584e30dfa1bd450e8ba9104e2f043048b8f01fa382476b8a8b03ee329c3a84a1d90e20c6427587fb0c52022c50e92611fd62a6c79795250d3a003c0e5929e943b1fec40c808b07aa04bc2ee43d58da61b6434d85c88633022c5b6831929422e3c2ec86650c122ea218cd5fd173a0c640458a1d0bbe03641ea881f10321cc43f98cdd1a0e1c2c0db8838943b0c641328b111a42022c50e89251a2e297a50ecb5916562bd41bb8bbb045e35848549245254628744338d071879297e1328b111a422cac18c8af506ee3d842ef80bd06560cb4b2b81fd040a2d0c5d98d0719ba204c3864a3187f2584218cc31924521fec5674319abfa3612132c0db0bbe022c690889d0632036c1dd8a310fea475c7518cb90afe0994419834884cb085c1328dbd00e528c606d83bb103a46e45188217010e137c72080728633005400b831920764574751821b0afe2fb244ec0db077601346de889d227e06945f286cd0226297c18c84eb237241a41a246cd8d9a4232690d4a71a422b3e5e495fd159d356e06d94be9a431ffc1d7881b2066219c5e48823173a319c418810e8d63040c7cd40fd81fa3e6c81d408b81161ac45ce80b9025644b46904d5786ee4162690cbc9104a00445a18c111b151ac604583c10d61288e117837722bd1ac6775836487c30f848dc43d7ab9604aa045cd69171e1ac4588908d01160f5a358c6b110ce574c358886717922b3c09595fd18ce139496f46b19ad22e3c6ad8af516b20c9c3fe8bbb022a40cc8498b2b1766335412e8b65045e1ac45588a6d07a224c426582050712144c39b8da516fe135451181672102031c7ae8c11123a31ec96f883719c613dc2bd924f2741288e5588a23116a417c45686ed003e3482358c3890402355c10140fb8d622c4407d812b1b0b0f545ce46b18bca1ac21ebc3d7168535a62f28d6916221ac60458b430d620f5e43383d68d63022c5a183bb1aba475c3fd86b104d640726b4c32701f62dfc0958601173a2ea443e8e0d1d56209c5e091ff0026335207dcd690ffe0ebc81993111036219c5e49531063603ec6c2801081f7005407d800a9b0b0c6c7b294409ad317946b483271b0a3aac7ec8cd516ca36966cf8419188e363c41b4d9f907619bc7ae4d8590ce2f244118b9d2bfa319c27296409ad32d645dd8e030e3e20d41e5912125163f1457a8b2b2b2a2f249e7822f1c9e26c2670c4291f5d321e1b5813d0276583406c81da98cf004432d906701b25842366c3bb1d464224366889c98af036c9064be98772404c06d8ea30fea5144a68834497bb2bfc21c8b1496d312cc25581a714312b2e0378f3d29d928c61dc8be8836f061415c833f0855004600880b9224e258c6a883230112097443e81b7025600f42ec906709964e3405e815502ba056c87581db14622b2c05b8fa910422e343048b6b1b4a59c40894acba4022b2c5d88af3040a1bbc1c49062959748044108af917922edc1c4875d040a4882518c4eb19ba4b82191cb5710422d7212ecfd9025505fe230800e802325dc3fd8467007a02244338a31188a00445dc8b2916ae2b2c0bf8c6725162da20bfc01112ee2ee43fd803d08ce219c6228b2914622d5c0448b0f200e2ec45d78af304ba315c6e58f3d064605fa12ec01112ee2ee43fd803d08ce219c6228b2915962df46da8b8d19c20972565c46701122c3c4bb8a3116ae0dd401e900710ce1fec56581b71a0e2ec45d78af324523ec484b4baf85e208bc1ba8d9e9597119c0448b0f12ee219c3fd8c8501c62bbc62b83f924522ec43ad8f0b15e500464bb87fb007a119c4338c45200e28c4044882717322c1c5908b4f0f1e2ebc00880e315de48a45cb8c9315d500465d784670112209c58389770ff600f44338c45164228c45a78375200e2e643c781b700222bac5658c9321262e5a008cb211732) (ReplayFast.packedGroup 6 0xe8c2c58f110c21162e5a187fb10320e8c08a83c50a2f367c356926482332cfc59e8ae100561fec12d887303be2b0c28b8b431a322bf4733931d1682134c74f8b17045e046228bc1df0d6a4c1c6dd402b807a2d1c12d8b3f167a2d0c3ca8f3b1672004432d858b00562cdc05b85d919a252e42658e670ab21bbc715898f09ee310428b402b967e1e542c587ff04b6004487a8f3710fa2cec0728b310cb6174459e89ff151229143048b332ce257f48338ae119a2136c06982f115fa399c067961100562b0c1fc89411475162e12d8f3710fa2cec0728b3f154e162c05b8ff28c23183459b426390fa19942ec883b1dbe20da12dc12b091626443fd812b167e00f44338b4300d6098c12d8819074635f430843a396622d043c78b3d0eba2b848b9919b07462c5a12dcb3b0ff644f412d4263966a26440358bd504c60fb4944426395fa01ac59d803d1662098c12d4bd5966a01ac59d88670ff635749374991966a00f44c84a2d80d62cea4c8cb330ff6185430e8b3b15862844438899093d32d1c41180e5167123a61e188e90ff6476a474cb472016162e09585650b1617f689683c30022319c32d95fd20ce52e460881b70856043c15a90af04f2011c88c458b81723fd22b2cbe9025513ce80587ff00221dcc32d84f1098f03546a442a7871238c2131cb430d6a2cfc13182a70917402c5a342a790ce1fec8198b1725162cf47558baf15c107160ea83a70961038e3948f2080d71f9c0718029166207145a3886b086203cc6328b43162e2bf41538b45106e1fec03586690cca2cfc3c6911b166a2cf42638c93158648a457042a7838a2d1c43580b90052038c1538d870cd2122c59e86db192e01ac15782b90f5e1d5c7cb855a89170a9c3328b35038a2d1c435802908622d0c5988c6515fa03cc58b837513fe2a24522880b138627244e68d131a2e31c445290810b5201ac1fc878d0f621ebc34490cf167e49ac0ff80c30e1e18fc621818d1da622f427e8892854f07145a380e302390716805865501c600a48df8b45038a22043b5883f054e2bf4a7685512ab25582153c3271e3e3eb20e2c0e3145a402a071c02901c603cc5a3900b038a2d1443e8f370255071607180f3168e402c3b6876b166a181430f8b3722f62b0a079c8031cf5038e60881670ef6361c3b98b3d0eda1d6c35a8b1701c62d147a781c510d603cc7d58b3481e72c5c0718b451e9e1dcc59e876d1016270460186b50eb630440b381c510d603cc216834d04521dec4f48e0718ca399c4e18d1303fa36bc3028b33166e17f424541c596862cc440589c31a261bac4e688a51382300c65889c91d76381c58b8a89148a2d1c5f1876b1b663b141538b35033a162c26a8fd481e71d6c3b98b3d01c62d1458b8f4f0eda2d0c598880b1386344c37589c1180627246388ebb1c0e30440b38a89148a319457e820701e62d1c7c48b3f166e46ec6e48fd50aca46dc3c6806a81e7202c4e08cb10d6a1dac6d9867309e5038e608877b1b0e21f42d481850302038c5e08b47201645ac09540e386de01ac42d86d280d716a41fc843118ca2cc4187875b0ee630448ef8167030a2f5442e885f0d2e10b459b8e7b162e2cf42d483f91686319457e806b15c203cc5a28dcb1586038c2638b3481e70dd44ff8a89148a1ad44058e07138627044e682071a26300c4528dc917fe585424080f3038a39a44744bd5967a2bf45448a450ff6200c5a28bd51016381c86789c31a261bac26580230bc22cd2187c5a9017220dc921866b055e0c3c94987f326b510c605c876d0f4a38f43358d870cd210c42d44faba2a616a441b8e9b830a30426ebc38d18c513ce239900b1086449c32a8fab1012209459a861f0f3a18145618b3722f64b0459f8c99162e2f8c6eb94df09e62b844058047139214fc29d8c710b8a3a6a7d6c82520161954a768afd237e2d1459a888511022cc45a1838d101627046588c030c3e18145618b3722f62cfc58b8f658f2a43f26ebc6550db6375c912868d2ab91dae4128843224e402c7b28b3b0ed6196c41f83f900522cc483395051f6215441c68fac9f6302f4a8290cf0aa23eb6a768afc8ed700a4598875b0ee6304459e963715860e6440589c31a261dac3754f65a01620944218f65224d388632d8e209ecb196c35a88090c4a52e48338ac30aa203646088e21a7da42b26d9cb3b2016195442191271b6611cc1a58e209e9f0e040148b309e7f49441a34f3b90462d1a799c54f24fd3bde730909f0476409a6a2c6251585334680c8010834b0c1c43b845319a23bdc6a281a526853c9635486ab24d53bde22983a5095534a618385c50e52006c3f8878519b634a479f81d30b4e41f425782e3001d3bbe10c8d86891f200c2474eeb875633c2765c0c306593a6e27b85169cf721ac54f8d910d3a2182734c6ed0dd607fc8b84e5d85e2371c0b7890d117a3b4c7634e4f90f24a9a0a5d1530cca036485e8cdd1d164b1c067403b8076052c05d4c458b92165c7a742a180ba0a823c8c7bd0f212a2e05c8c44870702e45454119870604624d9c3751365391e01e921e939f02e44e74e39864e486a715c0d52a0d389e05c957694cf299c5e540df86ea037a48ac1af122915b601e856c9c1b46bc5ea49d7863a275a704c3132471103e2078d50952f199454b4c958cca3252135c0b904d5364e18d914e863f)) (q (ReplayFast.packedGroup 6 0x49421a2c3450df60d2212dc4e90e3e14fc29d859704b51d2e18989788df71fdc7c892508d83363c21386c082331b7c08c46c18cde363c66e821d0d820d1c3fb925109c61c2a360cd8f043a19bc66e85d70d81044e68383150226363c32d882f043a328c1a386c18e16380408c4113862a34ec66e878701ba41ec7da86fb0ff1020e03887870105010e56e804316261b0456e804316262c3455f8afb15fe3b8408987d716061d2cb0c47d990023ae442f845f19ad1d2e435866519e637ec3a58ef108551f5e30f8b128e97473c0098dd48227542c57d40ef8d3a31a2021c3c5157e010c58180ef02262c046d086071609044e55f80430c3a2c0a077c04316062afc077861d160103be58683c515f62bfc56e80ef160a1ff43a540ef808604ac5838abf01de044c8d140ef8c1a2c22021cadd15f62c341178049078a2afc57f8ee100861d2c3fd87fd162a2f7458280ef0c1a0d4c584892918e21c5438884f71ca642d23a5c81b10321c94588950310ce2c52021cafb15ba2bfc77083c500862c3455f8b0114022c143fe8f591036206439887d910de043c86b4043961a08bc55f8a431602010c5008b051eb23e047cd871901d22c446368e2c8d832f7457d94df161910d663b88b2825321f409487fd0d824c542fd86990e9610d49418a2c8e971ff4a588d428e4f37c472b95128d831ff440c8d4322de52bc09488cf0d8204a47ac46c18ffa21f46a194ab103110d63fe93150bf61a649418f7d09de177a094c1290ffa21f46ae430f93ae3bda094c7fd025221f4644412990fa1ff441a804d025217e42fd93990d2a34f42868019061e10d40e886c519ba1c2c62982b9107910d609b86d9030e199400b430f8b9215f40388c5282531ff440c812915de09fc0159147203909fe008811310e210d481987fb10320f04508871f04fe2fb45e087730db60444a0a830e886b10d457880108a671a5c761874b253d10d60898a110e3e21c43fd827f00222fb45e084350ee61b6c6c094150d3a222a236c7990fad0c3e34e86c1001d044e089846d061e044c43884a705c614cc360800f0f5e0042360c08f2c7d14ce6ac80108a5b0584567430f82260c3c236c69d0f620042187c11310e21fec1878c7f1032343443084910b72334a187c113061e0b8c6e488710ff602e46868d7d0d8236bc015846d086a33544158d3117322c845758baf160d11b643887fb19a64e0c6c0903312910c3e43884a6822721c43fd8e31022602e490784668227044c43887fb1032284418783bf0e6236cc6d5430f822621c43fd8a111cce38c418787271b9614b434b802b017211b46dd8b6288db2d8405c882b08d914b64318d8111150c3e0898a11007a1cc2089c01110e21fec40c8d7d1cce305c27a935b001e11541e2885d0d2e10b41b98a111c6200ac6e480b90b520c3c1fc875b1822477c0b381d1030a1b6429685330bc604dc79380e91d1e044c0538e6501723c2c6dd8b069ccb2b7456f8a7d14720d3c732863e9ccf1fec4388e029c63217c42e845f0d39380e9ad84f52132003a6d9c45508ae003c34e88711b65372605c8b971b7700444158bed00d51b0604488710ff61b0468e81111a5a00f434e885d1cd61dec3db4db38ff63e526d7cbed002136ae5e080109afb1cac5084d3f85fa02340238ab3046e128c86c4c939002335caf1937699070edc62b4c138a0e3afa555c8050d322aaa602c3a123712ffe067813a97d3141c26d918e97ab223418385c51ecd2d969309174968316f454f4ac390ea3ce434e885c954f168c2ce863c953f21dc6024a3b8d461a7c0074a2d8cc617724ffc4e50bbd27a62278451001d26464c881ab00292646aa781ab02c123b643c8daa91d308441a346f191623b4c10386f08e7b220439e487395fa00ac5a292ef162d1ab63d084f88b1707544468c128adb3b6466b886083bf3f1c043402b83be04ac8058b470ff600ac93e806b16762ccc0ef8615166913ee38f913883bf01ac0ef44f381d217b221ac7ff153e2f0213fc7191905077e13f81df06261ffc0158d49002109fe13f81df005613ec279886720662d947ac84e3086913ce0ef802b09e62d1a27dc27f280110d60848f9a84ff077c2c5802b079613a438f80491a7e14fc29d8597007a096e27495150b9644e4386807124a9077e2c5802b007a077c035827f148613a438f91e90a7e14ec2cb88ed0b95077e59f858b15c22c5c01e8b4315fa077c5a3825b054f1e5415341df90ce1fec2c58ae1162e2bf41bb8b3f007a2d0c01586111666077c59b84fb1f322d043c78f13085a01ac72341df8d5a077c015861116661fec01e8b170b1610d43b98d55064a143476185fb1e4a1aac25187b12a2110d65988b3f15c22d0c0158b410f1e10d42b68b3a8d5b00ac3088b330ff6162c5708b1715fa0ddc01e8b43167e08bc5618a01166e3d647ed8f9b07da03a45a084bb06a1184670190928b17162c05b8b368b17162c1e18ac30c1a28b22c5c02b0e423e0459b8a2d0056290c823425b93d22cc208cc6dd010d00ae01588670232096c05b802b0ff6046462a8b3311d255aa1d1cabb26290466516803d023109fe44e8dba82332d0c08c8b31167e00ac3fd825b0b162b0c3088819206635741b983a3162e2bf4733827f11f6367c68b8f728c23219c015458b8056219c08c825b16862cfc01587fb1032) (ReplayFast.packedGroup 6 0x1b344a648fda1de015431e48c799521f32457c6c11c65150606e8cdc8a47148c5a3901d0a82148c44791ef0fcd15062918b4716ba223c5e58bad162a54741fd94451706202c4e18d131a2e0cac2a080bd1b3e3e6478f8bb7203a492471084cb1cb515063f385239796148c5e28bad111e36948394523911e2f2c39b8523176e40ac4bb45238e6e2d745e486e7115e2c5418a8417208220e441d858300e60aec87682b123e605e48fc83f506e6148c216880b216e3a644e68541076e229471248af8eba1cdc55c8a75071a202c85b8e071386132c68b89770a820cac05e924900462e0a2a0c3d107f215045c1865b1075222666588368f0308141c88eed0eef22e445a8935115a470420446b1819e177a27dc0190dc6287a0f6c2b9030a01ca068c6db129a4fe427d88c703da1ff42a880b901a24aec2ee86b10f6a4212068c02b0432209406841ed8ff207b405990668d9b083c10c807302a64212358c6db129a4fe42ab80b91f9623f476645d382ba1914b23886e8a1b4104773449b8a4a04da14cc71f053204ac00886db215e1dcc51b8705078f47243ab435b8e3e350a099c71f10fa45940994299803a0224443423f8db642bc3b993f90e0a3cbc27384dd012223f450f401d81a2007438f80110db608fc38382990112337c5f6429981a2007438f80110db608fc383870509ba139c4878041078e04ac8e8423f88d20072020c6db0e3e1dcc89c401d807a0a645ae823f176e2efc57c801d162a08145e4801105e201044cc86ef09960d6c015833118d62cba198c7ff0bb2363c20c833086b7007448786bc86630c6c1458fbf1d5e0fd437180b10bbd010657c8bb7003a2c545df823f01a20a645ae801117920bc41c48205121e2eb44808921114a489c1298a53045e01040158b2f1b4a0c6c3ff8fbf0662363c419828b1d1a3abc1fa842d08b61b8caa792fb14862b6a198c7ff06b60fe496f833109ca44a21adc31b1f7e584487a80d30bb90a6611f92ff002108fe095890f175a2e0c5df8af9003a2c54068803d1792004411f901d28de428c14c8b5d06b61ffc1d788cf27890d6e57c82f1176e2c541028b2f2b3608bc12688fb068b174c66142998022007458a8781053236a421691aa847f0ddc1c4838f165e2d7456d82038ffe44f207dcacf0ff100765db80d1121e2eb457c8ab9145629d45df823f16ba00743fa8313062a2cbc7a98be3045e0df449489271d76338c638894104061c5472a858f06b62e4c07d834515b503ee1be83bb1aba3e3407d82611cb90d6e27b8313165e0df492884b50fea144c2f2952b0bf6140c0d9895d138a22bc08a83bb003e3e347168bc8803b08fc5ae890f175a2be4668801d15b602247a98be3124e25041a2c03d25f62f2200ec01d01122fb200ec3bb0256007406d8d53237108fe068823f00210cd62ee85d901b2304496e40d1921e2eb45b880d12b19089606d834481a3013448787fd044a31a45c183352066487435883af17de3874081909f1ec243940d4895b0b46476428689e90d5e2224676801926ca034400887310eee345219acb2f009a08946348b830d9a2c544878af9007a52845e4801116ba0bc439b8bbf18d62edc24d833518120d6a635c22f06ee08146ab907e98d3243ca16435b8db61dcc01e87fd06b508965b8890f044a2eb262bcd571339314eadd87b897e714445f94c2989961b9c5b882911fc61e34a304beda03a00aa5eec0290021243e487802b10fa097480e4a1f8ea21d5c2d0855a903f004413f901d00d621f46d2413384fe207c0998815128e34b40158825143d28fe7f787b8826704cc40f95b104fe205450f8887121f21c40084887904a00aa234c773002104ce09985bf08d2243cab1451187de116c22c800e88d3477c02481330b722054ab187f50ffa11a429d8511246600648ef88871cb20d1c33291f688d31fd423491df0032137426d88871cb247dc1a344699782498c4e34133903e04cc36786d91d4e2fb2099c13323be19ac7ae80108267207c61481330d9e1b5c0c180731d4e14f440a8bdd0fe616742d28a3f002104ce40f8bed009247a409986d9103e09fc7e289470caa11a2614c81f185214fc02481330cd21b62614c06f103e15fc9ca86cf235204cc5f6d00317bb20543fe92148d4f024404686b284c7199443e82630bb2488c3534bc18cca21f42ec8c851a5a16046d14b698092096a098c71f09d23e0409885de83b321fc1da8421095612cc0d38c2903b12bc6043834295df1e3c5cc4add965242c458c4a43a0c2033c09b4a2d9b1e477c15b8b6894230eec6de8c5692f32b4c5e449498ffe0c6c7df89488b63272463885b11fa525263ff8e9d21ea31ac0ae8d930c8a42cc00791f51db5233e18d810321a2002c4ad829313164cc49a5888b8b3e1d62438c87d002521be4378c490c8219142cf800e90df056c63745418172150432a939c8a8302e426a87bd08e620241fc883b111e1504aac955a8a831b9c39b87bd07f220fc79e80b908e6202441d888f0ba21d745a385410aee1454b3c829b057621bc58a91f3023645b48fc83731d3218ec216880b076e361457c486f8e6e02e455c8a2b080e0e344588903177e1d7440589c313521bdc61c81e70e711f5e4f4800f2bca08ecb1c46fb82062aac84f8a7b0d2a003a2cbc42106ca0d021a2c345043a33942ef834309c6))) (q (q (ReplayFast.packedGroup 6 0x185c54c8a91152a201408189d717de011c2838bfe9023129440842ff8b86223417f84570d3a003c36a8583153d21be6be8ab8903b036c40e44a586e6010453e84a5151a0e641c0838d14f22a1454083130fae2a643028c29152a207640e821726691f5e402830e894b0dcc0208a7d0fae2a642528a910c4e186c53c8a950df62a141bd8a81139e3a8c85286631d4912960208a7d094a2a141bd83871502003453c44a58fae2a640208a7d094a21bc53c804722a121be0208a7d0726187c5408a951a1621ba252c7d715322014404804114fa141c5558bef0bea29e434a8393094a27a499e8a808faf0dcc0208a7d0bca184c302860f14f22a54548800d008e07547b78a81027e0dec06c8a8501fe24644e889fd24c21f5c2dc8e9293fb010453e80471ede075409f80d9123217624e8d543047226bc0398e511fba25824d7c3012a59246627284db00e6550c222c301047254b207acd2f01a901060208ab501ea337c1c88385072e0e6c5408a85151a29e42228a990c0a183c3058c29152a2a445508ca5180923fe77990c889a7286c04d809d0f2a1f2a222c041156a03d41cd8a79070a2a141c88a8119be0dcc1248e6113fa07a4668435986360d6207ac0f5088a01d403b805100f2013c0298a1b00822ad455882cd8f2a09468da911281eb03d454082511b362a82128c041156a23fc0208ab501ea2a041288cfd19a9094603a807700a201e402780531436026c04b8041156a09441178a8506260b340fe84d288d70c4c21093e881eb010455a82490132027419389191392272c4e68ce31312229407a846b0efa2a144d7888311022a34550931707f220fc32486bf0c4a182c339911514f126be2228041156a26bc4128a891a0e4d524d7c445239e35f248cc041218911160208ab512322a341cb880b135e010455a8919151a0e5c55c8445156209244e489cd19c6229407a877d1bfe0fe498b49af80822ad455c8445156221a46cd930926a924e630b8a94923311145588cc7152a246455080410c2e2ad248cc44515622ae46638a9510d201d403b805100f2013c0298a1b00822ad412480971b36123c4f58a81150a403416580f5045e081447d95ef24d120464ed8aa0888b2ae40208ab5013a11144358811151a0e5c2c88ca113920fe475d8ec910712046028805300ea01dc03c804f088a3e1c0148769904e0f6a222cab900822ad404d809d15421114546886d0ed22a041c8880b13923aec67187cb08d61e34542845310211da602089db156911160208ab500ea01dc0288079009e014c50d809b012e0e5c222891904a21da4696491980822ad41cb88fe8ed32a040208ab5072e0b340fe8aa10626010455a839719420fe4269c3410742557a222c041156a0e5c03a807700a201e402780531436026c04c809d1d1227244e689d11d76338c45282050f963b1c235931709061e3c1fd8769088a24e44d7404180822a442698a9512322ae413f8615154128464158a8892a30224805491989a604ac67644d389a6354c55048f9953a09fc67244d38d6a0104548824911f2134c0268a11113a21fc68e48f99502246435a824900820134548807500ee014403c804f00a6286c01e8ab10136182454c94a1151a254454282a718d611ac55c8aa511f2219c6018d071e2e2a224a8d09f1c3a06a4830491980822a44269c62314f10d6e30c8a948083010455c886701723e1c6a98aa1007a2ac404d8099013a0d6c3c68011182e308433984d3152a192c4a8875b1072410c0388bf70eaa0f7493944d380822ae41ad878d182e10b400888670ff6026c03c807700ea014c02780510c224c7428b8d9f10320b2c5468a8107f20dcca10435b80822ae44338d53154201d403b805100f2013c0298a1b007a2ac41249113136e34cc724835b1caa2a148198a791a3a134c48c80f486b718441ad8a950c022a62020c249108636045528299008200426c0c07500ee014403c804f00a6286c01e8ab10f2a444c4db8d331d2e09243738d81150203d44128e6d07122a243ad8d8b151936060448d7d904a2a226acc82107b5354e13f8ab910fa09746764d2d845e2a12676c823153911ae03a807700a201e402780531436026c04b837708d533964118ab899bf0e441c28a8106262a1266ac3f908424c5c5464cd186e60e5c1a084211519273e30d8627139d329698f86630801276e30b86210c4a182c54a8a9119a229e24e8c9d11015231e463880a93a33294166423fa15e276c4e887730e0a4fe411f857328fa363ca7649db93b6337a668d3811531332e43e920e994721f42d44ca1901633fc98b4c8989b6177a614c6130c0a273e54a80db14f126b62658e7890df49446ee4469860201ca057c15510dd007600e80af08d1207e9308d0900e511a64e7881f103211a45c18b71003a0f0c4d649cf88d21ff4a3a481f90fa3222234cc89103e273c5db8469003a32243288c29129a0042614c20f04323e4a4e7cc892aea194437380112232521ca5c90ef2ab2003c5c98c290eb629fc4e74c8999123ea400e4c89991202dc00e4c89803a2eb489880af16e131fe4378559159d1a6634c800e8bff553c2ff494d8db6253242ec85f10ba115434e43c79006380a13dc27b078d31be5a78ca1164131b6442900093fb0c4c73089fd21a131a626d8df10bbd290e0ae83f4926b2b3c1fa46cd8db6) (ReplayFast.packedGroup 6 0x129404d809909222ae41af842d090625044938e1b21522a245408d4d01dd124600d8a8d008229f438e807900ee01d4029804f00a224e454091b10db635621afc8750fd21a745098491048d006e17e801b152a010453e871d111a0c1c695877d1976210200dc2fd008229f438e82cd012e01e403b807500a6013c02886051532186c30f8a9114f2286c00d8a8d06be3034540893910022ae249cc2cd0452025c5428bd508723b944a0401b860e006c174c2e105d10bf6550893915420bf45468ac31572010453e871d012e2a143058a99100220442178a8918a2010453e86210c4a2a4453c84e917d21ac217ec88305f921be2748f60892307a438342fd808229f438e877d21c63c5478642cd8922276c17e8a910c4e29e430d8a9500ea01dc0288079009e014c50d8ab3153221bc55081d5059a1a5c66785331f9250fc08085bd001d0b360208a7d077a075455c82cd15620c1c9628cbb0cc645fa248c2fd1522189c53c807500ee014403c804f00a6286c5598a9910de2a842488097150a129404d809d17f62ac46148a8d03aa14cc4e88ab88a6721e42994c29812e2a14216843926262ae25fdc42d008229f42c58a8d087210bc55c80ef15112f5604b8a85094a026c04c843909052ace17e860f1521277e36085e109d6138c6d18f3e90df0bf43108a9085fb0bf45544251894a09422e0c75d236d0bf643785c1151a12441af8aa115862ae40208a7d15661ca404b8a85094a026c04c89cd114a120c98b842d085e0fe45448617152a2f54312860b14f22a640238be9192634fc17e87ad05ca0edc4ef4bd598a213a492e85df0fee1b7405883f09587025c5618a8486bf2a3404b8a8506be2ae4561c43910210d7e559888100f201dc03a8053009e01440778a8908620d7a077c87515863ce43d580ee95672a34558899f012e2a14252809b013a2044405842f087227245448ab91d7621ac3e5878d1c612a9608c85e0933f2ac45468097150a129404d809d1022202c216842f139227345448ebb114a1f2c3e693170f1a1e3c3ad83f9155a350414593551b1e20fa2e0c491094a026c04e85c11512267c558880b13923aec3e5878d0f2a2ae42268eac933f1704544804114fa1dbc53c84111106331c6948c1a8edf0c1c55245c1933e1dbc65d84250b81267e441886d15620b3455c45c1808229f44cf8ab10e520c1c66d85c0933f129440589c91d76444c3ca882b1f0d1dbe0208a7d013602744128ab910da20e43ad886f13923aec3b787cd15611dbe4368729060e1dbc6bf8ed9095d1246248899f142328447c3499f892235f2269c047077a07547b7922f036606c45b2830104451246269842d008229f403c807700ea014c027805109222a5430b86050c36187c5508a99152229e44008a1b15720b3455887290b8a267c2f7939f13b51246269842d0922276e5468811812e2a1425289da892301d403b805100f2013c0298a1b09a61fd404b8809008229f4224844b089a003c55c8807059a2ac41838ab31542223434a85bd0d9e12449cf866314f237743138a91102235bc3948bd5021a322c1384ab3808229f418386210c4a2a4453c8aa5877a2aca269c4a5013601e403b807500a60264027805109a6286c4e782cd15622a944a08483151a2fec6638a9497f7026404d84a5154a25042418a8d0c2e0c745504aa5894a33ea166c4a5059927f620887f501462fec41c49dba54a33fc9bf44d389a6025c54289cf08722a34252804114fa026c03c807700ea014c027809d00a22a5430b861f154229e42c58a1b156227463ca8cab1015134e04b8a85139e10e454684a500f201dc03a8053009e01446638ab11016272475d84d2939f2ae44008a990c1618143078aa1152a2a446858919a5be37ea408c72325411bee0a88072863b1fd44428411128e2fec41d409790222a643028a950df60c7454680971502129404d809910de2734452931709060fe41fd842d1512199441f831b07de0fc446dc2b1062121be252880a90231bec18e8a8d012e1294402881114f2187c3138a951522437c555800f10de2a2418d845919fa4c5c1fc915922a521be37d831d151a025c54084a507f64c5c4a0891b12320caa408c6fb22f62a7484f869719c91bee18e804114fa2a8431286210c1629e45488eeb15310d7e41483da863b204406a8097139e0c74550860b0c422a648e18a90863b025c06a89cf008229f418e835f1ede2a4430786fb15310c7604b80d5139e0c740208a7d10de236c54c49cf94f2187c3138a951522136c7b08c6891b7040c84f936514f6409a437c04114fa0e9430986050c1e29e454a8a9103aa03d4930866319765792408c04114fa0e944088aa110de236c54c86130c0a183c53c8a95152219944fe48db808229f4402836b06d22fac085823b204e5172437c44708a621ba408c04114fa182c54c955f023f040c95994b5213e168c4f44097808229f425280970132204453c86250c3e189c3098aa1152a2a4454c8aab100a437c007933d047610b44f48cc1151a03a49bf894111b6047c48cc0bd22a52046189804114fa204454c860b0c0a2a8440e8a949023010453e839f0fae2a844ed8621123112960208a7d06e612945508811151a0e641c08a79150a182c3108a99123333c45484811894a2a841b9804114fa2044540839306f629e4542860b0c42)) (q (ReplayFast.packedGroup 6 0x29541eb8373213e2fbc283850901aa43440da82ca838b026c52a81030406003c165831f1c1a4d9416981c4859727a404a8a491cc20d6a085c035006e28d40858a3907363c62085ca35021628f41c983d68217042c04d8a55100a00d401b86250c4e297452690df26923c641cc8a4882170e7c189809b14aa20141b5933d17d6042c00781090a1618942fa869514b9080e18782cb147a080c538809b14aa124452e86170c4a294451a938109a718845264491910a0c3e524820314e20c3c520838109210c3e04d8a55100a29241658a3d040629c401a80371e320dcc1cc8397146a28e4187937b14ba185c52842cb840629c41658a49071a0f5a165c2cb10da29d2165c20314e20b2c52484d307260dec1c88a35148228e41018a71013629544428a5d0c42293408fcbef023e141c06a44d385962924269888314d9134e1018a71094b00d401b879521c2202a248c20307b729c41ebc80b077327241afcc7122f10b2e1018037006a29c41c68f188407026c52a80350062080c530886714ea0b2c01e8a6d1a4a269443f887d120224b45248a5d27420bb451c8a41016e0eb45288c750c2a2932165c2cb1479080e101886714e9080e1658a3d040628e401a8031006e00f443f8a6d14921e541c48717191e38b2165c867011229d44128a448407026c1848a5483f3430c10c8d8e8137080c52c8035006600dc04d8a7103f233ac2f641f98d0a19d400e827f14b9026e1018a590bca00cc01b81f914a2183c3058613149a297451a9179133a268c68988cd0bda1a1453a809b14c20b2c37584cb19690b2e3ad92ec8137026c274825124b9080e1018a710596182c52e42cb840629c4165820314e202e453a85e5006a00dc1af8a6d0f2a1c5c0fc899d18e2294468989c9227657f44d58a610996292437585911d122094952875b147228f45228d3714810d7e1018a7111023bd43028a5086b70e3451e42038406097643e825c840702e453a820312e631c4166803d14d90b3601a80372b05080e05c8a7514ba19f401980370bd9026e10182cd147a026c538835b14ba332c008435b806e00d41018715134623341668a3d013629c401985ed0c1a19d451a8a5907760f5a101c09b14e21c7c1ad820314b90d6e04d8a7105fb09fc48742cd813629c401a8033006e1c544d189a5119a240406f872b0406297413f8a7510fa097452c86850bd9080e3048a4c81bf298401a803114724e848b0838f1446292451a82031481026e2f28035006600dc4048c9914b20b3451e860f0c0a182c3098a4d14a2297451a809b0e2a268c63888cd139217b4339868514ea037c2e28729273e417206fc8090e5e3a2452481d510f20ef42698b65060223b204dc613146a1814528860f149a0b3451e871b0e4613a404d80de859b20242f28035006600dc30786050c16184c5268a5114ba28d41668715134631c446689c90bda19cc17e872f147217149cf859114910bf606d8e23103a011c1db81cb24a20c4c747813a859b18145288613146a183c52684e917c9037e06f87230597183c52640df94da202451c8735072213a4305861314ba28d433380df0e16094636f86dd0d61037e01b877514d235d46df409b83fa026c5f28a3c813728e401a8031072235da04cd01b16e901e60a980ba80ef11841f883ef00ea3e0c0ab86e1029a30443a7883910963efa03ac2930516055c0a6854f00e5014e046808f0a2211ba028c76d110620e401e8411168a1ef464d882b0081013e394920880832e7401e8b9e8037006c55a804114fa014403a8a9d01ca004432d8fe9009e29e42b28c670bfa4b7c4189067066a3b8c067404f809e2a6400d8ab500ea2a7402880111fd221f40294075809e2a6400d8ab500ea29e44118ab904fe014a03acce500362ad40208a7d0ff62872029c60d154101460278a95153201443008aa080a3006c55a812b11f1013e03a807700a201e4027805300362ad40208a7d0132026c546825107720f0c1d68a8114f22a1405b8a950256031454e80df06b62a2455088710ed1094600d8ab5008229f405b825115422a54165861515210b2e00d8ab5008231d453e425184a2006c43e8ab484a3006c7418ab48137010453e801b156a0efc3fe8cbe812f02e4727866b1c51006e1668229094a0144029807500ee01e4027880b139231c404d83db003637bc554401b894a202c00d8ab101361f9c4e688a5157209445468811085a0b34252931707f23c3c04b8c7d048e0fbc3fa903684a32ae4028805300ea01dc03c804f059a08a42528877089a286c61c878d139e217a04dc4a51016270460182cd0452025c542809b1512280c508409b81362a3400d8ab1013b10447cf409b80a2014c03a807700f2013c25282cd0452286c61c878d012e31f400d8ab11016273445289c118062a1470d931710222a241fc842d0eda350200dc4a500a2014c03a807700f2013c00d82cb101627246388ebb013602743e6875b0eba2ab455482510f1a1ef41668229012e349455c8c7d0ea21fcc37194c110be21b4435899e80370b3404b84a500362ac417e835f155a1b6c40589c91d76444c3c68c7d0ea10d7e00d8ab100ea01dc0288079009e014c50d82cd0452026c04e878f13e230ca17ec75b00362ac4252809b013a231a077c78f236d006e3be801b151a0bf40208a7d0e3a0b341148097150a) (q (ReplayFast.packedGroup 6 0x6c45b407f8062006c03f435380362262135c01b1171017e00d805e84bb006c45a421f803630ea109c01b1161083e00d8bfc80f3097403c40af8cb653b42f9906680f31ff41358079271600443fd801d110e1ff413580af06a501e600883d70ffa09ac3fa87f30ee6253410992bb09e227bc47e855100e6083c06e821500f2054c1b19084841f1ff413583d70ee61fcc10992bb13de23f42a884f1129a083c03987fb043e0f6cae7815524e22132109c3d70ee625343fd87f5043208741568213057230bc52183db8d7a00aa1ebc7fd04d61fcc01e80110cb657f488c8e270c8a1dec18843b980560394774803d15f613842fe958686bf1fec00e88870ff600743ff835f12fe02be20d87f512c602ba1afc7ff0ff600741af897f007a1fcc00889631822389a1afc7ff0ff600743fe897f04d600442a88353a65601ca107c7f50d9a086410783630c7601cc06980ba8693169c359430f94fe15d427d430d98060912185c417238a3b9a17ccbc7177a2bdc5e58b2d0f2a08bc2218e4c85a302e4210886d0a19042e085803683df07240808138806b21dc43d803481bf26442fd4037861e037c00683b3101210840f780b9193600dc0e782d1025a048464c82f92a5617dc1a084f715360d4c24b8a2f1eda0c3217cc75f0a0e17bc7d980cc85a3326c21083491aca35e41a98fb324a254ac5178e59185e110201bcc9b061e00341d98809006e35e4a95844105a219841b5403799360c3c210803701be00341d9880901ae0b44a95834106a60be441f836b0c7a0aecb3c42f988420ecca958341189a0acc10884a9019a10b42838d010bed0b4664d84210766110451d836b18220b44626863505f24f1c25441ef88420c3c9c0800d06be00341879381077200dc18581ef08420c3c00683b3101235e41a0812d02420f5c28493312006166429b87010e5d0f5e0f783b31af2048421083410392073c006830f27020ee406f86af0bee3b9c27b8507092e03340f591f9061b16c440541ef83de00341d98203105e0dac1879381077225da0f7c00d061e4e041dc8421006e0ecc404883f061635e41a080d70ce201c42bd857f0aea0c341eb81ef019a1b7411043d79f9a25da186c5090a6a14dc09193310e5e0854b178fe501990c2e3fb87f5062a0c5c928952b0a0e17ec08086af150e1e44ae9420388420c2c101830c877310841d9886d06be3b9c41c81cf04050e6e06d82cd13fe4c7a1b5c4212c22439c20f435f91063af420f8ee686b73194845430f82160c3c20e82cd179d0c3e085830f179d0d564158b46861f036c0d289ff2709042e442810a85a311247b682d109510b360d293dc8217108400683b303aa0b3201bc42102164f7458e8617006e2c8a085c10b062a3c6a085c0b9165e042c18a8a08821710843dd835481bf037c1c2830f021610841aacb2327ba303a1a9ccdd2bc10c3e01b810b81be0e140d28b1d001a0ecc210810b1646075444282cd9b360b32085c6b501be0e140068315249a1744187909a81bf003406f831515c2042c57c80b910562baa187c0b9076610844368ee7107250a40e7928d06c9042e006810a859b20e4101c4b3056e0c2a0d2d25101b63222085c3152875037e006897b15ce185c01b8aec81371a5434c403783aa00341d9888511fe165a01ad43f001d00ce4358cf30cca37ec82b85d91c8240a4215403194ca00dc8bc89a5120200c401980df22f226944968037006a0dcc1d68cac806b026c52a80370ffa080c40c40338136295401b87fd040628f42ed8037147a45e44d28203147200cc68e8a408067080c04d8a55006e423451a892d006a00cc3a04031934a24b448080370406026c52a80350062350c74187190e420dcc5368a39195a38b41d48a48806f29c40858a75059a069401b42d381da335a0d2c09b14aa080c1698a690172209c52c4037806e28d4538810b14ea02e452c809b14aa29241ed8381071a290451e831f08ba20ac522403794e2189452e809b14aa29c40858a75059a4ac4538810b14ea0b3404d8a55100210b401b8a4108ca118c66b8c01001d00de53880370c4a297201bc03314e2080c0858a75059a069401a8353125231c404d8a55100200dc34b871301d50b4e40087a505a5069608a838707260e641cd8a41147a292451c92b903490b360858a75013629541dc82cd146a5264524880b070e18945208d6314b90b360858a750772026c52a82cd1472202c1c88397070a28f45248e4b14810b361668a4d006a00dc707809b14aa042c53a88010406202c1b9830f1482040c9b585f919e229ec66b430f90164a941bd8a49001a28f2166c10b14ea080c04d8a550c4229749b58a4107ae29b404d8a55021629d44008203006a00dc1c08a49059a36fc38b8a690f1a0b4e6aa8ed910bd0b360858a750406026c52a8035006626944968355085a18847c48a5c821700d4019810b14820b4c53682cd094a26941bd8381070a0e1c4968a3d149228e451a8ecf001a291452695930c362942169c10b14820b4c51a838707ad0b4e0858a4105a629741eb837b07020e1451e8a491472003426942d382162904101803500660d7c49489c91d9e2914405837306f60e041c28a3d149228e42058ccc85971a5484f41c5900a0eac4eb410b813629540858035006e0b2c526862114ba427c5558695038a3c62165c10b0136) (ReplayFast.packedGroup 6 0x202435a810516ea004480592ff008200f40448b4f160e08145cc95030f2a2c848d6831b0eb60eb4566862316c6099419884cb09ca1bbc96f898f107e32c46c789b1085a3a321d6c07906363efc01e92ff243a0ebc39883310a62321c49e959e84cb1ad433990091d3a2f5c3718010820b007440480410252099459086b515d6402c0828b4f2a062e620c1c03d10fe0ed4210820324ca060c7734105901221fc0824265a4f209945b1926d003a04a403c83af1a4220844678b9a84cb174435a812900f2144c30c8acd2942099214cc8ad083904a6098807905322dd41e58b07081e31549148b63159a12ec5ce8b990a322e5413f8129003a20645c28795077e0eb46a58b2113ca588a28cc079081e24e225dc0791e46103e14c8b7510fa02dc5ca8b850c1a2b341e1860900f21d4c5b143cb85322dd405b83cb10fa2e1403c8cf90a322d8a1e5c0790bb50c2628b801085330c2456680791b322d8c14c8309159a01e443e9228861301e430e861916c62e543958fc4854f130c4a54131881e04c443f8b4e853318545ca4131881e04c4433801c82632544207887d172a2024020884300f22c1c1e5830915d612ec0988b6318f226f4452910b005631445cc82a716423a7436e8109273104c61848131053112ee40490e900810f2e5cc8843081e21f45c28b07172a00f440480410f2a12ec57582f1054e312c5908b6305320f2c5b444bb881e21f45c28b9500f2183441a8acc881f103c40487e0881f103c13f8b9509762d8c00883ed0c122e1225dc0792125103e03c840f173a343403c840f173a1c6440b83c1159a11cc6378b991b5a2bac5b18a011a862e12207c0791a32103c03c8dad0c22408400e84bb20151846308829889772c1c03c8dad15d62b341c78b9922ee2c84117880916c625345008b851eb23e6c27180e91ad20d4425d8b9a881f2024207801c929b2e7c4a68079204125365b18f5116e9252e2858fcc881f3484082cb9f002235446c58583081e111c590842d0eb6022458380fd25fe2e5c46181048fc32e7c008894d172a252c590895b1b4a2dd430c87e092b72e7c4a6894b16422e540088079201600747888b85206618345664085969e0fec57580850a552536008827f00262fb24a5cb9f002231945838b4f06ea01045078b9501fa252c5cb8da511862bac10282f1129a0fe4202840710721d6c376898f1332344c60188a5136a371c90c84d31d8d2536178820500f226cc00e8baf1731252e5cf801101fa2e5c5ca8b4f18ca2c1c03c8041201600745cc8baf15d624e69148c551ac103f67cc80fc9263436c567491592622f0c05c8f008a5b02e413189f507de2454296493190da20ec41c8f5d02fa24b422689f90e7e3162496c0b91bbe2e7a494c18708520d0a487d265197a3d72479c41d11e608d2486ccbb253523fe65d93c2908343c442048fd92b2107247cc1b51d65002e06a810900150a9615285fc91db1e343ca8c17003910d621a944891271d745a9463780f235740d2863683b301e443f902103b104ce91a86ae826302dc01e813304b604c402444f580f209fc7238867007a224c66984f4874701e41d18d0e918f03541b841f98e4607e2437c723217e07e64378cdd03f122d606d8d8f106622d2460c6dd2b3e256a45ed23b0cda17720ecc1d91a6a0adc6c748b9841a533245bc313180922d61db93789163021c2ee489b905e447c6084899907e0afc6c74895a8224e1a449c07900aa003ca6584a6826304c412d4887894604da352c4630d4921d611c9638902306dc38547ff8e36430a3fecc9f107219b465d47fb836627123f4c6e30ead1eee58391f916711e4636e86df01991e261cf86170c0a187c5d38b8d0fae2b523c0c091074a27a44c0477795a2184c5c4477598fa09c23b4cbc3161e0dec5944721979630e45df45e98d1e18f42ca86d086bf03ac989817f8f621ebc0bf4357a01a2bdc1ab8b2c84c721b422689fc80f300f43fd87fd00f2098c804835f003a1ffc008900b104602245cc8b85160e2e743ca872125fe2d3c4f28f8513c2249c7248d6d0bd2349a390c0790ff6007441187fd170a098c8d0860116e91c4e203912e81fb411439080fc8de319b46c78cbb0f1220e2131cbdd0ff6007413180791eae1bc4389807906be1fec00e87fd0ffe20243b48b4f170a279443e80410eea2c1c1538aeb1d562b344b883f9194600423bac7fb003a01e443e835a8ed31fec3a0c82300391c7e12393408e2f124410947138ffa01e43fd801d137e1fec00e807904c63d5c3fd801d00f2180c56446f180f21fec4a5801c8d9b0f6c1094263807a098a359d2610d3325d403942638d32454c43e8bc10cca20dc41d8e9b04c51a668a9887d0cca48cc63088368037006c3c0468580361dda236c01b0de100c6018801b08d919d600d80311cd1199e00d80311cb90a8600d82a08c9f006c6fa463f80363b4a001c01b000518ee01891048c6b00c400d8c2a8bfb00c448645f38036417a2f7c01b259516c6018801b184d008e00d80310045166600d864e8b2f006c018863e8aff006c01892768acb006c018889a887f006c018843e8a1b006c018893089c3006c0189192833f006c0cf44d38062416a259c0310036405a252c0311129001e0188006892300c444944418062006c5fc441d8062006c46043db803600c445e43d78062)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7f43ad8763107e19246c7823908da071c9488916838f282c3b183531266234c1fc87f70dc6029c5b08b370812093c07c81c71da20fba127c67b03221afc3e2863a8473101c2018b4d166e071c47f41a9963e0dec0bb8b891012177c05e81f303521fcc3fb823919322e149688fbf0dc61ac211cc047231e1cec73941a9963e0dec0bb8b890bbe02f40f980470bb23d840d4853f0e7615ec03985cb044b0c0c023837b1016433c4e189c107f2345c601832d03fa2adc1398b4d04520bb45c987851bfd07ce57481c9840a33120d4c5df017a2c7c1bd81771712045428981a90e522ba45c5822f040a355c6358c7b11f624944ce82c5049e22cc1a88e55003e066c2c782988353177c05e85d9163e0dec0bb8b891012202c86789c31392345c75d832d03fa08145748c99170a363c0d4877b25a106a664c8b85008e0fe45c78327035220e40e48acf01662cdc0f983fb169907260239557038e0afc13482d1035658341f941ab834606ac09e41c785164b420d4cb8507f21fe4403883918b621b45a683fb166e421c968417789d2177c7b080bd04a2202c4e18d1719ba4f52013c17715d2071c5a6839710122f6c5e68a77039229cc40589c31a2e08942ef8f610bb202f40138b8919ba06a46c7422582ee2ba40e38b4d072e20245ed8bcd14ee0724539880b1386344c26584e91c6a2e220e4cea3234a08940d280db237252fc52d85df031208442728072838f20245e68a7717b6071c1cd8a72838f071c5c4880902ee2f345748391101641644e141c7901229dc1d3817715d22f345ed84e9217e08942ef8f6114e602f41c8880b1386345c66e8d8f1c0223049ea41a99c02033c36e93d4804f16444e18d17072e202453b8bcd017a036c0138a7282ef2f6c289880914ee2f341d5804703521ca45c78b8b02ee0634b0680ff23ba04f409d82290472072406d80cf169a29cc25a838d18723c643cb879911fa140a0bbc1c710122f342ef81c717b606a43918729056605dc4048bcd14ee0aac02383ab0bb2363c19884450d610cc65c2816113ce4baa155c0db170a011c0ed8bf1132217643368d8f0556567c4138b8d0ef61b8454985370a0a48f4a9b800e85a30b9c17b82b7001e14147dc85ab0b2a166c3e6875525f90aae1d58239041609bcb1c90f9056e13ec74887e6838f2f6c0d48729171e1c8c5c482b302ee202453b804707562f3426584e509b601cc0e380db019e29cc11c820b04de26bc15582b7169a13ec1c690b71719071e1d5813b241a1114acf41a9856620245e68a7717b606a40e342b3901229dc5ed8bcd01b24adc0c141c7808e0eac12b800f04760acc03984e50a7e15ec2ec41a9901229dc5ed804707562f34b0680ff23ba04f409d8b8b045208e40e480db019e2d3453984db071a305429d4177901229dc5ed804707562f340bb8c99038e095c0d4800f01fe2fc212bc0470756095c039873b09b60acc11c959f17fd0ace13a82b304ed095e27285b50a7d071e11d827705ee4e2c03941a990122f6c64c8bcd14ee05dc02383ab0352003c12b81da83532f6c4048a770756011c64c81a901722f340e482d08353400c1b18055035204f20bbc65d01b2060c0bb81c70c8242cc02a42d1808e0eac32d8eb520ce57f4896888f09ca136c66d8073019e21d441f418387563e8a094c129169e0ecc2108203083e07547734129973a2bac0208b9f172e2dd417883971016270c4e489cd1a263aec4528183172a04a45d0826507f2109c20b937524862ce4217875b1642200c7404265972a283c41d88390b52361c3ad8b9b05760ac470a8ec71b721d843c981790f1a011459c83c712ce193c5258b2082532bac0208b9f072e0bc4094882108fe2e6c1fc85a8830701045cf81318c2e2dd2094c473064e10b44f2836108661eec18983a1082e148204cc031209502163ae958f17310106008803d173a04a45758183169e0bc4020827f172a219c0988b970132145c6d28d9f160e00ac1fc82050712021498c8acd085e40cc5904099807a2e740948aeb03062d3c178804104fe2e544338131013220e441d8ee70ef6061c1328b0701121d2c7d7802b16420eec2178acd226e2504493927484cb01044338099107609fc773817d02ce20e43ad8b75007a2e740948aeb03062d3c1788131172e01e45078205071207641fd84050056348c59082651d2e34cc48d9143213a171c34242658082219c04c883b04fe3b9c0be8183169e01e40988b97007a2e745ca812915d60bc441c875b040a0e240ec83fb0056348c590840502ce283c4a089b71b8e385476384d30f322e620eccdf9128226dc740409987f200f45ce812915d6060c5a782f102622e6404c8b07011200ac5199019164102660988b970082219c13f8b9907f200f45ce8183169e04a4575820503b22c84819809883b30e241788c91263210b44764183808209fc5ca8183263a0fb4364418382522bac0988b97008200f40c18b07040a09fc4338b9d00f22e6c74f898f1332310449081d9227a2b341c7832907f220e441d8a2d07522c84a248b9883b30104433803d04fe04c40ec83f910723cf477341d982622e5c01e8b9d025201040c18b0715d62e6c74f899912420814433832906ee431c590418384fe34e40ec818305a1041603c8814808301045ca801d002221c48054041803a04a45758131172e) (ReplayFast.packedGroup 6 0x2b7c17882fd07762bec1b98079040a007c58b83fb03b21d6c24c401f8dce13b443383c3007a007c3988104803f2c7401e8b2b07862b7c1dd8afb040a13b4433812b05fa387c1e08b1905e20dcc591811513f6144c593822b02d61bbc30089971332344c58f896f120226d43ec85d504a61e34063801f0f9241d44558765043d05ae10282f1099e135427d88fb127e094c00f88a9115a124476580c3123a247c60391d504ba05ac0e0840702e913ee26a84cf1a26330c8ea82a684570814115922711f6344c68b8e130dd913b60958fde81a301e440a8fc509da196c06844ed964201e47548f54877342f42ee85d9019e036427586df261d03462ee80b907860eec1b98079007a0044633889b07f213c4067893d0772034468d8a4e89c313ac45744bb93ba443a250c92d25a64b3a1eec46108be003c3d5876d094230042cf83dd0ea912863b687f30ea20f761ee8838893b200443d8f39194d0c2e97a80b90a3a105c18a8dff1dce362418594cf076e28ba24bc6ff0d6d122e4e688a51382300c21b8191090111b63e08031032711fc0c98484888b353c3e3443f80822e7c213c61f16e9107e10f9650881f1e449be44098702270c68b832b139a22944e08c0311765854485825d01522342201cf9900210fb622a8457001e12248ef8a9e87974b7c8738eef215d0efe1de8f42876b50f46c343af860e579a0b4c16900390eb6054834e8397003c34a8ff681ff072c07f813c82d3208c0204147815605a40a34345868a1bba1d4c15707e10e6e8fb8944871f05bc1c4c04500be25aa1bbc0790ea50dae62b8e5486c71be43fc433182b2458a17cc99d136a1c3c71791bb094a255a176c1e904810ace40095b2855705ec4c842a78186031c38b40d18ee60342099d2ff200231b409982a7105e3ef49bd836a854f04cc0bc8421263a351c824427187664a1a0f7c2f9168905e6210931d18da400497f8cc7062a04e40f793bf1b1e0a2c746817909261f7c6bc41ef862a40043b98c110ef23fec06e8ddd0926046c51791f88273196cb08815518fe4732099cc6d25fe331c7de808f27fd048698e9048811f400498e8c6d25fe226c04782b303de363c336865b106604cc09086bd23c65202099c28b297a421c50f923d0aaa04cc2fa87f518a5023e800889b263a31b497f808f277e10446c7866d0cb6071c1458271159e033c25183ef092e124c09c427189b6141c37082d10bbe2a4c09986cb0a6d023e047931d0556122a0f7d00111364c7463692ff107e17749df83f9091a127405e81211fda1af44394121877a0acc80092ff024220fc2ec85dd094232ec26f84eb0ae6033c3ab93f903e21cb41384121877a0acc155931d18da400497f866f1b1e19b40e38833060207bc2eb80cf05a20a9c00786af282a54dcaf2923d024217da153c1011cee06d415385f685a3142c7a641ef86020ef42ef81ef02c60b4427184bd097e2fbc3ab93f90e5a1dd2168c4a3143e02ec14287f5001e2a1c2fc42b38db61b8437180cf117a1ac2047c3d1055631b415983bd008e023c60882ed038e0b44370813b819e128c09d42edac22342465d42d18cda071c54982c50bbe04ec26d84a2858b033c2838a2885674c7463686bc811f036404742ab8cb644b4a5c96110aa232ea0b2c665030a0af434c414b8296009c33288090556059475080d92c22336c40589c31a26460c6e7860f16d62d9c85b8b6c8557009c332883e85332edc5e290b71791059601386650bb21d6c0a584cb02ca304406c8c630eed059626d85810996009c15588810eb6052c79e82990f16033c15882b30fce033c33288091d222b3c0b284ed0a222a9c2f4812d193214f2159c4db099637ec33285b90d8e268431e82b31d222b3c0b242b39016270c68986eb28b10aae642802685331ddc56b90b7171a184c56a414b804e325405e814b07f206148958e8b084e106414c860f29a62dc214cd0cf1609052e0138665101244ac2ec8ea102961bf441f424f9c76202a11cc66f19b5089633786b103e719b46c7865b25be059474841db89d209449cd41c98dde132c35841c78cda363c32d828909f5069e1c881c8804f009c30581a7035302e470c41a79012009c30591a121a905de85b8ba8811f0ef474340378756567c1b64027901229dc5e68bdb004e023c53981a5006e036c2ef84e909ca05da0cdc047076e434c64141779712036c2ef84cb1b460d1ca2881fd183a4eaa047c115163e0dec0bb808f15d22e240f98b8b045e066a047c1a9163e0dec0bb8b89038e202c4e18d130996011c08a808f0bba2e2c377819b03fa08a46c781a7077a27ca0e3c0bd011d066e1bd880b1382300c4e48c710e2a30e41a68351059e163c0cd8de311ae10720d3cb4d09b62c7c1bd880b1382273460188a5034e1a4407493a51ada39fc21681c6834f2d3403681b903b6069c0d18dc5038f2cdc56791bc811f2c7c08a8b8706f605dc0e384e5011e089403980d90cde1772047cb8706f605dc5c48115038e011c27284cb14162e3c879808f0b0e202c86789c313820fe46898d171122300c95f86eb03fa1d6c3b18d47107e2e1433785d71b1e547c11c80e908da087c1a9834f09c224cc21f8408838f136c27284cb17120dec50588090e5232645c78b85216e202c8678b8d138627044e589cd07f2344c68b88911806262445292bf0dd6)) (q (ReplayFast.packedGroup 6 0x7360e68309012e074c2d382d70d4e1ee216bc31d0612074c04b809b05ae0bd4257431d8612074c36280a320910c260e9809710f2216c34e82d70f622e6c18484af0d8a20ea184c4112615074e0e98ba1012e073443c824b101a1f9c131851a849700a49c141d3910a074c4a38d2083a701045cf824b160e22140e981c907220e4c5758acd03aa0c2436941d3863a074c608908a863b1d6c44281cd173a025c3c689c91d7611143358c111fad073604b81cd0fa21f4c446878319b632ec33581d3095e1b540dac2e3036a169c00741cd80822e7c0e68b630b8a223418e92a7159a331c213431d80822e7c0e68b63111a025c3328d8716ea108c182861f0c0a2b345c281d50ece0c7425741cd80822e7c1b089eb039a01042898733111a20f448685c30fe2127c8bf41cd80822e7c0e6858b05ff189c56641cd911a0ddc41e8411121a0c1c04b82e306a6073419f848705fe06d4238437780822e7c1b0c6650c362dd20e6c09705c607343d3800f0f5625da1a9c88d091e111c93d433f911a2424486431d85c6026a04bc097110a00a418c831d10ba25da18cc0290fcd01d6148828b00ea003c2a592370df50b364428cbb1b2e12ac0e98468812f01045cf824b160e025c1bd8b2108a60b32184c8850cca19ac6c38669084638a204bc885012e2e8417a85a921150bd6208904885c3112471b409785c210b443c845308ae115434e8b21001e00a450a8b9b170a2e6417a8b9d086a2bac04b85b90b6e2d8c65d86031bf62dd204bc879142a2e1418486651b0e19a45ba86070846025c566430988aa1a7443c91fb0da90bd643c85bd16821fbc1da87db2c1d0b86244849510764aac41c42cd888e4122125c421059a2e846fd824a859b00a4845424b96ea01045cf861704962e52164c66300e21acc2ec85730fd10aae2df92a684ff3064458427b867e1772135c041173e0e5c1c0839915d62c8456683131039092e0208b9f0c0a186c30f8b8516c6092c566425b8c1e2d8a0cdc00d03363a8a129c7230436103c8508c0c849735ac08541e580822e7c31086170c4a2d8c5ba82cd1599070e3128acc831f1c8c82a418387de05261fb841b132103b618d82dd05c2364c1f782ab06e102ae435880301e62a2a054c3d108e602a41b08ba1085e2c84401824b00822e7c1c683fb139a229407687e71cf62e54055848505e22bac3108b63172a01045cf80270c4a3bac56640bf8c422d8a055c0a900822e7c12589c31a2e0f442398361174210bc59088030fce39ec5ca8dc103fa02ac5b180bf0a56019c2748130817f092c4e183d108e602a41b08ba1085e2c8440187e71cf62e540e18acd037201045cf838d07f6345c19580bd030502ae0208621173d02a60208b9f0496270c68b8dc103fa0e341fd832b139a22944e08c03139231c44738d1301da0f4445d848108fe40f457582eb10521f9c0548b970db642bc3b980670e462e645b180ab04f60f62055c16d031e02ac0a488e311be0f5c01884f8815306e40b683fb141e07fc05481e507b2063c055814911c2238c46e800706a618fc26686ea815301045cf80bd071a283c4838905120609ac31f86eb099a13440038b63015202fc6f48acd03062c82076cb9d07a203b2125c0411d122e7a076cb3901da20945ca8ba1110210c43f340ed84a601045cf838d0bca202c0208b9f16720fec1c687bd138627044e68d17180622946e0832b104a0b245d080ed164210bc70d8de9117611fc87b824b00d202a407c82f512222362129c041173e1ad4013422b8c0a2dd2076c47303b201045cf8869091e2e540768cd70c162e120ecc803144a443c35241c98082202c5cf4139808204e45cf416b80822e7c40592a506e60e341cc8b21160e2b3418d881d0fae2dd409cc605170904d61de80cb0269043e1909612820b2cb458e861f1581039687581ed07e903863ab875125ae168455740d38bb2177427280d300e503466d2865b020a2b3c2e940b780fe24da057c86b0cca462a00fc0af165e02dc068801f00f2219c40c80e106120f12070c0af165e039443380d10746335c35581391d8201e440c8373007a09fc0b58b25016e2b7c00f931d01c23b6466c8afb10be3c2c16b83f9095e286441d40e5815e2cbc433807901a2206405b801f01ca4c7400840e590ce01e41e280890a2e044427a40af90863f7c593803d16561e540b58b2501a202dc56f801f00f203940088b19027257f427280af15f60f148d6881b0eb6043a0b5c0d1003e02dc024813905fa00f412d84e90d82176209cc2fd003e3de2082c65b027220c427840b7816e0bf459140b7803e2b0406880b70c1a2c7a068cb1d003e2b0417e86191645007e08280d1102601e400f8afb02d632fc58c401f803e072431b889c8393007c08288b51d4505ae08280d11026007c0b5837716360bf459180b70c122c7a0b5c10501a2007c0b588671eaa01048c695fc82d705ac068c01f00f2034440d416b820a2b7c592803d1656219c597801f164e1e548d6875b1eaa30240204105803e00446d2801f020a2c6c03c9093164a357457d922915be08148108b19102a1c945958b1715ba369c52983250eb6247441b8c07038e0722082c01f00f248a440a803d0a26100c398401f80f2007c40c886709d9007e1e184ed10ce007c18c8b24803f13b4433812b07822c6401e8b2b0786) (ReplayFast.packedGroup 6 0x300c3de80e301c22c84400835f262603ac9c1842d134e359c6b640e181c204e42e880e3213e10fc5664149827205245908041173e0384071909f04d505265d0809702ca0d2c0a48b98810b01045cf8097169e05ac575839710162704601808516422e641158ba113ca22ca115c30900822e7c0708097169e05ac575839702ca202c4e688a513923aec4e18d130d6a105c435924b04ca2e5a042c041173e025c5a7816b15d60e5c40589c918e204e4042904905fe2e5c5cc822b24a50bfe5cc816b15d60214824841717420c4c0208b9f012e2d3c1cb8165101627246388ebb02721e546938e1509ee1d6c3ae82ff1a762e6c8b680530cd60584715408580822e7c04b8b4f02d62bac1cb81651016272475d80f324962e6c0428b9682d704e407085d101c605ac10d831d06260e7c402909f211e17e218ec165173205ac9258ba1012e05220b5cb9702d60c2659c8825174221ac632846682d701045cf8097169e038418a841702d6270c68982d706820edc13542ff82ca1d6c3ae8d3b17360bd61458d8685af07f410b86ed1b0e1d6c69d426b8c3e2b32115c13902ca038c3f986db045617d20e9c7631bb50726374832c827304e40704165973a05946cd8b0682cb025c5a781d3173903860e48b0716ea05940708ba101c6025c5a7866525da21ac0548b390aa62462115c4f720e107265ba816501c22e84057d2ed1bf602bc0dac4170fcd059604b8b4f00822e7c1c6826a81c32dd40708b971086412484586650db607243b990e7138634ec1fc92df1a2e08ac58340e19732209459c82d7083601045cf8097169e03845b181b5160e0e3440589c918e22dd48e78b9d0cca059459080e30f2a349c6a584f7170a427c40287270bb90b5e0208b9f012e2d3c0da8b07071a202c4e18d1316ea199441f875b0dd62dd433284cb21163d84b08422785e241bc102851f1d8d06d64128b3916ea0594590831b01c22d8c0208b9f082e301417f416596ea19944108b9b02ca2c1c1138c110369089e5ba8165214a2c1a0b2c097169e01045cf843902ca0e041138b9710162704658882117362dd460189c31a2619941a580e10d6a283c05491d51ada2ce408b961104b62c2c7b28b9884b701bc06c85e3066a13ba08bc9c1180635b44e688a51386345c1fc92df09020cac2458563022e05b420f422780822e7c04b8b4f07022dd41138b070152202c59c89c31a2e20843328b9b0db61dcc87383f925be08ae19484eb18e5089e5ba866510422e6c3b981b59a76402a0b2c1b5173903865ba80e3173203840b28a971739059604b814902ca2e820a4c041173e2d3c5908381101627046018cb113ca1e5452383e9069e3d942f58b8481c32e645ba822b04b60b5c07092ed12ed03865cc82d705ea498407a92ed01a62e8441f86e3104a2ce469d92df08360a4c53f84e5119203842d085e303f6262c3dc8e57044e052473742f5812e2d3c038806d0cca5844a76841905e90b5e16b877b05ae2e5c5ce92610eb601045cf8097169e1de460880f317421e54069830923c22baa069cd2f01a50c260208b9f0612178c45c84cb1bae2c1a184c7b5030a03747a582f485af19945068cf312ed096e8958b748457038c54b8b74825334bc45840e382522e8407181b5a39e402a071c0e3174204a609481b5170905966fd92ed02ca454a0dac09700822e7c302861316ea00cc56640e3973a19cc04b8b4f00822e7c5cc8795148e2c840208b9f02522e143078b630456038c0da866501ea176426d88211736096c805426b84d62c1a12dcf351d1a034a0e6c335019d052618d81490a2104a60948097169e073458381d38152473c59c41cd8252220434b835b174104a634b8ba11a422e7404b86971742026c07181291642201418d81cd06e2060c1488fd6839b0f445a78041173e08a416c8b990f761e546748e8882531a5c5d08097169e10e433981cd03a5038e3398097169e01045cf842d063a038c0948ba1067e2c841c082d6825301045cf80e3063a10b434b885508c6117c5c28b21167204a4575825b00822e7c04b8b4f167202a45838381170a202c4e08c031bd62b34b15890f0fcd04a60208b9f012e2d3c5ce80a9160e0e041248309101627044e68c03114a37ac9ba8acd07f237ec09440e3863a10b40208b9f069221542318b2106a62d8c2e280e315d6537c5cc435380822e7c1a486970c1e2e121a4c31d012e2e8419f91cf06dd0cfe22c8d20863b10b404b869d01363c745c2831d239e2e7218ec673063a025c5a78041173e0e34583826b04550c763de8041173e2e8416bc80b039b270465890a6836b169c16b878d036a07345d086970d3a215c3d682dd0f622e645cd8b9d00822e7c04b8b4f170a0c245cb875d0c1e47845b18aeb063a2ce43dd80ab071a2c8485b85c107d2132c2d584f71eb637ec33292ed02ca178a18ec041173e1d748f08aeb141e02a4583933d16420e0495283e90b8227042c484ff180615fa184c097169e492c4ec82f5960e02a459c41cd839a402a0e9c041173e025c9528b4e839b06d40098fd6836b025c5a78041173e21443618ba12092422c0da8381072e0e341cc8b2115d62c1c566831b2c4906d642888811742422c82485a70f1a19cc04b8b4f039227046588f85164206d407687b8836b201496b8348812f025c0e981b5110a073216bc2e31e59))) (q (q (ReplayFast.packedGroup 6 0x2a608c8360803b00745e5409988320a2c04c40979b1e034a042c1cd0bb901060208b9f010a2e540758b4f02362c1c054838d06922ce44e1805f12ee185c3108625004e2dd45b18acd1b4a025c447889b03b62e5c448820515d61ca45f48acf019e128c34880bb03464182077d5bb0eae1d4423785a10a21026618182be80bf03ac5a78041173e02145ca811b160e02a459c813101322e5c08d8b070692270c6898041173e03ac5a7838d141e475407790b7099605cc0cf805f12a6132c0758b4f00822e7c0428b9502362c1c0548b390c2e18843128b7509ae2b342ec84b5159e08920cfc11b160e0d240428b9513923aec577907482e7046c58383491386345c0208b9f01d62d3c1c6840721020cac6278b7481df02645cb8041173e210c08d8b070692273445289cb1312272463889c31a2e03ac5a7838d010a2e540548a0f118a232c5cc80ef0c7e101c38981c10656310c242846d02e61f14387819f0d7d03be5078041173e02145ca80eb169e046c583838d0692270c68b8099172e210c05488c5017e2bac5cd8d130f7a1bac265862116c6185c312802716ea2b3404b85d91d82177c023866d0b960b1205fc205151e069c19481710c7d026642180eb169e046c58380a9167202fc39b81b3118a232c5ce8b990ee61b6c04c8aeb010a2e540208b9f0c2e18845ba886f16c5026608d8b070692273445289c918e23aec4e18d1701d62d3c0208b9f010a2e540548b39071a283c10082f101de20fc04c8407042616bc825878d210e06b204cc2f1188612140c981c109a60262077c3f925be12142b181c1042502fe08d8b0701d62d3c0208b9f010a2e540548b3917362e6407781c3017e2bac1388131973a4b54098427180822e7c08d8b0706922724638879f1386345c0758b4f0402210c4e688a51d7602145ca80a916720e3450794490f1e30cc1788b21209608a42fe831b100611742d680b706e2064c4c88d02817f2e6c5cc8041173e02145ca813101de03ac5a7811b160e02a459c80bf03cf20fc99c92de817f01045cf8085172a07e405f41c382362c1c0758b4f00822e7c0428b9501522ce4036841b107e06b66c7813081df046c5838349139231c475d89c3135201045cf80eb169e0e340428b950152283c3ad8cdd0efa059c5ce8dbf0f1e0d7c0778c3305de16bc109890312be079c2a38738823701045cf8085172a046c09841498dda373431a411b80822e7c0428b950236036c0e1411b86de363c3368da30cde01045cf808501d6046c5d0904912ee0d6cac884130516304444781ad02c2287c3d387f3257a156c0a4802682370dbc3608b971b1e01045cf80eb26e62e741bb8b9b0fce1d7408d827103fa085c5358e0686ef02140208b9f004e0dbc3378c111b1e02145ca8041173e188431285df16c62b346498ec11e5e54921b7c041173e02145ca8ea303850d862f089df09d61c0ca76435f8f2e3ff21a9c6e31c2d0d260208b9f01d63a245a7433f8626368c704901e863b0e841898da31c123ca218bc4a30bf50c2e36084eb15490c2618f86a502061aa499842ff90d20c2a147c0db28a109c60428b9500822e7c1898417180a070a135c83f1a820a2c6c7426590be2fdc45f41b38f4a21a43b68dff07ba217c96f841b0fe62fdc72140eb973201045cf8085172a03ac0984139910610442268263144a217c90b907d0fa63e72090c41110da1134131851b10be317c90b40eb80822e7c04282650266048463889c901d6009a090c121198e2e741158ba10f2a01045cf80850e1e13dc0138265026604841158ba1198e04e4583808f01d627046588c0304d626c421682710fea2b3c2fa85fb03660c6c7be42719d1a363c7af426b80822e7c33988470bea17dc40280e92c2a2c82132c12112ee08ae6638411263a21b422680a31072363c336866f056214b2090c041173e02145ca812102610856436820f9002355468f856c82434c2c0908b9a81d701045cf8139160e02145ca862510162b341bd839101d62c820f9c86d0de221b49b341e59ef6128a0b5c20f06a105962058315068e0d0c1d8822082931b8c370874d0b3e16742ff916c8273021409c8b94806b200443b803519ae1eb48a6403590ee20048aa8034827310840f2410d88423e7a075c11f15d5038e33781f2812f025c3718019010a2e540208b9f0c4218940138b63159a3b0464987b1051e458a04bc041010a1b8c07190490526369404b844708b6223c3d38f30812f01045cc801920921b8c07d8097138232c44e48c711b4a0a4c5d080e3085a021440380eb173a26c44478d270ce6112c0bc808f09ee04342fb4097a0921b8c0208b9f0272494c5908097101504e60428041004e2e7a075c6e30291038e07580e30dc604e45ce81498eda071c3ab87510b423cbc2ec413997421ef48058f351f06213496b841b002903ae07182932091038e371808500822e7c0718b07062e3b5c01340e39732038c4348b9d263a2d3c4218041173e1b8c39b80a9071a3a2459c89c9139a0c8479a8f8318e2229476b878d101a0fe43878b85031a310c28083d71059038e6d285171672038c58340e18ee60382071c0a9263a2d3a070c1c7042a53b42758066812f01045cf8381070e0e141bd8b4f159a2bac5838421041a09c2042c041173e025c5a78165010a2c1c0548b39029204e41c6880b1382) (ReplayFast.packedGroup 6 0xb4637082d0847f1b6c11f450b863614420e2c1c51ded13fe4008cb889f71b7c5d944f98e461e8a27ac6df1ae1076661a81d884a70edc1294075852601d2190c66d1a11038e19080e2878f21ac1e3448f90d2123a278d5dd069513b6a6a80d289a3586413844bfa9ee0cc225dd48f05f9129ea25828c893f5714198440f8f3a034a1b4d46500390d9e8f180d285ab547400e419f97b20c3a0c7ca6f06dd02e6233849f08ce404457f8393158a0db425382db169a08ec0238373017254740cf836706d21fcc3028b4b031e43e433291530bb2036426d881f2a42567a0cfc2d504ee103c0cf40b990064cca02fc0b9104e017a253c46720222d5c11d837310422d7473e915a86db12641c68b5106da18845a444a18c7a01021b6c499071a0e4c562901106da119a24fc31b187912660138aff07322afc584901108ce3bac3108b00892b191c02041d990d207621b6ceeb004d076642781d885b7040c84f8bef013608ec737836d05b60b8c3fb80d509861d621b6c80502060eac1b64489a9d630e49e5448790420cc223fc6dd0dbe0422238c82501a511be0818e6e88db209400e414d89460532008c01109410416008810488d300443b44467802238121abc01106ad117e008872088af004448a444b802254fa0f7c01103dd11260088522888b004462e443f80223a8221ac0110fc510c60088e5e884f0044533441f802257a2207c0111931102e0088bde88070044a2943e780223daa1efc011282d0f76008958a87b3004496643cd802252021e4c0112a810f1600890d4878700449ff43c180224efa1ddc01127610ed600892e8876300448a043a9802229ca1d1c0111f790e460088a76870f004481a437f802239c21bbc01107990dbe0088af686cb00445d5435b8022289a1a5c01116b50d26008888e866300445e1432980220f22187c01116590c0e0088bc685fb00445b742ef80222e42162c01117990a360088b8084e30044589426580222b6212fc0110e6909460088bbc84830044396422580222ed2100c0110e5d07ae0088e5f1dd630fa0e6c8010a12141c35288c6838730fc2848f7b0a5d06ce66b88551ee105fe3d281b310d21db471e8dff0386108c0bf8cba838721a471e81c30eda06cc3d280b9031210ac15a82af09764a4c3708d952579070e3b6886903661e949c7883924ca368c0bfc2650aea49ca095c011261a2cb41bf8b5a816b0234048845d063602e405a812a82af2b3c1d4414d819602ea095c8031d0903f61c08c232549039e1f5801c81332b6c0738bc9239e0264597831b213e2fbc081880524a6168c26280fd019e02ec83381570d5d03f618d81f513160dc204cc0e71792331c5ae8adb003a0e0407e8bb702562c540b989c31a2e053405e80d9034e0cb41958cdb15f207f41fc8d47107e363c04c8976829b039c5e485dd047205320b9c80b003905362ef80e7179200748e78bad029a2b3c26d9124829b17746c790670bbe0534260929112ed053656d85dd01c6177c265866f0cda039c5e4812b01fa0d2c8e783d1094613bc05d8157177e547cacd412b81fa2edc8e78cc7003a0c547518be5082e0a3c32d84cb20a2441c0fe8c1c8227105c08940fd803a473c5d6877d03b64492073c01115b600743de80fd02562c54a3280e7176e05342918411011e2f140b49067104e01020b4c0bd01b2337441f85d704a219620a6d1530cca02f406c90cf19ba382a095c0112b26415c29140fd80220c6c84f8bef020620149299325098a148c8a99397019e11647f040e780222c5437387bd15b6039c332865b0a46023c4bb40e7803a17742ec80bd01b2132c8678a310531035e1468b6c81a302e402f4089a4a254ac28387fb0bf500ae03680d719c10046008802b10122094044801c811702e4415805e811302e402f8011105600aa03cc1eb11dd00f612f8364803f2b8c87d8b568023004443880d10256010400f874110ce1f640bf902f094d007e06888c301a25a0c068812b029a362c04480e7233a00f4045801f00f205a443380fd02e62d2c5bc8baf15cd05ce01e80fd02d2022c92b801f00f242e45d794a88117022cad7414d829a311c60881c3044a03441008c11039a22240be8c470e7e0fcc0bf8172840330440e6888902fa03440a68c47038604ac0b48c5918420f9c4458f76839b034410041c38fee070a0a6c0d10256039c00c86e3052607346238c111f063d2c0be814d11123544433810f06610736068812b0526010418781cd106d084e6d2883319ea363a0d6c5a70b361b420c1c7f7159e12fca5e40df85160fbc1f987f7159e52f461784c301bd046e2c1897481a303444338da481a303440b4410f901a455a068c079127a0342073c0e7021e004432d8948821f05a407388671b4a046a076c6e3021d039e008812b0082073474e86e10dc606b417e808902560c6c03c90331112039c076954f04260fc420d8182842704ac10980408307222417e812b0ce2304403c81ad1d3a1b8c37080892066039c07680410636060c3a482650e8103b6444831b017605f46088f5d0ce20f7c1f28bf706e21d540768240844b01e43fc421388ba1d02100c12b00820736433874083871b843a1815107e906b617e88c2833f208c0204173825605a2098c1bd087a120208dc03d00f2219c54540eb8b620dd42429149080a1b32069c02b1689)) (q (ReplayFast.packedGroup 6 0x4fc6bd81b1245e092c0c38537002e1a5404d809505f622149ca803c830f0d5c23383730b7e16e400782fb012a00f613b826f03da221401e4017808e2b1c29e8537030e175c3918017138d092e1ab804706e6119c0ea8d7b036248bc28485f1001e025417d82770a4e221436b402f984a0d5c233824b0ece00bc47c876e8c230554020460f869220ea305d2e10ed517fe2a384a08bfb1a94989454982ba160a29dc53b0a9201ca2d2c53d0b4a4852058c161016117ae2a986d08bd3151c69d437986f20992261c4c32205176e274830304a22f4c385836f03fa49022e9c82901a5173e41f81b70bc1171e1fd80d28b87209c198414f9002040c0f29331029e1edc35288648b830d0c1a3821b06ed00460088eb08b7b017c00e413589ba0ce40e781348b6f4b6c41c855925bd16d636e8f8a8b5f1b7c79545a18dba138c38245338afe14ca270c4e1063907960f285f88b1710c485f83a28acf137412f44ab8662098c22a4359888e0fbc1ac94fb09563c3c7b145338ab201ca03cd16d189201e21cfc41723f233bc74c8343068e0e7c517452d8aae14b40074531907220dc2ac8cba835f06bc0b14499890e0072237c4a129f20102231d06b134255f42c144559042007219dc31b082e301216ec1c1037a1b32131c05f0661095e016875b016a098c0408026805b07643ad80b5005a118c005825705ba47e43f342578eb6002c04082571006118c99e804904020c4c432845506e217c419d445584ae01241008313047a1fe437284c506771d7c1d1400b9006118c99e808d01220c4c06887b12a221fe4370810900160dc416c91f90eaa156c037857502c620fc19d80ba805b076405a8cd710060b4c01687470f6d00b666b82d300590e6e1cf8313107e53141a18929041a085c6c7839a805b00b43f3431996b2224c5ab42d399ae200c18990f50ff21b840848e9484c70cc4181875d044902960528b7e816b0b4c58482710c422c04068882b15fa0b4c584826304e202d440589c918e22c343058b0508aa1c3c3c6831907db20041f6445581a220ac57e8b0109ee0b4c584826304e22c14400861716063b0449e8f77012e1dec400832125be17d4817826a87db3b04190893d1eee4b7c04b877b04d50ebe40080d11d820c84352809710ca1dec66b9525050a156c370875085a7034481c886b0026098a05ac263016a09c423380f30931076643482d303b10ea6382870b0e4628da18cc617160502d605a83a9042a098a05ac0b51442098e02f8b0e849730942c58356816b02d443c8f89049502d61388263184a02d2131c4550d3a3d2443c81d504c616f436a83ed075e0d5c05a42639e92115434e826303aa14cc125c319016a2c14138824b0d3a0d5c612887908de18141808b651605098e2dc8fc8816b14c458880b504c514c6068817f207d098e405827084970d5c43c845505f611ba05ac86d01162bf4226826310be21842d3824b13ce02d40d7800e8497022c57e844d10da098c430885f01a2092c4138b0f205e048218cc44d01162bf2125c24b089a0c62125c9c918e21ef4989824b160a14c4586958100523752125c0d110f2218c125880d207d14c634e827105f614c41de95388a631a7422a887904e212c40ea953888df0dcc6648c2486fb2f84187837d06dd0e4e3e485670f950b7e04d8c2d001d095e73082df063d02e657f836d08ce40441c98ac501722d3416d909f16ae209c2a840b986da119c8088aff07262b1405c83730bca183c5a48729008e00bc2e292150b4a14147ee87eb08de095c930964c88df179427840b981722d2457f8393158a4044233836d0a6202442d08b4d08de0b6c35283228b4302e43078b488a632b142d0860f169902e657f8393158a4044233836d06e616bc05c8531169a168604d909e8a63011c07f800f0bca1704265853109d213c2298cb5516b22d4c2d085b516ba14c441185528b6b2d545ac8b530b421a742db878d0f5e170a2d0c5a10b8e208c2da45c781a214bc37b85c39bce2d5a2e0c5e50b7214dc2d285050b3a3f742dbc5310b6b0f1c5ae45318bca208c2788531094116be1b685af196a16bc57f8393158a4044023836d09ee25846988b310cca246496f922316ba20fc410889b16ad16be2338aff07262b1427b8bef09e101660238537232216fc2dc90f925be142a001c059000516ae6cd8e6a8b53200c545438390020e0a2d1c07120c9166e43687fc827300d409c450f80da143a2c7c6290ce10056314801482c318a40b0455f8c52157a2adc6290ab51586314856082c718a40b140418c8a01022c1c641008105760ae804082a7054c020457f8cc201022bdc639008105560aa804082b7056c020456d8cb601022a6c54d0081156632f80408aaf1a8c02045558d2601022a9c68f0081154634680408a93195c02045478caa010229dc653008114c632880408a5f155c020452d8d3e0102295c5490081148e2ac804085431544020405786fa199a001c0570541000600080028a43430433a4089834a022228fcc450b9d0ff61d383fc8a3b27dc146451ba83600720f5c1eb05890d8638e8be6854f1b041b0400b900a002a010c021054d00de06a80368077035401d40539c8a014a28cc8851de5009601286348a2303447db444f8c2e034a209c07108250e862278d9c867f0e8419f4139a39e04e2055d1cf0155) (q (ReplayFast.packedGroup 6 0xacb2e8d8f0626013406e832100e5013626c8342805709b4015836f26f608dc136802b06de4dcc40180d106260dcc0258281048245140438fbf0b8500ae1a5823706e609241ca804d04ca356c06d88b700560ae46d18d8f0bc61604976920c85030c4c1b9946706860ae420a426d803a208c1a58373049e036c132839506de15b42ec911908de0104afb83111a75093e2b685dc846f04ac9bd820b86fa29ac1a5419b8bba43ac02085830ae64d720bbc70b03fa093a0afc6650eb620fc1fc90cf095503261d680c8824b19ec2204123871a273445287130811035e5b380d70dd504065d381771745007e4008321011202cc6d18217068e007c01640b38f1611a200fc6971d820c842e5886d10020404100837f1826048c059801f057a20cc15a401f839e02d405e86ab1d82034492d85c3201e007c4e18b3d15c2355c58b4123810e368c7d941018642200409282811b46085c0448c130a0e3ee41368340805b0c844358ec110d2172c40085f90bea141caa1802d024a082c0cd8da3298a4a149c18e74805b03442e18869040220042fc85f50a0e550c27b832110d63b042e5886d02020c9ca9580db1b4608447d9804907b20dcc1ae853f005a2194265878d1016270c4e48d1318e21bac3794101840220042fc85f50a0e550c03680bd01a202d41b6917d003e04040918c93002a14fc0af84cb0805049603688010b360a042fc917d2a86011c6498125041608dc17b826e8b37141c63480471f71007e82e90cf13860fecb2b8d13003d0a0666b880105ee184c14080b2856b0c842cd92ed0bba20fca7680bd07f202d415a836d219d0ad619084690bba176426d80d11d82156c31a883f056a0ae415792df29da37f441b90bf00da166c1a583030c4e034a31ac8012a1e119caa185f88c4f089405a84db10020cc48b4836f0c2617e42fa93e522fa149409282788c27200466b885510a24f84059c0b3128911a60398d8f0bba061441f44678d56335c7609525205e544404b43e19046119c1f084110ed50f86411846707c211a43b584a726a11456020851507e5129e2b6883f2c221de40aa86110b3e148c170889e87c3208c2b6883f0ce619f42c183e10c26129c66e46138ada12b689984a087c315b441f858309420f84b0884a782aa1daa1f0c57709861d6c410876b171a055485f85d900e617d42fb85dd0996136c15d87f30fea201407488a72a9e0494ace83e1002e08a43504469904615b42c188490ed60554b0894ea88cf15b442183490ed6488c2ec4369906e20ec15e84a10b062fdc90943578a5e128217dc7f70dc61b84578424b82aa032c7a2815c839f174c06881ce805f119c0178035039f119c017801700a20bea065c5230dc21d3a017c02f08ce11a465d883f08ce00bc065859b06f20da2065c46908ce0d5c065802f094e005c1b981cf04960da20e7ccbb0c26034443681cf0b1d092e411846706ae11a42bf80730602210c2568cbb019600bc2538047002e0dcc12595f1079a189c314c61d22ce17c230ec7f70dc205741fa44ad88ce11a465d801706ae032c01784a709f2115c0398369095a20fa234c0170c3a119c23480cb06ae129c017886d0c260f041e6462798fa585a234c4690c3b15642e9c0170962119c01792c310460da2234c467005e005c7e18469107a10442e94613910a12ec4cd92a70b7e32ea2f8c28b297a0b842bd89f4894f17c41b4801705fa119c309888506ca187430a84a68c3b119c099824a8c27005c2f8836908ce184c20884708c2700bc41c45f1805e119c96180d1002e12c229dc2910f621d42293d537001e1554250413f8a5e143c09f43bf877e0c0a19cc3390e9d12ee44295e7107a0c046c344ad904615fa1bdc8230ab1018e7a2837b0fe61b84031437b8e9e1dc419cc2a100e5005e19c801706f602d458a802f08ce209457e8411089b20fc1bcc8230ad9061e0c3804e8673129c00b837b016a2c540178467104a208c57e8411059a185c58442cd910a151c41e402f805e032a10ac30719b6220c16640cb802e30941bc827080c3209c10a8330805f032c068802f06720dcc23380cb01a221b46088061039f073c256844d096320ac069409583aa0252065c3690672119c410882510460cc40698c1100c2073c2bf80ca8673005c1bd80b50962480204ac88506721e2c2be80948963005c1bd8467182201840e784b1097615fc0658afc897702d485d44b1816a468a065c1551e96062c065852300810efe3ca825086730c0415e95e685f7092c1b442cd884a0efa13bc1550b0504fe29d852f0aa6128200bc30f184a119c16681d504ee005c1ab88852bce0c0417d8d87027d0b361878017059a12ea174c2a109410b363108b2284ef119c208819f962e20ac4128f7e827f067c04d86d28277109419c403d904e15b200bc13b007a0c3c612827708ce0da400b808f2a75005e1878c25002e04fc5914277861e309400b802684972084234413b88ce0d5c1878c2506e6005c394876f008e0c1c13c81e90275061e3b78729060e0ba209dcb23008e0c3c0138617163a2fa409d403d861e30941878017164600f409fc617094d00f60688467263a00be4138468802f0d5c187846706e600bc01e80170b7e0b3201ecc25005e005c1ab846706e6075401e8301012b22146c386d8807b2214258401786e60d5c023846703aa) (ReplayFast.packedGroup 6 0x1cf46d187790cda075c214841722a606dc19b80a8803f2d7456d801f165d00b60da800a805709ec2ee401f968e37ac5c9400b80ae00e400f85170016036c01580d11bf600b46c7866d105e177c26d80271d82324c2ad95248057002c01c81a5003e036c1a388b70a2e015c01586650ada363c337866d069208442ef810109b6009c25180bb035e058c2fb81a30935002e00f8517007200b43328d8f0cda1b04417808706265964024804d26e6200c005809f0402077c15681290a7a0236739859d011904a62e58dd1011b1ebc3aa4087805a19943608d8f0072023400f802d0a2e20bc0e386650072021c370804d072220040448ed681230c5403b880d210d0136016856d0cca0c2c02b402d8536007a015c01f2c22037441f876d0a2e454c1a4401f8072015c0159373009a37ec00f80db034a1f3c0168d8f0422177c26d80270dca3b5a016c1a501b60b9441f85a30f15007e0158dfb009a4dcc01c802d0626007c6c7866d013e06b41c8402d805a00ac6fd804d26e600e40488d8f011b02343fa80890721024641f85e109ca136c3c59251011900b6015804d26e600e400f8d8f0cda175c01680911002022407087e6805b37ec9b9965900920bea00fc02b009a4dcc01c883b107e0244016801e812300ac6fd8390805700e402b802b0122045406d88b7034a454c14781290ada009c41180991ea6307c0b941299d46024610b80910bb9035e020906b0b05024606b8129048e201418980910ff104a601c812901ae091c2b6818b0fce08e42eb856d01ba0c84039831501c61f7c44a83d9010e1ca42838c130b76157c00784c91a221fcc2fa424781ba0bdc094c0dd0072035c02b802b0cca210489585d90252132c26d829924a2208c1234053850e3a440298014848f19942ec832100e6154413d82471d2212844538d6f13410c2e411960917590bee100910885ef183c66d883e84f711bc23185d8848f0a1c74880530a1632bc00a85b90bd5035e015814b00ad00e601c86651b1e19b436080d70ef6091c17b827b0785091e01c8d8f01ae145c336866f0ada19941a482f701b622dc080816190460d52080c3151d1a0a2c209805302b205842ad827881af00e4360866500ae00ac123937305ee2f9426581011016270c689862101ad0bde01c86650745091e01c82178ada041e41191d281231f9c40283130cde15b407187df010e0d0426285f50bf64a641ae81611cc502361a38211068e085c22540398536041c6fd8039116e0e8a01cc7e7020e01349b98acb107e0c5417b8ea31dae200402586f90482178c046803906ee0f647d98e58807300e419e820d0e3d02360688091011a312492d81610dc900e601c827303ea091a17bc1071bf60f0a169c5790a3d062e4118448820f041c189883f031620141b185d88317062c08342b5803246cc0b0808d1f4a014a0c5c8b7087d041e0c5810720ae10fa153c541054d062e1e1810780ae00ac0c588410bb2132c15a829900ae3a8c15a85d91082012c015883f023624ec05984bd05760adc08387f507b20904139822909110ad68a980dd25cd062e75183a280af015c0c58517056a105c6d1883106420b4a172c0db08010b4e1e680f300160f0a15ac18b056a015c0c5831305ca0344401804d0536363cb2c81df145e295c258400b80160b4a172c18b0a2e00741a4876d08990ad6332829bab7e58420c5c331007a062a0d6c8b72cb201241898ec10b96080488485390bae23a4372418b80ae062c0d680db067622dc0698da30bc61604040846c84ff208c00e41ad831606b420b80d30852368c236886b25da09d62be91a883af368c20b878709d60c2c40885e0835b37ec24c402d86260c847608ed70f161a942ee812905620adc01681f510a20b9466b418b836a098c30793730931015e255851700ae21ac00e866522a60374b0884171b46208c150846e8153176413f91190dc61d3c51f92d703ae06b202bc275060612ac28b80a9044a0c3c1a5835b00560d941a480d10316036c7518d8f0cde19b4419882f116a0a6c1b782f1056a06943e785df03fa0ab412884db192208bc3c687990f2e09343aa929319c634cc2ad87f3128626dc2cf933f085a015a15ac2fd04f60a0630482ee84f72f9488c84ef097a549427f418b84ea12ac28b834906ca09940c58d8f106618341778f0704f6022476b81df05f6085c1bb427b84ca188c17e41df9f7e077c1a3418b84ea12ac28b83490316077625880d08317105c18a8d3b00ee58443bd81dd01ba0c440c54275a6e60074255876d06f234ec23841139d2a2aec76140e19d82285c7bb8cd725c5007e41d88010252007c1bb8fb2803f4dcc00f40a98d82013400e848721ce038413f8da2809b1b0492582a70152044c06e8cdd29da20fc27588108057013413a802b06420e8a13cc7a7257909d6026826d8cda3a8a11bcb5d072e2be2015d0570055046641183c8805709b4332827b009a01bc0388373046e00ac24b881f04da366c745804b0482046413a823b1be509b6332804d005608dc1898373116e0d0424b820d04fd0136015823706260dcc6d188b706860d0406e8073042e125a015c2370696013401541198096090413c404d89c209941ca836f2816086cb13811901ba3fc46d1402b869608dc015804d06de0e541328d5b01b622dc15c8da31b1e1002026c373046e))))) (q (q (q (ReplayFast.packedGroup 6 0x117404f81f504c63a3404b409984d214f2043c4070c7d01b63b18dec805701b4015800b05aa2c545a38b5d07f605cc4e18d17065602f42ee882b0ad900ae03684711046002c00f836d00da15b401585dd017a1dac412876d015e2bf2036c06d003a007c5d680870c4a0262043c01f00da0f12037c82300dd01b6411806d003e002c2b6806f010e176406b85dc8137007c01340879a12177496f80d905ed01be2b68da506921db441f804d25bd01b600f806d1b860072036c82300da15b42ee85d9223211ba036c02d003e01bc411802d003e01b4037c01d22460262036c01f005a15b425685570a5a01b42b68da505220d2413c876d05424b82036c01f1042127a02bd0eb1be2227a026c2a10082010e125815b0f4d00b61e1801f8016199400f802d091e37ec0558cf3023a21ac0798f1f00e61e2c0c28181222e3c7c1ea402d8176007c0218805005a19942ec8bef097a035455582cb001e454c067823d29ea116469e815f0fcd00b602191530cca176400f8aab100a002c8759211005a44ac85e84eb05a603543688d4901361f9c22c889e805b002c00f804322a62aac908804d005a02f413f800b1046036a026d15321d619942ec8805009a494c16984c124761b44037809b1cae364c3724043803e010c005804d079a002c00f8043009a454c05e8112809b19942ec84db09ca454c89580f525be20fc024814b01b2033c04380b302c6014c15d82b70b72154c25086d1098604bc096853d2b120802024c5d909b6139403690eb010d010e0058119003a007c238801d0cca010c02588230099010e1778303003a0bf433282250086454c2ec80d9099609443ca8efb0eb612ac411883f25ba040496f4043803a208c332804900ae20fc79e80428233046400f8665087e42f48a983b90bb2035406780d90dfa1c0437a83b51d1607ec157883e809b341c332804921ce20fc026816d82aa337208cd1870cca002c8a985d901b2132c88c811908de05b460896111e3e10ac157811482db208c16a82988233046433291870bb2225c00f911922a602f400584ad0082154c0b183f925be20c426f8101064648041c690ce82c720fc46d850a82271dac06dcb1516ba0b546c640579b4a199402480572c2103261c680b880870c6c02180710b0217848758e572201010e18d807305620bcc1fa401f8176007a019c8010d2e044a00fc665003e04746fd80d10066311c01cc82b00d500ce00f8033003e1994435803925b61f9a01cc01f10d6199408e8cf30f163cf413a401f8cca007c01c80431102171436c81d119b620da021c039003e199402185dd0642176485f80d90996136c067815f0a36032406d415f8cca17742ec84db019e036419080730296304437182890eae1d448b3855b0aa2160c96b9404819301cc56792df050e014c1f7855102b2157425040438192010c00e8039003e19940a5847081931264021c039003e002c0e7866501922c5489580430cca454c05e80d9240a58420a5cda51a12226c97040c9803e00e4064866522a6342406c8c110c15032633280db001600e40e7866522a6342496f814a807302ec01c801f003a121c23886650096058a01cc01f0cca002c01c85dd0bb2036406496111822057c78f842b055e045485e86db0eae459c2ad85c90aa21b44afc8582822b446491d875681931f9c332801f0072045402580991046154425640398016073c33280390192439c1fc816d03362c520b6c665003e0324025876a819300e400f81150016073c35a85d1101627044e68c03114a062c58a8b5d165e068c5f18b471ada0fec6e290cf02da2f4494b80c88347199412d961107f2066e83690ce831700e400f876b02c7199412d83352c22304496f88230201057e332961125be021414982c882030a842ee8a7f019d00e600f866500720f2402580db904600aa025c5d9077213ac37e92e08073002c0e786651016270c68980390087460c28d40398016073c33291530bb202f426583bb10422ec40af86ea803f1994021801f110217148d486d903020a7a00fc0430016073c00f834b061e007401c804b05dd00e613882650cca2a8c4928d1710420cc48a980bd00da171c195401f8086002c0e78665003e454c01680bd007201b441180da8073002c85f85d90996073c01c4087a5be2b3c05991cb107d007e080804300161994a0f89c11806021c00f806d0bb9021ea0f89c11046021a036d0eb00da061420c8e57012d01b6b088f4b00da025a043cc030202010c332800b0bb2454c26d90eb0082160c2978555001e021c0248acf1891040600581070cca17648a980d7a1d6035a021c04301771cf4054d1cf0fcd010e0058043003a10fc025c8230059010e33280a90176454c2ec804321ce1b6c3b990bd09d6061403982af0eae459c2ad4043817a012c0058329283e270c4e48d131d76338c08083f9030a395c95a824107a638e40214101801617640258329039e20fc3ad893b0032322c12083d30086208c5ae8bb716e22f241138af881b72c545ae962d168d02ee08380a8815f481441f40a9801600b421f40878ed6007a02bc61102aa44649ae8582809b160c06b935c8093199496f819b17ee40a46f08040805b19948a9855121d6160a005c00b1b4609b4016403990460a62016c00b1b460c841d180af0016368c19083a30016368c190800b005a) (ReplayFast.packedGroup 6 0x2ec45dc8b0f01923a247038c39138627244e081ff1a263aec63882c31962300c3758d2723763d942678503046a23dc4ae40d9890e20845d88b0f151e2bca05dc0bb0eb6208c2f440bb80220264a75940f090e179428986b5001620845be8bb1177202ec4e189c91a263aec63886eb0f8e349c8dd84d501af12dc022895912d102ee5be880b07ba1e2425f402d862a00b2057c4750375026624c800b07d6014e0058fa6803f105c18a8d870a8e43b402982b5019a007a045c96501b1015e18a84171a760bd407740118116015c00e80111046209406980990a8e00ac05785510b060d5c29184190516056c007815d159e0fbc171951081331dec05d408b8016015c14682fd0c060bba02bc00b00ae28145c1406d8a8e00ac15094ec80af015c5a4800b0c362d2a02bc057019d01ae402802b0a46131a02bc011013e01ac21980990022002c06d840f00ae10e421d843d085a002c03684350c362d9c0458b1b1392201418d82db02060c7c6718ae520220dc458082f1040a41e205dc823015f361c2a880af005501b60058b1d01760c6c4e189c91d1a344c68b8c711b0e035c58180c916f247545af8a0716f61ab4388806d08820f6c05f821f11e6101c0dd40db908a01aa06bc31b082e0e7c70496108117202c952839701b501ae00880d70116002c7d080e1138232c44128849104601ac33985470056160c1ab82a10a4601d40aa815d25be2b3c6088bf306a503961c487ca8117002c02b808b13c2341495280bb1639022e00595471092208c339808a81af004406b80e3812e033a070c61b254a164421a80db95ca0b6c58d40d98c7e01142d887cc81af026400594431e81033e412806a8177164421a82db15cd02de60883388167151c2ff80af8542148c96f80730a9205547a540998016026204fc82300df1b6c3b9813f0a8e01bc29382a125bd02665b6861b16fd025e41185510117151c01585830542055496f9610802300443f3406f8a8e20fa015c5510bfd004624c800b285601bc0058011104e15442a3808b107e12842c192df08360f8c1f2947d02b614ac2a6800f0a921b7c27d825f0e110046008800b10420b540154011904e0042016c31f073d004618a841700de15442a385e90942160c2bb802d0f16168c15d80110681022e13b8cdc80df126402bc00b1f4100b60b685e88057090c14c401fac063a648d940119596105c41f800b002204bc368857d0b9216542ff4011a3ee580c2a4400b80ae0344016802b0696002c008801f04c61dcc36d84e907521d444068f9910962f4c03387b105da214c3c685db061e027c258401f805601bc02b801f005a00440ee86db0ee6022c40080fb09c61684168825f0b9a026464090e70a9e4b7a045c2fd05020d92037c02d04c6015e016801d08e2007c016801d00de1264016c02b003e002c1b6802d00ae022c274880b015e1dcc7cc86db00ce2f4c1d48ae30ea21e34425880d0f62214c17680971632027c61e409799ce2d5202bc00b005a02d4421801f06da00ac02b808b09d2025c05787730db6019c5e983a903fa1d44405878d101a270c4e489cd031a345c75d8ce3114a32746e08b3f16762d0c57082f11c2a412c12685ad045a08bc05b82a4812f44d4758877d1b1e0ae43ff408b80ae00b404b808b0c422cca057c0570fcd027e18d93a706e1015e015802d013e341c005801f06da02bc337866d1066009c05a91171d823ddc0b48056815f42fc015409f8056002c016801f06da027c01680d11dfe188404b409f8db6341c96a80b5013e363c04c908704be212c829409f8db61dcc41f83f925be13ac2f080bd02ed026636d877301a2363c336828b0a1e58cc8b384e30ab5025e00f81a9005b00ac00f800b005a1df404b809909d2076c3ff85cf03f21af404dcd451675026604b81610016007c04b856d005600b43be883f004e3c7c04c85570a5a1f9c3d386db0ea20a1423440998b0612840bd90e51bee17da04bc02b005a1df400580972736076c3ff87f7222e0c844378a3701c9025e04c91251046025a04cc097003e2fd204bc02b005a1df42b681e6805b007c01583491f32341c3f3402b8056034401684b100560344415800b003e00ac068802d06da02643f3880b17ea27246388b3f0c422ccc013880321ea025c1d785070f6213fa04cc02d0016007c1b6802b0136200404c83251016272463880d110562cfc1b3809781a20c84760809f0ab6025c3bd84672a4a3a5476e800e813f3b0406883210ab6200437187f903ee0e0c7088758813300b43f3408d840214d2042c26118ee08ca016c02b005a200404283211d824b7c7bb808d1b4a0fb449e8851101a3b0c2838156811b0c8496f8ec110024b5406880b30abe038456784db0a0e24c2042c01f005a00ac06883a3010a209c24f40859002369449e889b010a363c337866d10660a2c06f81151eee0b44358402d80564b5400580b5003e00b404d8225013e0e4412882631b4a226c0a588331b1e19b4071828b14ae04a4187808d124a267404c826b07de1e340c18e550e1e37641b74099869610b47bb8461116635b48b3906106de03a437080cf0d21023600580b5029636944198d8f0516295c33692d5113604a4448905903fa0dbc44c8047011a09ac109880d0b4a09a40d5408d808e3ddc2309167223a023404c409f81a20dcc2e98e7d0636)) (q (ReplayFast.packedGroup 6 0x3a64677916d1892056467b892318fa003c13981b10bee149427a91b30e190096012801d019e009400e8003013e1264012c00b004a0faa016c6db0ee61c8c7a383ca804b033c001809f00a5005e00e80cf003a000c04f8498800b1b6c3b990870ea2361c1d48a6321cd000e00180690039000e0088099000a000c00b8b5d004a208c0164025817204ac535962b0049005e001800501320e6400b80e3046e0b6c56d401780060e0404c800500222cbc00b8037004b3044411806c8007000c5ae8099000a209404b8b30803715442fa400380360264002802500062d1c415802d900a154401585f90a4643d408440258006006c5a380051016270460189c918e22cbc6f480e9004a2efc38784f70bee20ac2a8402580220014005880b1382300c001801b168e2cbc70d8de917c62edc5c18a2b139a22944e48ebb1386239c68b8d1300f6144c35a82cf177e08c43cb882b0a8e15442c181411ba60a7437586ed004a064424580f107fe0522012c441008223ac8418fe68037033c001c01101320014005880b139231c403d805d17062efc001801b0e1e13dc5f7923e80372efc5db8b8314560f4440589cd114a27246718ebb1386345c68985130d6a1e5c3cc802d162a4204020802515f20bc466191430326031400d402585b648fa001c05d176e2efc04c800500162e0c51580111016270460189c918e23aec4e18d171a2601ec28986b5165e0984045845f1caa38bc0018af901262c5484080a5010e0104173818d086e0d3c08b80e901e235bc0128597001e1bbc3ad829103fa0afc6c3883e814b202c4e48c710e1e38bc75d89c31a2e25b48dd84fd0eb61d8c010832d06561ba41fc8de50ba9024e0058b831a260c5420b82d706820edc91f408b80ba2edc0088099000a002c40589c918e201ec5df8b2f04c22e0c51589cd114a27046018ebb1386345c68985130d6a1e343cb808b008210dc0c8848b01fa0d3c24182a3046203c43e080250dd5022e0058b8302ce42046088b1506a6015c69d841718ca1fcc6c386c30bf20a2c0f288a722d900b6402802d08b6116416f407b979201a6067805d800a025c04c4059840a0d12022c48312561202002c00b000a039a020c3db00fa01740454005800a033a01bc12b2c560df2002c099002200141ad834b06060894177807b014a09c402089e113c63a5c4938e491d7609443878d251df2491c27b82290bde0c3c0228271044a0d2c005837307160ec4132836f008e016487c84cb13261bbc37581fd0eb603b43ab87f30dc200da022c35b05de39241288ef9069609c449392470bde0c3c1818d2504521c3c27b8e9723aa246c005828d0a261ad4840808705ce0bc41b783e70756011c02c89ad04dd0106138800b051a0894181834b06b60264008825100d20dcc1c5840b076209941b7804701fe01042c38687248e140420f800f134639bc46684f28083004404c882306e6102c02380ff01260ec41ba8547058e144c35a800b008a26743878d2509ee08a4479805903c2264c2ff80410c22154c0ae8c110dc23f32022c2c71046344c68b80448127151c160809304cd01168ea837506e601fc1ed807d11ea259402d8407018e011419781fd03fe08d46928e49136e1f2c173847904de212411d80938ce60d5c007406990460944163835b0d6a01a434387dd248e14047c2899d13463924689896d1a2e23344db860723aa17b40e99081043e166446a80f71d96030c19585d508ea1ba43e4406986b6094428986b50126249449f899d136a1c3c6928ef90bde0c3c18d80af08760bac034816f080a021a057c2c710460f6c2f38849085a3a3405989991242420431f8e150f9202bc47940b387b625942a385130d6a475403e805b02ce011460880730f9616fc150858505e2132c47981e30ddd024e1638d131a2e4754840807d05d6099c04389b71c92179c38740878726039203ec44107b6087c31f8dda80f70efc002c00b09e202fca1380a5017e02ec05980110a261ad406b89c3139227044e68d131a2e3aec6388cb1180618145058b050192208c8408b8b0e1e30e4002807d237616342c4863f148e212482587cb11e211d4afa4005987231c438788a5010e01ec21e8849033206740ca96150126120c2cb82f10c7e23c44aa8235000a140a043cc39010e099c161868b12fa18fa043c0870aca291a05fc0bb0166004428986b50016281c5bc8b73014a2c0c064880b138627244e089cd1a263aec6388cb1180622948ea82c716f630e49238ef90bde021c21d82eb0f960e4c1c740879016270c68b8d1307b602fc47988a3010e06ea05dc0b30f2a02ec3ca956e81af1814405838d160902ee0058b7a8167002cacc40a58132208c20b83150a8e17a4b08877b02aa02cc6248d110aa6003a04cc7e70022144c35a800b01321794052801d178a2e0c5e48bb70eba02ec16a880b0532272426a8ebb18e22b4c5df87c70e1e46ec06b40bb814a2d7400e80990bca00442898327017608dc1cc838115b6071459740bb977e2f245698bc5176e1d7400e880b1c0e0a6422f89c31392078c6898ebb18e2000c450870f2376082432184b6814b026400580bb01b212ac18c80a51c7e032440589c9138231c46588c03281e20845dc8d271eca13dc594861f17de2b5206cc00b0022026405d8513281e121c06c824929d617947c7882116ae) (ReplayFast.packedGroup 6 0x98a02ac207080a0192022c00301a2004c001886b0066000c068800b002b3dd430292d0802700e44358012800b000c068800b000a005492582c500aa1b6c15984b0802b001400180d109620014005828d0006015402283650c2a0bf41628801086205fc0688417062a01dc40687d903664a040f2800f1e962654284801502fa37444c99621011901ae434849c80d319dc0924055800a00be1318002800b000c0058005005e01542188309187d0156001800b10d64c4c9b585fd0666119421a85b9039500be00283270006002c16284f11f420f9c6cd924b008a0f1c12b878d005e01543028b8d171e2e2c1548ae9101632a4ac7405595ce47845bf402f808a366c1e39383249602044358803008e0cfc038857d0b0216ac01785a4800b000c0058005008a10c461f82c52c8a30c403482530db60acc276842f00aa4a9430b830d138101a60058003000a0114b228c3107020b1461f8431254a27044e68c03114a01a4276842f1bd203a403582450c2e0152035c801076e011c888813d0d5606e40f2952b25f21202034c0030016001402282c5100230fc218817f082e0c5403b880d0fb206cc94081e5001e1b8c7a589950a9602443da8dd128a208040e1404590d64372002c00301a2002c002924b086230fcb228c3104a60114276842f00aa185c781405596f6537c57340458016000c9258c3f0862094c02280110c2e2e945768ba9186e480a008cb7b15ce095490140058022000c068800b000a01364138858808b000c00582fe800b000c400886b1b364c4c50a9041000a010e0888cd28023000c00582c510d6366c925801080774bd420b8315004a336ca67817d00f100be29b869b134e4b22008d0410fce0016040886b01a2105c18a883b1b0e0ac487691f922da118400a80b08007001413f80050006002c03540099a262ddc5848ba300b22bb2002c0690022000c0058005005e01ec004803b0d7a0134069403b8086011403d86db0eda1c742d7944f215e1c143bf93f9043213741b0852f0afe054c41f806f03da00ec02a404d802201a4002802f0006010c0138045900a3522021c07b0db61db406a80cb0a461ea43ab93f913da42bc3ea8c96805f00bc1e6800b005e000c021882527b1010e001800b09d9002636d876d001208fc38d8fc1054251f4a76936900d900160348011000a0074021807b08e1010e002801d08e200be00880690eda013403480110eda010c96f8f4b005e011467b82910c3a5052022d2df07e60a2c036883e805f1db402192df00de1254145852312690016001800b27b2001430b802e800b00440348045000a01ee3b6804300f601362ac804c80f7364c18d92df07e20fd422d828b001e01cc297857f0c2101be020858300db15fc03940458006002c9ec9645008a018e41284ec808b002c0018c3127b210e4001800b27b24bcc001801100d201b41b6876d0086002c16285e527b2306c21887bd140e2ddc5bc8b1d16f6147458189c3138227346898d171962300c4528233069e22cc95f804510921e343d080cb06a62b3c053814d0966018c098852d07f23122022c9cd114a19cc33f867d0d0201141eb85630c4a236496f80f9092a3d2c29180a6808b19fc340804480db1db402184171a7645b42bf8559252901a6034849880d7208c9ec40698016000c3d993d880bb156441f404580fe0b744898044805f000c8d04011800611244118011079a00bc001834900b901062ac82e88023000c1a48041001611244118825002213b202bc773106e325c0c486db0ea21d3c1578bf700e50106001800b2c8a00bc00183490892002c02b91a100d201ac30b836d1016270465889c918e22de45bd80272a8e010461c8d27163a08a427b8805063601b4424842d06e2040c218406d900a19cc222406ba9c24682034c003089200bc1a480690f2a208c412805d167d01a60018449005e0d24411882516860176444857f0ab24b7c7ae4057805e000c1a48c6480a749942bf85591b463d72020ca0708720e0452392a50f361a044e489cd18ca3aec4528b0320ea1c4c07585b1079d00be0018449090e000c22491a10c2e002c9dc4025882e20e2008d2db0b6e15fc66e40058016551a001c003000a00748e780ce800b000c0028011004a473c1aa402d8eae156c15c8f96804b000c00280179046004644085470aa20da2002c00b000a033c1f54005a39e000e00b802500060014008802d00d6033c1aa4011800a2f8c00880cf165e2efca6f8af8802300bc00280110006009401686db0ee6002c39185af00ba42bc4ea870507f23c7c41981b703fa13749878181006e0f7c0828689217500de0238886805f00440018005005a08fc391820b1016270460180cf1ea500b63f38005804a000c008802f0ee61b6c02b800525ae00b4929810e805b00b40378773006e439c6c3866b1d1a1fd406f40378db64b7c20d84e701060054426402f800600940178107100a1544929847f0bf100be008802500060104017803704150106036805300da0094a75940f00d20102036c02500060044391806d16ba2cbc5e28bbf12f20fa427b88270a8e1544015801b0b061fcc0aa870909ce4c3a036c323281e0094034d3cb101627046588c031eca54ea02ec83f1dde1c1a029cb2f177e2be44bc920280832c645aa920315c500de18a841700161c8c129821b0b82))) (q (q (ReplayFast.packedGroup 6 0x14c00f857f0ab201cc1458e8d22da124c916402580020c546058e8d1d320592011c56d003d006e001801b0861008600f8001082215fc2ac8c1100e60a2c18095f10c51007e0008411107e584430885230a5e1d1456782e123c9006e00183a3004e007c411856d00361daa00fc001064237743fa8088803701242ee400580021044411856d094e09dcb084003800227ac0008029000a000c5c1861f15b6186c5b88bc5104e008c3f34003800a000444284730006209c8164005800227ac00080290042001400f88051046006a00fc001110a0f9c1d38a5f28ee5322009d409031d001601280e329d6004caeb8013004200044428005005600b2009c001003e004c20880ce803f008400f802d9f1e187c9474025800200a4012400b80162de2015c3b303aa080a012c0211f420f9c41194370047000420881d5110a151c16682ab254e1e2c2dc82e113a5008641180028037000444285470056154400d86cf0ae2130a00fc0010822049c30f87e50027000404a84ba80172df45818127276d00160008885000a028a004c0290001001e58e8b7b0d0620949018b35024e2b9a002c66b000200a4442801f0049000e00088850cca028c636853113d6321415e9679197611bc6db4001800603440038001239e00e2000c0010006001c758913503120014068800b058a163c0358f1e800f000400180d10016001c004828d00420d9421882c50c2a040c17e8eeb00461dcc36d80128047002425540218006034400380ab00710026003800100060344005800901e61dcc36d8431058a30fc0f58103002736d428381cd0a1234540f881e90fd2019c2b9855a80131f9c00180071006000400280d1001602ac18d845d08620b1461f8103029e16a41b88cd70d520b642859253296a0fdc41892df10661b744dc85b30ac214a409b40078002000c00280b501a2002c010834b051a0c0c187800706ca0b1430a880105fa002406983fb04c61dcc36d825120460dbc39190af0e0a4fe478284e71d82156a004c00b051a0d9430a82fd00060b1440084310002034400985c2800f0004002800301a221ac91980091e3e001c0178021800603440058021004620ac276402380420004002800301a221ac9198f1f000e0084001886b01a2002c00a88012626010c50a40218002000c005800908620b1461f8801008a004e3b986db0a76335c13e40098002000c43589d8800f1dcc36d8057023a490c3d782af00590006001800501a2002c009800100120d94146861505fa180430c82c5086208941a580b50606008447d80071dd6040c1b783b1040a0bc41268229039a36d2003c983127e0944068864b06b602d418781cf000e070406384072102121448f896f02ea17543188143099e1afc3e287c305f1001e0038085136a26744c1892501a2192c1ad803109a6008c33b87970d7e1c3c3e5847b09ee0d3c0748db4806326744c1893f124a192c33d81bd086e371c35f834f0f861f140cb80f10e1e0be42cb84b9131e239431940238c9601f4269844107b610744cb8e97043e18fc46b896f09aa15bc2ea85430186378c0b5402186ca0a3430a82fd058a10c41a580b51a260084775805906dd008612880b51a26475468b896d051a185417e80d10c960d6c18781cf104e02141988031210220ac1b780d3008e00dc4c28987131a249c7248ebb114a008c03e879723761c3c717907509fa00840e485d48047345c840892f0c9619ec21b80231b8e0d3c1a6863f0f82065c078823109221c3c25c8632806f034405a882b1a2e42040428d1323aa24bc325803700fa134c2c386770f2e1afc7bb805b0656030c2cb87630c7e237402a405b8372200405a83f908fa11dc7c187cb03ca26dc66b8927052235b41f980e9137204da02ac065065607fc0a380210a8a18ca01bcd1721022004068864b031a19ec0de880d0d7e008c3ad87bf0f8a0d4c6e381e51282335c724853b0e1e1b8427b83168047344c37686eb0b2e008c0788145015900c61028c8c801305fc2e14007a3aa32dc02a40018026000c00280b500160db4000880308620b14b2281eb03b2040c40589c31392345c67180090c2e2de4ad38ae716fe370491384ed04523ada000c0050026000c068800b00da30c4000861717e90006b22817f254a2704601836d016a10c41628c3f16f608cc4e18d1716fe2de468991d5139626245bb8a071002306c068880f000e01a4018805b02ce070420380010d120cac0fe95a7018200dc33b85ad0d7d00de05e85e50882107425288d7096a378c1a8822901da07948ec803680d34a944e688a5139626244e08c0301a219ec0de84371b8e1afc6b687c301d20fa427b8db480634a944e08c030466270c5bf8d1323aa27246388ebb16ee281c28985e500d2158c3b190751c0e46ec375803103fa569c20e84cb099a148402389590a061c5411480ed014e141c168926680d3134c4e5898913923aec10f806900621afc03787ca800f4a944e18d171a2647544e688a5139231c475d89cb1382144c06885690c5e18b431586bb0d72193410f825d0002001c0c684371b8e068440680fd05ce03a41148db50a123ddc659800e800f253c075803106be164c388875b09ee13f411484d7000e1bbc0fe80ed014e1b8429d84fe80df11ec23e812280db000c0058013008b01340684013800603440098003008a) (ReplayFast.packedGroup 6 0x61c5b840218062001406883c4802b00c400980150fce0004183888300a2331c0bf802117061e9c2288223247d00c6411802d80260036000888300190086004876d002a000418388830fda013c76a920b257a1fcc3fb86e31f3e0e842118294802b00041d28411088e35ca009c00300260cc400a85bc802f000c000842108ad005600184870027000c0028001002600740688009024212c2009c84300060052002c0050002331c0098005003600044418017042a00b4010942e805b047c0c34021800a005c4118001042a220c29840178862004e0008005002e331c00940178002075410a83bd0a3245fc4864013800a006c00b93bd0025006e01a80008027004c00e4019800210441ac4017802e0012006c5310f0a336c2998d82800b000c0028001001a108422b8498800b000c000800d0842115c0024015904600841e6400d801a0054001801301c6007200ac003001a1264009c0d10012170a006c00300020034008c06101a1003e0018486801b000c00e8487000f001c001801d079a208c0154007800e002e001801d00160f32003c00304e2001c1b78225040a007418181cf061e1af4006828d04a208bc2868d252bde2672006c003061e08941b78271060609443ca836a800f000c002c01d1046008423840038006001400480d1001a001c00a400d80060014000886d00650016007800300020014006400f8006000498e800d80060344026800110da083c01340078006000498e800584561f9a001c0070006001400693d9000210845d688b72c110036002800327b200140018007001e0014597800d15f20e1440589c918e22f240038001177e51245e2817906a9003e2b68426801b00140018bad20e600140018bad2c124dec003c00500064f640038011001e0034002803f0a210046002800f23a50036002800327b2001c008800517922edc58a8003175a00040068bc50eba2a3c57c9125023e009a006c003000200340034011800a000c0e7800f05324f645e284cb007a1762007c007000a000c9ec8001000600360478026800f001456d80050006448a002c001000a004c0038421001a0c743c3882300b900360028013000e00640018001021630fa003c003000a004c4118007001a006c3108011001e30fa008c7730db600ac008804329921af4227401180562ccc35e87730db600ac00885330afe58cca3e80411abd004600087730db6439c01c8cbb0846109415080b71f9a4b5c90b8356801b00c40038003005a00346188617002100c6016800d006100b600694370002006c003802c801b208c002802b2a620014411802b000e004c001800d0d7a2b8458b910d2a5d00ae3b98001003e14cc2ac802a801b1b6c0008c3f09f21c8c0064007904600140038013286e00fe2b6804a800f15b4000800721ce32ec27582a1007d010e00084f90e46011c2d78705026a1374acf4031800600c4807400f8fce00044f3831b004605540ad8cdd078214cc2bd8283050e003c0ae85050b690036299800c80831d3c7e692d70b4e36c424a40398db6494c4028001074a1dcc7e190e71976108c2468a8317d63cca01bc533047e4da410e929d0ace4942009c003002610c2018c9c918e251ea015c6db0be214bc28740198d82000421082a7107d004e0028003104615b42c5400d8276439a003c6db0ee600045e98132800b0014009940e800b00040038421000a00ac45b801908d60c4c0018c3f001a00c2015c019000a001c189800108d600ac018ca2f00461f9a015c003004e00640028007000211ac1068805084259641ce831307361fe479e878b0dca046c8fb4019800e0064002800108d60e7418984210006382445b8c112c2200ac517802f04221fa42ba9384805f28bc06682210dc201c43ab858f0a4500ae0008421000a3824b08837b067d00664128018804b000421080dd0ada584200cc0050002001c235831300060064517809b0047000422391e480330004235820d0136000422381790049001e00987e7000e00140018001037e009a009c8250026000c002800b09d9004e002876b0017208c0008411088e279c18d8f831d1a479414880750015001e00180070861002e0ad815502ba003c60880730dc21d3c2d38040800f001c9e4882300461daa003c76b000a000c0008411088e279c18d90eb13764794003800b06e6004c3c095e51b1e0a5c1e080190f162a0c2f084e5230d002e00180050002279c8758007234226ec40589c31392344c75d800b157a13443128e9f15a9002e000844708220e94af284a929d6363c1738f690781001e18d800113ce111c2088f831d1a363cb0885e10266136c0a8400580060014031876b000b0014a07800500062ea4411802329c1001600393c9000e00140018001005600bc000900f1386344c78480310c2e002a018c00108222af4411856d107e20843ad8a8f161d00ae0028003000200ac017c10b2b2630fa015c007039e000c40589c1196246840008823005600b630b81268057000420880030ada0f8441f8821085a188479e851516d6176418884db159e1032003c0032342000441180230c2e001a00dc00323410016002801b00562cac57a8b4308865242015c005033e006c0028ff910162724638882515c22eec8e34005800a006c7fc880b139231c441094eb2ba100160018005086100a60008411062a)) (q (ReplayFast.packedGroup 4 0x5a00ac00d0662005422a4013801a0004003842108ae00742388011000e001400083150026014c00f8029105e14cc2bf83b3233208440178d788027001c00680010842115c13f4011801a0cc402f8499001b00040038003021a1f9c000810d110600ea003c00b000a00040e7800d06de09c4008800710da07cc6638387044a0c0c22b82051d3e0fe477e4011858a00340008011000f0034000801300a2001a00ac0010822115a009c499001b000c00980030002331c001800d004e2fd4001801b0f7a002c0e78005020e1cdc30b8c31140e2c0c5bc8ae716f61af44058a8f2b4e08bc28681a713921a242b58ce304b205c42f940138002220c3be80130fce00044418005192e38f48f88cba80273e74000400b8002002c0098015037e331c21840138002002c4418013002a104422389e70636008c4fe8019074e02844dd83712b4a12bc0f88305052d00563f380138002002c0bf8013013a0582009c00d0017000c00584ab000230d4401886d08a6217c2d38365000a364498e83fd051a1864132400b800600740058486800b004c0008005006200b4004803523a5001601880010026001400a8b93027205fc3f34015802600c400a80330002008401ac1390fcd008600a8013006200848e980338002220c0028cc702fe1db45c183e70c06) (q (ReplayFast.packedGroup 2 0x2002c0a900030004003800d00260044663800306ca00740028679004a093a002c007001a004c0008011198e000c0bc800b000a07ba009c001198e005a006c001000e1084002800d0026005402890e7003200ac01b4019800e004c00c800d04fd005600680070026006400e801508e1006600084211d62) (ReplayFast.packedGroup 0 0x1001200140018331001e16f2002c0050012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2173071 : (runProg 6 (evenMask 217) (s2173071,get4 s2173071 0) p2173071).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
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
  intro h44 h52 h58 h59 h61 h64 h105 h115 h122 h126
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2173071 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z3037 121),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z856,Z3912,Z856,Z856⟩,Z1486,(R u44 Z2224 44)⟩,⟨⟨(R u71 Z301 71),(R u126 Z3304 126),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1031,Z3983,Z1031,Z1031⟩,(R Z1610 u64 64),Z2392⟩,⟨⟨Z507,Z3515,Z507,Z507⟩,⟨Z1200,Z4051,Z1200,Z1200⟩,Z1763,Z2583⟩,⟨⟨(R u70 Z673 70),Z3757,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1382,Z4120,Z1382,Z1382⟩,(R u70 Z1950 70),Z2792⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u61 (R u57 Z3116 57) 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z894,Z3930,Z894,Z894⟩,(R u126 Z1520 126),(R u44 Z2240 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3335,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1069 6),Z3999,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1628,Z2420⟩,⟨⟨Z554,Z3570,Z554,Z554⟩,⟨(R u121 Z1260 121),Z4068,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u44 Z1814 44),Z2688⟩,⟨⟨Z709,Z3789,Z709,Z709⟩,⟨Z1404,Z4139,Z1404,Z1404⟩,(R u71 Z2000 71),Z2823⟩⟩,⟨⟨⟨Z141,(R u126 (R Z3210 u122 122) 126),Z141,Z141⟩,⟨(R Z947 u115 115),Z3949,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1546,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z427,Z3385,Z427,Z427⟩,⟨Z1110,Z4017,Z1110,Z1110⟩,(R u65 Z1676 65),Z2463⟩,⟨⟨Z580,Z3616,Z580,Z580⟩,⟨(R Z1317 u122 122),Z4085,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1852,Z2732⟩,⟨⟨Z755,Z3858,Z755,Z755⟩,⟨Z1420,Z4158,Z1420,Z1420⟩,Z2049,Z2863⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3260 u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z991,Z3965,Z991,Z991⟩,Z1576,(R u126 Z2365 126)⟩,⟨⟨Z469,Z3445,Z469,Z469⟩,⟨(R u71 Z1155 71),Z4034,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1725,(R u121 Z2531 121)⟩,⟨⟨(R Z628 u69 69),Z3674,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1362,Z4103,Z1362,Z1362⟩,(R Z1904 u69 69),Z2759⟩,⟨⟨Z792,Z3883,Z792,Z792⟩,Z1459,(R (R Z2168 u105 105) u122 122),Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3052,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z866,Z3918,Z866,Z866⟩,(R Z1505 u62 62),(R u44 Z2228 44)⟩,⟨⟨(R u71 Z309 71),Z3308,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,Z3987,Z1037,Z1037⟩,Z1615,Z2401⟩,⟨⟨Z516,Z3525,Z516,Z516⟩,⟨Z1210,Z4055,Z1210,Z1210⟩,Z1777,(R Z2591 u122 122)⟩,⟨⟨(R u70 Z679 70),Z3762,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1386,Z4125,Z1386,Z1386⟩,(R u7 Z1965 7),(R u126 Z2797 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u61 (R u57 Z3123 57) 61),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z3934,Z898,Z898⟩,(R u126 Z1526 126),Z2276⟩,⟨⟨(R u1 Z370 1),Z3351,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),(R Z4003 u115 115),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1634,Z2425⟩,⟨⟨Z559,Z3577,Z559,Z559⟩,⟨(R (R Z1291 u25 25) u58 58),Z4072,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1832,Z2692⟩,⟨⟨(R u71 Z721 71),Z3803,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1408,Z4143,Z1408,Z1408⟩,Z2005,Z2836⟩⟩,⟨⟨⟨Z188,(R (R Z3236 u59 59) u64 64),Z188,Z188⟩,⟨Z951,Z3953,Z951,Z951⟩,Z1562,Z2329⟩,⟨⟨Z443,Z3401,Z443,Z443⟩,⟨(R u7 Z1122 7),Z4021,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1687 u105 105),Z2470⟩,⟨⟨(R Z602 u5 5),Z3621,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1321 u122 122),Z4090,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1880,Z2739⟩,⟨⟨Z771,Z3862,Z771,Z771⟩,⟨Z1424,Z4164,Z1424,Z1424⟩,Z2060,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u126 Z3292 126),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z995,Z3969,Z995,Z995⟩,Z1582,(R u126 Z2369 126)⟩,⟨⟨Z474,Z3470,Z474,Z474⟩,⟨Z1168,Z4038,Z1168,Z1168⟩,Z1733,Z2560⟩,⟨⟨(R u6 Z638 6),Z3691,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1370,(R Z4107 u115 115),Z1370,Z1370⟩,(R u6 Z1923 6),(R Z2778 u62 62)⟩,⟨⟨(R u65 Z821 65),Z3897,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1466,(R u44 Z2179 44),Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3087,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z876,Z3922,Z876,Z876⟩,(R u126 Z1511 126),(R u44 Z2232 44)⟩,⟨⟨(R u71 Z313 71),Z3317,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,Z3991,Z1045,Z1045⟩,Z1619,Z2411⟩,⟨⟨Z525,Z3548,Z525,Z525⟩,⟨Z1215,Z4059,Z1215,Z1215⟩,(R Z1798 u115 115),(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u7 Z691 7),Z3776,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1390,Z4129,Z1390,Z1390⟩,(R u7 Z1978 7),Z2808⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u126 Z3199 126),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z913,Z3941,Z913,Z913⟩,Z1537,(R u61 Z2292 61)⟩,⟨⟨(R u65 Z399 65),Z3372,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),Z4007,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1638,Z2433⟩,⟨⟨Z567,Z3598,Z567,Z567⟩,⟨(R Z1295 u58 58),Z4077,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1841,(R Z2696 u115 115)⟩,⟨⟨(R u71 Z729 71),Z3823,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1412,Z4148,Z1412,Z1412⟩,Z2028,Z2847⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3245,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z976 u52 52),Z3957,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1566,Z2356⟩,⟨⟨Z453,Z3415,Z453,Z453⟩,⟨(R u71 Z1139 71),Z4025,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1705,(R Z2483 u108 108)⟩,⟨⟨Z612,Z3639,Z612,Z612⟩,⟨(R (R Z1346 u25 25) u59 59),Z4094,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z1886,(R Z2748 u125 125)⟩,⟨⟨Z778,Z3866,Z778,Z778⟩,Z1428,Z2117,Z2888⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3296,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,Z3973,Z999,Z999⟩,Z1586,Z2377⟩,⟨⟨Z486,Z3498,Z486,Z486⟩,⟨Z1181,(R Z4042 u115 115),Z1181,Z1181⟩,Z1743,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u6 Z650 6),Z3716,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1374,Z4112,Z1374,Z1374⟩,(R u70 Z1935 70),Z2783⟩,⟨⟨(R u65 Z830 65),Z3902,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1477 u125 125),Z2214,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3101 u108 108) u122 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,Z3926,Z884,Z884⟩,(R u126 Z1516 126),(R u44 Z2236 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3321,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1055 u69 69),Z3995,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1624,Z2415⟩,⟨⟨Z529,Z3564,Z529,Z529⟩,⟨(R u121 Z1252 121),Z4064,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1803,Z2684⟩,⟨⟨(R u7 Z701 7),Z3783,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1394,(R Z4134 u115 115),Z1394,Z1394⟩,(R u71 Z1993 71),Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u126 (R (R Z3206 u122 122) u125 125) 126),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,Z3945,Z926,Z926⟩,Z1541,Z2311⟩,⟨⟨(R u65 Z411 65),Z3378,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1100 70),Z4013,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1653 1),(R u44 Z2446 44)⟩,⟨⟨(R Z576 u108 108),Z3612,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1303,Z4081,Z1303,Z1303⟩,Z1848,(R Z2723 u49 49)⟩,⟨⟨Z739,Z3829,Z739,Z739⟩,⟨Z1416,(R Z4153 u115 115),Z1416,Z1416⟩,Z2042,(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3256,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z986,Z3961,Z986,Z986⟩,Z1571,Z2360⟩,⟨⟨Z460,Z3427,Z460,Z460⟩,⟨(R u71 Z1148 71),Z4029,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1720,(R Z2487 u108 108)⟩,⟨⟨Z619,Z3645,Z619,Z619⟩,⟨Z1350,Z4098,Z1350,Z1350⟩,Z1895,(R Z2752 u125 125)⟩,⟨⟨Z787,Z3872,Z787,Z787⟩,(R Z1449 u25 25),(R (R (R Z2164 u105 105) u108 108) u122 122),Z2896⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3300,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1003,Z3979,Z1003,Z1003⟩,Z1592,Z2385⟩,⟨⟨Z496,Z3508,Z496,Z496⟩,⟨Z1191,Z4047,Z1191,Z1191⟩,Z1752,Z2573⟩,⟨⟨(R u70 Z664 70),Z3735,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1378,Z4116,Z1378,Z1378⟩,(R u70 Z1944 70),(R u126 Z2787 126)⟩,⟨⟨(R u65 Z837 65),Z3908,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1481,(R (R Z2219 u105 105) u108 108),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3038 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,Z3914,Z858,Z858⟩,Z1487,(R u44 Z2225 44)⟩,⟨⟨(R u71 Z302 71),(R u126 Z3305 126),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1032,Z3984,Z1032,Z1032⟩,(R Z1612 u64 64),Z2393⟩,⟨⟨Z510,Z3517,Z510,Z510⟩,⟨Z1202,Z4052,Z1202,Z1202⟩,Z1768,Z2586⟩,⟨⟨(R u70 Z674 70),Z3759,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1383,Z4122,Z1383,Z1383⟩,(R u70 Z1951 70),(R u126 Z2793 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u61 (R u57 Z3117 57) 61),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z895,Z3931,Z895,Z895⟩,(R u126 Z1522 126),(R u44 Z2241 44)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3337,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1071 6),Z4000,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1629,Z2421⟩,⟨⟨Z555,Z3572,Z555,Z555⟩,⟨(R u121 Z1261 121),Z4069,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1828,Z2689⟩,⟨⟨(R u71 Z714 71),Z3791,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1405,Z4140,Z1405,Z1405⟩,(R u71 Z2002 71),Z2824⟩⟩,⟨⟨⟨Z161,Z3211,Z161,Z161⟩,⟨(R Z948 u115 115),Z3950,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1547,(R Z2326 u125 125)⟩,⟨⟨Z431,Z3386,Z431,Z431⟩,⟨(R u7 Z1116 7),Z4018,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1679 65),Z2464⟩,⟨⟨Z587,Z3617,Z587,Z587⟩,⟨(R Z1318 u122 122),Z4086,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1857,Z2733⟩,⟨⟨Z758,Z3859,Z758,Z758⟩,⟨Z1421,Z4159,Z1421,Z1421⟩,Z2051,Z2869⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3261 u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z992,Z3966,Z992,Z992⟩,Z1578,Z2366⟩,⟨⟨Z471,Z3446,Z471,Z471⟩,⟨(R u71 Z1156 71),Z4035,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1727,(R u121 Z2532 121)⟩,⟨⟨(R Z630 u69 69),Z3680,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1365,Z4104,Z1365,Z1365⟩,Z1905,Z2765⟩,⟨⟨(R u1 Z795 1),Z3884,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1460,(R (R Z2169 u108 108) u122 122),Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z872,Z3919,Z872,Z872⟩,Z1508,(R u44 Z2229 44)⟩,⟨⟨(R u71 Z310 71),Z3309,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1039,Z3988,Z1039,Z1039⟩,Z1616,Z2404⟩,⟨⟨Z519,Z3545,Z519,Z519⟩,⟨Z1212,Z4056,Z1212,Z1212⟩,Z1783,(R Z2592 u122 122)⟩,⟨⟨Z682,Z3763,Z682,Z682⟩,⟨Z1387,(R Z4126 u115 115),Z1387,Z1387⟩,(R u7 Z1967 7),Z2802⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u61 (R u57 Z3124 57) 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,Z3937,Z902,Z902⟩,Z1528,(R u61 Z2279 61)⟩,⟨⟨(R u1 Z373 1),Z3352,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1086 70),(R Z4004 u115 115),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1635,Z2427⟩,⟨⟨Z561,Z3578,Z561,Z561⟩,⟨(R (R Z1292 u25 25) u58 58),Z4073,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1835,Z2693⟩,⟨⟨(R u71 Z723 71),Z3810,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1409,Z4144,Z1409,Z1409⟩,Z2011,Z2840⟩⟩,⟨⟨⟨Z189,Z3242,Z189,Z189⟩,⟨Z952,Z3954,Z952,Z952⟩,Z1563,Z2330⟩,⟨⟨Z448,Z3403,Z448,Z448⟩,⟨(R u7 Z1127 7),Z4022,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1693,Z2471⟩,⟨⟨Z607,Z3623,Z607,Z607⟩,⟨Z1322,Z4091,Z1322,Z1322⟩,Z1881,Z2742⟩,⟨⟨Z772,Z3863,Z772,Z772⟩,⟨Z1425,Z4166,Z1425,Z1425⟩,Z2061,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u126 Z3293 126),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z996,Z3970,Z996,Z996⟩,Z1583,(R u126 Z2371 126)⟩,⟨⟨Z477,Z3489,Z477,Z477⟩,⟨Z1172,Z4039,Z1172,Z1172⟩,Z1736,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨(R u6 Z641 6),Z3696,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1371,Z4108,Z1371,Z1371⟩,(R u6 Z1924 6),Z2780⟩,⟨⟨(R u65 Z824 65),Z3898,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1468,Z2188,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3096,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z878,Z3923,Z878,Z878⟩,Z1512,(R u44 Z2233 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3318,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1048,Z3992,Z1048,Z1048⟩,Z1620,Z2412⟩,⟨⟨Z526,Z3550,Z526,Z526⟩,⟨(R u121 Z1246 121),Z4060,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1799,(R (R Z2617 u49 49) u52 52)⟩,⟨⟨(R u7 Z694 7),Z3778,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1391,Z4131,Z1391,Z1391⟩,Z1979,Z2809⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u126 Z3200 126),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z916,Z3942,Z916,Z916⟩,Z1538,(R Z2298 u41 41)⟩,⟨⟨(R u65 Z402 65),Z3373,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1095 70),Z4008,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1639,Z2434⟩,⟨⟨Z570,Z3602,Z570,Z570⟩,⟨Z1296,Z4078,Z1296,Z1296⟩,Z1844,(R Z2697 u115 115)⟩,⟨⟨(R u71 Z730 71),Z3826,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1413,Z4149,Z1413,Z1413⟩,Z2033,(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3246,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z977 u52 52),Z3958,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1567,Z2357⟩,⟨⟨Z454,Z3422,Z454,Z454⟩,⟨(R u71 Z1142 71),(R Z4026 u115 115),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1707,(R Z2484 u108 108)⟩,⟨⟨Z613,Z3641,Z613,Z613⟩,⟨(R Z1347 u59 59),Z4095,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1889,Z2749⟩,⟨⟨Z781,Z3867,Z781,Z781⟩,(R u61 Z1432 61),(R u44 Z2132 44),Z2889⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3297,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1000,Z3974,Z1000,Z1000⟩,Z1587,Z2382⟩,⟨⟨Z490,Z3501,Z490,Z490⟩,⟨Z1184,Z4043,Z1184,Z1184⟩,Z1744,Z2568⟩,⟨⟨(R u6 Z651 6),Z3721,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1375,Z4113,Z1375,Z1375⟩,(R u70 Z1938 70),(R u126 Z2784 126)⟩,⟨⟨(R u65 Z832 65),Z3904,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1478 u125 125),Z2215,(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3102 u108 108) u122 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z886,(R Z3927 u115 115),Z886,Z886⟩,(R u126 Z1517 126),(R u44 Z2237 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3328,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z3996,Z1057,Z1057⟩,Z1625,Z2416⟩,⟨⟨(R u44 Z540 44),Z3566,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u121 Z1255 121),Z4065,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u44 Z1804 44),Z2685⟩,⟨⟨(R u7 Z703 7),Z3784,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1395,Z4135,Z1395,Z1395⟩,(R u71 Z1994 71),Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u126 (R (R Z3207 u122 122) u125 125) 126),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z929,Z3946,Z929,Z929⟩,Z1543,Z2317⟩,⟨⟨(R Z417 u105 105),Z3380,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1102 70),Z4014,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1661 u41 41) u49 49),(R u44 Z2448 44)⟩,⟨⟨(R Z577 u108 108),Z3613,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1307,Z4082,Z1307,Z1307⟩,(R Z1849 u108 108),Z2727⟩,⟨⟨Z745,Z3830,Z745,Z745⟩,⟨Z1417,(R Z4154 u115 115),Z1417,Z1417⟩,Z2043,(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3257,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z987,Z3962,Z987,Z987⟩,Z1572,(R u126 Z2361 126)⟩,⟨⟨Z463,Z3434,Z463,Z463⟩,⟨(R u71 Z1150 71),Z4031,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1721,(R u121 Z2519 121)⟩,⟨⟨Z622,Z3649,Z622,Z622⟩,⟨Z1351,Z4099,Z1351,Z1351⟩,(R Z1900 u69 69),Z2753⟩,⟨⟨Z789,Z3875,Z789,Z789⟩,Z1455,(R (R Z2165 u105 105) u108 108),Z2897⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u126 Z3301 126),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z3980,Z1004,Z1004⟩,Z1595,Z2386⟩,⟨⟨Z503,Z3509,Z503,Z503⟩,⟨Z1194,Z4048,Z1194,Z1194⟩,Z1754,Z2577⟩,⟨⟨(R u70 Z667 70),Z3749,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1379,(R Z4117 u115 115),Z1379,Z1379⟩,(R u70 Z1946 70),(R u126 Z2788 126)⟩,⟨⟨Z840,Z3909,Z840,Z840⟩,Z1482,(R (R Z2220 u105 105) u108 108),(R u121 Z3026 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z3041 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z860,Z3916,Z860,Z860⟩,Z1492,(R u44 Z2226 44)⟩,⟨⟨(R u71 Z303 71),(R u126 Z3306 126),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1034,Z3985,Z1034,Z1034⟩,(R Z1613 u64 64),Z2394⟩,⟨⟨Z512,Z3521,Z512,Z512⟩,⟨Z1204,Z4053,Z1204,Z1204⟩,Z1773,(R Z2588 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3760,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1384,Z4123,Z1384,Z1384⟩,Z1952,(R u126 Z2794 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u61 (R u57 Z3118 57) 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z896,Z3932,Z896,Z896⟩,(R u126 Z1523 126),(R u44 Z2242 44)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3339,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1073 6),Z4001,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1631,Z2422⟩,⟨⟨Z556,Z3574,Z556,Z556⟩,⟨Z1263,Z4070,Z1263,Z1263⟩,Z1829,Z2690⟩,⟨⟨(R u71 Z717 71),Z3792,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1406,(R Z4141 u115 115),Z1406,Z1406⟩,(R u71 Z2003 71),Z2834⟩⟩,⟨⟨⟨Z163,(R u61 Z3226 61),Z163,Z163⟩,⟨(R Z949 u115 115),Z3951,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1560,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z437,Z3388,Z437,Z437⟩,⟨(R u7 Z1118 7),Z4019,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1682 65),Z2465⟩,⟨⟨Z593,Z3619,Z593,Z593⟩,⟨(R Z1319 u122 122),Z4087,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1863,Z2736⟩,⟨⟨Z761,Z3860,Z761,Z761⟩,⟨Z1422,Z4161,Z1422,Z1422⟩,Z2054,Z2875⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3263 u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z993,(R Z3967 u115 115),Z993,Z993⟩,Z1579,(R u126 Z2367 126)⟩,⟨⟨Z472,Z3456,Z472,Z472⟩,⟨Z1158,Z4036,Z1158,Z1158⟩,Z1730,(R Z2537 u115 115)⟩,⟨⟨(R Z631 u69 69),Z3689,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1367,Z4105,Z1367,Z1367⟩,(R u6 Z1918 6),Z2766⟩,⟨⟨(R u1 Z798 1),Z3886,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1462,Z2170,Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3083,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,Z3920,Z873,Z873⟩,Z1509,(R u44 Z2230 44)⟩,⟨⟨(R u71 Z311 71),Z3310,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z3989,Z1041,Z1041⟩,Z1617,Z2409⟩,⟨⟨Z521,Z3546,Z521,Z521⟩,⟨Z1213,(R Z4057 u115 115),Z1213,Z1213⟩,(R Z1795 u115 115),(R Z2593 u122 122)⟩,⟨⟨Z686,Z3764,Z686,Z686⟩,⟨Z1388,Z4127,Z1388,Z1388⟩,(R u7 Z1976 7),Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R u61 Z3129 61) u62 62),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z3938,Z905,Z905⟩,Z1534,(R u61 Z2284 61)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3353,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1089 70),Z4005,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1636,Z2430⟩,⟨⟨Z564,Z3579,Z564,Z564⟩,⟨(R (R Z1293 u25 25) u58 58),Z4074,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1837,(R Z2694 u115 115)⟩,⟨⟨(R u71 Z726 71),Z3816,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1410,Z4146,Z1410,Z1410⟩,Z2019,Z2841⟩⟩,⟨⟨⟨Z190,Z3243,Z190,Z190⟩,⟨(R Z973 u52 52),Z3955,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1564,Z2333⟩,⟨⟨Z450,Z3410,Z450,Z450⟩,⟨(R u7 Z1129 7),Z4023,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1699,Z2477⟩,⟨⟨Z609,Z3632,Z609,Z609⟩,⟨(R (R Z1344 u25 25) u59 59),Z4092,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1883,Z2745⟩,⟨⟨Z775,Z3864,Z775,Z775⟩,Z1426,Z2062,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u126 Z3294 126),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z997,Z3971,Z997,Z997⟩,Z1584,(R u126 Z2372 126)⟩,⟨⟨Z480,Z3491,Z480,Z480⟩,⟨Z1174,Z4040,Z1174,Z1174⟩,Z1741,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R u6 Z644 6),Z3708,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1372,Z4109,Z1372,Z1372⟩,(R u6 Z1925 6),(R u126 Z2781 126)⟩,⟨⟨(R u65 Z826 65),Z3900,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1471,(R (R Z2196 u41 41) u59 59),Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3099 u108 108) u122 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z880,Z3924,Z880,Z880⟩,Z1513,(R u44 Z2234 44)⟩,⟨⟨Z315,Z3319,Z315,Z315⟩,⟨(R Z1051 u69 69),Z3993,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1622,Z2413⟩,⟨⟨Z527,Z3551,Z527,Z527⟩,⟨(R u121 Z1249 121),Z4062,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1800,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u7 Z695 7),Z3780,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1392,Z4132,Z1392,Z1392⟩,(R u71 Z1988 71),Z2811⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u126 Z3204 126),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z919,Z3943,Z919,Z919⟩,Z1539,Z2304⟩,⟨⟨(R u65 Z405 65),Z3375,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z4009,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1640,Z2435⟩,⟨⟨Z574,Z3603,Z574,Z574⟩,⟨Z1297,Z4079,Z1297,Z1297⟩,(R Z1846 u108 108),(R Z2698 u115 115)⟩,⟨⟨(R u71 Z732 71),Z3827,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1414,Z4150,Z1414,Z1414⟩,Z2038,(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3247,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z981,Z3959,Z981,Z981⟩,Z1569,(R u126 Z2358 126)⟩,⟨⟨Z457,Z3424,Z457,Z457⟩,⟨(R u71 Z1144 71),Z4027,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1710,Z2485⟩,⟨⟨Z616,Z3642,Z616,Z616⟩,⟨(R (R Z1348 u25 25) u59 59),(R Z4096 u115 115),(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z1890,(R Z2750 u125 125)⟩,⟨⟨Z784,Z3868,Z784,Z784⟩,(R u61 Z1443 61),(R (R Z2142 u41 41) u58 58),Z2890⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3298,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1001,Z3977,Z1001,Z1001⟩,Z1589,Z2383⟩,⟨⟨Z493,Z3505,Z493,Z493⟩,⟨Z1186,Z4044,Z1186,Z1186⟩,Z1745,Z2570⟩,⟨⟨Z656,Z3722,Z656,Z656⟩,⟨Z1376,Z4114,Z1376,Z1376⟩,(R u70 Z1940 70),Z2785⟩,⟨⟨(R u65 Z834 65),Z3906,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1479 u125 125),(R (R Z2217 u105 105) u108 108),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3103 u108 108),Z35,Z35⟩,⟨Z889,(R Z3928 u115 115),Z889,Z889⟩,Z1518,(R u44 Z2238 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3331,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1060 6),Z3997,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1626,Z2418⟩,⟨⟨(R u44 Z545 44),Z3568,(R u44 Z545 44),(R u44 Z545 44)⟩,⟨(R u121 Z1257 121),Z4066,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u44 Z1808 44),Z2686⟩,⟨⟨(R u7 Z704 7),Z3786,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1402,Z4136,Z1402,Z1402⟩,(R u71 Z1997 71),Z2817⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u126 (R Z3208 u125 125) 126),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z3947,Z935,Z935⟩,Z1544,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z421,Z3382,Z421,Z421⟩,⟨(R u70 Z1103 70),Z4015,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1670 65),(R u44 Z2453 44)⟩,⟨⟨(R Z578 u108 108),Z3614,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1309,Z4083,Z1309,Z1309⟩,(R Z1850 u108 108),Z2729⟩,⟨⟨Z749,Z3832,Z749,Z749⟩,⟨Z1418,(R Z4155 u115 115),Z1418,Z1418⟩,Z2045,Z2859⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3258 u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z988,Z3963,Z988,Z988⟩,Z1573,Z2362⟩,⟨⟨Z466,Z3441,Z466,Z466⟩,⟨(R u71 Z1152 71),Z4032,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1722,(R u121 Z2522 121)⟩,⟨⟨Z625,Z3651,Z625,Z625⟩,⟨Z1354,Z4101,Z1354,Z1354⟩,(R Z1901 u69 69),Z2754⟩,⟨⟨Z790,Z3880,Z790,Z790⟩,Z1456,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2898⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u126 Z3302 126),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1025 u5 5),Z3981,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1601,Z2388⟩,⟨⟨Z504,Z3510,Z504,Z504⟩,⟨Z1196,Z4049,Z1196,Z1196⟩,Z1758,Z2579⟩,⟨⟨(R u70 Z668 70),Z3750,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1380,Z4118,Z1380,Z1380⟩,(R u70 Z1947 70),(R u126 Z2790 126)⟩,⟨⟨Z845,Z3910,Z845,Z845⟩,Z1483,(R Z2221 u108 108),(R u121 Z3028 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3050 u115 115),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z863,Z3917,Z863,Z863⟩,Z1493,(R u44 Z2227 44)⟩,⟨⟨(R u71 Z308 71),Z3307,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,Z3986,Z1035,Z1035⟩,Z1614,Z2399⟩,⟨⟨Z513,Z3524,Z513,Z513⟩,⟨Z1207,Z4054,Z1207,Z1207⟩,Z1774,(R Z2589 u122 122)⟩,⟨⟨(R u70 Z677 70),Z3761,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1385,Z4124,Z1385,Z1385⟩,Z1958,(R u126 Z2796 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u61 (R u57 Z3122 57) 61),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z897,Z3933,Z897,Z897⟩,(R u126 Z1525 126),(R u44 Z2243 44)⟩,⟨⟨Z368,Z3341,Z368,Z368⟩,⟨(R u6 Z1074 6),Z4002,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1633,Z2424⟩,⟨⟨Z558,Z3575,Z558,Z558⟩,⟨Z1269,(R Z4071 u115 115),Z1269,Z1269⟩,Z1831,Z2691⟩,⟨⟨(R u71 Z720 71),Z3801,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1407,Z4142,Z1407,Z1407⟩,(R u71 Z2004 71),Z2835⟩⟩,⟨⟨⟨Z187,(R u61 Z3227 61),Z187,Z187⟩,⟨(R Z950 u115 115),Z3952,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1561,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z440,Z3390,Z440,Z440⟩,⟨(R u7 Z1120 7),Z4020,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1685 65),Z2469⟩,⟨⟨(R Z601 u5 5),Z3620,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1320 u122 122),Z4089,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z1874 u5 5),Z2738⟩,⟨⟨Z766,Z3861,Z766,Z766⟩,⟨Z1423,Z4162,Z1423,Z1423⟩,Z2059,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u126 Z3291 126),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z994,(R Z3968 u115 115),Z994,Z994⟩,Z1581,Z2368⟩,⟨⟨Z473,Z3465,Z473,Z473⟩,⟨Z1163,Z4037,Z1163,Z1163⟩,Z1731,Z2541⟩,⟨⟨Z633,Z3690,Z633,Z633⟩,⟨Z1369,Z4106,Z1369,Z1369⟩,(R u6 Z1921 6),(R Z2777 u62 62)⟩,⟨⟨(R u1 Z804 1),Z3896,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1465,(R u44 Z2175 44),Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3085,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,Z3921,Z875,Z875⟩,Z1510,(R u44 Z2231 44)⟩,⟨⟨(R u71 Z312 71),Z3315,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z3990,Z1043,Z1043⟩,Z1618,Z2410⟩,⟨⟨Z522,Z3547,Z522,Z522⟩,⟨Z1214,Z4058,Z1214,Z1214⟩,(R Z1797 u115 115),(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u7 Z688 7),Z3775,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1389,Z4128,Z1389,Z1389⟩,(R u7 Z1977 7),Z2807⟩⟩,⟨⟨⟨Z88,(R u126 Z3198 126),Z88,Z88⟩,⟨Z907,Z3940,Z907,Z907⟩,Z1535,(R u61 Z2286 61)⟩,⟨⟨(R u65 Z396 65),Z3359,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z4006,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1637,Z2432⟩,⟨⟨Z565,Z3591,Z565,Z565⟩,⟨(R (R Z1294 u25 25) u58 58),Z4076,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1838,(R Z2695 u115 115)⟩,⟨⟨(R u71 Z727 71),Z3817,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1411,(R Z4147 u115 115),Z1411,Z1411⟩,Z2025,Z2846⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3244,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z975 u52 52),Z3956,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1565,(R Z2353 u62 62)⟩,⟨⟨Z451,Z3413,Z451,Z451⟩,⟨(R u7 Z1130 7),Z4024,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1701,(R Z2482 u108 108)⟩,⟨⟨Z610,Z3635,Z610,Z610⟩,⟨(R (R Z1345 u25 25) u59 59),Z4093,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1884,(R Z2747 u125 125)⟩,⟨⟨Z777,Z3865,Z777,Z777⟩,Z1427,Z2063,Z2886⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3295,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z3972,Z998,Z998⟩,Z1585,(R u126 Z2374 126)⟩,⟨⟨Z484,Z3495,Z484,Z484⟩,⟨Z1178,Z4041,Z1178,Z1178⟩,Z1742,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R u6 Z647 6),Z3713,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1373,Z4110,Z1373,Z1373⟩,Z1926,Z2782⟩,⟨⟨(R u65 Z828 65),Z3901,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1476 u125 125),Z2213,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3100 u122 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z3925,Z882,Z882⟩,(R u126 Z1514 126),(R u44 Z2235 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3320,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1053 u69 69),Z3994,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1623,Z2414⟩,⟨⟨Z528,Z3563,Z528,Z528⟩,⟨(R u121 Z1251 121),Z4063,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u44 Z1801 44),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u7 Z697 7),Z3782,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1393,Z4133,Z1393,Z1393⟩,(R u71 Z1991 71),Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u126 (R (R Z3205 u122 122) u125 125) 126),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,Z3944,Z925,Z925⟩,Z1540,Z2306⟩,⟨⟨(R u65 Z408 65),Z3376,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1099 70),Z4010,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1644 1),Z2444⟩,⟨⟨(R Z575 u108 108),Z3611,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1301,Z4080,Z1301,Z1301⟩,(R Z1847 u108 108),Z2700⟩,⟨⟨Z735,Z3828,Z735,Z735⟩,⟨Z1415,Z4152,Z1415,Z1415⟩,Z2039,(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3254,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z984,Z3960,Z984,Z984⟩,Z1570,Z2359⟩,⟨⟨Z459,Z3425,Z459,Z459⟩,⟨(R u71 Z1146 71),Z4028,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1715,(R Z2486 u108 108)⟩,⟨⟨Z618,Z3644,Z618,Z618⟩,⟨Z1349,Z4097,Z1349,Z1349⟩,Z1892,(R Z2751 u125 125)⟩,⟨⟨Z786,Z3870,Z786,Z786⟩,(R u61 Z1444 61),Z2161,Z2892⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3299,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1002,Z3978,Z1002,Z1002⟩,Z1590,Z2384⟩,⟨⟨Z495,Z3506,Z495,Z495⟩,⟨Z1190,Z4045,Z1190,Z1190⟩,Z1746,Z2571⟩,⟨⟨(R u70 Z661 70),Z3733,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1377,Z4115,Z1377,Z1377⟩,(R u70 Z1941 70),Z2786⟩,⟨⟨(R u65 Z835 65),Z3907,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1480 u125 125),(R (R Z2218 u105 105) u108 108),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3104 u108 108) u122 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z892,Z3929,Z892,Z892⟩,Z1519,(R u44 Z2239 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3333,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z3998,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1627,Z2419⟩,⟨⟨Z548,Z3569,Z548,Z548⟩,⟨(R u121 Z1258 121),Z4067,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1812,Z2687⟩,⟨⟨(R u7 Z706 7),Z3787,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1403,Z4137,Z1403,Z1403⟩,(R u71 Z1999 71),Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u126 (R (R Z3209 u122 122) u125 125) 126),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z945,Z3948,Z945,Z945⟩,Z1545,(R Z2324 u105 105)⟩,⟨⟨Z424,Z3384,Z424,Z424⟩,⟨Z1105,Z4016,Z1105,Z1105⟩,(R u65 Z1673 65),(R Z2459 u64 64)⟩,⟨⟨(R Z579 u108 108),Z3615,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1312,(R Z4084 u115 115),Z1312,Z1312⟩,(R Z1851 u108 108),Z2730⟩,⟨⟨Z751,Z3854,Z751,Z751⟩,⟨Z1419,(R Z4157 u115 115),Z1419,Z1419⟩,Z2048,Z2862⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3259 u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z990,Z3964,Z990,Z990⟩,Z1575,(R u126 Z2363 126)⟩,⟨⟨Z468,Z3443,Z468,Z468⟩,⟨(R u71 Z1153 71),Z4033,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1724,(R u121 Z2523 121)⟩,⟨⟨(R Z627 u69 69),Z3661,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1360,Z4102,Z1360,Z1360⟩,(R Z1902 u69 69),Z2757⟩,⟨⟨Z791,Z3881,Z791,Z791⟩,Z1457,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2899⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u126 Z3303 126),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1027 u5 5),Z3982,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1609 u64 64),Z2390⟩,⟨⟨Z506,Z3512,Z506,Z506⟩,⟨Z1198,Z4050,Z1198,Z1198⟩,Z1760,Z2580⟩,⟨⟨(R u70 Z670 70),Z3756,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1381,Z4119,Z1381,Z1381⟩,(R u70 Z1949 70),Z2791⟩,⟨⟨Z854,Z3911,Z854,Z854⟩,Z1484,(R Z2222 u105 105),(R u121 Z3029 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2173071 ok2173071)
