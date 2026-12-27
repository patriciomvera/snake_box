import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2447587 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1144045712696787118) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 1106053) (lf 55528894308389) (lf 55528894308389)) (lf 11658900734476825231388) (lf 122610110881991)) (node (node (lf 1695889) (lf 17114579134) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 16644104312) (lf 58827831877675) (lf 58827831877675)) (lf 13624713411) (lf 990912328639266970)) (node (node (lf 47832446984211) (lf 3408169) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879686313) (lf 109963242962996) (lf 11879686313) (lf 11879686313)) (lf 8560262142083443769540) (lf 7181475939)) (node (node (lf 6241624093) (lf 3391835) (lf 6241624093) (lf 6241624093)) (node (lf 31339772813353) (lf 138553766936676) (lf 31339772813353) (lf 31339772813353)) (lf 1712209) (lf 16712016041))) (node (node (node (lf 172037) (lf 1007699) (lf 172037) (lf 172037)) (node (lf 8412526040113556504708) (lf 13422862408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100905971869) (lf 5973401673)) (node (node (lf 1712273) (lf 3293443) (lf 1712273) (lf 1712273)) (node (lf 1053944579064430763) (lf 13422960712) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042086981) (lf 121510733455565)) (node (node (lf 1253401) (lf 3359031) (lf 1253401) (lf 1253401)) (node (lf 12148170915) (lf 12214648886) (lf 12148170915) (lf 12148170915)) (lf 129206375243971) (lf 59930430971973)) (node (node (lf 6375596059) (lf 3408231) (lf 6375596059) (lf 6375596059)) (lf 12416639129) (lf 5839151123) (lf 1071986469458690250))) (node (node (node (lf 40134926082057) (lf 16711876792) (lf 40134926082057) (lf 40134926082057)) (node (lf 100616656707747) (lf 16912523388) (lf 100616656707747) (lf 100616656707747)) (lf 17114325167) (lf 119311441764553)) (node (node (lf 12013756563) (lf 3326221) (lf 12013756563) (lf 12013756563)) (node (lf 12685025453) (lf 16912621692) (lf 12685025453) (lf 12685025453)) (lf 8412670172895966150788) (lf 6376087583)) (node (node (lf 119307817394325) (lf 3195205) (lf 119307817394325) (lf 119307817394325)) (node (lf 11363464596172608667668) (lf 117661166649416) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497029) (lf 1062977070778040484)) (node (node (lf 1318945) (lf 3391859) (lf 1318945) (lf 1318945)) (lf 1531963) (lf 51132995625029) (lf 16980484331))) (node (node (node (lf 1417361) (lf 8389501021) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678582280) (lf 12483354682) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12685090993) (lf 104576584825608357357961290)) (node (node (lf 117108525670547) (lf 3522841) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 139648178307096) (lf 11879702695) (lf 11879702695)) (lf 927851487757353094) (lf 140202699579551)) (node (node (lf 102815008792731) (lf 3457357) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638307581975) (lf 119861129461846) (lf 34638307581975) (lf 34638307581975)) (lf 5302214727) (lf 57731273498697)) (node (node (lf 11208532131) (lf 3391869) (lf 11208532131) (lf 11208532131)) (lf 105015911211163) (lf 121510330671253) (lf 1957999)))) (node (node (node (node (lf 1204357) (lf 16040927409) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 1187973) (lf 99517145063587) (lf 99517145063587)) (lf 16980091067) (lf 118211661586583)) (node (node (lf 1433759) (lf 1040509) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 17046757502) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14161600707) (lf 6241869901)) (node (node (lf 100615582834835) (lf 3195179) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466419) (lf 125356405981236) (lf 1466419) (lf 1466419)) (lf 8560262142083443769480) (lf 6913024035)) (node (node (lf 14832345243) (lf 3375457) (lf 14832345243) (lf 14832345243)) (node (lf 66524279136297) (lf 16912449638) (lf 66524279136297) (lf 66524279136297)) (lf 114912858317001) (lf 1925227))) (node (node (node (lf 1220741) (lf 679987) (lf 1220741) (lf 1220741)) (node (lf 30239321546787) (lf 14362386518) (lf 30239321546787) (lf 30239321546787)) (lf 34638576148511) (lf 48934106505241)) (node (node (lf 3422724115) (lf 3482023) (lf 3422724115) (lf 3422724115)) (node (lf 7315234859) (lf 14362484822) (lf 7315234859) (lf 7315234859)) (lf 117111478853827) (lf 139103053766813)) (node (node (lf 48932092846103) (lf 3506487) (lf 48932092846103) (lf 48932092846103)) (node (lf 12282388627) (lf 139650191573046) (lf 12282388627) (lf 12282388627)) (lf 129207314800843) (lf 13134568226422340206660)) (node (node (lf 86441664369572614550798358) (lf 3539303) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136901614297241) (lf 14698586323) (lf 1071985919098699946))) (node (node (node (lf 6198790635083801870468) (lf 8523849851) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 819750800968704134) (lf 1187847) (lf 819750800968704134) (lf 819750800968704134)) (lf 140200551866551) (lf 119311441666201)) (node (node (lf 29138736029715) (lf 3260687) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906349229) (lf 98966247473176) (lf 15906349229) (lf 15906349229)) (lf 56629748359235) (lf 8523604047)) (node (node (lf 7969714099905612644488) (lf 3211591) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916265447573) (lf 128656283091016) (lf 103916265447573) (lf 103916265447573)) (lf 14832738507) (lf 57731273482279)) (node (node (lf 10805829789) (lf 3539315) (lf 10805829789) (lf 10805829789)) (lf 67624193450011) (lf 12544200349672429731908) (lf 130307900350669))) (node (node (node (lf 1679493) (lf 139104127525053) (lf 1679493) (lf 1679493)) (node (lf 128104984289447) (lf 14228185172) (lf 128104984289447) (lf 128104984289447)) (lf 104466222612640) (lf 104576584825607806998102042)) (node (node (lf 117110136316053) (lf 3277083) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 109962437656616) (lf 12819226795) (lf 12819226795)) (lf 44535120453701) (lf 1144036915530023070)) (node (node (lf 102815008776339) (lf 3391829) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437260579666835849238) (lf 136353804124246) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7449862223) (lf 57731273269289)) (node (node (lf 11476983971) (lf 3359103) (lf 11476983971) (lf 11476983971)) (lf 855787295844155546) (lf 990909030104334484) (lf 69826438324303)))) (node (node (node (node (lf 1335431) (lf 15638077617) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 11275378728) (lf 125906229436579) (lf 125906229436579)) (lf 139100906021037) (lf 972895731106496662)) (node (node (lf 1187857) (lf 3162371) (lf 1187857) (lf 1187857)) (node (lf 129204227498147) (lf 11275477032) (lf 129204227498147) (lf 129204227498147)) (lf 8338874188302428700867) (lf 68725718605909)) (node (node (lf 118209782161559) (lf 3211569) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187603) (lf 138550545711156) (lf 3557187603) (lf 3557187603)) (lf 58829979623499) (lf 15369789635)) (node (node (lf 12684861589) (lf 3514795) (lf 12684861589) (lf 12684861589)) (node (lf 66524279119897) (lf 139653681234026) (lf 66524279119897) (lf 66524279119897)) (lf 941365585509941392) (lf 109412288176133265261609002))) (node (node (node (lf 73735) (lf 1728691) (lf 73735) (lf 73735)) (node (lf 56628540153895) (lf 15301910628) (lf 56628540153895) (lf 56628540153895)) (lf 69823216672815) (lf 5973385241)) (node (node (lf 3422773267) (lf 3178761) (lf 3422773267) (lf 3422773267)) (node (lf 4094009381) (lf 15302008932) (lf 4094009381) (lf 4094009381)) (lf 125908377182403) (lf 995415378645057692)) (node (node (lf 88520954929301) (lf 3391803) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482805) (lf 119859250413626) (lf 1482805) (lf 1482805)) (lf 1053962173398221003) (lf 13134568226422339960868)) (node (node (lf 14966595743) (lf 3457387) (lf 14966595743) (lf 14966595743)) (lf 101716973658265) (lf 14430134467) (lf 59930565189677))) (node (node (node (lf 368657) (lf 8523833451) (lf 368657) (lf 368657)) (node (lf 22542605918217) (lf 10201653272) (lf 22542605918217) (lf 22542605918217)) (lf 140200551833759) (lf 136903762026649)) (node (node (lf 46731190542357) (lf 3162391) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228259887) (lf 116558433779736) (lf 4228259887) (lf 4228259887)) (lf 56630687883331) (lf 69825364418639)) (node (node (lf 7969822190145161560200) (lf 3408201) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 828761849185206420) (lf 117661971955796) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906513101) (lf 13208364209916567371846)) (node (node (lf 1335331) (lf 3424633) (lf 1335331) (lf 1335331)) (lf 94905178124558541550665754) (lf 12544200349672429617172) (lf 16980484325))) (node (node (node (lf 918828892453732484) (lf 139104060407996) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 14630838362) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1597507) (lf 121510733439179)) (node (node (lf 7822230220957683957892) (lf 3391779) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 125355600674856) (lf 16040583343) (lf 16040583343)) (lf 99135754527527676485877768) (lf 778273)) (node (node (lf 837756402579759250) (lf 3539285) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015642841239) (lf 14630568026) (lf 105015642841239) (lf 105015642841239)) (lf 16040730831) (lf 66527500509225)) (node (node (lf 15235113123) (lf 3473791) (lf 15235113123) (lf 15235113123)) (lf 33539064504365) (lf 52232641470487) (lf 13503584176538449985582)))) (node (node (node (node (lf 1597603) (lf 130857723101360) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 12214902838) (lf 125906229502117) (lf 125906229502117)) (lf 16980091061) (lf 5973401685)) (node (node (lf 663569) (lf 3227907) (lf 663569) (lf 663569)) (node (lf 129205167055019) (lf 12215001142) (lf 129205167055019) (lf 129205167055019)) (lf 55531042021443) (lf 8389369941)) (node (node (lf 6715326495144419672198) (lf 3424565) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3959840803) (lf 116560447045686) (lf 3959840803) (lf 3959840803)) (lf 12175328513094859710530) (lf 1053967672365564066)) (node (node (lf 2214846487) (lf 3457381) (lf 2214846487) (lf 2214846487)) (lf 101717107974313) (lf 5704933443) (lf 130307900334283))) (node (node (node (lf 1122439) (lf 1693419987324829752) (lf 1122439) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 15704563818) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 17114325179) (lf 8120901705)) (node (node (lf 14161191059) (lf 3195149) (lf 14161191059) (lf 14161191059)) (node (lf 11611234469) (lf 15704662122) (lf 11611234469) (lf 11611234469)) (lf 125908377247941) (lf 1826911)) (node (node (lf 119307817394327) (lf 3277117) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363464596172608782372) (lf 136351925076026) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241755211) (lf 130307497681093)) (node (node (lf 12819095703) (lf 3244399) (lf 12819095703) (lf 12819095703)) (lf 16711622825) (lf 8043744303020015894674) (lf 68726792429613))) (node (node (node (lf 630789) (lf 8255266875) (lf 630789) (lf 630789)) (node (lf 89462576903014139050622984) (lf 12080701492) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12819341473) (lf 1117012018962530456)) (node (node (lf 83418980840616371454885892) (lf 3375385) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228243495) (lf 10201382936) (lf 4228243495) (lf 4228243495)) (lf 113812943986883) (lf 122610245099679)) (node (node (lf 50031738740763) (lf 3162443) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638441930775) (lf 128657088397396) (lf 34638441930775) (lf 34638441930775)) (lf 8707854109071898132676) (lf 13208364209916567142438)) (node (node (lf 6644080675) (lf 3539321) (lf 6644080675) (lf 6644080675)) (lf 105016045559963) (lf 121510330785989) (lf 16980484269))) (node (node (node (lf 647215) (lf 14093884496544365527102) (lf 647215) (lf 647215)) (node (lf 8560118009301034123400) (lf 1106022) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644342851) (lf 999920078253867210)) (node (node (lf 47830433718291) (lf 3211559) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702701) (lf 138549740404776) (lf 11879702701) (lf 11879702701)) (lf 128107668906183) (lf 663585)) (node (node (lf 2214830107) (lf 3473751) (lf 2214830107) (lf 2214830107)) (node (lf 828762948696850582) (lf 139652607492186) (lf 828762948696850582) (lf 828762948696850582)) (lf 14966972615) (lf 136904835899593)) (node (node (lf 55528088969251) (lf 3277185) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860061) (lf 12617969311018801217558) (lf 17114718415))))) (node (node (node (node (node (lf 286725) (lf 16040960233) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 139269) (lf 55528894341157) (lf 55528894341157)) (lf 12685107381) (lf 122610110881943)) (node (node (lf 1302663) (lf 140203706269886) (lf 1302663) (lf 1302663)) (node (lf 58827026554915) (lf 16912449543) (lf 58827026554915) (lf 58827026554915)) (lf 14161584323) (lf 999919527894007962)) (node (node (lf 47832447049751) (lf 3457321) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879686313) (lf 116560312827956) (lf 11879686313) (lf 11879686313)) (lf 7969930299079227113608) (lf 6778806307)) (node (node (lf 10805813403) (lf 3440987) (lf 10805813403) (lf 10805813403)) (node (lf 31339772813337) (lf 139653278580836) (lf 31339772813337) (lf 31339772813337)) (lf 5436465225) (lf 15638012073))) (node (node (node (lf 303109) (lf 1007667) (lf 303109) (lf 303109)) (node (lf 8412526040113757855876) (lf 14227767301) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298010295745849426076) (lf 8120901719)) (node (node (lf 1204243) (lf 3326211) (lf 1204243) (lf 1204243)) (node (lf 1053944579064422562) (lf 14227767313) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 97926681079912863791333380) (lf 139103053766869)) (node (node (lf 13745439023113) (lf 3408183) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170899) (lf 128655075131446) (lf 12148170899) (lf 12148170899)) (lf 129207314784459) (lf 59930430971941)) (node (node (lf 4228112407) (lf 3424615) (lf 4228112407) (lf 4228112407)) (lf 16711622839) (lf 6107586627) (lf 1071986469458690218))) (node (node (node (lf 79791760533807327459983364) (lf 136904768684216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059377319) (lf 17046683653) (lf 100617059377319) (lf 100617059377319)) (lf 17114325151) (lf 136903762043093)) (node (node (lf 14161240211) (lf 3162383) (lf 14161240211) (lf 14161240211)) (node (lf 15906250925) (lf 17046683665) (lf 15906250925) (lf 15906250925)) (lf 8412670172896167501956) (lf 6376054863)) (node (node (lf 101715094446217) (lf 3227973) (lf 101715094446217) (lf 101715094446217)) (node (lf 101716973740197) (lf 119860189937736) (lf 101716973740197) (lf 101716973740197)) (lf 100344827939109294114947140) (lf 1044961022799544484)) (node (node (lf 2214846489) (lf 3424627) (lf 2214846489) (lf 2214846489)) (lf 34638710399003) (lf 46734814781461) (lf 15906726093))) (node (node (node (lf 1679505) (lf 8389500989) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678565896) (lf 13422362631) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 12685025441) (lf 104576584825608357357961242)) (node (node (lf 117110136283283) (lf 3162395) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 98967321215016) (lf 12819243183) (lf 12819243183)) (lf 963880284776317062) (lf 1144036915530088654)) (node (node (lf 120407194837147) (lf 3178833) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579666835947558) (lf 125358687682646) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7449731147) (lf 57731273498665)) (node (node (lf 11476967587) (lf 3416479) (lf 11476967587) (lf 11476967587)) (lf 102816351084699) (lf 990910679573217476) (lf 69826438324327)))) (node (node (node (node (lf 1335429) (lf 15906709713) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 10200743941) (lf 125905424130211) (lf 125905424130211)) (lf 103916399665325) (lf 122609976533143)) (node (node (lf 1695903) (lf 1040505) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 10200743953) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235342531) (lf 8389369947)) (node (node (lf 118207768879251) (lf 3260715) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691421747) (lf 12080431156) (lf 3691421747) (lf 3691421747)) (lf 8560262142083443753096) (lf 7181459523)) (node (node (lf 10805813397) (lf 3408225) (lf 10805813397) (lf 10805813397)) (node (lf 66524279136281) (lf 17046683750) (lf 66524279136281) (lf 66524279136281)) (lf 14027448525) (lf 67627415085163))) (node (node (node (lf 1351813) (lf 1666398938913718322) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 14630469637) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705591) (lf 66526426882073)) (node (node (lf 5570207763) (lf 3514795) (lf 5570207763) (lf 5570207763)) (node (lf 3288703013) (lf 14630469649) (lf 3288703013) (lf 3288703013)) (lf 125907571876035) (lf 139103053717709)) (node (node (lf 84628054252196339615170568) (lf 3522871) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12550824099) (lf 109963645616186) (lf 12550824099) (lf 12550824099)) (lf 129207314768067) (lf 13134568226422340206628)) (node (node (lf 10805829787) (lf 3359083) (lf 10805829787) (lf 10805829787)) (lf 12416622761) (lf 14295916739) (lf 1941613))) (node (node (node (lf 7379382255801213173892) (lf 8389615723) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 819750800901554310) (lf 1105937) (lf 819750800901554310) (lf 819750800901554310)) (lf 140200551866543) (lf 136903762043033)) (node (node (lf 46730922074131) (lf 3178773) (lf 46730922074131) (lf 46730922074131)) (node (lf 8707709976289488486564) (lf 100065759117336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47834058006599) (lf 52232909938767)) (node (node (lf 7969822190145161576596) (lf 3227975) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103915996881045) (lf 136352864600136) (lf 103915996881045) (lf 103915996881045)) (lf 15906480331) (lf 61029942616135)) (node (node (lf 10805829785) (lf 3252619) (lf 10805829785) (lf 10805829785)) (lf 32439015923739) (lf 12544200349672429731860) (lf 130307900350637))) (node (node (node (lf 1417373) (lf 16980476124) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 14362001415) (lf 128105521160359) (lf 128105521160359)) (lf 104466222547104) (lf 122610379350227)) (node (node (lf 117110136348821) (lf 3440927) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 116559507521576) (lf 16040452267) (lf 16040452267)) (lf 40136939708425) (lf 1144036915261587614)) (node (node (lf 120407194820755) (lf 3424597) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437260579116744491030) (lf 138552827412566) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14027448523) (lf 66527500738633)) (node (node (lf 12013854883) (lf 3383707) (lf 12013854883) (lf 12013854883)) (lf 846779546229620890) (lf 990910679573102740) (lf 69826438324271)))) (node (node (node (node (lf 1597575) (lf 130857723298000) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 12080021509) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021021) (lf 999917878962077846)) (node (node (lf 139273) (lf 3187075) (lf 139273) (lf 139273)) (node (lf 129205167038635) (lf 12080021521) (lf 129205167038635) (lf 129205167038635)) (lf 1613893) (lf 51133398294557)) (node (node (lf 100615985488019) (lf 3309873) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959873587) (lf 139650057355316) (lf 3959873587) (lf 3959873587)) (lf 58829979639883) (lf 15369789603)) (node (node (lf 14832345237) (lf 3375461) (lf 14832345237) (lf 14832345237)) (node (lf 66524279021593) (lf 138555109113976) (lf 66524279021593) (lf 66524279021593)) (lf 1728595) (lf 109412288176132714901618730))) (node (node (node (lf 188423) (lf 15168323762) (lf 188423) (lf 188423)) (node (lf 30239724199971) (lf 835589) (lf 30239724199971) (lf 30239724199971)) (lf 12819325111) (lf 66526426865737)) (node (node (lf 10134659219) (lf 3211529) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 835601) (lf 7315234853) (lf 7315234853)) (lf 117111747322053) (lf 1135028616763703452)) (node (node (lf 84122774184073) (lf 3440955) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638579237) (lf 125356808634426) (lf 31339638579237) (lf 31339638579237)) (lf 1053962173398212802) (lf 130307766132963)) (node (node (lf 10671579287) (lf 3506539) (lf 10671579287) (lf 10671579287)) (lf 136901614280873) (lf 14430134419) (lf 68726792478797))) (node (node (node (lf 630801) (lf 8523833435) (lf 630801) (lf 630801)) (node (lf 57727649128487) (lf 11274616839) (lf 57727649128487) (lf 57727649128487)) (lf 9371806279240076607646) (lf 136903761928345)) (node (node (lf 46732801155093) (lf 3211543) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 117657945423896) (lf 7449485359) (lf 7449485359)) (lf 56630687948871) (lf 69825364418591)) (node (node (lf 1269787) (lf 3457353) (lf 1269787) (lf 1269787)) (node (lf 846776247694688404) (lf 119860995244116) (lf 846776247694688404) (lf 846776247694688404)) (lf 14832738501) (lf 13208364209916567371814)) (node (node (lf 2617548835) (lf 3449251) (lf 2617548835) (lf 2617548835)) (lf 94905178124557991190806554) (lf 121510599237843) (lf 15906676941))) (node (node (node (lf 253969) (lf 139104060407996) (lf 253969) (lf 253969)) (node (lf 8560118009301034123428) (lf 15301640199) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4765294659) (lf 121510733373595)) (node (node (lf 7822230220957885309060) (lf 3457315) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8781505959783715651750) (lf 11275124776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 99135754527527676485861384) (lf 761937)) (node (node (lf 981871590655615122) (lf 3359063) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015642742935) (lf 128657491050586) (lf 105015642742935) (lf 105015642742935)) (lf 13893198023) (lf 16712016101)) (node (node (lf 8338730055520019054755) (lf 3506559) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 33539064504349) (lf 47834326425623) (lf 17114718443)))) (node (node (node (node (lf 873787397950718084) (lf 130857454665904) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 12482723845) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 16980091053) (lf 48934106603593)) (node (node (lf 1187977) (lf 3252619) (lf 1187977) (lf 1187977)) (node (lf 129205167022243) (lf 12482723857) (lf 129205167022243) (lf 129205167022243)) (lf 46734412161093) (lf 6241820701)) (node (node (lf 7895918115861830975622) (lf 3473717) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959840787) (lf 117659958689846) (lf 3959840787) (lf 3959840787)) (lf 120410416455883) (lf 1876069)) (node (node (lf 4228128799) (lf 3506533) (lf 4228128799) (lf 4228128799)) (lf 101717107974297) (lf 5704933395) (lf 130307900137643))) (node (node (node (lf 1237127) (lf 136904835801273) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 16643981317) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12819292335) (lf 5973286937)) (node (node (lf 10403111059) (lf 3244301) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 16643981329) (lf 12684992683) (lf 12684992683)) (lf 7822338331541218279556) (lf 6376087639)) (node (node (lf 119309428007063) (lf 3350935) (lf 119309428007063) (lf 119309428007063)) (node (lf 11363464596172608782356) (lf 138550948364346) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315497035) (lf 130307766132933)) (node (node (lf 14966579351) (lf 3285391) (lf 14966579351) (lf 14966579351)) (lf 16711622809) (lf 1744981) (lf 13429720636300764741676))) (node (node (node (lf 368669) (lf 8255135803) (lf 368669) (lf 368669)) (node (lf 89464347826477860678582308) (lf 12214255623) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 12819308721) (lf 1117012018962432152)) (node (node (lf 99516071190675) (lf 3408153) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 128653061865496) (lf 7449468967) (lf 7449468967)) (lf 118210990497987) (lf 140202699612367)) (node (node (lf 50031738707987) (lf 3195211) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772698647) (lf 136353669906516) (lf 31339772698647) (lf 31339772698647)) (lf 1695823) (lf 13208364209366475784230)) (node (node (lf 2886000675) (lf 3187075) (lf 2886000675) (lf 2886000675)) (lf 103916399648923) (lf 121510599237829) (lf 139104127590605))) (node (node (node (lf 9961593105864873607174) (lf 140203773386943) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034107016) (lf 15704342535) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033746499) (lf 8191345281055680184474)) (node (node (lf 30238650343447) (lf 3227943) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702697) (lf 139649252048936) (lf 11879702697) (lf 11879702697)) (lf 119311039013061) (lf 12986931216839938277408)) (node (node (lf 1946378261) (lf 3490135) (lf 1946378261) (lf 1946378261)) (node (lf 855785096552431766) (lf 15301656676) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040714439) (lf 136904835899561)) (node (node (lf 55528894275619) (lf 57349) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810925) (lf 12617996333166656798742) (lf 17114718383))))) (node (node (node (node (node (lf 548869) (lf 16040960177) (lf 548869) (lf 548869)) (node (lf 88253503491431971867082756) (lf 1187845) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12685107373) (lf 119311441649815)) (node (node (lf 1433735) (lf 140203706269886) (lf 1433735) (lf 1433735)) (node (lf 58827831894059) (lf 16912539772) (lf 58827831894059) (lf 58827831894059)) (lf 15235326147) (lf 1810525)) (node (node (lf 84022336846697872777953286) (lf 3506473) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450157) (lf 117659824472116) (lf 1450157) (lf 1450157)) (lf 8560226109437932765320) (lf 7181492323)) (node (node (lf 10537361557) (lf 3490139) (lf 10537361557) (lf 10537361557)) (node (lf 66524279136309) (lf 15704342630) (lf 66524279136309) (lf 66524279136309)) (lf 5436448841) (lf 136904835670185))) (node (node (node (lf 565253) (lf 811091) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 14228168788) (lf 1368103) (lf 1368103)) (lf 1564735) (lf 5973401625)) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 14228267092) (lf 3020251173) (lf 3020251173)) (lf 97926681115943859833552900) (lf 121510733455517)) (node (node (lf 31338296188951) (lf 3424567) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550856883) (lf 136351656640566) (lf 12550856883) (lf 12550856883)) (lf 120410416439491) (lf 57731139018789)) (node (node (lf 6375596055) (lf 3457383) (lf 6375596055) (lf 6375596055)) (lf 101717107875993) (lf 6107586579) (lf 1071986469458493610))) (node (node (node (lf 79791760605864921497911300) (lf 136904768684216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059360931) (lf 17046741118) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309487) (lf 119311441764505)) (node (node (lf 7748434236364146507923) (lf 3211535) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992677) (lf 17046839422) (lf 12684992677) (lf 12684992677)) (lf 1630279) (lf 8523604055)) (node (node (lf 119309428007061) (lf 3342661) (lf 119309428007061) (lf 119309428007061)) (node (lf 103915996995733) (lf 125357748158536) (lf 103915996995733) (lf 103915996995733)) (lf 14027432139) (lf 1062975421309026468)) (node (node (lf 2214830105) (lf 3473779) (lf 2214830105) (lf 2214830105)) (lf 33539064487963) (lf 48933972254741) (lf 15906726061))) (node (node (node (lf 1286277) (lf 68726792364093) (lf 1286277) (lf 1286277)) (node (lf 97318121824421) (lf 13422878792) (lf 97318121824421) (lf 97318121824421)) (lf 855787295642878112) (lf 104576584825608357357895706)) (node (node (lf 99516339658901) (lf 3195163) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 100066832859176) (lf 16040468655) (lf 16040468655)) (lf 963883583311200390) (lf 1004422578034032798)) (node (node (lf 102814874558611) (lf 3211601) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579666835947542) (lf 14362132566) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6375989319) (lf 66527500755017)) (node (node (lf 12013838499) (lf 3441021) (lf 12013838499) (lf 12013838499)) (lf 855787295844221098) (lf 990910679573217428) (lf 61030076833871)))) (node (node (node (node (lf 1597573) (lf 15906709681) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 10201636888) (lf 99517413499043) (lf 99517413499043)) (lf 103916399665309) (lf 999917878962176198)) (node (node (lf 1695919) (lf 1024121) (lf 1695919) (lf 1695919)) (node (lf 129204361732267) (lf 10201735192) (lf 129204361732267) (lf 129204361732267)) (lf 14161633475) (lf 6241869853)) (node (node (lf 100615985504407) (lf 3309867) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959857203) (lf 128654940913716) (lf 3959857203) (lf 3959857203)) (lf 1663051) (lf 7181459491)) (node (node (lf 12684894365) (lf 3440993) (lf 12684894365) (lf 12684894365)) (node (lf 31339638497305) (lf 136355146301546) (lf 31339638497305) (lf 31339638497305)) (lf 14027448521) (lf 61030211084363))) (node (node (node (lf 1613957) (lf 1859795) (lf 1613957) (lf 1613957)) (node (lf 30239724216359) (lf 14630821978) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705583) (lf 5973385289)) (node (node (lf 1812127763) (lf 3547567) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 14630920282) (lf 4094042157) (lf 4094042157)) (lf 117111747289283) (lf 139103053717661)) (node (node (lf 84628054252200188107210760) (lf 3211577) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12550824083) (lf 116560715481146) (lf 12550824083) (lf 12550824083)) (lf 981897982156300482) (lf 13134550210374361710628)) (node (node (lf 10805829783) (lf 3391851) (lf 10805829783) (lf 10805829783)) (lf 12416622745) (lf 14295916691) (lf 68726792478821))) (node (node (node (lf 7379454313395251101828) (lf 8389615707) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1384489) (lf 1187975) (lf 1384489) (lf 1384489)) (lf 140200551866527) (lf 136903762026697)) (node (node (lf 46732801122323) (lf 3227925) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433647) (lf 102264782405656) (lf 1433647) (lf 1433647)) (lf 56630151028807) (lf 69825364451415)) (node (node (lf 7969822186296669536392) (lf 3342663) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 846777897163571364) (lf 138551887888456) (lf 846777897163571364) (lf 846777897163571364)) (lf 14027432133) (lf 61029942616103)) (node (node (lf 10805813401) (lf 3375481) (lf 10805813401) (lf 10805813401)) (lf 67623924883483) (lf 12544182333624451366932) (lf 139104127639757))) (node (node (node (lf 1679517) (lf 16980476092) (lf 1679517) (lf 1679517)) (node (lf 101716705222821) (lf 14362402902) (lf 101716705222821) (lf 101716705222821)) (lf 104465954111648) (lf 122610379350219)) (node (node (lf 6641530511650192507012) (lf 3178785) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 117659019165736) (lf 12819226791) (lf 12819226791)) (lf 99135754527527676485877828) (lf 778333)) (node (node (lf 120409073901723) (lf 3473749) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091763) (lf 139652339056726) (lf 105015777091763) (lf 105015777091763)) (lf 14027448519) (lf 66527500738601)) (node (node (lf 15235080355) (lf 3408255) (lf 15235080355) (lf 15235080355)) (lf 855786745484361882) (lf 1761367) (lf 69826438291535)))) (node (node (node (node (lf 1335443) (lf 130857723297968) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 12080685108) (lf 125905692598437) (lf 125905692598437)) (lf 12685058221) (lf 999917328870719638)) (node (node (lf 270353) (lf 3195139) (lf 270353) (lf 270353)) (node (lf 102816082649251) (lf 12080783412) (lf 102816082649251) (lf 102816082649251)) (lf 46734143692867) (lf 68725718605853)) (node (node (lf 118209782145171) (lf 3375413) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691405347) (lf 102266795671606) (lf 3691405347) (lf 3691405347)) (lf 58829979607107) (lf 15772442819)) (node (node (lf 14832607389) (lf 3391845) (lf 14832607389) (lf 14832607389)) (node (lf 11511308765289750265880) (lf 139654620758136) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 5839167571) (lf 131407546245323))) (node (node (node (lf 319495) (lf 2039929) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 1089638) (lf 56628540137507) (lf 56628540137507)) (lf 12819325103) (lf 48933972287513)) (node (node (lf 10403094675) (lf 3227913) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 1187942) (lf 7315365933) (lf 7315365933)) (lf 125907840344261) (lf 1135028616763637916)) (node (node (lf 119307280507029) (lf 3522875) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339638579221) (lf 12483084346) (lf 31339638579221) (lf 31339638579221)) (lf 1679437) (lf 128108474425541)) (node (node (lf 12819095707) (lf 3244397) (lf 12819095707) (lf 12819095707)) (lf 136901614280857) (lf 14698569923) (lf 68726792478765))) (node (node (node (lf 237573) (lf 8523833403) (lf 237573) (lf 237573)) (node (lf 31338833174537) (lf 11275395112) (lf 31338833174537) (lf 31338833174537)) (lf 12819341497) (lf 1117012018962530504)) (node (node (lf 46732801187861) (lf 3227927) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154468903) (lf 119856968712216) (lf 3154468903) (lf 3154468903)) (lf 98530627489893313900199942) (lf 122610245099727)) (node (node (lf 32437673631771) (lf 3490121) (lf 32437673631771) (lf 32437673631771)) (node (lf 846777897163456660) (lf 125358553464916) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480325) (lf 108202919607636519910162470)) (node (node (lf 2885984291) (lf 3473785) (lf 2885984291) (lf 2885984291)) (lf 105016045559987) (lf 119311307530437) (lf 15906676909))) (node (node (node (lf 385041) (lf 2089087) (lf 385041) (lf 385041)) (node (lf 8560081976655523119240) (lf 15301927012) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033730115) (lf 122610245066907)) (node (node (lf 1237015) (lf 3522851) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 128654135607336) (lf 1450033) (lf 1450033)) (lf 128106595147973) (lf 6241787937)) (node (node (lf 981886983818403986) (lf 3408215) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 855785096552530086) (lf 136354072559706) (lf 855785096552530086) (lf 855785096552530086)) (lf 14966972619) (lf 15638241481)) (node (node (lf 1351717) (lf 3539327) (lf 1351717) (lf 1351717)) (lf 68723570860085) (lf 12617996333166656897094) (lf 16040943823)))) (node (node (node (node (lf 1089541) (lf 129757943038128) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 12483338298) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16980091037) (lf 66526426882133)) (node (node (lf 1319057) (lf 3260675) (lf 1319057) (lf 1319057)) (node (lf 837765199746654370) (lf 12483436602) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530505183301) (lf 8389369885)) (node (node (lf 7896026205551489900678) (lf 3506485) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282405043) (lf 119858981978166) (lf 12282405043) (lf 12282405043)) (lf 129206509478091) (lf 59930162520133)) (node (node (lf 2080595991) (lf 3539301) (lf 2080595991) (lf 2080595991)) (lf 136901614297269) (lf 6107619411) (lf 131407411765419))) (node (node (node (lf 1368199) (lf 16712007896) (lf 1368199) (lf 1368199)) (node (lf 88859811120682653817520134) (lf 16644087928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 12819292319) (lf 8120901657)) (node (node (lf 12013723795) (lf 3260685) (lf 12013723795) (lf 12013723795)) (node (lf 15906218155) (lf 16644186232) (lf 15906218155) (lf 15906218155)) (lf 8412634141899923931268) (lf 6376087631)) (node (node (lf 88520954912905) (lf 3547567) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363446580124630417428) (lf 139650460008506) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436448837) (lf 128108474179749)) (node (node (lf 14966841503) (lf 3482023) (lf 14966841503) (lf 14966841503)) (lf 136901614182553) (lf 48933972369477) (lf 13429788191944845393964))) (node (node (node (lf 9887797121271134814212) (lf 2072701) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347790445215167578120) (lf 12214919222) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 12819308705) (lf 1117012018828214424)) (node (node (lf 117108257235091) (lf 3473689) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 136349643374616) (lf 7449600047) (lf 7449600047)) (lf 118211393167559) (lf 140202699612319)) (node (node (lf 10404224882845128286226) (lf 3244363) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638307680279) (lf 138552693194836) (lf 34638307680279) (lf 34638307680279)) (lf 5436465227) (lf 1908841)) (node (node (lf 3422871587) (lf 3219847) (lf 3422871587) (lf 3422871587)) (lf 103916399583387) (lf 121510599237781) (lf 139104127590573))) (node (node (node (lf 1302673) (lf 17114710238) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 15704580202) (lf 1400875) (lf 1400875)) (lf 6644392003) (lf 999920078253867162)) (node (node (lf 47830836387863) (lf 3260711) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702697) (lf 100067638165556) (lf 11879702697) (lf 11879702697)) (lf 128107132035269) (lf 1859683)) (node (node (lf 2214830101) (lf 3539287) (lf 2214830101) (lf 2214830101)) (node (lf 855784546461073558) (lf 128658162139236) (lf 855784546461073558) (lf 855784546461073558)) (lf 16040845519) (lf 128108474212521)) (node (node (lf 29140078370853) (lf 1105925) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810909) (lf 12617996332616565440534) (lf 140203773485263))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16040927441) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 1089553) (lf 95119098552483) (lf 95119098552483)) (lf 12685107357) (lf 122609976631447)) (node (node (lf 1695879) (lf 8523849849) (lf 1695879) (lf 1695879)) (node (lf 58827831861283) (lf 17046683655) (lf 58827831861283) (lf 58827831861283)) (lf 13624729795) (lf 6241869909)) (node (node (lf 84023517546408279781031942) (lf 3522857) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1450153) (lf 119858847760436) (lf 1450153) (lf 1450153)) (lf 8560262138234951729288) (lf 6913024067)) (node (node (lf 12684861595) (lf 3318163) (lf 12684861595) (lf 12684861595)) (node (lf 31339772715033) (lf 16643981414) (lf 31339772715033) (lf 31339772715033)) (lf 12396576851988690042896) (lf 1117020815994978472))) (node (node (node (lf 1122437) (lf 811059) (lf 1122437) (lf 1122437)) (node (lf 25841275035683) (lf 14362001413) (lf 25841275035683) (lf 25841275035683)) (lf 34638576148527) (lf 66526426882121)) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 4094009387) (lf 14362001425) (lf 4094009387) (lf 4094009387)) (lf 112713432342723) (lf 139103053766861)) (node (node (lf 48930482233367) (lf 3473719) (lf 48930482233367) (lf 48930482233367)) (node (lf 12282388643) (lf 138550679928886) (lf 12282388643) (lf 12282388643)) (lf 129206509461699) (lf 59930162274341)) (node (node (lf 6375858207) (lf 3506535) (lf 6375858207) (lf 6375858207)) (lf 136901614297257) (lf 14430150867) (lf 1062978719843958954))) (node (node (node (lf 110512261243017) (lf 136904768684216) (lf 110512261243017) (lf 110512261243017)) (node (lf 783718705347707014) (lf 139271) (lf 783718705347707014) (lf 783718705347707014)) (lf 105015911309471) (lf 136903762043081)) (node (node (lf 1220629) (lf 3244303) (lf 1220629) (lf 1220629)) (node (lf 15906218149) (lf 92369177608216) (lf 15906218149) (lf 15906218149)) (lf 47833655337027) (lf 6376054815)) (node (node (lf 6789122479188201341064) (lf 3162439) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 99517816152213) (lf 13422608456) (lf 99517816152213) (lf 99517816152213)) (lf 13758980293) (lf 1062977070777794724)) (node (node (lf 10625473221738958618640) (lf 3506547) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 33539064422427) (lf 51132995510293) (lf 139104127639781))) (node (node (node (lf 1417349) (lf 14020088513050138345532) (lf 1417349) (lf 1417349)) (node (lf 128104447402149) (lf 14227767303) (lf 128104447402149) (lf 128104447402149)) (lf 104466222612656) (lf 104576584816600607743361050)) (node (node (lf 117108525703317) (lf 3244315) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 102265856147496) (lf 11745452199) (lf 11745452199)) (lf 1646665) (lf 1144036915530088606)) (node (node (lf 120409073885339) (lf 3375445) (lf 120409073885339) (lf 120409073885339)) (node (lf 11437233557518980268054) (lf 128657222615126) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7449731143) (lf 66527500754985)) (node (node (lf 15235063971) (lf 3473789) (lf 15235063971) (lf 15235063971)) (lf 855787295844221082) (lf 972894631594852500) (lf 61030076833839)))) (node (node (node (node (lf 1204359) (lf 15906513073) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 11274616837) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021045) (lf 999917878962176150)) (node (node (lf 927837191354318982) (lf 211114689265784) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 11274616849) (lf 102815948431523) (lf 102815948431523)) (lf 15235375299) (lf 51133398294605)) (node (node (lf 118208171548823) (lf 3178801) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187619) (lf 136351522422836) (lf 3557187619) (lf 3557187619)) (lf 58829174317131) (lf 15772459235)) (node (node (lf 14832378013) (lf 3490145) (lf 14832378013) (lf 14832378013)) (node (lf 66524279119913) (lf 138554169589866) (lf 66524279119913) (lf 66524279119913)) (lf 14027432137) (lf 109412288176133265261609034))) (node (node (node (lf 1105927) (lf 1859763) (lf 1105927) (lf 1105927)) (node (lf 56628003282983) (lf 15301640197) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705567) (lf 8120901717)) (node (node (lf 3422740499) (lf 3383707) (lf 3422740499) (lf 3422740499)) (node (lf 7315267629) (lf 15301640209) (lf 7315267629) (lf 7315267629)) (lf 125907840311491) (lf 1135028616763703500)) (node (node (lf 84628054252200188107194376) (lf 3359035) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 6863008549520194945170) (lf 117660227125306) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1053955576194228418) (lf 13134568224772871192612)) (node (node (lf 12819112095) (lf 3441003) (lf 12819112095) (lf 12819112095)) (lf 16711622837) (lf 14698602707) (lf 59930565189709))) (node (node (node (lf 237585) (lf 8389615675) (lf 237585) (lf 237585)) (node (lf 31338833174565) (lf 10200743943) (lf 31338833174565) (lf 31338833174565)) (lf 140200551833775) (lf 119311307448473)) (node (node (lf 29139004497941) (lf 3277077) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719399) (lf 109961363914776) (lf 3288719399) (lf 3288719399)) (lf 56630687899719) (lf 52232909938719)) (node (node (lf 7969822190145161576584) (lf 3375433) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 846777897163571348) (lf 139651399532616) (lf 846777897163571348) (lf 846777897163571348)) (lf 14832771277) (lf 57731273252903)) (node (node (lf 725166411895472272) (lf 3408249) (lf 725166411895472272) (lf 725166411895472272)) (lf 94905178124558541550665770) (lf 12544200348022960848916) (lf 139104127639725))) (node (node (node (lf 1679533) (lf 16980345020) (lf 1679533) (lf 1679533)) (node (lf 128104984289445) (lf 14630469639) (lf 128104984289445) (lf 128104984289445)) (lf 103366442483872) (lf 122610379350171)) (node (node (lf 7822122132367603810436) (lf 3277089) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 119858042454056) (lf 16040452263) (lf 16040452263)) (lf 99135754527523827993837576) (lf 778321)) (node (node (lf 120409073868947) (lf 3490133) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107859607) (lf 125358956118106) (lf 101717107859607) (lf 101717107859607)) (lf 14966989007) (lf 57731139051561)) (node (node (lf 12013887651) (lf 3441023) (lf 12013887651) (lf 12013887651)) (lf 1548349) (lf 48934106488855) (lf 69826438291503)))) (node (node (node (node (lf 1597587) (lf 1071986469257216176) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 12214255621) (lf 125906229469349) (lf 125906229469349)) (lf 12685058205) (lf 1777753)) (node (node (lf 401425) (lf 3219847) (lf 401425) (lf 401425)) (node (lf 129204361715875) (lf 12214255633) (lf 129204361715875) (lf 129204361715875)) (lf 55530236715075) (lf 6241820749)) (node (node (lf 118209782210711) (lf 3391797) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691405331) (lf 109963377180726) (lf 3691405331) (lf 3691405331)) (lf 12175256455500821782594) (lf 15772442787)) (node (node (lf 1302559) (lf 3424613) (lf 1302559) (lf 1302559)) (node (lf 12416639157) (lf 139654889193596) (lf 12416639157) (lf 12416639157)) (lf 6107603027) (lf 131407546245291))) (node (node (node (lf 581639) (lf 8120901689) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 15704342533) (lf 56628540203047) (lf 56628540203047)) (lf 12819325087) (lf 66526426865689)) (node (node (lf 12013707411) (lf 3178765) (lf 12013707411) (lf 12013707411)) (node (lf 11879686315) (lf 15704342545) (lf 11879686315) (lf 11879686315)) (lf 125908377215173) (lf 1135028616360984732)) (node (node (lf 88520954929289) (lf 3178813) (lf 88520954929289) (lf 88520954929289)) (node (lf 93089501971846011145191444) (lf 128655343566906) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 5167996997) (lf 128108474425509)) (node (node (lf 14966579355) (lf 3342701) (lf 14966579355) (lf 14966579355)) (lf 12416524441) (lf 14698569875) (lf 68726792429645))) (node (node (node (lf 368645) (lf 8255266907) (lf 368645) (lf 368645)) (node (lf 31338833158153) (lf 12080021511) (lf 31338833158153) (lf 31338833158153)) (lf 12819341489) (lf 977398781112287384)) (node (node (lf 83417800140907063963435012) (lf 3277079) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243499) (lf 125354526933016) (lf 4228243499) (lf 4228243499)) (lf 98531217785703672605851654) (lf 140202699612375)) (node (node (lf 50031738724379) (lf 3539273) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499191) (lf 14227914836) (lf 1499191) (lf 1499191)) (lf 15906611405) (lf 13208337187768711561254)) (node (node (lf 3422855203) (lf 3506553) (lf 3422855203) (lf 3422855203)) (lf 105016045559979) (lf 119311307530389) (lf 16980484301))) (node (node (node (lf 647185) (lf 8523735135) (lf 647185) (lf 647185)) (node (lf 8560118005452542083208) (lf 835591) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5570601027) (lf 122610245001371)) (node (node (lf 30238247673875) (lf 3178789) (lf 30238247673875) (lf 30238247673875)) (node (lf 1369121227842879504) (lf 136350717116456) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 119311039013063) (lf 761889)) (node (node (lf 1286173) (lf 3424599) (lf 1286173) (lf 1286173)) (node (lf 855785096552530070) (lf 138553095848026) (lf 855785096552530070) (lf 855785096552530070)) (lf 16040714443) (lf 15638241449)) (node (node (lf 29139809902627) (lf 3211649) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860077) (lf 12617996333166656897046) (lf 16040943791)))) (node (node (node (node (lf 73733) (lf 1007715) (lf 73733) (lf 73733)) (node (lf 8412526037914533249156) (lf 13422362629) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100905971885) (lf 48934106603545)) (node (node (lf 1450129) (lf 3285391) (lf 1450129) (lf 1450129)) (node (lf 1053937981860438178) (lf 13422362641) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042054213) (lf 68725718556749)) (node (node (lf 7896026205551422750854) (lf 3522869) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550840499) (lf 125356540198966) (lf 12550840499) (lf 12550840499)) (lf 120410282221763) (lf 59930162520101)) (node (node (lf 4228112411) (lf 3359079) (lf 4228112411) (lf 4228112411)) (lf 12416639145) (lf 5839151171) (lf 129207851638955))) (node (node (node (lf 1630343) (lf 16712007864) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 16912449541) (lf 96218610196643) (lf 96218610196643)) (lf 17114325175) (lf 66526426767385)) (node (node (lf 14161207443) (lf 3293453) (lf 14161207443) (lf 14161207443)) (node (lf 11879686309) (lf 16912449553) (lf 11879686309) (lf 11879686309)) (lf 8412670170696942895236) (lf 8523604059)) (node (node (lf 101715631349909) (lf 3178821) (lf 101715631349909) (lf 101715631349909)) (node (lf 11363464594523139899412) (lf 116561655005256) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315529805) (lf 1062977070778040516)) (node (node (lf 8191210140627843104918) (lf 3359091) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9150418326558640242840) (lf 48933972369429) (lf 15906726117))) (node (node (node (lf 1286289) (lf 8389615725) (lf 1286289) (lf 1286289)) (node (lf 89464347826474012186542088) (lf 12482723847) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 12819243169) (lf 1794139)) (node (node (lf 99516339626131) (lf 3490073) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 138548666662936) (lf 11879702699) (lf 11879702699)) (lf 118211393151171) (lf 140202699579599)) (node (node (lf 10404368998033204142098) (lf 3260747) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 30239992635415) (lf 139652204838996) (lf 30239992635415) (lf 30239992635415)) (lf 5436465223) (lf 66527500755045)) (node (node (lf 87650737709102135901454371) (lf 3375485) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105015911276699) (lf 119311307415701) (lf 9298226494919463764140))) (node (node (node (lf 1433745) (lf 17114710206) (lf 1433745) (lf 1433745)) (node (lf 58826892337187) (lf 16643981319) (lf 58826892337187) (lf 58826892337187)) (lf 13356277955) (lf 999920078253801626)) (node (node (lf 47832447000599) (lf 3375401) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450159) (lf 102266661453876) (lf 1450159) (lf 1450159)) (lf 128107668906181) (lf 6913040483)) (node (node (lf 4093878293) (lf 3359067) (lf 4093878293) (lf 4093878293)) (node (lf 1515577) (lf 136354743648356) (lf 1515577) (lf 1515577)) (lf 8781650092566125297862) (lf 16712016073)) (node (node (lf 55528357437477) (lf 1089543) (lf 55528357437477) (lf 55528357437477)) (lf 11658900734477227884572) (lf 119311441748119) (lf 140203773485231))))))
set_option maxRecDepth 524288 in
private def p2447587 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x85c0908a0513fa00741d5827704e6012c17d8641188212dc26e890b011e183c2f187470832105c36c85570d6908ee090823a88030eac10b8272878f27ac4f4423b941e01545018023004200044fd823b143605744728897118a0f1c5198839046e30fc4e789d500f628bc45288a9122e254c19e8c2b1426287c1d5840312150f1e50189fb078e01ec11b8a328477283c1128a0513fa008c010801d047610045198839139a273c45788a5125e245c1e7833d07de284c1d58c3f145e085c485804b04ed30fe37f8bf8921727f400e8217069a20bc19183210e8612ac00d4401941e015c02a8a03004600844fd83c7146608dc03d88c3112624dc41c89cd139e22bc452892f122e0f3c19e888d08010f1e63a8a328477289c507822500ae280c00189fb05aa0f1c61f8a130756242c03d88c5118e225c44d890911f60a2c11d870517f228bc10b8777060e09ca63bcc2113992fe601280230e5a2fe441c490b98c6242a637c6d70c29242e4f4899f187e284c16a805700aa000c0008a331072273c452899518de28ac0af85af11d2227c485828b0e0a1f943a884c50aca185443c86d7148531be6378a3718ee31e64468a3e98ef008c20c886d0f561f1c60d8a2e98eb00940118839139e275445288a9132a254c6158a1f0efa28bc639c6ff0e5931c64a989bd13a931be3f28705133e26fc3a884c5099a287c6208c19144531b66338a3a98d727f400e8c6986520c9c00d425384a61d746178a3b185a285c633c3a3107d31963b48c51143d316e41f8c4b875e30e619e8a12985f1d9c519425384a608940938125033a03d4011801f185e03fc50b8c391476312c1318901114a245c62d8a1b064a0e8c1bc4c5b986e31566308a129897285c1128055140600044fd82cf1896315403d88c5112e239462bc15d10b6057a625c225142e316c1678c3714260154501800113f6315403d88c5112e23940ae830d18ae312c1e78c59915e24ba62ac55b18a9111e192844706f9315650289fd07460dec21e843b011d30e609381250046007c61c8c54888f28144fe8447088a023a61cc2cf185e049c092819d140627ec62c807b1872230a62cca3318b2318e45789cd10713166167819d00ae0154501800112e61b2c0af88e31126243c17b4c2f84a608940938125033a03d402a8023003e00044fd8c2d142e041c46888d31126225c472815d02be216c6178a3b186e284c6308917114a240462c826298c30c3462fc02300420cf262ec3a3108131661128c3714260c3462b8c4b115e316462dc42507460dea62bc2f50382315a62cc2f5038224bc1e78c5787de0e8c2374c2f8046007c519822f185e315613183cd920622a41e64c49896e142a614c4ef079624121e6c9d510710f2e4558954866f1f1c4364253844a049c092819d01ea008c01082d518520f2c1e383cd04a628cc1188a1718921d743a487690ece1d3c50f8a3b186e284c19b8915115e25cc4df8c51144e31542f8882a98ab17d42ca8a2318a7193441e4c518c8e20f2624ca17033a30a41e383cb024e049407a80230042007c131890112062294454891713aa31222b4c4d30bea15a43a84c4593a627ba61dc3af107d252e4e5894a84a7067416a8c29079a0f1c1e58225024e049407a805700aa280c001800113f6094c61d815f185a285c6228a270b3a28cc62588af12e626fc365807b118a225c484828b189f1c144154c4d943e133c27746cb8b3a1b2c26985f49897008c0108915139a312619b8a13186e20e451d4c47872e30f2622c2d5000227ec2f6810718722342621c5970b9931062d386410c2130fe0118021066e20e45fb89169857009400f8c2a987b10642374c3b85aa238c61cc893185d30de18e839d06f130d62378c33883228fa618c41910d930be487805714060bda616c231146530ae277855f09e530a602b8055000600040ae828911d226ec4854c27861a0fd419c4c2586160e04118833d0eae308e48a8c2193d6267a60fc55300e1307624f872c98371bfc3954c1990ae165c4154c038a92300a60bc5a70c86183a4acc95913b624fa60ac7430e8215543ea807098271d0c3a08555097530362bd8c0c98230a6c3d44c0f93d626aa606c2f1011d302e295829b0035302614a83ec980f112c43f4c0593d623fa601c54b10d53006226844b011d2ffe2e484c5092612425fec71310652fee3fc887c97f326545fbc9e3139d2fd6081810117692fce4938bf1937a26925f7c57710f92fb606385ca97d705bc33e4be9915226625f3c0ff06c92f96118836297c7034c5f0c5f70b962f665ec897297bf185c3068b9c8f2f1e5c4364bdd8dba1b6c0474bdb8b922f66457896697af1d7441e4bbf800e080c5df4bd58d4e01c25e9c32b065a006a5e8c7cf10d92f3e0fa81f2979b1ffc3fe808e979723145e4c05d1173225c45c4bc79122001a5e2c7150a561e9a5e1c7150e2e006a5e0c007177f017444889db116d2ef64e68bbb93d624823e7c7cf0f9a01c25dcc5290db619e25dbc31f08060f9a5dac235046e2ece003807b112a27744624bb1918a01ea5d7c8a713c92eb64df89eb13992eae24284810f412ea61d2814e974f16c42d9801a974b04443084ba381d2179a5d0c0e906a12e7e311863916812e765ce862f0c462d425cecb5b0c322da25cdc171001201c25ccc029016a06140b8807d00e1) (q (ReplayFast.packedGroup 6 0x12e40384ca58b2a1732635c31d073a0dda632c91b04be302e4548902886324544f589be824f07040ce815301ea28144fe80551406007400089fb144e049c63584250792286c0ae88e5112e2314469810718ca290c424885310a210c451f8a2b146e01ec20485af0ab60f9c1f4832d0532302c04786d90d0531ae0938a27000604940e0815301ea28144fe8c6b18da290c42a885310a2286c5158a37086e10d42d7808f192b1b54294868298db28144fe84390882110c50d808f10b21b7c51b8bcd10f931ae6328a4310aa212450d8a3f176e102450983e719220c9450b4c65995228ac42d884d10ae286c51f8a3708120fa43cb887e8def281400e886f10da1aac356823d8fba01c2093c23d084a289c0938125033a03d402a80250046008400f800113f61bdc6328a17020e0e8c4af88d306ee284c44b8309106231ac19e88e5122e24740af88a5115625444b78cad1446190c42186110eba131426d8ca498cb000c0938125033a03d41ae8a33084a054c02b80551406008c010801f00023194521842b0862286c0ae88e31126243c6368a0f176e284c19e8917114a240417b82589217287c4858a2e98cb07040118021003e32a45158c6d141e3254509833d122e22944808c6504bd3256011801f075e2104632864304be288c4838cad115a25c2636c1c1077223e237bc23d146628ec2128003024e04940e083cd141e1bdc50b839f11f11bde0928127000628ec1e68a0f06ba28ec21281c1140a00940118021003a31b4509833d192a24743af88ab145e25bc18386f7111a11ac2e88a3f083a106c51187d100e232ce355886a98db10946364ca9940a27f42d786d70cfa1a0c30a81bf110a121c2a48573179a14ba636c3ab038223e25d3c9e313c108f6513823d1476000c0938125033a03d402a800113f632a450b810711a2234c46a8893112e226c48788e5118e05740af8ba71466283c09080571406008c010801f18da290c35f8cb114260c3419e8915122e22bc45289e9120221e412c87ef05ed32c61d189fd003a0c7461b895f05da091c00a81e1069a0d4420b80ef195f190c4204cab873a2102636c1c113fa0e8c21f837706f611b419382e1048d2e9e5198a03004600844fd8cab14861afc5d38a13061a0cf448a88af13d221e43f68c6c974f28144fe8a03003a27ec61b895f0486090421e8ba7011e156c03d87ef10f227a44578967195a288c60b86430af21842656c0250042310a655c3a7038210fc1bd846d04d220fa654cc8f141e28cc63280250046008400f825f11fe240445788a51242267c4b48363104e20a43ab85cd098a288c3218c9b8b4e1842632c75d18c93246011802106160cf41b18c35977624525fcc781107d26ae21c8bb691f722944d0423d8006049c092823d142e23ec519495f863a0e5c1bb48fb91f6283c1e6c767079924be21f888b148523ee0e0839f1116290c21f88f9860e11b211ec23d141e227e61783cd8046007c1e6825e8f2730bc12f423d847a0c24413830b0626284c50d8a330756100c3c98a2f042e0d323c9c75f17f11d26207886c847b0d8c49088af122a08f2129c30708dd08f60e083070477008c010833d142622341d58c348007049c092819d01ea094c11d80ff047a1d2400188231042285c5078225004600846488a13067a245445789730de217d43a78a328e93285c5078225084a08e61cf837a800703d4129823b01fe285c50780030612089464d400381ea0674092812704a608ec07f8003047901e61f7846e8007285c507822501ea008c0108c9114260cf448a88af135626fc4f48a33033a28144fe805900aa0014001800113f61d243a6882b0b3a17c4515815f10f223944748a43112e227c47c895f047201e416682d50a2e2f743c9887d0fe628da11eca170bda283c11281c102a6048450289fd047a28ec1d38c3706f20dec509830910620c946358425143624bc51988fb10aa216442d8a43146e28ac2278bdd0a561a0a652c4ef143d24be502801d07de0fd451f8841107e21b4437846f0f0a155c18080710d5a195a47dc0551406008c0108003000227ec1a08915115e24bc4b983cf05aa08e447c88fb112e226c47288c702be1b2c03d423d942e283c112823d0612326e1cf837898db1fbc03d48fd915a247a11ecc951922284a11dc253141e08940938125033a03d402a8003000227ec11d875d194a285c08388d311ae324444b889f1426239447e815d047a0c3464d8c6c994b08ec1298a0f024e04941af8c9f194a28ea653c3b9060e09e2652c75d18f9328e3708ca18ff6023a64fca0f193628ca64ec7d11039326e3ae8225140a00940118021003a1d7c51783070802284c19e891d115625bc44686f7147e17443e88a2310d621b440e86ad0a9e326620d80708477094c5078225024e04940ce80f500aa00044fd823b142e041c469889711ca05746488a13061a325451d8c978f02319a64ac023004220e44e78c9393c6245c19e4c91863a0e641bc423b84a6283c0938125033a03d41af8361047628ec647c78118f93236455896e991726543964c898e5a321e2e68c85933226f44b64c83867a32064b78c7f9322247263ec3b9107d31ee4f1896898eb0ecc4214c2b97d2246a11dca27141e08940128023004208ec40f882110722fe44e78a2f114a245c4b4833d0b9a284c51187770b4e) (ReplayFast.packedGroup 6 0x4a402b8a130aba208c0118021067a245c45289010c76287c1b08cb90475157666a8c908477185c41e4057800a28cc31d8a1f0252185c0ce8c5711ca225c46989fb0002041c0a98057084a0f245db8a1a80af30e4507882304620d8c49088af11fe339a002c003033a03d400280ff142e08ec2ae805714751e4e012802318e5015e485805684d31f5c40e405782a6008400f812f11b6237445288a9122e240c6198a0f0f26284c630826914360fbc02b88e3198133ee20c8cf98fa221b23c9c397063a008c00f8379044a1e4a619c01f004204bc46f88ab13ae236c4528917004630cc5098c6104d20cf450d83ef061233d621983e6996b1f5c6704c33873e257c41c843f148628cc4438c3311352ebe21f895e93d32ebc48c455d800a03fc50b8003047603d44f4837f0aba290c21f8cb518d60dec4578a13133e0e3441f8cf5141d332e5d7896a8abb03d4001800501fe285c11d89e906fe32d4457899f199615745094cf78dfe1d42665c0f5063a30dc635843b107e33d44fe824703c20d3420c8cca99eb1d7411287850ef628cc50f8a2f19e7133c65dc6ff0ead32d61bf8121129e32d4509838d141e328c41f4cb5929e0c7461b8c6b195610ec41f875d1946313651989fd004a007c00e8247002a07841a68351082e03bc3268c4c99471d74012801f0f0a32d2621ccb7144527a600f8021025e2374454890312a624bc509826911b6229448b80230746256c50d83c50679256e2198cba925f009400f8c37073a089441f875d197232d2471c32508920f9a1e1c269142508ee07f8a170c2e18ac62e8a3a80ab33a448040058006067407a8055000227ec11d8357020e234c44b88e502ba00141e188e312170e4446a48e38042007c09788db114a245c63088d5942624bc4af489b8eba1d943af890a878718f4002c055033a00044fd823b06ae041c469889711ca057400180f51476001421283c318d6284c471826906fe15761c68bf9141d09a60118021003e04bc1a0874d11b5016643f8ca31101001651d8055033a00044fd823b06ae041c469889711ca057c0ae88d51136231c4ad8a27000603d401280230042238c621837f1082190c51186870b2e17444b3896912de22bc45288ab12fe27a44c5891d000a290c21f8c6b06ee0dec5098309071a0cfc41f8a0f07de09a4233400580b2280c00289fb0d7e198437d855d00f614643f5887899e30bb40474c43804a008400f812f11b6229448b896918c2284c65586431886288a471ca3b04760d7630b8c5c8477289c00181530042007c50b823b084a0d641b0835d11c628ec31e812f11b6229448b8cf11926290a678c4250856286c011802119430cf45db8a12992728144fe888110fe1b8436f8ca091c7008c010801f11c604bc46d88dd114a22a448b890318b61d7465f48e38046008430b8ce51426334c649890080af015c02a800102ba238c4498937926e0ffa669c61719a6339e41e8cb98046007c3ae8785197133961d78840985f008c0108c41107a2104262875d0f0a1de41d78a33141e28bc50986ff18491d364f189168477000c0908021003e33941ad835f19da04bc46c88db11ba237c45788a5115222ac4f4891712d2254c4eb874d1486339c51d888d147e2814011802110720cf46178a13141e0eac20c830708ce21bc11d8443031e073a673cccf18b7008c0108c5a8e9b1d3451d8a330462339c5074cef8eca20e2673c2250046008441c833d0eba1d7c509830719cd1d360128021003e31e450f8c4b0c86288c2e886f30dda13cc3a688789897008c0108c4b108131e63238c7899db18f466a8a3a99cf10045174c7590820ee463a4ce58006054c6728ce706fe0e1c1c58a0f17f228ea675c95119d3278c4ca4ce7804a008400f812f11b2236c45788a5124225a41b1882906160c4c2e68a131436288c6738a3b111626ac5214ce78c86337a672c6170252337c671c63d147533863ec807099bf008c00f8841107a0ebc1dc875d1426283c185825f06c633765dd88fe99b7264446f4cd98efe20f266bc7e30eb5335630b8cd498f331e441e4cd5907a31e4669c63b143d33464ed88e2999f1e0463acc75146531e6519878518eb08c4507474d8e9a28ca61cc78518e9049e4ee88e4824b236c4528917004600844208c2d141e0ecc61c400382a603d40928003024e03fc50b8c79198f331c21f84331486333642a8a1a998f28144fe8cc7147e213442788491456286c521832507da22041be82e717b9331e50289fd198a286c42a885910b6290c51b8a2b10fe22043ff8bdc998b0c946624c5780aa000462b4c79942e070463c843f0866290c50d888b1476331c665c889147d3326012801f196e20fc4208a230eba193465accb5143d331e1d18023004220fc1338a13061a0cf43ae8023003e245c4528901197f097c65ec781141d099e1d1883f003a106418e8c37069a11bc0f08267057e1dcc10e4c79942e008c010801f18f228ec1d18c6b06ee0dec5098309067a245c452890108da20fc17a8269197931e650b8c7902a632fc5098cc306120c3450d8cc588120f9a661ca0513fa008c010833d122a22bc4df888b148621fc44087f30ff62f7451b8a3314561c142ce882a9983221c5214cbf88320e5c2344cbd84b2283a65dc32506ed32e612f8a0e996f00940108ca4996b13bc2678a329953))) (q (ReplayFast.packedGroup 6 0x1cfa676c39f06e9339e601852c99c721f44408443181933862a984ba99bf154c2604cd599aa1fe40478a5514da29e4323876914c933565488aa90c8e2a843b48ab499a700ec01f861514d9333e030806301421f7c40e4ccd969e1dbc5c14cc1997a1f6c3ee8cc09993331c3ae8cc3013e0284550881d0ede1f445584cc794421da451a4cc3997a1f643eb8cc197aa01c465fc41d10dd32f6435886d08362f5265cc38d008204ba65bcb6d0c862d7a658ccb1168e1dbc5794cb18ec21d8c5744ca38b5e1a0c33c861501761aa40b84bd58d522f52650c5770ad6206a64fc7f90b1a206a64dc43f1101324e20c834e9923191464d4c8b97ee20e2630c8391896318263cc18f0aae338263ac30708cd31b6255874298c3187465b4c5b8412315e11f827698ab09041bc4953937a254a626ca370f5a28ba625cc7b139d310e45589d698670b140384c2f92de1cbc455899a941f0ed441f42679476283c1334c2d98f61742507c001141630a41e186170ca2192c5118a27141e32da614c37f107d2f364f589de84cf099c51d492f915e267c3ab42678002282c1338a13179a289c497883f108230a4507c96d115226641e6492f804600841d483bd142e283c185833d122e247445288ab120225bc497883d1853185c3288c4297af1fcc43e4bcd8002282c32588410002282c32582671426008c01083a9077a285c507830b067a245c4528901107a24be011801f0eba24ba50dc9eb132527ee4e9897692172f642fa48e393d625ca133c90b0002282c1da80f513f620fc4208651144632dc4b4896d114a22a44718267142d27ee0008a0b0c2e257e1da8840925f30b412f490b944e000450588f9876a1e4e3258840888f30844c943cd8eba1dcc002c4471465000607a800114760f3407f8a1712160012223c793145d00161e680ff142e000451d80f5140a27f4002888b1486331c21f888110fe06dc2be8bcd011e28dc1778859088e286a46ec2250eb1227e10b87770e8100161e680ff142e000451d800501ea222c521843f12be284c6618309113e0dda46ac7d9083e21b2468c4cf0ea10f3651383cd11a2285c46a8a43087e324a46ac001111628ea44fc39f06fa283c112889e91a3000451d8391000a008c010801f06160cf448a8917115e229449088db139e04bc41c8005000228ec4458a43192610941b18c2d193d0f360008a3b079a285c07a88d48def23444ed88ec879b00140008a3b14260e2c4468a3f083221bc3428a330832009401083cd107230fc4e78a2f114a1bdc4b488dc91370eac47c42538756094a1e6c3cd141e0eac44d4903863e100c1a643cd84620f32456c3ab060e1192133c90312a624ba000c001000a22b41bf826714260e345078025004620fc651875d0ef625445198a2f114a1bfc645426781ea000407f8a17115a0dfc0908c6b087e290c21e831d140a222451f841904ce0d3c0c581ce92ab0fd41e84907933e27ac4a748ad800a03d400080ff142e22b450983a312b6286c186802300420cf448b891d114a22ac4a8896f199122b600080ff142e03d400288ad074620fc3ae801f0242008c4af8c37063a10ec1128bf9141e097c48288ab12aa3132472c59d0d76198a46ec5d1144522b662e8a168003001407a8a27000223744118821004a008c01088ad0c86288c2e6896912de2294455891d067a284c1d789fb11ca31b450b8a4312b63332456c8231896246c48e88a9115622b44b789071445000651380f5000223761bf883f11ba284c1c68cbc91bb0dfc41f81210f02283c6588387142d0f0e1bf88408003289c002800101ea23743218a23078610944fdc90712d225bc45288ab123a239450b83a312b631ac62a8a1a920f28140128023004200742e886850d3228fc437886b07de106420e841b0f56284c03883410fb6173448d8a2f104a22a44cc872e91cb238c41f8c5b075e2392471c9010046007c3ae8ccf197d0f0e3218a230c8e287c0128021003e0f0c47186f90ba225a44b788a51156254448e84f30eba20fc62d83a3075e285c472c30b1425238e01180210d0a1a6451f886f07de10642048a1314360d04186891907a2229c49943c3804a008400f812f11b622944b485d10d0a1a6451f886f07de10641e148dd944e001407a80250046008400f8ce518ba284c50b830b11ba0d844718a23067a245c48e88a51156236c480895112de04bc67385d1143e1bd45eb84f291c7317450b80250046007c2d38c2f0c22210441e8a1f098a0ee43ae8a0f1852097a46ecc5d142e31d466f48ad907a1d742d38611098a009400f890312a613bc50f8c5d197231e450b43c986160cf2094c47f09c100160028ce2824b1f4c0384107883221ba02bc8ad120d0016094861719ca284c62e8a17061600141b08cd31202229448b8c4a800b185c0948ced19bd000e4c9872c800303d40a98005000203fc6638a168003001451380011476222c5218c6d1925000602b819d000a315c472889711a627ec0008107144e208c00181530046008400f88dd025e049446d84250792229450d891719412376410881f004a008c010837f070e0e0c5078a1319ca20fc32186470eba1dec5118a1f145e15766438c1c824b20840128021003e04bc46d88a512d217345118643104623644578921024a0d8a02bcce3000a067462b88e5112e234c4fd8001020e) (q (ReplayFast.packedGroup 6 0x2a441008a950bae2af43b68d6b1a8e2ae40fa8701010201f4526806300be1ac46be866d0a5e121c20c8353063a33fc30a453195522a4455e876d152a2ae438086170102018c2d38d47111a2b0420c886f0bb61a8c2ee85311af9360634284930bd135f654889cd115e267c6be8d7f88320d4a6beca4d141220bc1908323063a006c54c8491098a2ad46bdc2310ead35ae2eb8abd1ad635de4468ac09ad7066c54885d7157a1db41008a9503f207fc4ca896903ea185c55c8a49140a02446b58a8d0c9219145508aa5093e35c46bb80c70ba2173434d8d798b32166c5e04d7788320d526bac839177a0d926b5c19b1522080454a81f51ad610641aa85dd10dd35ae0908201152a07d420c8d6a9ae70c84191801a9ae31c043d784a10e5135ae02f8a09069a0d5419180ee9ac71c0439485d10b921ebc6b145d783362a441008a9503f207fc4e0899512d207d455c87010c2e175c1d78d6b1552191c325864315422a34552876f0e521eac3d687af158221ac34285d10b92358e2cc8d629ad7185c55c8d69154a1934550876f1ad535be0968d6d924227ac46c4d6b95721c0439487ab0f5a2b0443586a30bba2ab41a8859d1ab935a638085951aba173406383509acf028404f87ab1039175e0cd8a9104022a540fc81ff138225a40fa8ab90e02185c5248a050122017c5048d531552175c550864d0ca62a9454684a1093216546b185cb0d321a6c560805d116e224c4488007014603bc6ae835106a60e742078a99153a0c5c6b2c8591055358e5248a050122032c0688bc08baf354c393849303362a441008a9503f207fc4f089c103ea127c24e8497154a0ebc2eb4d5b86ce32961188ab48baf2aa438d808100fa018c030805f0bae164c2ce8d5b155a1f7c351886f0bd2103c1a280e302e21a04297848f1065175e38d865115721c0403f807d149a018c0308ca51aba1f7c1a8834d0bae038c207811b153a2164415831315320de441981ed048d356e5248a05012220842d0859d000e2ab44488893116e01746ad809f013a1a7403c8866994b194455c807d149a35741a885dd01c6046c4358ac1109620ac4448ac512062ebc6524d61881e2a746afc859062620aa6aec309063e20ac42c8a9c9ab72b04351886a8337066c55a4d538c8e190c550849f154935364ee889497972f2c03d40d99196036247bc0ff06cd1c9635186e4840b0ecc13d419b92d207d455c87010c2e028404f809b010201fc392819b0f561eb43d887af0e4e206440e8ac10fc220043c08783157a21b4435820504e208943a9899f115e273441c875508322a523aac09f013a0e14692420587de2af455089690e4a09344e089170e02185c1bf826b10722734457899f0ea61d440e984cf09922aa43aa86a30c8a2ab45468857040a20ac47b8a950732103c652ca9906262a7247bc30906160c3454c8a9d08920df43018880840b29245028091105216940038891112622dc47b805d040a2e86067833a8eab2a842678aa9098a1a1430b8aa51a9a17242c9861502761972392c1f50c2e027c04d875d0ebe1d84392827b157a2a841d9864d0c8e194c54a8aa515522a340ebc0d31949066e4ca81f515721c0404f809d01361ca42498d531542127c5528755157a066c1bf827103ae11b421f84eb91162b120ebc37f00fe293454c824b070a0e2c0f58a9517422a320cdcab90e0207d42498d531542127c5528755157a125c30b809f013620e44e688af1242267c0cd8271044a1d4c3ab87e10fc61f9c3f284cf158a2aa43228a8d10fe10940eb843f1531066e30b8ab90e0207d42498d531542127c5528755157a20e44eb88ab11be2734457899f1242125c0cd87e10fc61f9c3f28ac509d61d5c2678aa90c8a2a3443f84251ab6075e5248a0501220d8c1b481d7062e03ec5d944eb8fca0e7c54c84eb084a0eac1db8a95151a0c2c6ac836489d71f8c6a78ac48337185c3a88753099e13ac2668aa90c8a2a340cd8d5b873e2a620cdcd5903360eac54a4d599492281404880f701f62ed20cdc30b149228140488365025a04ac0cd8d5781922ed23aac0a1013e026c32186510f022aa4546881b04ea09ec26787e1044a0dfc1d383b30eaa2a6454a8d55934a0c2c07f88a9124e0d9a6a9c6170142027c04d808100fe29343c1881b04ea141413d87e1044a13141bf8755133e22bc4e68839157a0e9c323824b003213926a8c30d1539353e3f0887e9a9b127c2678aa90dae2ab42cb86870b91352e40088189a9322dc02e4d4786fe20e26a2c0a1013e1d7440e4d43840230726a0cd33107134fe38080a1013e1eac40e875d0ea22ad269ec88d157934ee21c846a9a73185c323865315522a3469bc5951a6b034c2e54d338ebe2ad2698c76b093e1ca2697cc870e5134b668e8aa0978f224c5e34d2b939a34a64578973156a349e26785f49a4b346454c4d1f9a3e275a691c75d1a43027c6674d1f991a172a68ec7651569346e54c8ac51a3310fc2364d1781a60cea68ac83906fe11ba689c49f1a231ca4687cc850b9132562d78c948ce320cc2468ce70ce221aa686c281050e198c330815702b614542888bc09a1730ac3954d098902151c260436f83c20dbc1a84d078b5219f2659cd0519321f5c6594d0590de21b43568cb49a071bfc5c34d01867a0cfc1bf807899ff02f408c4c99883a326267ec5510a9a) (ReplayFast.packedGroup 6 0x20403f87ab1a9534fe06c86171572028404f8ab5099e3644457899318361eac3d6881915821f844358d3f0d46269455688a90d7625e42fa4d91899e2ae43808973133e17d43a886b91a471f8443e4d0187462a62665c3a706f130be3808cca82fb036455c87010c2e031c0be8a8d1a462a94617864b0ca62aa45508ccb8b2a127c2e6896d115226643978c1d0eba359a617cabd157203640be8a8d1a462a940638c2f1582051438086171a022aa43248aa10ed6127c60e89951332229445489cf12da17443428ccb1b0b041c54a4d01957a2ae406c817d151a348c55280c7185e2b040a28701013e02742ca888b158a11bc2368439083210fc54e8a9515320c346af84311a01348e0638c2f1582051438086170ca203a432785dd157a2a54550876b1996273c45289950e56333e3d5886a999720e44458755158930be38087ad185e2a943288d3c985f34f430b8d910ca62aa45508699093e30bc6c9417d81b21c6c30b817d199636146918ccf157936561d9883e9b2716542e54d918c2e190c6a98aa50e5e1a646c34d8f80c6018438d87df15721c04050809f10321f846c6c8d11569333e04f809d08de20ec6674d238e362ae4380809f013a348c395846f132a0dfc6454d8b939e20e26c2c71b024205f46c24d898ebe2eb64158bad1071361602f8a0910de177407980ef002a005c05c83231b0935963ae8d651569358e031805f1ac5361e64285d09ac717743584d418a5e1a0a665c17d0f562ae43d6886d158105f655c8ccb0f5a2b0420c817d157a0fbc06380d90c2e2a541c88341122e22944e78d40999705f455e83ef018e036455c87011ac62a541c88341123622a44cc8d330e5505f6090805f141205f4554864301e603bc1a28015002e02e438d8d8482fb0fbc090871b00be28240be8ccb0f5621ac2ee80f301de0d1400a80170172361638c88329b0714bc3404ccb8242332a6c0c8011035332e1f780c701b22ae4380861719961d743958993133222bc4548973133e246c3bf8aa1156a1d7426787570ea208943f087e3158a21f43c086b9152217d42fd8231105203d454c833f186e2a52665c5ed0e36028404d8081149a018c02f8a0919962a8432680ef002e35a626084e50a09332e06c8ab90e02237c39589991152246c665883e9acb133c68dc7e30ea1332e1f780c706fe0d241a08a9482fb031c06c8ab90e021c6c30b806300c22b043ef884b0f5a05f4552864d1542332c4f288a7132e237c3954ccb8bba1eb442580a1013e0274031806110ce22243458ac5155a206440e883b08da10e443d8b991a0d05f62ca86990b96332c43340d982fa2af406c83b9075e2a441008a9481b305f455e80d90eba20fa06cc1f502fa2af468d8a9104022a5438d809f013a018c030846f08da10643ef80d89ac303fc5464d4781fe3516189836481b32a4406c88a513422ae438080a1013e020403f8ab510321f844008753087e08c454c4d1b813e026c3c0827a9a2b0e7418e834c91bf1d8455a417d8c2e036445289a1139e05f2298c4cf0ead05f60fa8ab902fa14c4548870111be0dfc6a049e1884a10ac23584091539237e04f809d013609c413d82250eba20e42378419152a1d545628ab50baf1f8c3a94531813e0274100876d152a106468a419b872e11ba0bec1f515721c0438d806300c22b043ef819b15223514050809f013620e41bf8271044a05f440c419b813e02743b6883906fe0e244438d1a81b32ae43808995138227840cd8a9104022a542eb8abd0eda351c6b080d907de0d241cb841908062a645608a9d10961eb46af872910ce164c6c0417d8fc21d4c55a40d983362a446b08201152a03641d68a8c81b3175c55e86170a62066c548876d1ac20dfc41c89d71156237c4e688af1242351c2dd8201152a07e44e081f515721c045248a051ad20d4c184831d1aba2a642cf85a101fe0d9c0038d6504a22244096889302fa03626bec49d0e5135ae24b84c709dd35a60cd8a9104022a546b085310bae2af430b876d06fe20e44e688af1242275c45588df018e359407f8397153135961bf8617013e02740958251072e2a641b4842508d535866a385d7157a14c42f6819b15221db41008a9503ea185c6b08a8d072620e44e689d7115e22ac49088df1aca0d341aa8309063a031c54c80ff06ce09440954d6583362a441008a950bae2af46b1c4191aed358604e809b00fa29340748351028e0c8c18e811e9a8f175c55e853103362a443b68201152a07e40ff89c1132a25a455c8aa51ae21c0455285951aba17b40fa86170cb2351c2e580c7075a0d426a3c7010b2a357430b8a49140a024434c869b1582017445b88931122351c6b4834d0932103c0038a9d063635926a3c14507360d4c6b08a988a63066c5488201152a2aa46b583ad0bae2af46bb81f5132a066c548820103fe07e42eb8aa91ad614c45528a8d157a1db454a89691572185c040806300be28246a380c7069203bc00b80a3017202d42978d71149228140488d630932001c4488893116e017434d85cb0b2e2ab434186d709d5358e38087291ac61eac34288709a8f2ae44ca85d7157a066c548876d03ea08040ff81f9155235ac2988aa5151a2a544b486171afa351c2498d630d0a041a6bec201152a07d44188d7e9a8f175c0cd8a9103ea08045548d6b0a622a5408386170336)))) (q (q (ReplayFast.packedGroup 6 0x258c0e386fb0a7a157c2c34bf7954a2aa430c85950d0a027404d807d149a017c5048d291a320054190832701e22a5454c811f028e2a345fb86569a3320fc4178aa90c321a145268a090ee62ac455a8d9d154213e432984ff09222a3468c801a9a530eec69441e580c228240f2821a9a532a945548619151a195c69483af152934a62ca8d3912ce22bc4b98d9b1a0134662ca832306522a5454c8bf79b1e34e23c5c97b132224a2338cda110661bf403e80810dca19bc5528aa90c3222ac2ca809f013a29345048ab50ce21c44389870f00362ae43c58abd0cb23464236846f087e10e420c8a99153a2a546af875513822fdc6ad4d19828a04ec062478b95522a942ca807d149a017c504878b07760ebc1d1811d01e603123c5c09f013a11b4237883f084a10fc21c84190ef62a6454e8a95152208c41c0830d1abe0d8c4e089e3124519c655a8aa51552186445586b90d0a027c04e8ab11b3a2a846b4878b157a34a441d86708f171a1435c8aa51552186455a8ab11b3a2a846b4875d1156165441a86591ace1e2a338c46d08de21ec21c88690ce11e2e5588ab50dfa027404d8ab902fa03646d48d19028e0dfc1db83a1075a356c5488a99152a27344e78231061622bc452899f137e26543a9882b0f161caa68cc09f013a01f4526813b1a32047a6d4c015002e1c626d2c97513c62702694c75d1a51368e1188a909b3b1654267849f0bea2f642e44d698142026c6b48d97891612142824d698142026c0408a4d00c628246b448df8eba1d8c41f8a911ace0ef41d988df151a034c54a4c73903a1f4455a875f15612f863ae80a1013e027420c846b10f6206a455caa5155222ac55e861d17c2165435c8685010201f4031805f0dd61adc6398a8d1a4a356c4e689cf115e22944b989691b36364c54c80d3175e2a52692c09f013a0dfc1c58d249ab7028404f809d10721d7440d881d10f621a42354c738c3a1654050809d0136053c0a483b706fe031c5488d9312ce25a445788a512e6273c2fa8839098a1d743b88d96915721045f08aa9154a1ae4342809d0136017c504837f075e2a546398a8d02920ea41de80c701e22a645488017061620f45528aa90142026c0408a4d00c628246ad8ab10982080419e891d115625bc6c9861b1b5a2a826adc5950ef22a8455a861b099e242e4858d9298e70ebc54a85950c3e034c6c9896712da22bc45489731332366c54c83a7152220f42fa8ab50eba1314050809b099e2a843bc85031562124c1008c729a5b1d5c5f1c493098a140a5f0c0f5154a2aa42ca86b90d0a028404e809b1b3a2a545f18abd0c3a17dc5f08973018e034c4578a8d12ce27340a885c906fe124c41c875d0a1634b25f1caa50d0a1ae46ce8a9501ea2aa42ca8d5b151a187c5f14d5b952a027404d805f1412356c08483a901e205426adc0f5154a2aa42ca80a1013a026c03e8a4d00c6282454c811f0616005c059815106fe0ef45488d5b125222ac4bd85f70bfa186c2628aa10a121de426085029b3b027404d807d149a368c6ce8abd195604741da81509b3b03d455485950142027404d807d149a18742fb8973115e259c4e685c90926367408e815106fe0ec46d44d9d89262aa430e8da50646005c0848a8d1b5636bc550849f15620d4410b8a91072636726d7c0a1013602045268dad89ca140a6d5c0a101360dfc1cc8da990722a443ae87711b4f142c5504da5813a026c03e8a4d0236047c1cd81509b4703d4554807d149a031c059811f19562af430e8be18b2a2f826d0c06300be19ac3584d9f91c627326cec7711071366e07f85f69b2f14245504c4392f6310c41c40b980be282405c80f09b1f259c07f88af12e617da69fcd3f067519c6435808100fe01846c7829d03de07c433887a09b1f020403187a50f4619b4247852c9acf028404f87f30f8220626aecab90e0203646948d670e56264c45789bf133e237c38d80a1013e026c0318a0910362ad43f08751098a133c550864d0ca614145528a8d0982120c2ca80d3090a2a546ae88329a97127c2e44c2f985e34a606c8ab90e0234a4562877f1a962a843958993115e267c6b24d299a522ae438080d915821eb43958993115e267c3bf8d8f154134a606c8ab90e02366c39587ab10d61dfc5508c1d154a34a42e98d970b3a2ab26cdc617132622bc3bf8aa1156a36442c985950b3a2a946cb8aac9b3316542e44c3583ce20ca46fc8df0efe30d26c0c86b158130d661a88df0c9a2a942ca80d915721c0430b80a1013e026c6b3872b1326266445788a9133e25b42e684930a0a131440d8ab50fc21d4261ac8df0ca62a3406c875d185e360435c883f11022ad41bf84250ec62a441d383b315322a5407f830b067a30d41b24d818eba237c3268aa50b2a194c54680d90c2e20fc55a837f0ec62a441d383b315322a5407f830b067a17dc69fc8e3122930be04080a1013e01fc6c048df9542237c5508d3f0b3a2ab42c98ab90c2e03646178aa51b2f19445468aa102fa036438d8617157201f4031806100be28246cb87df0d4617a443784bd0902121400b868110660f6c0b84d978e02028404f881d10321e043f08a91156a01042678751133e22bc4a7899309de1cac24987ad0bd21a8c5604d3f9572185c06c8c2f154a237c694c0d915721c0430b8d3f158a1b146a5872b1a52264a6a5c0a1013e) (q (ReplayFast.packedGroup 6 0x26944f98dcb1b5a20643b987c115622ae437f8d649b972b14050809f013a01fc04087e1100221e43e08425103a20ec2364bff8c862aa43268aa10c2e21f43f080a1013e224455a84cf0bea25e44de89a50ea21d743b08bfe98e72a342e986170ce2222c5628d25023a20e44ea89cd137a27ac4d28921193621f44408a990fc222442128439156a2a743a88313098a0d9430a80ff15510476050809f0eba31ca03cc079158a04743288db8823b01e456288530d7e03d430b80a1013e027403e8a4d1b962aa408e859d0bee25ec4c889f311162af41d1846d08de109443488791b9b1f8440c4dcb958a190c6dcc88b157935d63e8881880f3185c33886851b962a7403c86410c862a8455e813b1a3a03d464d8a9911020c4c2128d74827736e464d8a9880f3326c55486bb0b3a216c07a86171492027c04e809100fa29345028a99023a0c4c09d85f712ea278c49889811ace2ae46868dcd00f20f3a6e6c09f013a10942364dcb8ce2372621c8880931f26444c74dc7802e05bc6a04dc58a062a826e1c09d01360ed43288db69ac30dfc1dd8d6106c9370604f809d087e0e8c2364d59813e02742374d45889221fa5e6cd4515391c9655c87f3103119c63928ac10ce234f24e8c97f137e198c415815306160c4c54a89ab153922463f98ab50e0a2ae2338c7251582356433886850142027c04e89d1108220fc328875d151a11b423787810ee621ec21c843f07de2a4455a8ab110322a7454c838704621bfc3d5884f062622424e8cd590e4a2b0433886850142027c04e837f13a2193441d8aa107460ee41d7881d10362a645488a950f5621ec3f9830b08d62ad455c83ef0ed208c442587051123219c5e688ae8e4b2244338808100fa1c924e8c83d0eba0dfc6ac83a3077233941dd877f0ee62a645488a95151a2ad45508ab1061608c402086ff0402274412f4c059056097c60289be912322446accac51ab236fe4448ac09b7b1bfc6bd4dbb863e0f9a6dcc09d01360dfc1c2838b152a2a343228db781d205426dac433153936ce050809f107a1d7440c8773156a1eac44b8ab09b63027404d81110752053a6acc671010201f435186e89a9f1c143a84d2d884a0d8a50dc6ff06fe0e8c22a8a9910da08c418587ab115e286c44b49d1980a22ba462c3ef0f5621b245bc42510fd229e06388a6915f24844cf83630ea610946a748a981c60d4a453c4930bcd22966d48832912f080460d489389161382448c0630dae017c35a8d67157219c455680a1013e02744488dad103221fc3d588690fa2109421f843908de2a6454e8ab506262ac4380837f0eba224c55e8781075e2a4454a823104020d8c395889594362482449c31315621c041bf875d10ae224c3c183b707562a845468a950c7236c441c87e5139a22bc49089bf06c60d9441585a31ab1224e55888350eba028404d8a910f0e08c432083631242249c45788a913262694696872891231b5c556805f00c61ad46b38ab910ae19c435c868514922814050809f013a02443f0887b08da11ac55a837f07de21a420484190e0a207454e8a950eba0c346648abd1b622a445f18775154218e441c89cd139e274445788a5114e267c4df8917131a1d4c3a8882b06720cec11782310456132426685a503fa2a6400383a1112222545468893112e033c45b88c500ba01ec2c281c30df536c6186875d06fe292450280910f060e7c1db8aa115322a3431d8839139a22bc490899f137e1d4c3a8882b099213342d28d59176a10a41b24be395621d7455a80a101362a443c382010c820ce448a891b115e22a44cf89990ea22f8c3964cc98eba0dfc3c0877307462a445588a99040208c419c8c230ea519c6031805f0ce2332436b86b0999322ac3388aa500c6017c56286b1193a1f04664875d11162af43bf87810ee62ad44368aa115222ac41f7840908321bfc54e8a95061a347c1bf838d1082192c5464daf84021cb2664c7c10142027c40e4c9d958a1a14050809f11162af46d7883f107a20741dc86470f561f445488aa11562332464e4daf8d0a028404f809d010201fc3ae877f0f021dcc5508a9110022ac440c87ab10d232742374dad8142027c40d4dab81a60cf26d0c2310ea523ee47d89c09ad327bc6adc9d3124934e64f78d2993a6268a68fc201067230ac60e4c9d893e0ebc1dd8a95151a080406986351b0e1cc2623c0a1013e020403f881d10361f044004bff993a2ac25fbc42510f12f8631b80d31a3e20e24b1c09f013a0dfc61e48ed813e027462348ab80c6017c35b4671810201f4375806300be1adc03e80810dca19b45528aa90c3222ac6d086b90d0a29345048671105e2fdc55e86550cb2258c476831d0646006c08f8bff1a522f8441c4d29813e027404d837f028e0d1423748ed957a20bc30c86b90d0a29345048a9511da2a64194801b17fe356c68cc37f0ea923b654a8121157a20bc30c86b90d0a293450483851ab62ffc5e988ec97ff16544e689cf115e22944b9896917fe17d2476ca9d157a2a541c283570c32165435c86851ab627344768d67115e2ae44df870d1abd258e455865902422a9455e86551552186435c868503a20c841938a9515320e146ad88ed95322a5427386190b2a29245028091139a273c4e888af114a229c4b98969131a17dc2fa85c91b260294081847301aa001c448889311da) (ReplayFast.packedGroup 6 0x1b143bf8d9d1541249603c88ab0d462a946e98ab10f32165430c8ab50d0a20f43ae877f1542127c5ed8d9091571e6455a86710d0a2b044558889158a21f444888811b822f5c3f0842508722a6454e8925107a328c5f98cc8924b19443268a8d15422ae442580a1013e268c5588773103a20fc3d583af124a2a544e983f518e7279443349a38ec23572492c37f124a268c639876915220e9c1d98a99152a0c2c5f34cff8efe267a651cdc1110221046728a99084a2a541858d60993b028404d84c5099e3712624c3ef10cd2f4e5048a4d1ae52f0e3268c4892d7274c4b54997990a1ca2490c3251065224e4e989968f332ad403c8de90d462a945548de5157a37ac3258a8d0b5e1e644198a4d0ce2224c30a807d19fe0c7454a80d3141235d455c86850e0a2f0c55880d912412f0e6f48de51ba62af2490c6471542185c6a987611b0e1cb23cccaa90ce2379455e80790b5e224c30a8deb0c8e2a843258a8d0c2e37a43518aa500fa017c5048a4d0102018c34286fd105e2ad43cc8ddf193a04640778711091e2ac45e98ca28f3319c403c8aa90b5e37a46f28abd1126185455a882f0dfa03d46f586471542192c54686170d462a945048a4d0d0a2f0c3878115017602cc5588a990d06354c3b08dd50f32248460e81f51b5a2a5418580d307060d946b185d09b5b379455e8deb0142027c1a8883b103924864c9899913d626f4490896d0ba217240698829152a0d941bf8c92993b16bc30a8ab5105e1bf43238aa10c962a3430b8aa500fa017c5048a4d0102018c6ef852f023203bc6518de115622f4e6a9876101b21cb44cc89bd12da17440698a95073a103c1a748939552379455e8deb0c8e293404088931bd201e455485af0ce2282452688331bde1a0c6d683df07c62f4c6d98c9d0f822f1264ecaa900f237a43518c9d154937be5548de5157a37ac3238a4d0102121c2704deb8ce201e45548de51bd62af26f6c201184937ae2d7860d0c1e01f45268081108220f43bf84e107460eec00b81189bd32aa46f28abd00f216bc338807d149a02040318ac11bd2183c4448ac510fa370442087f30776377c08c4de99bca2af4554805f00c6190c35b4daf8dfe1d8c6d74ddb80fe01845048a4d1bb5379e38287e31b413796554813b09d524ae49e892a827701e42d786711aee1a8c08e8aa510fa2ad431788910275378e247852e827721f43f08881087e2a644b1883913aa27344de89eb134a24843a8813b098a03d430a4de19412293400d8c6917f9377e00b80bb1a81375e3af876515622a843208dd68f3f1e7c1f64dd5905e01e403f8061141229342128dd5158a10ac54e840907ce0f940b78ddb83e22f0c14f4dd5884a36ce33888809b5b01f402f8da7818205c2634ca09149a31a26bac5af0c2a04541928327194614ac00d4ca5863a20ca5e6ca09149a35cc4194a1b876e11923aacca5152104ee4408963084a10e45e6407980be018c3588a1b157a35d45588079155a2ad43af86ff0eaa36b43f0813b1552167435d8623133e2a84622c4cf17c717d43a889d197e225e24cfc0a10136293404085090a1612a4272413b8eaa36b43f08a1b157a2ad46ba8ab10dfe1d7c03c86710142027c04d85a713a204ec306881d098a1eac3a889a1133e278c4f58995139a1ca441c84930c72369a4e8c755188e376a3aaca1b157a2ad46ba8ab10dfe1d7c6ed8079155a19c452680810d0a31144458ac51102359c43e8ab90fc2200c42b886d07de106421f8439152a2a643aa830b13a22aa42d38be31b961e0c631c4e1002e0064245832f106527462ce86bb0c46318c4e84d018142027c3f087e310321f0455c4c4594362af44458ac51bb619c44408d0110f9286e6ed8d7500f219c46228a1b15893406401845510d9286e41e875d108222045588ab5187a0ee454a8a1b152133263ae87811ba931166ed8ddd155a1afc429887513c221e46228cc893c3027c04e842513c234042364cc9932e376c61e8a951aea2ac403c80a1013e2ad437f8db310da20741f78409153a0c3466488409b6730f454a809f013a01fc04088690f8211bc40083b91b662a426eec0a1013e1f8440c87c1156a1f8c55c49e1813e02744f04ddb80be018c35a4d7580be018c6ba86b49bb308c4020825e9baf1d743b28dd698931de46244dd798922a826e7c0c706fe05426bacdcf1ae93126050809b189135d6050809f1ae937566d187529b9f373c3f98ac51b72374e3e88dd18142027c3b9881c9b9f2ae43e887e100f219c4050809f00fe017c0408063156a2004382881d0d621d743b987750eee2af45508a910c7233ec54a838f107227544de89a518e61d4455484c51b97169c3064c7f92de31fc19d4c8b991625a26c6c78b06c930f604f809d075e30f26b2c015003216e26b1cbbb12cd351e1f7886c9a571c04395436186c21d6268ec36517ea0d8a4b1c37f0eaa258c54a48c7918e01ea5ffc8ed013e02745f08839152a273420c89eb08d624845ff4c738fc222446c64bff884a10fc21c8a991a8e2a724f9c4cf0bf123b61c58391153223b454a40798c2e2ab404e809b00be018c35886b51ac601e44f981470c8a193c328837f15522a8455e859d0d763474695883893e701e43388c73157a19343218aa11552167435d8bff158a214c56286170142027c55a84cf0bea25e44bd89bd1322))) (q (q (ReplayFast.packedGroup 6 0x1b8436f8cb11b2210c46f0c08f14ca29c453e8c9d14d1376624682a110da1f443e0886f0d0a1cbc41e875d0f02200c43e887f0dae1b7c3708dd50882023c53c8a6514e2295453e8a7514d20804382862d0b2e33526eac5a71a0a373e014802d0bcd352e31685971a9512363238cd8854326643fd87f90fe61cbc2f682a1091a1b5c2d786a71102334c04781b503721a0c30a8dc5890e14ba246c41b054221a43428c8f13321fec3fc87f306621cbc24686e1011e00445008a7914ca29c452a8a7d0436326465987690e0a154c534862d0b2e269453a8db38402335624f8972934b1dcc3a3448d8e5e1fe43fd843107de17b44408c9b08aa110c420883f011e3354321877314f2299452e8a5514d229d437f83811a3d0a8639789990ff21fec218886b05921f443eb8803107e20f41bf864b091a0a82457c4511101123636b85af110219f40da8187173510c6184830d06162692150c8350542185c3f983ef091a22bc5bd8b6f15ae2df40698705183210c419d48af87de127c4578b7115b2165c34380d318fe17224ccc72f10fa21fc36f86e11331357e186830b1629355e2d386430bc9327624f8c190e522fa44e249998882106c20e8457011e280465a807110d626562a788188e5f17b404f80a10f32374c6b3886b10de2ac43d583ef193a2a74397881b156a1d743c08a91187a2a541868dc11b5a0e0454c472f8f562ae43808803156a20fc41e837f0c96191c6a980d9151a2a843b0872f132a26644f189bd1202246c5ff8a9507660e745488dd9153132762f6879918c7102443749a5934a2f7401d803d17b629725eec08f1802247a4d2ca61162a023c228891f8dc22202457c86b100620fc1bf883d100a1eac3f98d9107de12343b0849f1a3e1ca44c9899913d626f448d833b0672034c0fa8a51141a2b1c02583a704ea2b2c11288ae891b185c43587d707de1fec3fc87f3144229945678cb501a6061c19d848d123e2d0c49e85970d0e25c42e542a18ff61fe464e82a117ba21ac4018d7318c620f43218b650ff21fec1508c9d17ba21ac6b98c63100620f43218a29196a104c597830d14da023c0cb864d1682194456987f316ce289c5358aa7107e0dfc3d58d9107de1f846ab87611b5a2bb41d38b1b134a357a6d6c2011b5a225a631ca8116d2023c2d385e518c617a26abc2a1193a2f744358d730fae200c3d587f31b220fbc3fd87f90b2620a42f285e9005a32d42098d570c86318c6d2ca81011d355e016849306622da441f864d097a2d0400b8019090a1d844198729065e26641d389bd15da246c100837f0671318e04186410dc204a444081b90c292f763f98d9107de0cc43fd87f90fc22d445ad8b5914d228945518a6714462d5c047886b032e1b843d58803196a220441f883d082611440dc837f0c96191c5968b1915a22cfc18689a51abe164c5e7cc630c2926963b089c5137e26f44f58999134a245439487510ea60cec24b84cd1aad0a863f98c9d1b221fec3fc87e105422d6c5ac8a69144a2a8c5338a2316ae023c43581970f56200c3eb8cb5107a05dc20981870c2e2cb41868859091a2d4c2ce8dc4891b2f7433e867f091a14ba150c7f31b221fe41508bcf10d5364637f870117092f3e6b987d70b5217a40168d87196a23ee0c3868085431f843f987f910d636446b9880305921eac3fd8dcf0bd217ac41688310b5616b430b88fb170e29e451a8b8516e220fc328864d003632d41bf8ad9168e104c35d82a1166a311c59083a719622f3a623cd5f1b4a366a5e7ca350662088c57981f304020104112872b00ab015412f48fb8c2e375441f864d11f628846238a2c91f71934328861705921eac65a841305422f3c5b98b311aea216418684cf0ec220ac47d8750979f2f3c6238db2979f27144e089bd13c626644d289751bc21d4c3a88225099e299400d8bcf183537863b08cb1159e0e9c35d8d9b162d37563d58a81147a2aec53f8a3b171a2dd40478cb510ae065c0bb841316720c346e2c82b138a27044de89e3136225d43c787910d9614441408dc49b9f00b46594dc5850a2f2a461c9db118536ce5a48b2b10ae0c344154dad98560ce26c8cd730fae1eac2c9859d0bd2124c0168cb51b0e17940c386811aea2dc42678761088d361e240852e9aeb2dd43268b42888f1d4422387289ae700a40c88cb4993b1fec3f98b7f14ea28c45bd8b7d16aa1c144358803196a20f420981870c2e190c3268b3316c62d1442c830d099e327465185930b3a2dbc5ee867c994720ac6d285f4993b1ae435d8d0716dd311e26787610d762f8a4b4c029005a17a248bcab50f3201e435185ed11562e7455e86710d0a245c4b448d780f6041446489bb11ad245e55e888b158a2ac437f8abd0ebe258c41c89cf13c6265448b8d6701b21cac3d5886d07de10642048a95153a2ffe186833892e71724642872c92d32ac43af8aa50b2a027c04e809b00fa017c504806311162b145ff8a8d12d225cc64e84c11a12005c2da868302e210e4204846a92e7311c07a85f892d325d44b989e313d625a44e685cb1b9e20e2623c6ff013a026c0a4814f018e0e841d683b715322a546f68a9097b711241be49a393a217d2492cbf306c522ae03c88ab0d462a9455a87991ba62ac44d18d67124a237e46f8d5c934701e445586a3154a374c55887990c322ad43428ac5188e) (ReplayFast.packedGroup 6 0x28e44e449c79442271a4e2ca151389270e50689c2937f28d44df49bd946226f24ddca111375264650e8990930f28b44c349fd88663312047ca09011d261650489849303281c4c04039804e00e2017c9ff005d24ee00e893a809b009c0264049804e0122025c0270095010e0498042808b024c02240438062010a022c0310089023e500808e8027004c04740118022023a007c00f011d006e536801a93d729a400d49e394ba006a4eeca850035274e540801a93972a2400d49c994fa006a4e3ca650035271652c801a9387294400d49bf94f2006a4deca75003526ee52a801a9323298400d498794e2006a4c2ca4d00352606525801a810b021400d40838106006a01fc03f003500f601e801a807300e400d402f805e006a49dc9fd0035021e043801a807700ec00d405d92760172003c93b000d22864c388a080f726ec03d48a39376228a44ec9bb113922664e58898919b272c46648b5939622d2484c9dd121123c64e988f092ff278c60048c193c623024bdc9e3130124c64f1893091d727ac475493d93d625fa45ec93d117924d649e893491c324f447049619322261247ac99112f5150e4de854283bf26f40ef482b939220aa479c9c7105523c64e1882a91d726fc41548c9938a20aa2a1c9610a85077e47981de918323c40ef48bd91ea077a0d4c8eb035101ee464807a80bb230402e48bb91760172451c8bd00b9001e451800691432284003489d913a001a44cc899000d304638b8c109a1b21646864c9d8e02327268fc76f1a3d111e37f844685431d841504bf580662fd25dac035176931e604e8c78818703040614ddf8b6e377a5f0c39117c1371e2db8dc699c700fc6714cff8c9a33fa1b7c32706dd335e3828cd69c1f0ef47074c7d8ef631f2669c3a119a5225e3b1889698c3187463042f7812e0bda0e3c095038d0416019810489ab00dc26a44d7806e135a251c0250945129601284a48087007c02145878132161a022c01f0089035e01080d69c970ebc4814df9875637e2218c0a1086136c63258db0825300fc0944ce1805a338266fc02d19bd139601f84e489c700fc27144e1807e138225fc02d097d013601c804c8b2302842c840ed805203b2077c02901dd03c601480f0809300e4024404b8072012a0e7c09d039d303601f8c0c823300ec08c411b8076046a124c03d0491047e01d811e897700b425d40f3805203ca111c02b0445092e01e824a848f00f412344c1805a130225ec02d0979130e01684c2844300ac110421d8056087210fc02b043d086e015821a9be702746f94e0d805238326c3c5471b0d34260168d089c930824109829e9c8f18ac6cd4e45808e053a721c5290cf1313e2048c7908dd27064f189c1189d39063e0886c9c7f07342374e3d8afa15bc40d4e3b902a15c440e4e3987062f9a71bc88d16b938d670d8b5c936326f44d84e33808e054248cc9d3123126b64f189ac9c63060c2344e2f8b3a2d4263cc86d18f221ba716c7c30f8a01c2461c8c300f538ae15e829e914b133c4524e298aa61d126a7c4cf1a9d389e35c888285bb0b7416d83629c4b033c1fe833a917f01744c388be9c471b34710c59d0be9387e41287289c3b1a2c5a94e1b91122d7a70cc8150aa2206a70bc1b108d9385618580ff07060d9c3c585fa9a9b1bfc5aa49119a9a001a45cc05d117224424a1c9cb1285384e16882cf06c525964b2894193ba2502708c40910d925de2ce89d312ee17da707c7851c05383605a818501e1382e02381469c1307ac0f483e49c0f20bc3878713053e0f92702c0ff15a1380e32988429c030ae41f24dff846a1c243a94dfd85360f926fdc1f5067137e610b89029bef1b5c4424df58b5e20ca6f9c1ab0306073a452c8a50ea137c63bd883e908b1e14323884493b716745a948a5904a17e23eac4b50e7d04963ea81248187030c452494793b6251a6f6c23116ad3786189842b07a137662d486a310de341c6eac6790592061c60180709b8b03fc31485f89a270bac14f4d118d5a1aac0384cf18c323662675c351069a06440774cd3887a04341bb4c1398261cbe0168742886315442c842a18dfe344a02cc72f091a0a842188059140229645e7841910de21b468287ab0f821f6465a81930fa228040088a75043a0d4c1848dec979f1e046ca40599bde1cbc02c8441179d30662cb862d1a2130064e0882a979f1cbc6f78443011d2666105874092df33ac27744319bde1cbc2f686d70b5e220443e8bd719a61fec04781b5037219f434186150d4e3712150cdef091a1cbc2f6833105421b5c2d7888110fa334c60087fb011e11440dc8bce85430cc42468999086225bc0088013140229d43b987d1107e20f4435886d0c86065467082a108221ac44d2854f043609b440e496f9bde1cbc02c8999086237bc246872f1802376415086170c86192c437886d0d0a1f445bd8b6f16fa2ccc5aa8ad70b2e1c1418680d312de172a603c03d19e126663e087f3133221b2218c72f0862190c6ea84091bb110c624684310f5621b420482a092df25bc60c8991138d10c66f7848d0e5e37842188bdd8ff6301a218c4311bda2f726f0cc8f1bc137be36f8bfa9bdb364453c8a6514e229f453487611939379617e87fb103537866ec8643091a0a8443687c10f561cbc6c88cb11bd637944408bfb0862110c6f04deb8ff637a6220887e9bcb)) (q (ReplayFast.packedGroup 6 0x2e8618683f317413e3e217842d17613e362c184cb09e13e2e3dc8a4c9daf0c4c76b4f898a8a16427c3ca95001e004c00889c49f0b188c5b64e1d8d3238722b1c11106ed057e2b1847d176502b60ce80ad02bd3e0e2678b8a9f031da45c54f7f8dfe1d8c3964f7d802226ea7bdc01113a539ae3c48e6a814b02942d085f69ef31dcc6334ecb9d962e327bbc0c71aad3dd6321865115a50006010801f000204aa7b9ca671d7e293a7b8c4b70e8d3dbe088814c9edb1fa41454f6b923a336c0954f69896e178a7b3cbff128e3d960fb8bc09ec7168405685f69ec333446a44f5f81aa0cfa778c5af0c963bc27aec59b019a172a7adcbf111913d6637f8d1e9eaf1edc5e04f558e022c327a9c68507de21ba7a8c86f10da1f745ea4f4f893e13ba7a6c6c51e313d2e3ba88149e7716642cd89108deb247466d8c8d1236254c5f480d30c62010424f8f3b19721bd42794f259e4a1f3c65e4f298ca63ca27a4c59516d93d1e63f8d9284a325fc4a889a109e209443ab4f4591d6264c3954f438c963b127a0cbe90e553cfe19b8a3919821e644374f3d8126025c1314f3b893e1dbc2e4882518393ce616982db04b53cde23c897e9b632a645468db115513cd650c8a0d1442194c62e4f339e6237746614f318fa228c2797c70116cd3cb61dd83a315953c8e436886b1e46106c342891d17aa3234004800b001a28a450c83a31082185c3258647141a271c0698f2b893e1742794c77910793c9e3258a0c9e4b1aa465f4f2390da21ac1f7841b11560cec5ea8f2181a63c7e514879314193c7656b8b630f270eec3c94f1b8ee620fa78cc5950bed3c5e2ca88f09e2b0c341f980d506753c4e0d8846a9e23004c007803c9e1f01042794f0d8fc62e22785c2010e613756437886b1baa19f26eccd2b16b123ee351886f10d60b242d489691bb223ec3e387db00e2061c0c886810bd23c262ba8d8691f71a8c437886b059216a44b48dd911f606440388c030d0202d473848fb859216a435189690bca17a43268555097a01c424088fa9e0f0e3c4a3c30d128d170e19e88250b861cb2782c1f703fa35e2781cc2b06793c0664085d09dff25ac2e44c8381a6320c69a4efd8b32166c5e3414b8222052a69ac6311a693bee0698ac6936f169444c47bd8f7a01744db48c1850e230277cc64310793bde5598a7717953bd63b38b7a9de70804453cce90e9a1cb4453833c9de304443074eef8e163bb62d1897e9dd708bc1158bb2838307042354ee98e861cfc163821a9dcf1f444094cfd99fa16424a3c3f103fa0ce249fc947127d339e3e38ce71a2221aa772c5a50b4605645d94ce78fba1c3c43682c505761d143d187a7096215dc6734ee39266260c68683ce9dc31c3c3e3886b10da1cfc2a98edf832a1ac276ec6190c422cfa76dc7730e813b661dd88469daf10ac1b24ed58e0a2e1a769cb7d0e0a2dea768cb7d0fc62dea767c42f085a2f2a766c82f06ed3b2e3f18b869d931d743954ec78ca23b161d488409d871f8c5854ec182b62f0275fc65111cd3abe75786ad0d561f3c64c886c833325ec33181990cc13af65b186bb16dd2ab65568013001e00444c340078946001c4a24ebb92ba14626f6c3811bda0d8a75cc6ff16153ade186897e91cf0eec42041998bea17dc759819d12fe0574187889911cd05e60cc80ad02f2057275ac3a9107d3ace37f870312993ac642a885b16f13abe435886f083a1f3a756c327048d3aae60184910aaa154c43546f78332055c0ad81c70dee0412754c1c7114623ba4a6c0370ac2135c003894c9d4f1a5c25085c89d4b2c1c35d8b049d472d4c35d8b509d431bfc5b84e9f8b3a17da74ece9d07120e3c57e4e9d95c60e145724e9b90aa214c5984e999d321afc3628b609d332db435d8b789d2f0c4c1b1428d851a1e9274ac5e708fe1842749c68b16e93a4636f86e100253a3e2b785790a113a360758417069d3a2e07f85fa9d133a24572839315953a261c58389158d3a1e59187ad163d3a165c1876d15f53a0e0d881ce9d03049403884b90e8939fe71687a094ab02342ba87a914aa0a7273ec84f10962cda73dc06900ca1ad44b44e79807e00ec3084e778aea14ca73ac84d10962dca2ebc7050bad39be7378e7397221eb45c14e71836e05c2737cb911cd22e0a736c17d156139ae6c887ad0e5139a638087288e5f00ac3974dbd97062bec5c58dbd1651399e04486ea9ccb00ac01483509cc71c5c373c32110651b8e373808b0dc5398604380830dd5397e4278849167939762d587151065396e0dd811a9cb3208441185f71caf1e2c1b34c01980218e431e8ace98032b7431d8b4a950330045404e558376047a729c3211066079c1a64e51869e0d54190821c809b026c0264e4f8012002c1974e4d8d162dba6d6c5e70326178a6cec3230b5a20ca662c11506ed30fe426884f16613006311863d15a52a26311801a950b1a2c4c34a6d802a0c8c5364a8196d2189456e4a7d80da05c253cc02b00520d5253ac97f0eae17ce2f9836694a3078c5284a718402309a536c0e314d30d441a782c50439299625e85e294c314ac2484a5d8c9a29663bc884294ab1e8415e87a894a30ae410d4a4d83fe306a525c7631b59290630d8d9c945b22ac4354a018ebe30fa00dca29003527ae51289ea93c728644f149dd948227724e9ca3d13a5272e52289ca9393) (ReplayFast.packedGroup 6 0x1cbc518904d075e27141978c83074e08044dd504d801a002c004831f064a271479a8a18a0932894823882f001a002c004883d207228c481f90438efe271a81fca41146940e6006806900561c6c7988fb091bb28a4004800b001a25a44ee904704a21a1446e831f064a271450c9039207e289479a83bb141940fe81c837f145223741928a1904a20024005800d12d227748238309106220bc3518dcf0c9a19444c38617107628844e1859d0e5e03fc6cd8a3112fa24ac1b2842510fe1f844df84cf0dfe1d845f15039945223741928a1904a20024005800d12d22774821831f138a411c184883f10821d7430b89bf20721a8c3268651130e28844e1859d099e349c1c180ff1c2a25f4118892b14220d946f88425146221fc37f87e117c540e603280690d621b6c36e866f011e112c43f840905d60fa246ec009001600344b489dd207e21fc3f08a2904a2410c82383091062019403489bf20921b740dd89870d6216746e7864d0c2e194451089c31a4e25f449588dd1432393c81c80ff06fe0ecc1b382311375237630b8a211a4e25e45f884cf209a20fc1bd875d11b9413651084cf0c2e20bc006800b00120e9c41d89bb0e5e331c51886ff17c541260068009001625a44ee9043207e21fc2be87fb011d40fe004800b001a25a481f89dca08f1ae43628a452087220481fc439087e393c81e903e92d30944032806910ba1ad44b48d82a0831d5c07e8eea92d325a436d86dd173737ac047496990620034034887d17ae22043fd87f90a5e023c0da868284a328a4418800d001600244b48a251736277412890411ef228c2820c00b0012003418e89c50d3218642ca8c670eba1e044dd82010efe288424f8ff512e5348e3c2884287ab003400580090f021dfc4df89bb1eb22882172c4a109322f02128ca29143220c44b48a250012002c0068b9b13ba1a6430c82e507de0f5450a83af107e1dfc510825113ca348c6c1c8891489094618485950d320c7c50e884f0efe28843ae8619105e00b4006800b001200ac43387ab0e8a2f3c51889bb137e127c26786ff148225cc37782509a471d742ca800d001600244b589fb1a52172424f8a310ef626fc4dd84cf1a4e08c435c8d230eb10f564188969144a0024005800d173627741728a190d3228a4198832f07b60f544448a451102360c35c83bb1e6a270a6c1ca19106225a45128a290052009c00680690012220443f86b91caa15f479a8a0d028e072c04786e50ffe360a172ca190d3228a40148027001a002c004903f138a0cbc4448a450872220443f86b91caa15f479a8a0d0776051c23381cb05ca023a81fc3af14f13cd630c85951b362f6469a4b9ba07e20c44b48c6718ba2e6c3bf8656973721ac3d583a320820c944188969144a002c004800d06ae28a430c85951412019c032806902423cd48218b9b208e19f44c3868720923cc2825c70517c541261508a34a08f20c437186eb208b15d434050438052009c0e5810d028d4106435903f087e319c401887ea07f21bc81ec00b00121064204832ea07720c43218dcea073393c20c8a78a06f2824006800b001203fc1b2892911ea366c78c859d13d623ec4c34d2b89c218523e5c2031a551f263e587c900e140d6118870706ce040444c503381d20d3a818c5f9205f27443ab4907899e1da40208757120e13c2816c4890ada1392815c4d109a62eca814c41f084201c260fc86d10d6107c2108c1e986721b44358741032a30ca813c97f13421d5a812c92b1055408e47d86a310de21ac20884130aaa01c2810c5970d0e34d280fc5950c3e034c63f85cca03b11fc272501b81fe2b8280cc18907d5405e30f8d36a02b0f9c15d83ec9c5736ec1f582e91c55404e10b87409fe71bf44168ff30e51404644989190e56403e4138338a01b11241f2500b893e165c7f0cfe10e512efe0fd8bbea0131c0c187897ea00f0e741ba500587ea1a44640c33b1902172a801c3ad120540060d9811885b30d9416c8366995317942f3819519513ffe02385069ffb0044009803a9ff707d46134ff9896e3da42f58831028604cc1bb4ff78c2215e40944ff58dfe28d27f9c4930bc53fc604c809309e62a7a6ecc7ab0f8237627f7c30508d53fb62cb8662854b0c1440c428b8c3a3c620eac1d5054a0a2a7b5c021003e099c62f8f6b1415052e1d0814a9fd732344794fe98e0e25fa7f3c4f508fe12f27f2c3ef17fd3f3e69489fb0c523f3a7f1cc810b993f865f488c89fbf00c401a8a731fbb080412f423d8fb608f279ecf3d04022aba7edc70f0f8e00ac01687449fb300dc01985f89faf22c40214f5f861a0fcc7af4fd58d1e17227e9c5a71ed13f463108fcf899e3f363a888250be93f2e16982db04c13f26130825f05560bda7e3c4b70e7d3f161188e969f871c2411587529f8312047dfc54709793ef644b8b8a9f7722d445d4fb9905a17a27dbc5a70c82178a7dac2d104c13ece2a386809f631d043a287790975345e1c68d169f5f12dc2f34fad8b3e17d277bca331ded3eae2ca85f49f530e345d0894717913e9e73886809f4b19347b441c7838e19e27d1c7bf0e7d3e863a28f9f94a21e9a7cbc68d1f2d3e765c6870116fd3e6e1938f998e2e20ca7cbc1570cc523be02084ee838f06dc340407b838e01ec4774f95830a02d40764bbd977a3a5a7c9c7c710e13e46243857309c1))))) (q (q (q (ReplayFast.packedGroup 6 0x28627f1c00d001600247ab89bb04a2274c82c8a4514f20f541bf876d107227545f88fe3063a0eb450c89c3207a21f443f86b9037a1094220828b011e1b7c00d503d801a002c00487e10fe626fc6c88da09fc70f541bf9059148a0034005800904a2274c53c8f5713761db441c89d517e2273c3a68309140e27fc00e89c51c9e080443f8881067a1f843fd87f90fe603344df8d91011e1d4c3a88fc3032e1b84117902b14513d5e82c8a4507aa0dfc1848065001a002c00483ab073e0edc18389c51c9e286419789c310fe22045ee87f90d723a0c047846b0dc20fbc46e8a2894f30034005800904a2274c418802d0052185c2f3862f14491cbe63d897f0e3a17221eac00b001a00241ea905714890f561ea8e4f005220c4004800d001629e44f58dcf0c2e09444e983d5138a0c24013887f11021fec3fc87f3137e023c51c870503621b8436e81bb1452261c0a3859d10ae270c4758391139a1cbc41c4a7987aa41645228a791c9e21fc44087fb0ff2201470b808e9c9f10e421f8e4e94f3416452285bb14f20194034886d10d640f47f1843f193621fc3fd86b10dba023a53cd05b105e00b40158745146241645228a790016002400683d5138a09444e9806700ca27747ab838f070a28444f18307064a10fc21184669eaf1cbc006800b001209444e98309140e27fc013801d005620e44e789d519d21d345f88339067608040fd8203019a035450883071a7e1e0c1388a21137e089424f86ff0eae1ca42648f56a0b74164522800b001200341ea89c507de21b44ee83f5132210e45ee887f110211a43fc81b1011d4166006800b0012415e12890559116274a824c231146934fe013802b1a7d1cbe006800b001209444e9882f004e00ac3ae872f14621db48245051837a06dc1f44fe380ca01a45fd86db0d6129e6006800b0012094431789d287ab0f54522800d0016002412889d31fc629e2824cd3f14213f8e20c888713b90f561ea8fe317371b7c3708b9a87ab0f547f1c88110fa1fec3fc8443011d0f5651483d5063a286453c8029004e002435c8e551fc60a2c506814708b2410e43f903b8ff61fe4047428b801a002c004825113a60c24418802d005203fc1c58365125223d4723828b0b3a27ac4c385e90d4640e644689dc9fc71ae4514800d0016002412889d3061200a401386dd03622a244c381470b3a270c6cd80ff071636321eac31d14320c7c50e800d0016002412889d30052009c212842b148a21fc44087fb0ff21fcc35c89bf011e28e437086dd036206ec3828a291512261c0a3859d188e270a128c25107aa285418f831d143a28647f184250856291443f88810ff61fe4370808e9fc740e41ea8a15063a286418f8a1d04a240ec512800d0016002441f8841091a2f3c3ae87730c2e192c51089bb146226fc4e183871fc540e61ea83af14293f8e020849f1e071bfc1188e971246249c6748c0b12a62fc4394826109e61d4c3d5886585ea16046e646f584021bd419e43d584a2219441e800d0012002c32589c3107e40ec512882f0e5e28c430b864706fe034c1ea89dd1442127c7818fe3077228427f1ca21061208046638f2690cb219482a4f23940e27fc00e833d1e2a3c12432c2510bda3c7c82488651442094481d8a250bda3c7c31a80d3093e1d74004800b001a0f544ee8309141201940348f03137e1bfc39487ab10d621b4358903d06ae3c8a793c49f183a0cf44128fe29b5f003400580090f0226fc6d789ba9e433c9c4204f038612266c4ce8c8d11fa0cec7a985d098530ef442048658012002c00683d513ba094432387790f0a210451889bb137e0804432899d112e1eac43683a3207921961bf8251207628942f6830910c90f56006800b001230a41ea904290cb23f4790833c87ab094481d8a2520b228c424f905720a230a43ae85ed06120034005800910820f5478f83b901a618d44dd903904022194781873087ab094481d8a2520b228c48288c2906120f5282cc7731851415e8288c2904a240ec5128309001a002c00486170c8e192c51089c301a61a6481c90558ee628c2829c87f0dc21b7c220808ea073127c2e8897111fa0cf41009038a0a341441e14f6f8052009c7b7505198520944006800b0012192c4e19049871a40e63c08a10985330a41288c51105e1cbc518825120762894510849f2072246c48e8be9191a41248288a1120aa210c30b9052a0ab094481d8a25001a002c00483bd138618d4829c6990ba14146417872f1462094481d8a251442127c1008f7f14694126128903b2092289281cc2512076289481c904981a62834823c64b1db140e6417872f14620c24013802b067a080450883b91a7f0c1c13d49698ee60f5451848dd8b2a187c0698d3f1b3509468248841209228a4004800b001a25a44ee82510d0a23745129047105e20fc81c877f146240fc51048dd8c2e412446e8a4514520024005800d12d2277482382510d0a1a8c32689871442214c2ce89bf099e349c4ba897912f62fc4330850d107e20bc006800b00121d743b98a310dfe2f8c68d87e11392413e3e087a0a09328a446e8a450012002c006896913ba411c1288309106220bc82486a31b9e19344c3883b1442214c2ce872f1462413c4ba8ff512fd413e30b904d9a4e28d2824ca250b2a0dfc8238685061220bc006800b00120eec4e190491076) (q (ReplayFast.packedGroup 6 0x28943588687051621aa02dca1900ce2914004800b001a11744ee8d7f138a287442a83131412261c47d8a251bfe016c1c18381141a3c7c50886c50b2a383c4df8a21099e328c63e86ff1461016e004800b001a11744ee8a1900ce2914504898711f628946bf89c5143a0c4c0ea805b01a6283478f83bb0ca6288416a83ef12d220fa1e9c6ff19450b56437886d0d0a0a2e362903f1e6107560058009001a11744ee8d7f138a282447d8a251432019c5228a1d0626094401389c303a6006c2d7883d106625a43b983ef1c821c620e9ca1d08560c4c3629004804f00a4013800907761e4c0a880ad829a072c08f405b9bfe002c004800d1afe27141898a4500b6283478f86530b2a2884056892318f61d342e58f53067502b652283bb00160024006842b0626009c015836506c603d41129061015a118c138828a815b16543628dff10de1a146c9896711c6413202dcdff001600240068d7f138a261c42a842b0626094402d833b07de21bc43686850f5602b469a8967177623ac1b286fd01fe37d400d40ad86260cec1f8833d1e2a003400580090b2a006c3238a21015a248c63d85d10936127c7918a3118fa2842056c59b0b320c4c50389ff003a0d941b180fb03a63cec77e889d11423524474890d0936161405685d112ce25b462c854307a60b540ea850f1761016e6ff800b001200346bf89c5130e2154215831304a2281c4ff801d1236245448e89b1078e2eec62c8c8d06ca0d8c07d80ff01ee006c32385af144220cc37e88eb0b32016c1f783f107e621bc43686850f56174424d849f117628c479988991e7e076c3c8405b8b32215450389ff003a0f441e781db05aa3cec44e88a1176223a448686c9015a21e402d8f6c88bb360c033ca1904a2019c014800d0016002401587951fa211744ee85b9084a10e42208443053a023c5428a1518e70d4422a8352950b0024006800b0db6261c36f8a290b3a2a142ba8a1d109e0c4c35c83f51b1a272452a87a50dfa1eac4788c729b1b0c4c50389ff003a3b8c47887051469174e49583668b731e5443f445d8f2a21fc7e880090f2a414c72a8a1908ba40f451e800b001a35fc4e28383141a41847f18a1106fe009c01584410496117c138445d94321e547e890531452002472a86b9001a002c6bf89c5061640dc4e98ff50b2621fc21284410886023c36d85b9151211744e180ff1b1a366a22ec029004e412443785d3029a11740a450498052009c22c8455028d40de0058009001a35fc4e2830b20a628a435c806500d221fc21284390882110c04786db200a283475f90610d62116443750058c4a40da7faca191fa21e5445b800b001200346bf89c506161ae4128883310fe1bf421c84410886287404786df0db628a44c38a8910b61674415897f194624ac4e7836310721d3c51a4fd18f2a21f2727c597200937fe30c86311e3d247e08185f68f2b286481d8e4f0f2a2854006800b00123fd44e9800d001600246bf90388f2b003400580092076110c3ca891f00351e56006800b0012286481d8e4f1fea274c044802700561e543ae89bf04961d9c508830704e91e56005800d00123fd44e985ed15120e141858443032e1f8450389ff00ca00740348839139e27544e68c7b17e22eec4718fd1144a41943ca86850d622f847ae86dd141a072c4df8dff20d241240df50699bfe072c0cb8a0713fe00a4013800d0016007400481b302da051c50e83b7137608c43ac8e97084e40aa3cac00b001a00242f68a89107227340458251111a2774435886f081228743ca9067130e216c47586fd1065419e36e86788f2b003403487950a5d4196221800d001216e4831c6dd11013f46006800b00123fd44e983850bda2a2441c89cd11c6065c3f08029004e418c2d489870d76391c2fb8a0d01ea072c7e88148a0c71f846e78fd1946a0034005800913a60e142f68a891072273447189d517e2281c00e8dff20c628343278a211fa2133c36185f90ea21d643838bf4a0c7275c66d89cd11c62eec005800d0012274c2f68a89070a0c2c50389ff003a048407f8d9b0cb60b641b385f90d86139c118902b1186032445880450255412607a82d9205617e27fac443001a002c00488810d721b840dd81b1145241844e186251b3625e44be8bf1125603fc3f08027001a002c004802b1cf62714185838306ce08948248a1118fa0ee413b89bf14621d743c28ff50ea2133c51050618052009c1dd8146a00b034c8024e7b84a200a40158e7a9c9f40ec727905f88862202727c00d0016002436e86e11c9d417647589cca0b7164c41950598872415e20483e49aff0944014802b1afd40f6128837f070a3d5a7f1c25106fe0e047abce65142939ee1d783509c9f261c2ce8a289b13100c1f24a798c3a364a0c0c18102fe364a1eac6490c1d0db6121843b06f50a2e82489ba84a30f541bf800d0016002412889d3061220c4417802d005200ac53c9059148a3d5c4f585e905161fec3fc87f3137e023c51c8705088622040d886e10dba28a44c38e7b0b3a215c1b688690e8a3624518436d88d62014436428b801a002c004887d10fe1ae40de842506da393c2208a19075a023c4e186df051628a27abd059148a29e41ea837f001a002c004825113a60c24417802d00563d5c4dd8fe314621d0c3a2875d100620e44df887f139a10941b68bbb17ca) (ReplayFast.packedGroup 6 0x274c1d689c3075626ec1bf89851986261c20c8d1113d618f42cb886d0f8232d43e889c9032626f410e88570e021db41a9883906124172503c18f039d24360c4817291f7261420c88fb060e0c144368009196a1f44728819310dd23ee004841918f211ba2dcc34f06a60ecc10e4565894212645df428b8dfe023c01382510515150e2fc85650bed009e60d8a4d004d0a2e7758bb104b60abc5e44251845e3ce43a9408f83fe009e0fc8bc0803b002401e803b06120c2c18689e317b62642006c1fb061e0cf2005c43f047100260058009001a023c5229055003a009c0ecc77f18cd023e013828b0bda0944006800b001207644e9808f07420e7c64d843f1cb621fc1be87fb048d07666b68026803b0024006800b0b7224344f58543130e28840ec801d1462009c6bf89c511f60dfc1d183a1073e274c4e189bb0ed620e4100804113aa273460588e304be089414581d9004e09444458a39148a03d421f837c91f70024006800b121a27ac47d8a07143923ee0058009001a287414585ed004e094400588fb198e342c512cd3706ed2436510801d146200340058009121a274c3b5828b093e16542dc81d9004e28941bf8839139e31ec2e68d7f074228a44e24a25801a002c004890d143b023c4e94a0d98961732047c88b011d243600e8a31093e0a2c2ca81d9004e003400580091cf627144868a0d1d6a1d746d78993133626fc47183cb099e349c37784ec811f023c522490d801600240068e7b138a0074518828b0b2a07640698a1d13760e344864a1d992e009a4ffc0d3121916e6004800b001a27746c18027087e0024005800d13ba09444468a3d074623ec4ff83748517009c006800b0012006c14589dd111a222451e8a45074610fc50e904285170024006800b0036009c14589d3111629145cd8c9a8517002c004800d1afe271400d81d9004e0a2c1d18a25091a319c78f88fb144216e41c689ba9adb0e8c0474a1d804e094421e811706ed0766013800d0016002430b81d9141a287400d83a11edd2876006800b001228744e985ed151128760ec8a0d0c2e3b1401341d983b218c451241d98c2e076430b800d001600245448a1d1479207e40f872a990f06cc08d490d8ede127c643890c9a7f133c1fec59d0d7617d21a0c3fd019e0d024ffc9ff10fd023e0138251087e326c04781bb06ed023e0138251087e326c1ba887f05de023a685c00b001235b2663c02704a200241ba837918b310f408d45b9803a28c40058009001a16e44e2849f11f626ec1008cc71a16266c4ce8c8d11fa1724342869913ba31644374d0b803a28c424f8dae921b080448688271839331e00e8a310ede002c004800d0b72271441485950dea3c8400d4c7f8af61392542c7fd10f928e62ce86bb0bed287662e8026940f3b1c01349ff8016342a047c57d011d1e5624f86991b3116e61288e6482bf16544bf40ab8b2a17e2016c6790afa1e82015c6db110900a61d0811112b50076006800b001234fc4e99039001a002c0048d3f13a6009c1288a0713fe00b400e802b1fb628e42dc87d113761d143a38795150a1bf43ba89bf10da28841f78639005231fc204815f138a287441c830d10b2273c4ea89cd0e9a24c44bf8bf1078e0cec05587530ea2089426484cd06ea3bac212843f07a229140d0887882bf1154663815e9adb091c044811a9a7f3de40134d3785da091a685c2ef048d331e0138251001621fc440903b0ff606ec123837c98ff1f84013870f14721f8c51a8a4498b30fbc2048bff143900a60138251005200ac1cb8350950b09441bf838f1ead28d621f887e8b731f442dc4a2981a6270a50cc3170b3625fa504c84b1381265e30f8d9a8da3165c34885ca89970a641f644c785321ea222ec1fd1ec90b5636884cb0be9074e212888080d31aec723406781a6187c63f8d3680cb18d4795405b8b2e187c69b86cd1b1d009e02d80090016003422e89dd0812074c51e886f0d0a38440158e4b138a019c5228a19005a00a416a8027138601942f385a714521894263406587061a143d5830b04a20194006800b00d2002451286b101a6282400d85af108220f441983b90eba1ccc37e89bb14620804685833c85ab102443786851c22002c004800d0056392c4e2830b04a20194034861705aa006c78f86430c8e0e0c51286b11442034c2d78833132e20fc1dc89bb198e3cc437ac0d30de9265e37e87ab0eba1ccc518849f132e174216ac617081221bc342800b001200340158e4b138a131c50686510ca6289416a8a20898f1b141858251001a002c004838301fe28244f58543130e214c2ce85f712ea25f4495836512f6131a50ac12b1ada0d9a508c231099e3852504c6c51e6925a63bf8846921b08043b78f2691f71e0469f47958ece28d2364c0a702b916e6016802b0eee1d1a2a1c02d00521a8c287c5a90bd1131e331842502a60f9a16ec3ff114624e20e9c06702bd016e033805b03a507562638bb283a72914004800b001a41520afc88b1489016e004800b001a11744ee8a1d00ce291450c8d7f138a016c0ea838303a6006c0af89eb0517190c0ecc5a71b9d057e1c186bf10aa10ac1898a0713fe007434385971a6a320c4b383c7177624f4475887906ca19840ec82dd01f603dc0af41d580ce2914004800b001a11744ee805b0cbe01940348a0d1e3e009c32986511442))) (q (ReplayFast.packedGroup 6 0x9e4829c1e104414136125827098d31b143128be70f163a2a2eac11d0baa12c463488329f9f3f3c4f75049834617da34fc69f09361722822c09d0136017c0a8814f016603c2756c3771d5a0dea821c5b5106541063bc8aa08da703f436985f697d716dc5f5503f84220d4a81ec52b0cf1120e2418832a0771ca437f8ab4a06f1e8c55c502d86a202cc6755029891613927dbcfb709c901e63518078a04f05bc1f54ff38f5a1caa6f1c49f1541377e0a280f29bbb08ac44c4c458c4e31126e3c6b90d76371a6edc5951889374e24284c09b8f19e45564d5382de1a02392c0a1013e1eac3d687249a77121425e45bf813e027469d411d8b7e354c560811d157a22ac32ac7c110d516fe6a98ac1023a2af4455886b105a374c2df8ac50caa200c41e8e6d11be2a943268b990bd1237e55a80591552374c46f8ab08cab354c560811d157a16fc5628ab51ba601645548ab1115621ac3d5882d0dfa028404f887d10361ae43ae877f1542133c32a86211732178c5528595093e17d43948d2599d225d25ccc4851489195608e8abd1aa62b042df8ac500b22aa404f80a110361d746e98d5d156116fe6a98ac1023a2af46ee88751ba62ac4455886b0f5621bc050809f00fe020455a880110361d743c0877f15222a842df8aa9099e354c560811d157a22ac43587ab105a30bc2238493093e178c55245bf87de01fc03e8081187a10243c98f87153a2a3409dc30d071a292a08ec4eb106a354c560882d0142027c04e809b00c202040318d67156a047438887130fa214bc4c2886b103a04ec3cc867100f21dd46e386a31bbe1a0c5cf8aa10caa2e640a48d25151904766a98ac1122e21ac3d5886f07de359c6d48ddb15622ad455c811d105e20b437e80a1013601fc03e808112c6041c82c8f87153a21641868a4b152216fc394872b092603642f18aa51a622a843c1850a8b7f20b437e8993133a2fa447588fd13aa0cec19c8839018e03642df85e51549354e6a98d3c9ac30c4c7ad4d5992fe248c5f34d259a4a1bf43b284cf107227544e68bf111c61d443f0887d10fe1ae421f8e8b1531354e4448ac5156a1bf404f809d1b822a648118d59152a0ebc6728bcf08de11b441f8a91080610943ae87730efe2a745588aa1109e0c4c6a98a8d0ca2192c5528aa90b2a133c8134d538626185c1c3804106c63c0c4938d5317e214c45544d59956a217404f809d00c2017c1988d611552378c6ac8f7788da10e42114de3891a2a843c98a8d10ba370454c902306620c2c1c18de30c7601f403f80810dae2ab445586fd013e02741dc8a910ed23fcc235887f07de1f843a989a10e9a345c19d8f7715493fce6e08a9907060c2c45580a1013e109421c887b06c62a7440d88191246393c3b9883b0f5633a45528ff31561378e6e08a990dfa027c04e806100be21f444087e1084a10e41b18423124e11bc5f883b90ea61da45484d61956a370454c9023115620b403f807d0102018c2f68d610b2a16745528aad19fe3afc5508a8d099e18a470a86b917ae378c33c5023813e026c112823115220ee43c082789ac3370454c830b0dfa027c04e8d6108da220443f83bb0fe62a3455c8a090c4a1ae44ba8d9a9ac3370454c830b0662217404f809d00c2017c2128439153a108c427846f12fe248c6b04db586160c346da8a98a03b02fc08f500f813a026c1cd814ea00b03a42f24ffd8a1240742854ff588663f8c0c28bb69fc70e5c1a74fdb860e20527e8c41d0f9d17ce41485f29f7f2eac7df4a25944a0de27e6c29b0f4d3dbe1a8834d03223dba7e2c31f069a102e205840d00e13eb6190871306a20d343a08743032215547b7c2c900e13db6195832d13c53d9661088e31eae17d42fd87ed104a167c2d090409eaf30844718fcc9ea718a46224e77891e39da79fc5a71e7d3d4638987449e7f190c2f14f398aae065403849b78b4626da799c41110d93cc62cb863317593cae3e7842110dd35f63db8d7c83933c9c23481c900e13c9e18284669e4b1b8482f4f2395320044007801313c53c86388871313c53c7e183881c8e63009401187308e3f1c7c8074f1181c603ac0b94eb58b5241146834eaf817e396a740ca8d0022004c00789c287a70c2c1e94e7f8a1640b42834e7b832203b273cce6506c60d9411880ff15b139965b28fc5165d398627f8ce09a5f127c6974e55813e026c13a883b04e1391e2398fac983f01fc03e80810b2616a42fa86bb155900260048c1e9c5b00248114dff801240a26fac0091ff908f6004823c8f9300243e44bd180122f426eac0091d5d30ce0048c32995300246544dcf801237526d7c0091ea1363e0048f24997b002465e4d8d80123c426c1c0091d01339e0048ce6810b00240424d7f801239826b6c0091cfd020e00480828077002401d40878012021a01ec009007934460048e78807f002401f4c79801231e2627c009189d342e0048d10824b00240924d05801238b2675c00919d5331e0048d04996b002465a4cb3801232ca660c009198132660048c98998700246614bd580122f5260ac009182901c600480708f9f00243e74c4b823a20e25dfc19503120fa25cdc009130a32ca522c555097928f62a3852c9463061c0b84a2985720a72510c55710d9287620c818f10dd23ee20c88fb0fb221b247dc41911f621ba4c3c18b08d523ee00488fb075e) (q (ReplayFast.packedGroup 6 0x1645548ab51ace0d1408e883305a62a3404e809b00fa02e45fc8a910ec63574762901d029102e606c867b158a01646b388ab10d60d1408e883300fa02040be80b9107a16a44018c3c97f303641698a8d077a2fe2637c43f06e91c9606c88ab0f561c946c0434581b222ac66e8d33068a31bc3d588710e4a2b02637ccdd01b20b4c546895f19ba0c846378d33068e332454880c705a62a3406c8dc3154a185c325865315522a842ca876f093e17344b68be9207534ce1698a8d01b233741da832318de027404d807d028e0544698c64b023d33766378a9901b222ac1698a8d00fe01f40408f8719ba21ac43787ab07de3afc1dd8409154a411441f8a9d0ca61d74550849f1a322fe45484d19870208047858c2b17fd337606c82d3151a19ec56283bb133d332606c82d3151a027c04d807f077a4132637c0d90cf637045624c2f8c4628e260fc1e304392f4e2078870979b193c2f24ab9818e0d5254ac29b0f45036655e8d33157a03646bb4a2d8b5e31ba4cfc09f013a018402f8f7708dd036606c8abc922f31ec6748db491db09041ba43698762193c0748e3281b32ad433d8ac51ace1c6c48b811d00fe01f404080d90c2e18bc3118639154a2aa455085a7133e21bc6d188330bca26741f7830917a6031c47e8f871a320cea06cc67b158a359c55c87010e36245c1698a8d0142026c1b489cf13aa27346748bf111c623b4550899f154a21ac3d587290e56124c06c85030a1613146e387830eae2a4444b8231152a2a64088900e91db19ec5628d6706d2273447189cf19d22ae4380871b122e21ac3d587291a62124c5528cdd183e169c2678aa886d319ec562896310710b4e47682d30eba3482169c67b158a2ad451688ed1582223455e899d00ae264c5dd8c210dfe34846e087810efe2a645488aa1070e408c66480410eae1f842b3826104be132416981f9185e22dc1b447258cf61c9456248ed945a2fa44ea8ab5179a2af431e875f11da20e2667c78110792f3633d8ac50e36245c435886f1c3e0fbc3d58ab500fe01f40408419081237047c38d5f1496323c5484a2d956a1bfc6c28a2d158219ec56287251d923482516cd85158201fc03e80811a4228b47c3820115221e0469e4a2d956a1bfc6c28ac10cf62b143928d210eba1ca42498ccf145a378c69e87f3023a01f402f808111563cfc43e8d9d0dca39c42d48bcd0d01378e20185be979b04742d4852b1799375e3f98dcd887221fa667cd851582036466788ab1a79333e6c28ac115721eb45168ab50dfe1c6c050809b010237345508da31a421d7466787289b9b36145608ab90f5a1c6c03180610fbe28b455a86ff0142027c03f807d01021d84394849319ba164c2d385a915522ab435d8dcd1ea536165168ab50dfe19ec562871b00fe01f404089171ace21ac3d5899f15421d84394849319ba164c2d385a915522ab437286bb10fa1f847a9499f8cf62b1438d891710d61eac6b38ab5133e03643268abd0ebe306a4cfcd850e36245c43587ab156a1bfc050809b107a142c4cf8abd0926375c3944d858e36245c33d8ac51ace368c43587ab156a1bfc050809b01021d7460d872901b2333e2498fb70a0528b638d8e55122e2a9433d8ac51caa2ad437f8a2d157a1d7c6b380a10136378c5508ccf18361ca406c84930a161e0c54888971b09378e5528e55156a1bfc5168abd199e34c2516c67b158a359c51688df0f56378c41e4e55954a2ad437f867b158a2b0469e87251a42378e3ae877f1bc61ca2690c67b158a1c6c050809f10361fcc6904db9802a36e270fc07f00fa02046e0841915320e0c7c34dc795521654262807f00fa020455484e50bea12242438dc69b7f00540f58db983c233aa6dace1f0b91368e2d584a919b93546185836699bb178c73685e8987b1b9443e4c2f9492024450280fb01ee2eca60fc5a7183e2aa2532c43f19d919ee33d8db893c317ac2f285ab097924961b38cdd04bd19ee4f08aa1124a2a9445588750e3604740318ab50dfe1d848378aa914ca30bc33d80170b5a12f42f48c11816e20ca33dcab520de2aa43628aa10c42133c03f807d0102018c61e8f870cf6164c41885a90b56307c5f1906b130a14b447a87e111e630446a84c3d987a36fa33dc65120de01f408d8ab515521b145508621099e2a3443a80810dd622ac04f809d00fe018402f80631f0e03b42f484bd003212041108da30746256c2368a9d02e236d442a867b194616745564da3956a01fc54c824b1c2a39546d14e39861638e2532c9e115421c6c4928aa520de2aa426786210d8a21d4040807d0dd61bfc455809f013a01fc02f806318ba2a645329073097a16ac2408679155a214c2ce83d319462a5418983af153a100c23750738bd641c675f8ce501d9299600b85ad14c941be455805f00c6355c3218f3f0f26339425e8d01802e03b267fcc5d0f2604624f0c925154a123467f4925956a020403f807d11122b0461e8f8713c2340437f8875013e0274492846d08de36d41f78409153a114c41f885506ae325c3ae877f15222a841008d1f183a0e344c98db10b2a23aa492c37f07460ee454c8a9120460c2c3b1892520d934066808dbea0db1bfc3a9506b823a01fc03e808110a620cc2d48aaca0d30c748034f4d8c323d32832c1e1043941864f789fb1e31416604f809b04f6078413c505584f6) (ReplayFast.packedGroup 6 0x33b62b58f8899bb22245894cc9848633b2662c7ab0541321e3238f9097f3127c5fc4c6f885631964bf89ed10f1312e5898ec3161931161d18374987b127c30d85950dfe349c608897490ef127c30d85950dfe133c3b08c1112ea268469388770ea130466748c7b0e5221842e44c07893e133c5fcc761088d2f0e2ca861b05412e6657f831315f914be2a4852e958b2ccc1008ae695831a0c33c818902e1295652a860e957b01ac35b4ab5817605c252ac05f1102295443e4ab180be003c6fa4aa99a121a0c33c81890aa61ada552c24306e92a861d383ed03d2091a54ec5950c32328c41584d309a224ac68e4a858dbe2a1254cc05f0022004c00789dc95231394546c5070a1215342604a5583723032526c4930a0d2926023827a9453011c13c4a0f85de028602f80a0940b017c3708e910022003c791803d00760df2047c38d011d237618588dc8f971ec43e546f586523312359c05f030a01c2357c6af00da1aca0ccc59d0331023e3b786f48047008c0474565804615924f0c0372055267e01a8eea930b1d946224963861a393a4a6c64f1ff1241e314890691bb0e0c46e407b812a01ea489c5ab1d29237e42d8f96915718847c648a18ec6293223dc47b129911f623e8eb29123215c77747998afa29523cac7051a351d563b18f8a8e7321546f0467b8e2e3f321b6c39f06d919c6192900c8be71ce45cc45d583c628a22dfc0bb200113ae283856d0a150dc602f8011001e004c4df42058176321a0fbc05f180d02860088d8c813f2d745cb8f4d16d501e610d874480c723844b8405f80c6028404f805f1039018e0318ab100f21dd45504149872e31ba08ec42b1d2d036608a8a24817b1a6467840b7873a20fa048c015042233aa040c32b106501e603c805f00c637445584079957a34f456084eb0c720204249896301221a143cc807918962a944e78c7b19e1026e5078656810302040318ab1023a017c39f40818102175455e408181362aa455a84cf0c421d740318ab10eee017c05b8a9911162b14040888d18622b02040ca91071208c402f80631562047441c89d517e21d143ab808114a21c1481b40b780be222c562888d158221ac3388c9a813b0c74088839b06f1026e0318ab10ee617b43cc80911aee2af2048c86b00bf018c55887ab0fa2017a040c7e111221d4a03fc92b1a5a21fa03ec04118ca36aa030c31d19d640b400a8a2480bf2b044468abd03ee017c1bf885d1112267c562405f911a2af40308a9d00be020403f807d1f0e0364552885d12e223f44448ac50122081454c8a910b7e267c18583ef0776345c546405f911a2af4040807f00fa3e1c02f80d9154a1a6442e811d11122b14419899f0b260eec69a8a8c8123018c7bc8ab080c3223455e808100fe01f47c3805f01b22a9434c811d109e0fd4186886713ca25ac48c8d5b0676031c069809120b60182048ca8d013a026c30b8619029205446d880f5077a1d541b34061861a0fd419d80cd184e07d478a869900c62ac408e8a49012228142e484930e861de43bd8aa115221a7c24a8f6680bf34f418480d9154a1a6403f807d0102017c00a8017016e0cb405e832306522a747c38a99109e0fd443389e51232018454682d181a60e0c19d406180c62ac408e809d013601840a38149077a20ec329821b1825017e02f81f780c62ac40f2c7731875017e33d80d9154a1a640318ab1023a01fc03e80811f0e079402f8a8d0c62034c2ea874309263c0408e867b03ca018c5588a9100be2a3406c8aa5010201fc03e8f870baa1d0c184838d01a618c434c8a49140a345c2f98e2507ea0fec0fb8a9d06560c944c28a9908e20dc44b3896d12e22eec60588e109562a840208ab502561da411880f706c6098445082d10e4b244c17b45d580c61dcc558437181a618c40318ab1023a29240488a051a6a17447828493093641043a1405f81b2217402f80f1013e027404d80610776051c2ea8371064a108c23245d580be03c404e809b00fa175233dc06318fa2ac22f9c30901a636ac19f838307ea2a641928a9c840b08141dc899e8bab4114698814681b3018c558888d157a22ac2f980d90cf617a42f2807f0ef6047404f809b10661754392824b077209e2392c0631562027c04d820b03d609d233dc06315621dec2d585ad130a0ee482c45f3911a2af406c85f3040a047402f80ed0b5a30422f9c063156205f63bd817c840b018c558877b013e026c10243c981d20ec41a84205842e08120bec651077a210a06cca9101b22ad40318ab10ece1da455e8bc31541036669e8a9102fa036455a43458be6366a06cc06315622f0c55086431552133c06c8a8d0142027c03f807d01021dcc7bc883f10362a641bf83af0fc208c407f8f870eb20c2c169c5d3135105f603180b9156103660318ab10ca202e63b9883c80c71c9406c82d3151a01fc03e808101722b040be8f871a421e043bf8ab515222a8444b899b191a018c30b86510c962a943ca8aa880c703640be82d3151a018c1dd904480c71c94040807f00fa05f47c380b91a4203643c08a91156a225c4ce88fd04021dfc45582d3151a1c6c0318ec713c2210454c80c706fe0f220bec0b915821c9406c82d3151a370c4af8aa50c2e192c329869915522a842ca82a1156902e633d8ac501b20b4c5468d670172370c4af88df154902e606c867b158a)))) (q (q (ReplayFast.packedGroup 6 0x647db87130eea12ec2a3867b2186092435c86d510d60cac419859321c643744448b93169a2dac4c28b8e84933edc00c87750976151c3bb873d0e260cac046867f07c20922861c7750db61fe486690c29f6f0cac00c84930982342425f806d00de1e0c870882d1ff23edc33a90df0446078c20183eaa1bf0cac1e0808d002a43a443890030866437a874c32b07ae092612481f29f6f00646848ff91f6e439a7fcc6db0ff23fe2870c6810cf20f6436d90e0a1cf438c872c88911162e4a871cb95111a2e5a124c4330491438619583c1002a21c421990df186a400a86fc2ad21b7222486d50dd91162e1a86dc88d1729400e1a9900301dd0ab65c08a83157e2e2457c8b2716220c2c15650d9972e1b145b550d78d8a2d8a825c7e32095435612481f29da7364476950d396be18645b650cfa19e2db2868c84910962e42867c0bd16bd433639e87130656023400c85af124219e433e851b07c212ec0f9877d0491432e3628b689f0b3e145ca50c9869a0d4c1d880eea18f2fbc33c50c5a18a18643128ad0a18b2d443188ad29f6f431428d8fb6a18b19fc1ec8870a187006425d85470a9a138c2bf4ff98cf216a426084bf0a9a13d42bf4f699ff23da25dacbb506c5430603885231ad9348618f87a30f8634142058d20a17f06e40d983eca17b06cc05d811e89db133c2ca84ed079623ca85dc06d00de108a85cc7751f8d40f62da903ca16f109c2148bb0a16b085c1d58354a1671e444d689a099df0e4467750b1845e1f9c3a950838022420a857c43b08d90d164ba8923068942b62d48eb51b0e1a02855c6a30b5236bc43587c7047a061c0c88eb50d02361c2f450a99b3217242cb8b60a14f129c2828545092140ee038902b207542961fc8866a1471d4463b8838a143154c815509f8b3a1aec31185f4a13b0c6c475509b905e0d4284cc20b1825425e1098354a12b03a43224ec182ae3b02849c6e10dbe028220ec86b10de107411e509182220e841bd508f8ff621fa846c5e71b5a03b2842c2fb04e13a4600984df1d2142068409084a117045c21e837ca1130b8c40c50878a1a1982842c1bd0afa0bc4841c00f0026272a840c57d037a0bc4008507f887a07dc18e839708762ac41bc507d8a56367283dc013001e004400d5079882e073a83bcceb01de01ac10e507584220d42748ce910b621852839c449110941be79a8dab11ba1a6434d869704060b72835c75f070a20e282dc595194541662ab905908d6119c0c783bb00e20af46f983e8a0b3155c161807103122efc1f382df06561f0414f504d8f4a1e840f8829ca08b110c43f49858fc61c144c2504197ba21fc3fc8ab0a06f21a481b503b81ca0d3a81bc34f01ca32d2333c6910ccd40ae20b841500e1408e2aa80709b97190c6e5501390b2215c598500f998e403c809501d8c9a3362809c86d10d61aac6ff474384161d0a807c7d71bfd399658d8e6515d9403625c900184221d127fcc5a71fe732cc7e8c88d16d50a5e14b80109f9b1b944424fc5880e10140384fb790e23eb6209841100e13e5e437886b082608f27c6c51117953e2e6318cc70822342a788cf1106a53df62678ca29ef73dec38a871713753dee3d087a705d61fd46f04bcd81ba2f3277acf7b1dea2bc27bdc75f0eda2bca7bbc68716e9017e02f8fd08393017c0e44f3980be3ce27b7c05f1edd3cae02f8fc49e17017c7d6400980be0022716c05f1c5937fe02f8dfe847b017c11e47c980be1f225e8c05f17a1375602f8dd49867017c6194ca980be32a26e7c05f1b9d36be02f8dae9b1f017c6c74cbd80be32f26c1c05f1b05339e02f8ce69adb017c6b6401180be0042007c05f001d004e02f80129d23017c7484c4f80be313a685c05f1a15049602f81249a0b017c6824d7380be35ca663c05f198d32d602f8cb49967017c6594cc180be3302671c05f19c5326602f8c989987017c6614bd580be2f5260ac05f1829012602f80488097017c0254c0d80be3032038c05f00e11f3e02f87ce921b0fac1f281b512193c163af820318360ad419c4f018dfe1d7c3944eef8f821e92775c05f0d4a1a8403846458b4e19142f34ec981d206340c79033106217924f9c62713e53b163808ff29d870b141104eb380be37fc43682c706a53a5602f80131ef5369602f86db0dba369272ac05f1caa1b8436f800e9cdb1ae44404e5580be1b8436f80111d22274a727c87f141e0df270fc05f042e404c3a185551edd37d66108bbb1a66209c1b3440b80be102a6f4c2c9058e0d526f1c0e5075a39426f0c05f00263df26e8c5770b5e1a0c51686791b8f062455a49378166046202ac0551efd160e266858309e10ab61c082310ec61bfc100872d132626746108bbb00ae23f4836875706c60d9c128825b06720cf42b381a3055a05fc46189369b8718846934dc18d421a026dacdb1172e21345bc4db19092214c5bb4da38ffe37a26cec7a70f420bac14e4d8d80be00440078013132136063d08d810f49361602f87f31ada1e9443f8d818e2e35de174829c9acf017c795886a9abb017c3e887d5186534f602f84b71ed21cfc3a18dad0aae0b1c0384d3384621da43ab4d3193a217ea293c0190a4e0a7a696c01702352ad60d98ab49a43059c1f54a298f0628a2364c38b15f90686333866103421b2268ec7011759346e22184411f0d33c63d585811025) (q (ReplayFast.packedGroup 6 0x446e88a84bea19b1e843d2882d07c21a027dfc2f117560212721c6790cfe20b41f087a694fb21ac53e90ff1f7e44340608a7d0e6a440c0f984b11c861e6443d87a322160a7415b88189c87440c6838e4302e201ac0c38d7710e21e8c4ee87f31396221c3b989d29f7f030453e8735220607cc86681bd0f32004c7df50e98b5e446a866c0c114fa1cd40f9903d1f7f1dd47df4e438b6e390c007501b836a020c2db867c9f7f349486684ba94fb21ac80d81f3018229f488685a9227a44ec00b800f1d6a15f487890e91f7d44ee80d81f3018229f4886913b0b5244fc27f84a9223635fa89fcfc10d0205c4036806b1a76367289dd01b03e6030453e910d0b522ee454c81f3018229f4886901b0b522ee4009800f227a21ec7df888d0efe274a7dfcfbf227612f289ec5a90cf219f47e090f121d1406e0f980c114fa44342d4808d05e2343c5d58fbf010a13fc27a85e521e202cc6838c4108821baa53ecd09218e343c53e901b0cf21e642be8dd3227701bc6c04a7d9a1229f40098681098220b4866c06f1b39343e178828d1b0103064358d0f0ee64334060513997d6447c33c5137801e15d46a9c5b71aa5030643580c0915340ac19188a8a2671854306864b0b7d44ae1aa90f10d0103066878773018134962a38481097503068738d0f03e644cc2d484b9215a44ac878843f1a1e1cf439a81f31a4a20cc36d887b0182442c197902b1f6e0d52899c4411cfa44ac39a91330b6a16dc80d89dd0ee644d64468e94a26744ac2498d2510661b6c36b83090026003c54c907b139226fc4f586190d32165438291319fd63662000c001141544be54c888d1b4944ae0458d87218d3496419867d0cf2030488f4d0f83e6343c2d4910d1a4a42b40b783d902ce21c488f8679086a10e4895912d8dd635fc2be856f095a0a94038512b8daa44a6841912791122a62892c7e310f1448e3218d10a23f361c24080869a4b21ac692511d863a0d42562cac515fd35a65c78b2716222dac5c48adf0fc638e46b48878a2332ca41c28b129f9f0e5c5344d259a4a343c8868fcf222e114a7e7cd251cfa343c886842509261d7488c86b9223a13fc2ef911f0dd615f42b78fb721ce1e043288819060a115c7289123171e2e5c5b58b8915be2d343f18fcf10f1448e87c8cdd133a23f4444912197062cf45708afb071a29c288fc64321cd447662e90e6a2371b54009800f1a2144662d490e70efe3f0433c511785c60bc404691009e1b3c345c75101a2162062692cd0f0b5242b40da90f11a4a1b6c2208013001e44040b8510b89fa15342c84d259a1e42b40da90f10b5219e42a384811a49343e4358d0e9c1b16545f14d0f83e6343c88590cd08720f0468490c70492124c3ae877f0f0212fc261804d0b6a004c03786810cf21b542be821d1032117c2198e4b1f6e42f470682ad028e22246fa5113910e3a52687c1f3221621ac68750d1863a324a687cd09218e1d74687911321a244563bf90e6a2273424340867f0b6a16bc2db8d7e9a1f3424889849314fa343a889c6db0cf2406e2da85b7010d343e80d86810026003c54c85930b5e27ac00d89c9137a186434c8d0f1cd529f6009800f14fa1302888c4cf20b5443e887885510a22cda887cb3d10b22e42878c0b521e139f673e8b3b10b22e3a885c2f105c6092440c50d1897e130c00b8a7c849313f42a684c283e7442c12481f3221a4342885c24903e64434008910b096e12e400882e305e2164440c510d837a06d4683510ba2161c5c881510b811207cc2d48019002a42b40b890f1220301b4692d0e9097907ce12480191a4a4404389873d03e600440b681bd0cfe361c29190e283e70cac176829503e54426225844d0021440669282491a1244040de90d0a20f20b443883d90d01440633f816d21a310d400850c3a1a2430a692c2491a4a1dd488051059cbe215459d510385e20ba43d151018492349427e8d09218e004487dc2e305e22062861d0c3172d349600c84bf09761c4c39e806d0a8e3494863c1bd036a19fa692c015002207dc0b882e90d0220c40f942498492349486384ff011616a400a8eb50bca43c60c28170a18f431c69290fb097243c487fc77321cd43f62bb8818973f2e7c5a5862116d143ee04582491a4a006400a84bd00da05c475a453196da2e2c2988b4ea1f3222473750c79a4a16a436d90c6a1d313fc2f24955861a255268cc7ad07ea3462692c0191a4a43a428d90e281e305340a7818b01e143de3828752a1eb2d643828b56a1e716bc30650e99a4a1dcc87450f1993221c2877d02b21db0e5c1a650eb965e165459650e9986a3494124808b0032005480d817100da438e3ba84ba9a4b0924046808b003200542608d09097e01b427f81712036114c62e8d24a1bb1a645aa4d258032349280dc6db0cfd34966848ff9186b330c8734249865609242d48bfd049216a41958019092643743bf84bd0a8e3fe461a8d249beb2d3c57d8b91172e2e0c5b68b8b16522b842678e6b046203fc1c38df5132534962d486790daa1ae433d87810efe3ad41ec887107821d742198e4b055a3afc4448b6d1a4a406c59450e18e5a39ac86fcb0d04022bd2692cb4f172e2db45c584cf1cde188469285faa1bb092475a83d910e2433621c90e6a18721244288b8e9f6f116c40c4985875a40ca124c01904921dfc3b984be8493) (ReplayFast.packedGroup 6 0x21ac5dc518581fe3b5a8bfcb3d17222e2c57d8b291e920c4c118870522fe2322851c38f099e428a8c1c0a115620dea8c0c57909c102ee05d803aa2ff2fc4298517d96761a64596467f837619fa865d0cb172919fe0d9867e9e933d245af4bb99772439a016c529005945ee01d803d047145e618e839906990b061608422a2ef061c6d34bb990d62ee28bac67d0d021b6c6c3517396ca366c56c517196ce366c56d4bb9977245be36e80c1110145b63f98882a26f317c5094bb9a26e16a48b68bb92216087c39a87f3052e1e8c40c830505fe0a72718c1871c6145b689b90ad0b52087c39a80c122d720cc43f8da71012061c0c1846aa2d3133c699515d962e349c5905137818245742db88810db621fc3fd9136a2cf133c38291658626328a8b1cb5716a2370c59f49878322261a8b0c69916a1457e233846b076e37ca015cd87229e00aa8aec21f0eea349425d86790d0201b42a686db1f7e0f828adc31316494566059803aa2af0eac1a851558f420bac3d35153870a0e4456541d796d62d7458881d715bd2216442914f0cf14546109834c9fc316547f043d987b242b48a285e4a29f15dc6c3514d8fe6439a14bc717052e1e8a8a5c679228a1a028a4cb6b1712349c5a64b999abe2e62122c37706ea00ec1228ab0a1e710ac58c421fa1e6087a8a2c1b721e144fe5a68b8916d644ec4688d399a7221e289ecadd0c622d6a89dcb3b08562c9a896d12d085644ea056c15114da02b210fc21f21cd44ee89d8b32a25b44b458f513b9cd62cda896cb231d0e39a288bcfc1097a154c33c421f8182087c2d4888119be21ac8478412a2270804588421f843e43ce43590678d46337a10fc21f09fa030444084131f7f1fec2b8c2ff1031104e36d86dd225d0f86007817087b319e489e808b1b0d087e7e084bd097e1e1c036854d0aa637047fc906702e2003c3fd82fd103103061f0877308260f8487980c1227e3bac2f080190f0210141ec8fbf043e0ebc1a743d9818244fc775841307c243cc2da91131f66120423f8571222e176c84486a50032005c89683d88ae3112c89d914510fa15c4009513f87c203042a991018efe130a879c0c10aa629f41f050898b52372c88086109f7f0c7c8794a7d8ee642221f0c413018229f42088fbe87b316d434183e107b20b2c408913ea28f1a0c0c486b6a227121424085b50f4e440c5d583e10d0606f4889514588961b6c0095115963e0e145844a7d8182445453e514385261e9a53eca7d082603048a0cf3317a944fe16590fb101215fc0094a7d882629f4240847f0492439c89dc44b089a004c36d87f90afd29f60608a7d222b1a8c7dfcfbf21cd440636a8ab09f6706f47d94f2f9e5e2d8a879c32b043d3efe21c84129cc32dac5888b271c722b7a6d7c6d721e513d618f84f497df06e45584a7d818243bc66f441197aa10446d7441394fa1dcc209487b8bb63982209cbef082629f439a80c11f7e19b443d87a09f7f03042098fbf222a3bac2098a7d0e6a1fcc3d087a30a520adc8804fbf8b6a3efa89bce95226b223454c4fbf802e14ac7df441394fa1dcc209510d95f62c4c68b8ae097df29f466090e6882729f466090e7221a104c5f7510d94fa1dcc88680c1220e4452886c0c1222a3bac5f786db22164432891cb5d0b2a2daa7c9c321064634425f7c0c117de005c2da8f92a237064c0ca8352a103022c84050ff873244725f7cbef0182445435190ff14f92fbe06091150d4a29f42d487351f6620cc6d3868317de361a88aca7d018243be3ba8ce0a19b0c748774d0f9916366265ec39b223929f60608a7d197a06f43368d0f219a2eac889c57d0025433653e80c1197a19b468781bd219a3bac3518553097a13f43bf90e7221b21ec15250cd8aa6337c6e980190f32004a65ec0c1197a443486686a322293f3e18e8fcea21b342466f80170b6a3efa866cbd714f9390e0079134997b154c86684c294fb030453e85db197a444c0de910d1c86444c36a81bd0182154c7f38a7d0b52176c3088ab105e2442c1528eeaa22744343bf80c10aa629f4866c5a91f82433425e510d997a030453e91078d46439a866c0171f7d42060468452997b030453e86a30aa632f40de86db22164204220801321131dfc25e50818db621ec0de9089225d3e4e2408fbe997b29f42d48fb301821a947c9908110fa15dc65e50c78c462daa840cfb31b0e003c7dfc1f30d053ece04581b51b0e1a0a7c9c0c114fa1a942d4808d0112361c65ec683018605c253eccbd14f9390e375808d18ba114a5e6c3131fc129f606085531a12337c261877f21ce005c0f985b50d06104e0de86db0882004a0f9c189036a05c2060c0c114fa07cc39a8bcd1f26104420983d700e2151c3d34bcd83e6431c87f44f588160d4a0f9ca7d1c8616a40f988710822104c1ec8fb300e107ce8638e4314fa441c27a80c103e61d7488a910d226e1ae42d484251f82433434087e10afa42041f08013153221243d389c721ce1bf41b8887913de34a4468912320f513d68838e43221a16a453e80c103e60234178844b088a3efc8668fc109fe13d45e685e5126e310437551079c8644342d48a7d018207cc81e8beb1a0e19e4042808707b23f044388a99218e272c3bf9112a18f10e453e4e4394fa03040f98d09218e354c7218fbf219a21ec2be80132236441c3d383d710e1))) (q (q (ReplayFast.packedGroup 6 0x151e36a86d90025130e3219088895b2d345ae8af91702023c56f4485863e100c1d782df87ca0b7c233402d90d628c42a3877f0ee603b42408485005a16d400b80c1095a30f42614d1985fe11aa61ec06d1f4d12b624284810b6a006400b84ad0f021dcc8018c3d22ea1b748b54c3d987a1e043b984930eba3fe459e8b91172e2e0c57d8b131a322ca261ec3a3187a1a02801d02b075e3c9c0e4821d22553fe635c90030ca2190c7fc50038ee60f627fcce7d232139c636d86dd10fe1fec0094c3d9c6239c2518c86b0a8e1e043b980ed090a12042da80c109261d741e08681038e00b47698a3121863fe461e883b124220cc184831f07b60ab487c899311d622247a4864b1be611a261ec5470ee63fe407684810b6a071c518877f0d7211fc00b875d20062d7c5cb8b4f17062e2c61e903916d9400e2a387810ee603b400c877f1ff2130c037821d1c9616d424081c7146211fc00b80c10926400c81cccff0c21400e1e086eb011a091c44482ad064a31127fcc0ed0a8e16d424081c714621a040b384ad00e23fe432186eb060a38027fcc0ed090216d434081670a8e005c83885e494631b6c5ee80128c3f186c30f8ace93a72d145aa8b6322222dea2a3c0ed090216d433c80ed090216d400b89d30a8e1a040e38a3110e538360c58e829beb18e459f48f7963223dc5684ddd88d60bfc00949d398c6151a3cec4cf0c36383233acb0304022baa2a3c0ed090216d40e390e709fb1b6c009910b1f7d12fe07f8d508447102c1f2421f8b2a349a016c5b5038e00b48aa801281db19d427e80ed0cf2151c53e40ed818613f443586750182124c6ee8f091aa6071c07686db0dae087c5ee8010843f27244ee879d003503b6061867509fa124c10f886b1bba3c246a98dfd06561a040b381c7078203043ae87730efe1e0453e84bf00de15341118ff907ca03b4046857d0daa274c40c81ed08c23afc1ba8df511120ab27fcc3c1052a07c400889210daa0ab487c8993184222245c58b4f16da133c6de4ddd818237743f9887e9bbb03040618ddd09fa1dcc3bf8fc11aa637f64ee8889139537de5918b6711ba2b6a4e9c92121a903b675f80ed1aae1baa3cec75d0ee61dfc4de89c7137e21fc3d684cf0fc2111a33bcd111afd0f8e3d383e3106513f606080c30cea13f433b879d0d020f743d2886b22991e762a38fc48cef2214439867717d6274c4ee888722da272a33bc8850cee354c85146778cee0fa43ce887f21cd377633d867706911e7e41786770f3d22161958dfc86930cac1a444fd90d6439c6ee8df70cea030c060917502da3fe43c3888509fa1b6c7df80109ff31e0c7e08ff900221fec14a823f05fa0bca442c675018222126fbc7351bee3772700c56f0afa20626fbc0c30cea02026eec675018644e47848d5313a6318c81c4c619bba22ea33ac5a90cea45843b9867590d60304061867521cd30268898af88ceb16dc4188881214619d460484128cff3184511434985360fb210fc0c301820c7c10f83490aa61784775840b1c0213d21a4c21f0b52030c18f8349200619fc27f85df107612f41a8883300de079c3c0821c8cff087c2d485e501c64014061834920060c7c06091871f8212f488b8dc11bee19fc8c68d7e8cff1b54270867f0b7e18428c6c3490186087c2d4918d1ef70c7c4194df78d7216a40e385e501c6401418f8df70db620cc33f86fd231a271c4df89c300361c644f1863b099e3a2c4bc8bf11a661e047bd518d83ce392a8c3c0eb20060c7c259840b00e20f94419828f05261c62801c31f0d671cd4419434981862f4c10f834909fe177c3598fc11aa6400a8b7c31f08062612801c31f0f0e400c10490a2a007455c3c346b38e7a12e427a4349843e16a42f280e301862f4c85180c3043e16a40608bd3200a179407580e320061acc2a384b300961e1c0e383491ff2439a359c31f08161acc0385003863e1cd439e84b91b06102c359c3e5051e428a1a4c31f0412004414a823f05fa0f941a48270843f030c18f80c1043e154c66f840b0e7a36ec88d816f0d65087e80184bf0efe030c5e990e720060304061821f17a6354c851831f1ff245bc00882951b11428e81c89d28cff31ac1ce867f0489400e06180c1043e354c39e8775097601b4359c31f0806400a10fc31f0a8e3424205873d07ca36ec27a816f0d660a4c147911e8187087c8c385a9214646343bf8a7d1f8201b40378553232a190c33c8681038e39c43758015018602343fa9196a32322248c84e67811a399a634c31318d1465e14e87a4a32b16a48a585e4a32745645125191a27635a28c7c5a9229642b46c3808b21e131a61c38c68a31b030410f9187214616a43bf8a7d11023f040368dc110fe1b7436d87fb07c1462e18e839d223a20cc0f38a68a30f087c85191618efe12fa877c5950c3225ca851c773043d3b7676e8b410c5a2d426d3d16116d52ee61a9834d076a03ba151c8310d02071c6d3421f843e330415143bf98f63662151d0e7177221ec2a9821f0e7a03043ae90ef096e1a947758df7173e1ddc8c687e10ff61fcc151902b077e369444043bf911a2e245b58af9169a2e3c588870521450a8e182846b08ce0b2c8c3918b0546072c1df518d854a220c2b7910a85471fec3f987f900220a8a8c5c3a123133a0c64d5187875a3a0c4404df79b5e37dc2bd84e09773) (ReplayFast.packedGroup 6 0x8241aa415f8626057a8f4c44108862a628f3c30108c9479659d8b5d16d62c9c2ca831311d547565ae8b6b202e2c428e3d1d510fd46563fd8441110536162db919487c31c3c6fa42978e1e1fcc3df8d85238e1e8c14b82a51f7e0a720c1c1ab03060f828f1cb2d1a763a5c58c51e196ae34ec47b51df9f0e0fd46c650f9909e43e2878cd070a1e06d487851dd8e1e440c3d191db8baa1d128eccd051be9475e0da91c8a3ab114422790891d2946a642c91a89c9f0c947274a75939a2eec4ea8bf1139e0e24118831314e9474e3f08882a3a32d7430e8b6aa0832acc83e8a9e9c9f11248208e4e9b5f004400989bc9aff112444048a58dae22946d748a18f6222825f7d1d1168919be3378d7e914b16bc8e288a5211222043fd8beea3a32dec5aa821f16c5473e59a8b2f165643ac6934d4187c2004c6a04daf8b5e1b5c8e2908911021fec8e78d2a94ab185c5ce8daf0b5e1b5c52a51cf8dae06e40da8683114a39c28e6c5a9186a47144c3850f0bca13fc32d8787039a472e1db846ca39316a433e90f10bd1471e5eb86db0b213616036806f1b0940e6035903885e7110417951c58dae21f26c2cd8500e1470e22186dd110529862da8a60a21311348848013001e27aa8dcc10b007536162918d84978b0fbc204833b061a2cf24e5c29323722f144e551c1819a15928dfc6a30b5221bc435840f1bfe15542a5914b0a1d306e37f8c1b0aca1ca28dec8291b5546ee31e8ac8a3730a4c81351b797aa0c042334eb790aa3ada8dac64f0bc546ce17684668a37146c28f84e49bd337a477550a18c7a2b7a7c9c649212a42842548f92a14342548d990a11309421611f90849f13062c0c6834e956b20647c487a485470a8c33e8f91156946ce3279004a2632d7c5b68f492261427677e909d178d46c63e1867aa35f0cac1f54f13837a3c4a8d6c30b10a21bfc10083811bce170c4d051ab85d20f9a8d4c30d11d5469e0638d92a15b321444b4cc78d46331c32a886b196a35cc0c390ad0a1d46967ca850ea3471f6420d8872956b2ad430a428d9a0a1fdc14651a19f8a10d423545c399d21d342e1897e985b33bc0698c2d139d09c61d5821304e136a66d4832d1065467e2d485e2a3231094215919116494676597830d1609464664c839f18e923b619388eca0fb02640498aa7099e13c26bccfc523212ae62e885c901aa35e2165c1f515710a4600c871520f9081e1038291059519ee291867aa3371a644f551998e2a14ac6fa8fef0181465e0b3868282770fd409d50038b5e05bc1969003192a0fb436c8299001d221633d88850a463f128cac32d20051fb63f684d30ea1464e0078de0a3230f9c1f281672321298638a8a60845f08bc3f7906ca3230a4c038518d806e00d43ab4c1f8572307a8c3c4a10f6e1ca28bac40910e545ae1008ec4a2c303d41bc514d89b600fa8a3cb350fc62cda7f4cfe91ecd45063278ba2a257042401d5117863a1d141a887110e26464a889c7070ea12e8e2d48ba2914b185427c860e86c3189c2678361114944465808385162d442e5818385163140e62d480eb2071441e064899ea2032c9c89d8be4a1f30fd418683cea06b231c3849034a1c70e3c1c98ac89f6b08bc7da473b8e7600b286fc38d025543563d98f6699eb0c9467a50a39dd6341a179c7fb05fe0bca844c6db17f541c65a684cf16d50f7e00983df0a4a1a0a833c58b1031409e1969026a0733bac2f4500382de2fac80a83e70d063bac0ca85490d6d0926528824904353fe61d6903a9d2b003c74a49f38b2a27ca7b6c3251ed93fbe3fb82990f4539c67c886149a57004c5588d2a9beb14a43fa87a09a3310d468c4dbb8bc617a4074865a9aff40547754d099186243c17b4abd80de2af25d5c62f1be905c60b88614898336ec1f582e9053d10463da8bca84930b141f441718e221c4c01d40c3875e29a2060c5b5002605b4341402d8186030444084111afe34240168553098216d40618fef0d06005c3548ff902e206ac044808b17aa03041248bab178a202415d846a849309247384ff9805a45047f7c4111afe00b42a984c10b6a030c5544d7f998635fa7d3cfef00e135fe208802d0aa61dd469280c3097616d48a34d3b95d608c458c4411818603044408411018600b42a9877314fa005c3bf8fc11dd61a942d480c10d0634ec6bf8171011602248858e7190020a92111c4f5063e0ae41114d7f860a3f142358467077637ca69dc4110ee61dfc7e085a901861a0c01685531a7629f477580c117562f148aa87f510120aec00981ab08d534c637f88d08823030420880c3110133fe3828756922700fc01d861281db0c147e282ca818700b42a980ed018619b63b99100818703b401685530bb6178406186d914fa005c67f8912818700b407685530182030c7388a7c818700b477580ed0cda154c06080c31cce0c143bf8d3b1c02442c37582a503622004235887b85761e9a33bcfc507d113f627e8b7c8cd7353c2678d3089fb437c4b940c3805a19bc06084b11dd6030c33b9015065a35fa076ccc301da439c36e84fc8823441c01640ed805a030406180ed0822419a076c55301da438c26040ed8cde21ec3358eeb0cee405419680ec8cef0cac14783ec81db02142098676805b03b42da8481005a19e261ecedd16762d345c48b6b164e2d7426786c50626416a518c4ad1621)) (q (ReplayFast.packedGroup 6 0x19c57046e78e261b9a39bc64d19c91cce39b8733222d024619080908a7f456453444ad893e2d3a223c49f17990dae0078dae848b07d4063911c827709145c4813b17ae0a464448b8a848b04ec8ff8bd70efe1e0402687730eba111c57d8b4f167a2e5c5c186ff048a16a41b58b6d099e18841488b13061a080425686511d8e2ca46de8381114d12b65c18afb04022cf41fa830d099e2b848908041071a246c5258c0b12a62fc43d5826309e22194698429196da2bec1518b29015a36f4189823115c226a41c380ff0ba509168ff877302762f5c2238b830efe2d3c5af849f0dfe2e5c59e878115f61d7434c824516260c341fa8201011e347c8778ae107022db47788b28848b47fc09d8bd7088e2d7c5cb86990efe2d3c31687731706127c37f8e5f167a1e04148824516520c4c8984447827647fc5eb87810ee61dfc3ae910511122cec51f8a83157e2d345c08af90dfe111c2d4836b21b22dac2678621095a2c44604830d1946167c2d0853f15be194476389d1164d14fe2678041071a3d944c988ff122a253c44b825f128e2e84278853f18c112b62d48af916760a8c75f8b27227631a456f4447a3fe1dcc4448b810dfe2d748ff877317021dfc5a68b3b02762f5c88287810eba27c45888795061a16542568b6b0c96111a3cacb1118120c343ca49f1a3fe1dcc09d8bd7220a1e043bf8291048a30f2056c0e9076a194405649d1870234cc453c8a71341229669989d11d15202e47a88f28f2b23ac4c98c1c8d3b127c73742cb893e157418488eb1326259c60e82cb0b99157624f834f069a031c0fa855c8cd7078401e4245875e1e043b9877f18ba0c741518657105a16dc2da8cd309c6091429487f51bea202c2bf4245863a41fc12244478b5e358430742a3873a0a8a148c5af075e398c15184471f221a0c33c8189157a341410e82911b3a00fc05a909a888f16bc7318aa90c2a44cc5308dc70cfa45642918abd0d6e065472842a39cc60c748c58833144a1c548ac413b914a47ec15188a523fe1dcc7698e7d0f021dfc3ae813b16762e5c5c78a3f15062afc5a68b8115f23c3422390d916d644fc267862111a23b1c7ab866b17e22b7c48a894f01ea27c4020887909de22ac2128f8f093a31ac7d48b10888f2e5c3218c171b96210407a84c506fe1e544d4892b1dae0e8c593413b854622948ff87731da639f43c0877f0eba451c4448afb169e2cf45c88e7306d62db426784471d8e2b8434e813b16251a761d18afb14da3122223c4cf15862a1c5218afb165236f4223831313422fc424e8497119233a45d385a1004e1a748524c49875e2d3c5b686211d8e0c74570804118b226844d38ce9174e0f2c76284f103ea1bcc624834c98b314c41128c3718b2401a1b5c5a9182e0dac6e542a3914a0a8c8fdcb8b17ef22245c442a3914a47fc3b98ed31cfa1e043bf875d05462cec5cb8b8f16ba2d34786862d17ee4364787cddb16d52fde5ae8b4d0c5a2e0424f8af9172e2fdc5938e6f0f262b7a5fbcaf917022d345ae8b9707461e4c56f8bf716220c342564bf78c5a127c18e806103ea30744c9899b078e30841e585d71e1e08943778bf7200d0a8e8ff8773114a0a8c8a3c88917050a8e8ff88a50efe435c3ae91ff0ee622943bf8e6b1c36127c44482a29cdf010421583871e050a8e2d791ff0ee6229473e87810efe1d7459e8e731cde266c5f486990c5a32344f385d110ce031c1f783f516260ebc728834f00d62af41514e6b9c3639ac86bc889169d39ae76e8ed31cd62e0c5b18ed121ae376a735c49f111239aa896c6c5148139ae8678c851cdd111e3d68e6b088e264c3f18c211b793c9e00b811890ef2ccc75b8b088be31054793415f9da639f40af917f228e21dc89d88d113422fc4674912d21e6165424f85f1119143ce8798b2c9ac318341b5cf911b8d057e2f68ed31cfa45fc8a3887711a20dac4d08b3b16ba057c593487795d22d2459f8b2b162e16546b08de686d723444d089a917e224ac4f8887906d6165443b897f0be32c7c1898b3286d72cb458c8d3b06260dac2f888c8a28f3f8490491470fc616542678af523f62c8a904cb490fc62d3a768ced117053f865ac87e316bd2296440908910fa1fec401802d114a16a487886a10d4a110c6a048a5a3fe21f43fd8881211222943b9877f0eba326c22191e91fc241ec008800f0026466c4e389bd139227ac3d68bc29fc33b4c73e8b35170a3f845c451ffa3fe2f5c61a5203910646548e18e4323d1322e30e8c8b14f1373e2d486a31b9d47fe6618c350eba39f48ff88a51936480c902920724163f443119208a41722345935209911a2e3c57c8705071229d441c52038eee3b4c61a88a523fe480c9025207911a2cea902c88d1711480e3c18307232a2e7c3ae888d16d62c9c5a6887d24031f843fc88d1153247a45f889d510720dfc1c5846d03962b7a7f0cb7b16ae2d945a38b210f5a127c1898fe0a3ff30d443e87fb0ff2417c74a51fd87022c3a8fdc31323f33d6c6994dc78cf2371c34151f781fe47d61c38366a38303548e051f38882110c74a4f179e2e2da2107c7dd041e1d128f8caf315ea1c145758aed15ea2b8c2ca91a8a1ff085c87f51ef96322bf469a8aca9d733ae45844dd18af637428f6c2f1088636341b88013002241ec0078f23109e27ac4de83130b2a1bfc47551eb8756) (ReplayFast.packedGroup 6 0x36328bfc33119861ae41869183242648548bb8edd241e0c3490c8b9722fe2d3290cc595061a213c90bcca3099e435a90ad2130776330c35c86db0dba37ac0078ab1002641ec0088a99007218642ca884f01e2328c32984cf233d484e6618b5d1c36475636d86dd1bd6463a8c1ccc30d72460c71a91d5241e431418686b924262e5c42a905b099e07645a652138b2a0c3434c884f11d622244b39211a02e2b828ead0c523aa483e5b6920d91122daa8eac30d241a28fc55f8a83172e2b7c89d8b2710aa4752906c595061a213c4bf888912ea47fe5708d9b1651460e35c86db0dba37ac83d8e81231e47fc79183a3087e460a8ffc8dd07ea330c54c518f801e004c8c7519f801e004c00889c6a31f00444f5517f899e215482d4c1b9eba306a8bbc77f23bd45ce7948296a21b167c2688ca2a1d326c4464506f83ae2e1c8378cc30dfe2dfc3828b8d07c2439c3f99202a0df075c5ce8b5b167235845b48cc320dd09a62c78268a157035434d85caa0df0c342ca8b9321ce213c1fa8699232a23ac6248c9b12ce277c48a8493164a405c4338add0f5641bc61381f50e4e1d1c5bf506f86fe0e0457b83071c763a548f981cb08d9416606a85ca985b443c8bf40278ec6009a1ecc5a907b10d863b283608e6b18cc61640d9802a0362399c7350e653fd636c90e890d321a47084d5d8eea35726f1c4171bc5199e2cb8666881b10347fa4ce7a156339a5dac365020604045da428b8ec60a2a781c38320dd1cc63b08f02804f1cc40134ee390ae3b8a61eceaf18790f661ec85e294eb1d9c53a429787c20a5a03ec38d00f901563b1805481b30ca406c4d09812e342216fc43505bd130618f84c09a1f1874687486990d24162759c06f1d65281636f8a049bc701ac6f14e2b863e38aa242c435090908be3b1822e81db01bc076422380de088a858c5e1231d406e0de901a93ff18d44ff4cef8e0a42c231fc63f19dd199e42686669dc3339c770428d80d60a327c9c5a71f25087e30d821e84e30c041384171905a05c2882c7d9054925564278954a2031d7c41c4d3f8c4234fa6e0c5a91b813fd618e8ff4841f1c4c10750d18d46467a852c39721a141d619090748a4f023429343db87b645da757c8752209181e3038eae947b120451e4f3985923ce2524c3b714913e7e06a869b14f13e3e3f3823721ed0f863df83e0990f183c64386149eb745cc5904e05826a28923cac795162531866308b829beb207471d859083af330c0eb4cf19c0a2d420ebcd61107a42941d18cf103ae37d41dd83b9075e0dfc6b0864717e747ec5cc820b1eb62e5c5938af9171e2d343b4910117e6379a7add1fb1732337470d8f5b07ea3ea27adccdd0c2e22245438ac315c22d3c5c88b2915f64434069870504621da4020891b00fa2854605895317e207f407d82610b0642c46844df59ac220f443e888121121fec6fa4f0b9ad2085c73cc27b04ee0bec1254e718e1e32926b4c2111e15075e6b08c3b1ac2319c0eb4d639cf22b1a0ebce7116d62d7430c8b27162233c46b08f5b172e4364882913b1ad21c3c3df820b0e7e477c2498adf03ae358c71c4d69a2762e245c78d690e0a477c61e4f5b910242248f44e71973233c46b08f5b1b4e3e7c1484da797321c3c3df873f0e82124c0fa820b23be47b46d38acd165a45f48758aff162a0e0c6414da7973239c46d38f8e9ce3222473851ed999e0c1c27d881c9ce32d7c5898b291ce22b828efc6531db13e7e6b08b991eb63e7c4448b6c9f3f35845cc8f5b1cbe386c2ca88891f3d466e1788800a03f248c71c4f9f96262e4434c870511d6259c69a8ae11f230eec41f4f5b9102465441f908908860dfc1dd91df0026346c83d8011001e3a048cd806713d5082e1058f598e1e1efc39f87411a4a3e7a7abc70f0f7e1cfc3a08d25043208446ce420b8e1e1efc39f87411a4a08541058d9c8bab45542ea87a689db186c2ca86ff09d939c618983f50706407a4ffc38d13fd13b67ad84ec9bc32d1c3298ad899e333c46b0887d110242243fd883f107a0dfc6fa8c9b075e0ee48f484431a3647b400780131b1a004448a8de114e226f26fac5af0c8e34ac0da81b91ce21a0a698c2c500e133c66b08df5214a0dfc1dc83a3077647ec5cc8cf1107a191c7ac4cf19c6a3d5c34c8f9089db165437f88c917d2127c3b08d3109da1ca43f08cf0a3ab0e0c54e4185816a061407751b78ec63b125f6c30910522fb41a7486597062bec5708b290dfe1d8c432513f967a222459d51318dfe44b624f8c48a2432ca458b8b1b225a2c7a88bc7632359401e2ab9006a14b358441f50078a9e20727acca311c6a3d647d4c88916793d664448ef119ba2e0c57d8f59169d3e465cc8e351eae3e3c8758aff158a320c5664f57972e2dac89d8f569f1f33744448ef116522bec1c087949eaf2e6451f8a83157e2e045cb8b2715f2436458886ff220a0e0454e4ef187ea337276bccdd162137d66b08c3a9b8f1da45784db3a1b245226d7c38119053586661813a98d321040a3865698c32c4c5a78afb011e2b8262ccbd50d521a9c1d38c99060246dc237843d039d31267f585c8984b2c4c5a78afb1e9236ca5e6c8d517aa041a554c77b073a1ccc6524a6d87020e3456549f19eb623424e8c5af0cfa19e47c8913285db0bb412548a7a3aa2b7a432c20101a630923cacb5f16da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x447fa4aa5864a11145524bdb81a628524e5c5af0c1a183c24385bf0d051ffe0888c548cf700ec01e837887c320d40af83e11a4219ea3e2c46d08ce06340e7467b87c22db4661920c88173fac69a43e1906a057c1f0867b063e392c201840b08722f3c60f83e48817330c8fd8cc31c6a165433d83af106a057c18f8403069e121472583e11986186420587c507d606148bb8bdb228e1ffc86b47c59c92307a205c6190b2a0ebc18f84031c96330c205888517b6323c10e87c51112272a5edcb810ffe2d32442c77f18751ffe37f87610ab919ee66183e1106a057c33d84391f4637ac84488812182418c1b88a990d722f6c1b5869914823cd48cf9177227519ee66191fb0cf6330c1f0883502be0f044428e350b2a430c76986190ffe1a648a3888916262ca4739830b054223ac5a7896722ee4842442ccc31c6a20d40af832508660e8c1bb80f522e60894661867b07c23b4c63386190b2a1d743bf9031099e435c5a6467b998647ec6618e350b2a19ec1f08cc3106a057c1e086190ffe1a6464791470dfe22143628b1315f62ca4100876307020c2c6128c8322ee2b82442cc8f0d3218642ca8a4119ba22245a79177227e39aa3ffc6190b2a2c445c08a3f21b21bfc4429177169a36cc24f876112ea0ab46ed8ce9060e1e043f087ff0e5119ee41a815f064a10cc6bc87c30cf60e8c1bb9173192e319c62e8f0f048e1dfc04281090cad221655f8b27110a2b7a781c4391b5f21a46314885861616544cb89750e9a3c0a1f0c1e5198220d40af877307c210e47d18deb218220fc844888120c60eec35c8bdb15323a0434c8f3487c3330441a815f07c231f471a8f790c3222141488f790c3222142ca87731b5e3374444830b17222bec3828a09070208c449189a11aa203fc57091df169e1da42984e678776195a6d7cf79236122162ca90c317122c4486c8b8f164e0c2c38288f311ea36cc4cb8e6687c33de43b98cc10e1e0f8488487bf1fde1d048ea8f5914a245dc3ea84ab1f8a409c8ee8daf231e22144f54daf8b2a1c3c3df874103ea471c34c888916262bec570830b1b5d477654c89dd110b10dc44251d58ee60c1c8f68cfd1039471e59391b191122ca2690cbdd2112418c83d440b863e1c5c14d91c71a421fd4008816d07d646c4205490b8b2a242a8e3c7f7053234823eac7d30fa93db6035821918293cae18f840b1e560d3c10c80e500e12f6e050801315623c8c7b68bdaa383405414f5173864a0dd2889c4d1222544fe1858b28a2772f7484490631d0144263b98296a1832f748448f8720c71b74821c44d11013e8e5ee90891f46418c8c74ccb864a332a7d4c037006600d48184fa388964422550c32506ee2a841be4f0f8e2a410a6d3d1c10671369637f9172931b213c42a8b9682bf057c4c6815f187b30f48448da523e6423a61ec881211247ca14bc70f1f45057e03d81d702be48646d3807b2276057c90c86fd03ae1bfc38282971e1e2e045c783af18793c3e03d815f22760a5c37f83af1e36451a735cb2915f62b848ff8231070e03fc72b4c3d8f7e0f843b9873f0dd63d5c25a81bd2056072214bc7050dfe33940eb86db0dba0ebc14b883e979b477443f42979bd61dfc7d4865682bf075c0af8b0b179a369a0afd13b052e2f3489f8297179a075c35c91d502be1bac61e8f7918ce317464b875d0efe185c32b8de3238e39ac5cb8b4d1e1a3c3a61ec297179a483c5e681d7052e475435c8595187a07948ea884f0b2a0a5c0eb86b918761dfc76e869922420c4c90b415fa3aa0a5c5e683af03ae06f40dd81b118d611a42368417205610540f2920f03ae1ae42ca815f187b2e5c5938c3d0c3221547a58e67a2ee2b7a0afc30703ae399c35c92130eba1dfc404880d02be148c86087a50e2e0a72909c84f0b2a211c30b921322ee1a64444912117062d3c18984eca427213c4448b291e962b828ecc96b0b95475614b8bcd1c69471e151882d23b10a5e1d78297107d460e4d08d32a2ff194c56b429799ca185c0eb86dd0db61ae466191d523060a5c6f5877f153241ec791919f109e16548b9c3131ef944ee89d81d6988b0c246228b98a277330c5888cdd0db61b746f58f869ce339c4151506f9196035a7a5c3131016366a3ffc7ab10290a5e1058ab1014230da105c44f211d01ee1058b8720de01ec37f8705171a26345bf86dd1b4a1ffc17f87bf1e960a5a03dc20b173a2ce45ad906f00f626365ca8cc321c901ee6618da5059a0c345b48595170e29fc35c8b9307ea213c34c8f1711e6328c4c689e5191a23d426987fb10ce42ac80b8f19238e1eac5928fbf0206160403d86fa9a470ee46914bf797061f1c5c8420ba0de2fdc90c820b1b4f45fc8fd420ba2e6486489f88250dfe1c148b986b91986484c10591771b4e483a105ccc30662486c3b9820b171e37de4448b909b4f330c19890c524363de43b98df71b4e2e5c56f8b272276366c3c58e389bef2e3c1fa8df6a437451c5c05213998638d28b9c7050dfe1b6c36e921322e548666608d8f1da548565b38da320f5484e36e86db0d72330c6f59183001e004c83d801115323ea44e189bd07ea23747bc8f22a2e743d46d1918e8863206c21888149f53003c0098011139245cc4de4bf7a0de3ea48bf8b8b19862fda8bfc6db0dba37ac1b84fa9a0de330c8bf8b3b1f52460e36d86dd1bd6) (q (ReplayFast.packedGroup 6 0xf643528eeb0d421644897830514b211047df8f39024a0af4233878704d60bca1ecccc70dba1b6c00d912f0036298436d86d70ff6296417f8441138e0f6439d8125130e143a1ecc5a90f0e47341ec865b076e11b423381410592408c2f44a61998e1b7436d801b17ba44ba52cc7fb05fe10c251bcb8516ce2d248b48af489e731c42794a3196160fd45c442c188d20b04236416b82d614ba517c54b10e1286e0e58a1a93a32e345bf87ad172527261938bfc865f005c00c832f1cb9210e06e85e6805b19442d4900501d20ed46f48651076a2e8c01688428be73f043d28fc10be61ea24e3c4310b52206401685910bd215148a549c59c5a43424e1c5a90d4646fc4378e2d1cf617a24cbc64d1a4522964408e0d08d11c663bc8c52898726ec26788251b89006e4cb8ebf0b52422480e8deb191e00448c98ab10026003c8cf8e81007e130c00d862906e2133c38c8833061222943b989bd137e1bfc4dd89e2937f10fc1d18eac9377133c118838701fe0b4c69948a598ce30ec4f1832f138a08c46e486b91c291c666f588a50dfa003c009801106e21c6426781e51ef23c8469989c504620e1c6aa48a58dfa18a46f5800f002600443f98bd706e228d435c84cf114a278a4cbc6dd20bd12ee6098ee9043601bc25d48f7a0ee29a246ecb2f165a43ac58a8997159921966018d528f8b0224041832d0de91f0e15b829e8e633d2426f46f5a3820fb236cc49f1682405c567461f8c3e366236ac8f716a11ade5af921116d919b630c8b6a8c03127c5a0454780260044247452596120c2c58f44df96be2d3c5898afb15c227fc5c144af8e023092245c4cf07a512169048b4688ff186c4b943e38e0a1e421f0c595132d0d0e6588b451b8e2dea174c2c704410b865af8b6d16522c4c46e8ae085a3463c8418013001e004483d919f06e2464c4e48595099e1da4825418b831611ba166c04b04f50a8e18582d083af0f8406086d71b92075a060c3e1091a0a8c1f080c103ae1b6436a8cc3191e1e4c17082e9068630ec672875d0c2e12141f182cd1c36222459e8b8b14862a1c5618afb16522e0c7398ae1169e1a641188041070e0a8424f80550b32166c48b873103f2254421488990b06231a1a1c47f1f310ba666183e10f2603040eb86d90daa0e8c1ef912885c30f843c98c8f198603047bc877303ca20fc41e837f17e50a8e1f0848d1b1e0f8406081d70db21b542d782a305c2323c3c98343075e398c61d8ce50eba185c300848505d220bc19180850a5629848aa85550cd90ba678782e914d11216242918e85d31fdc17f808501be34147418ab505d211b2242cd8d233e3c8c84191931d020dc434e836a87c72d745c48b9716762be45938b81169a1a7456f4343973211fc51842e181820f8464783430ee63d62151c3e10182075c36c86d50b5e0e8c7bc8c8f0f260a8c1ef8d8d1f0e0c3417043df85fe10ec3e242e1a33e463c8c98e811f0e023c1b540c187c212341f180c107c216bc1ef82e1063e100c1d784851066394c66542e185c20f846478cc30f260f7c1e08e4908ff337470d888916520c2c63043df87c2323c66180c10f261b6436a85af01021dcc0f2883f107a180c1ef8dfd0a8e1c4421a82ff1dd233f440d84af05d646846f9867687bf0cb40b7800f018a131c0c88dde87b728dc53d8ab717950a465178a73155e2f2a060ccc307c20b844e88abd07c6323c1e085af0f2611fc6d480c1065620cc0f381f11c9639241488437023218542628e1b07b62dec5798b2116162d1c7d18ad885230f0472483ed2266131470d829107b73374444886481831e4c2d7848f091620cc0608437086a0f7a060c5af091e03045038119190e185434184df07b6377223fc3e10f2627442d78773107e11fc22d8437086a401c69586b71942465a247c03f007618521f1c3e1091a330c64782e107c216bc1f18525091e1f0c60f879313d626ec4e389bd137e278c4e186f504620e1c24f80411c9607d402a47c38db21b548018435001d1bd64f589bb138e26f44f189c31f462712292c3e10b5e1bd460f85248deb16bc37a452587c2149429187c31bb6466401f43e387c60f82292c3e10b5e14944e849cb870636aa23fc3e10b5e020455e8d850182046464386150d0600fc0b3848b08fe1adc2ab873e8183022c044816d0106030414f85490ced1bd6801816f086e10d464a8d2a8a4b1adc0b38683190e14ac01d42e18866149419283a307c2158c8b985af124207b412382e105ce0fb46f9846c8a4b0f841d1895b022e10cc37a9173064a158c2d789cb154a23b4050917b0a4a1a0c33c816718b21adc2a78557060e1e0440e42fd85fa090c13c43438b5e1dcc38787bf1eae20cc3a086470686296262acb8917021bfc62a40818e260202263d1ab07d5123e38a852b0a8e1fdc263448b891e122c6ed4fa38616023a7cccb5d15be28c45888b8115f22d34735c82913fd39265ae8b81169a127c1564e358f5a2c326edc5af22661a0a62ac7611839307e1958f9893970e9c5528c1f074e2a9462a45bf8b5e183430789cb09ba16fa670cce1167e18c45674ce18c5a18ec56843e38b5e1c3c88487bf1a4a3fbc1f186830d02151c6704db3824a1cfa6bccb3d16be2c4c1868c609a430e9c6f845bf8b7e14be341852f0cf9332e2a3871898ab1b5436c86030142332a60fc6d50db2) (ReplayFast.packedGroup 6 0x1baa304c86d0aae1ac2272c6df0c19123e1db80e508bf073471941098f0604221b9c01b18690da617e8bb90b950bf62cb859516c1042e104832108324322084ca55076e011c084808b021e04340e58f0b06d2042c00c8a90821729541db8109039638cc0868047037239e41a58468821329541db804705fa38cc55e8c3902162ac426e8e8f09b215ec457801506460424649824b04f2117c44190e68217295455e83b7008e0bec52482790412090c272810b09b61824305848e85fb29541db804701d2036c0728131187a45641b9850709b2136c55882fd023d30f600c82091ad2315c00888af09ba2a321b9d159094e40ac038830106e5307e81591e700e12ff62c4850494ab29541db81390f060c1c64f8a291136110c0fb4a55876e04d43298a5506aa2ed620c90e694ab0edc32981350c922ff452a90e72056324c8528323023e06e450d826f17692ff64178bf294ab194c873820917fa00ec3248135076e011c20c8c93214a20c408f81b9143609bc52a90a697fb04d432983b706462fce64990e6977338743438b76976b082409c83b7008e40ac1838373958209e4232837304952b06046808905f609e40fb8464957b0edc0238e330a12141c0e6854d14b340ac84b807094ab0edc0238a550216137426d810f0076316c5584a55876e011c18382791492078452a84e519a604241218ab109b222ba272c24b011a02242724a5586460c741258089023d22be01d811f0412090413b48a780363f323efc555103913962728017023d1f26220846c8dbb02a40bf8bc08daf0ebc746415181d60ed43288ec902a116fe2cb8b788a8f16ec0eb40698b3a01a2276c70f0f921d1410c82111b3a152403844ad96be12b45c144138b7e2d6a0dac7b30f6a22ea0afc44108cd006e00d81d709da057c0da841317ad13b66d1815e880316541c2906b139e27346748c7b0e9a238c7828f9f1d4e19f428d8bca836b363c0afc15f0b5e1b5c43e888105e206d42a384391ba1057e00d81d71986057c36e820b211229620afccc3157a006c52a8deb08262b046b0815f1cfa481c90592050626229c457888d171e1c148f289cd09da2ad42008bb515f113b62769101169a0dfc1c4838b15f21f7c56f4bb587121d9c41c48a7a40a482c9038abd115e22342ca8b8f16221c141c291a912ce273441c87670eca2be45a68307193e44d48f48ba315be229c3768c469747072c8e54ac18826372255ecfd116d122be71b8b5a8dbb1b744574ab7a2362ee2530c8f50bf114be0b6852e945b0c7c1a744878c7a18bc56843d5821e0f520dac5af037206d42438a2c8a8f003c2a349b998f61d346d385c8923f08c413047df860e1b6e5148a4903c2092a200c307075610046b4824a8d8f2c6c1c28b048d87036c87f42b985720a7a1d8c21707620d3233ec4d30cf902ae01b8033015629aa33ec6c31f5516fe5a5849f16fd15ae60a821500e1146e363891e87b321643808ca2859300cc46b41f3913226e20e0c46708da3f1481582c9031a108a0d5c3ef0381060e1ec8b470ed62dea015cf4b15b9006e01587f30306006c43e41839b4600ae01585a90ad607cc8ca8dc9035612a425987df205619e434186a51dd60c1455e8182835707cc6e48c9b232a15ac01585a92072450453085bf0ff206ac3508ab6835735848a090390b52472433c867d21e206ac28d401b8dba1b6c663801b225d15ae01585a90ad612cc0f991951b921f7c33c86a51dd60c1455e8d411f66220255ec02b1ac2327a3efc02b096612dc6638d610fbd15ae2d4856b0d4a1a840f991951b9229843fc8ab7a0be350255ac88d170129866e491951ac2298209fc46b027e119a52cd135187915ae015856b03e7331c00d86db0dba30f40f987fb226907ce36e86db198e006c61e887f088244d20c1ca59030607cc235454b940e11aa28dc51b20563e9a28dc58f0a96146c40e8505060e01223efd14f1b0e163464f8813060a1f7a530c02b0b52470c8e486a51dd61a841828c9f1a8129660b58d40890f121c34145bf805619042df4a318c9e3ffa4e3c3a5008e0bf23a1ca931e7a2a3a25fcb6b15be2c445938391097d1b263be87428ae7454c3648ac8890f15cc243852e930f0edc722456b8b5246d42b548a984223d423c3ca31166907c60f888328e772e3c3808b808a1f0e04592402b8a1e2f5c015459f969a2dac6798b808ad716a48d2867c8a1f00ac00d86db0dba37548978da300550c0e383910c84d720a41e8402b8b5209ac01591c511020bc4287402b803630f41358dcf0036326c8ca8b9f0b523f44902920b1b92358473e920700561a9477586a10ad60c1420a8df50f5604941638ed307b222a418187e10ff244d4221846b08ce06ac1bf83ab0d0620e428689cf14ea26b43c78af4805709ac6b0801b193646542d48679005619f22b5c01b04d6373c64d920b1b92481c1898e7d1ac248143528eeb0d420c146fa81251da622341ec8c9b2416465451f8abf169a2c445c09201070a44049018883139e27342ad842512fe2eec2cf8bb48a1f42242218d2a8607206c21891c30ad62b02160c303042609ea015d0bd058242c46c3802b1942179422d830708be196c0268146858316a4135867d003636ec8eb8cc70b5219f444187f90306472428785e302c63e540a282c087b31d7c3b28b4484d7006c36d86dd198e))) (q (ReplayFast.packedGroup 6 0x44009800f007e2ac469f907b0cba3a0464889eb0d0e165c2e4849f06d60c1c3bb89a294cb20c4546465d939a238c00d8aad1a7e41ec27389cf18f603c453480130022003c0908abd13d6197434390210b2e34442e585c91f0e20c4063849f14ca455a55ec0f11d2a28466599134941b18fc0698a0c9347004c008800f0072028413c827506fe0eac1cf83b703ea3e1c7918e81061636aa462c897118a0ce233dc9a30eb112ee4b5902085a310fc1bd40f18cf63c8c53480110026003c01c80a102e203c400d8aad06e20b4461d8f870616284483d8ef900b227ac54c85970d222134246919f22620dac25d87930dfa102c7404a1181e20b4461d8f8700362ab433d8f230022004c0078a11233e40748bb89eb1d022a2634386bb1e6928461688c3b1f0e19ec79183710142004c008800f007205c48c984c31f223a02168c0a100260044007803902e2464c33d8f2301e20dc4118801b155a1d743bf8773233e26f4168907b099e244e65d878b934e23d469f42d181e20dc40098011001e1dcc4de86ff0efe467c3ae867b1e46006c5568a6900b22a2454c89eb109a165c348849f189225cc00e831303ea3e1c725899081e302840098011001e00e40b880f11f0e420c47d912682e31e0465340f18662420c5348011002628440eb8aad0f1603c483d86cd02e20dac3b982d10e1e12ea0b8d07b233e0044009800f13d61a1c520837081e31e2c8cf80110026003c8418a1113d6075c556859723260cc401c8ab102e226f44ff8e810776192c07841718022004c007803f02e11e2e8418a1103ae2ab40088013001e27ac33d8f2322ee1ba4740868700b641ec3238912898708c41c0830b01fe130c3c58d50942340748cf8ebf1d02003c0088013151241ec8c9867b1e4629a43628a1106e119ee5588013002202840078c371f0e0e8c7bc895b0cf60dec4de8991061210fc6338c8f21061d743bf919310aa467c1b882010dfe2af44f58c1d03ae264c556859711d52af655880a107460dec21f9083001e004c0088b9b224d2a4635d8f7c9513190c55e41718ee612ec374817094d32a248cf8a910c2e004c008800f14d22af62d38d1095132a2454880130022003c558803f188241ec3128ebf1d012a460088013001e27ac5448617108218c41dd8e80951b10e41f34a899d2a2a2431c919e95133a540088013001e00fc5588a890c5e31044f54a698c4241ea532c21706d529662f385531aad29565af8699172d293618e8e1e90f7144c3f2878e89033ce40ca87150e8a154c240887b00e128be2d584b10bd23ce43a24a1b80362c745b989db8fe628d247bcaab00362b0a421c84d108522be36286bb10872ca400d8b1c805b169c3288151005a425480285530d69205e2488ad68fbf2e5c35f8b76816729a405988f6888f2d8c5768b1b16823cbc3b784468aa33d2400d82fd8aa20bf45a846eb9d0e2c9a36dce73172d19ae5b78b770f5a2dca309cb4d093e2e02077c0ef032621ca2f2cef9091a304a2a8c2fd13b51536031812e8487090c53245098d7e2c72094c129126d136632184c909b213da27fc85110a62dca27cd15100e113de32185a71fee305a26cc6430b4e1364094c08b037604a46e544d9926e04642f280170d5612f2264c5a70bce42340598017182e4604308449181fe189451c448f8ca216b442144899a7e2de21a3c8e31a7d0bee10c807084e32e0c5c8870f066e2fdc32a8e29193109be26484cd1765092e7bb8b5a848b38745bb868716b9084e1c2830b0ed63cc20a0c4c5149904fe12285cc821706ec372410996b63ddc17e85ca807b153409f864f076e011c01e8419021213fc27c824b14b201c406d8141042609c40858c1f22f20bb2125c419076e092c64991eb064623ec1328549145d092e06d810b11f6050420c83b704960d3441788311d55099641788310921092e137846e821300f42a6813f0c9e0edc023824b06020bec038810901b6042c47d848f094e365c282848910660c741a38e788213106408483b7008e324c70591eb0646072c13288fa849700f420c83b7008e09e412590a523660b02125c54d1492084c0388209076e011c13c803d083204fc06d81410cd62b041258264891f10642a7855110e10996253801309b22ff201ec13f0ca6042401e84f909ee0c1c8738baf1bca0b02125c265091e092a01ec13f0c2605042a68509007a02343c18307058229241a5819a8c271534284803d076e011c52c8783060e16243ef85048a9b04241db80e5039a382a284c109008e0edc0e5814701121e0c1838a4905820d2c247c43d14350b061db86da807b0edc023803d01b6003c52c82fb0f0609e4507858f102e1554282403d8f06011c1db8a55076e011c1608071076e011c183858f14521414253803c827f04241db8047029a123c4c380db03961bac2848a550c2604fc3c18ffd0a0e15341608070827f1e0c0848987008e0edc0a680db0a12072c52a803f00260db417d8e7904f20d2c0fb813e8c27184c26d89128a13042402383b7029a036c3c183b7008e0c1c2c68279149214240f084d900791bae02386eb0f063a3a375c109130e072c02383b7029a036c3728a55229a011c1db8109130e072c52a86e50dd622ba52ac209210a0042457c047076e04240a680db01d200f404e87831e162a32375c6e50b621842372c6e50036) (q (ReplayFast.packedGroup 6 0x2be4648c41910da33ec6f18cb485a30dfc5718e9d07222b1c3e6888b02222bec1688c9b1bd6424a643caf50f5a2bc2638cc3510fd316e0f482e7048d316600a824698af0bfc85747cd91162bec64d843f041628d43fc810b1d5907ce0f98ad08c1318244374481960a3a94362801b16250d2e3e6848081df0d2c0774c538ef636520c5c419196a1f64406818b1ca131063e08c308f8f03fc24883870462395a276c86b1dbe21b210dc71304350396190832301050076072839b069d002600e87c71ace0cdc004819509d9037e06f8082987b35940404c39871a04b409581c3220d30d62be86e498670bec1a64c1f8e1e1efc76d44818e1e1f1c19b886b032a01c416284811f611f363e6886b1423300c2a98a10865b0cb40414a6194c223ca60dc39107062e5464b8b288fef1fd43fb8012982717b42dd8cc116f21a1c30c86bb18262d3c67c8409167a1064589830d19823ac45bc86bb0c321a1c2cb8c7d171634fc4ba8c7b12f627042e486611722124c2868a1098271de47948c3b18ce2ff647d8b1297ef2e0c5c58b2915f622561c0830b112e22545f24beb863e0faa5ecc3f514952f4618990251d2d2ee64448b7897371e8c2bb87a68b6716cc2d880829583338424690c489970e7c4ad4445888a132a55ec651076a03a40a64ab78ca23b62558c68716f12ab60eb8e9894eb29d45854aa999d231ec60d47978f2e414254cc6e100252a363c28c5094eb2c0410f8b0494d31a940eb40e181c2020a4e5c30b139527ee81e8beb010527c64fd896b05fa3b741b4916293d72bac5aa8b570dfe1d8c395473d8c9620ec3218091063a0184512873d0bfe2aa24f1cf89039d26f614d91ae8e0f1c1c776400b8886110400546c98b5a16ac041882d096e1b22243c4872279268e163821c93232e0c35f8b6e8b6b10dc1f244f9886e004a042c5b70b6a020e0418084810f0eac746902b09f1021604380850025260625690ce82c7058c340493b9f8a10dc235427196be2bec5708b1309be0e348de40c18f262ca45c585ed15c203045af8cb71df240746678ce510821dcc5a78afb162613241bf8b83008208c4249820100a903065948313171616ec31880c116f23ac42cb868704e22c4c24681e5169e44c45c142718d0e165c31883130706102c01f89630dfe1c140fa8271172d24362dd885d14aa0c341fa884f150e290c5b6855121a6433c4b3896b11c624f44f2886721ce075c5c58c4916f23a6438387050d961c243308fed1ec6226429d8eba91f715445b686b717b247fa462c6cd16ed1fc642a885b16da006c5b047ef95a62bb45a08b5113fe2d8a36ec39b0ac5197637086df001516e601980351aa2296a1b8c77d1f8d0dae2ce89f085bb1c3c3e3886b0e7e154c619427588a2004a128c5550bc507ce24f8ace816b0c7c20783eb098201ac03782bd0d622f4a034c39d069d00be207886f00d200bc050c6a303ad01a6207886d10de155c00e831f002a01a45e880711c5602d4759406980d6064c2dc402f881e21b44378557003a0c7c48682bd1a1601c455b819303c616e200ec31f081e21b44378337047a1f740c4911b04221302009c00b06e1004619e833902fe0ad416e400b81e23a540058274801f209c18783111132267c46387ef0ea5002e005919301e23a543b38a6900260044007801b155a00bc41c89cf003a165c1b5402f8016464c0788e951562004c00880a1001e268a00ec0f11d2a004c008800f0016464c3b38a691562028400e89d5134620e200ec0130022003c0788e950cba26f437f801b155a231454c884d12fe00747c38ce910ea002c8c9893b005e2ac46058bf100d246dc7bf88fb0dfe1d9c1c482311b420c5c18a82511976159c23981f30fe101a60098011001e03c474a865d137a1bfc00d8aad118a2a64426897f003a3e1c674800b23261d545d38c7b0ece29a44c0893b005e07d40fc86dd13d6278c009800f00220c4c4c8801d1f0e0c2400d806908063c424f1cab10026004400788fb975e278a36ec84d0d221b448c385c909321c9c36e8866918b1d3467480130022003c32e89bd01e23a54005919311f63e1c1c7801d0402231247dc0130022003c47d49c190ae2702508c7c70e1e3e824eec389139a2eec1188e97084e10a418988e30d9640d453a4361939a2eec118838913aa2fc43b38753104e0d9c1b181a30e0e1d647e188e318160d8407f810113c22f1c7eb8fb48cbb004c008800f0cba284465989dc942303c472149a386fe0e2416889e28cbb03c474a80110026003c4f5913500362ab42cb800b232603c474a876714d2004c008800f130224ec01788fb1f0e0e3c00e88390d0e273c63d874d0fa23d74855886d07de102464c89910a6a216c7f4400b81e23a5400582759116420a01cc7cf10e1002e0788e950022004c00780390142006c556800b0eba0c1c13c827506fe0eac1db81f51f0e3a0400e803f06d728444f5403f8d0e165c641400b956202840058f2301e23a5453480130022003c01f8839070a268a01fc03f06e101a60098011001e00741898f871356264201fc36b233e2ac4050800b007e3a041b5919f0f06197201fc9cd11c6273c63d8f2300362ab40788e950022004c007803f156201a483d8c4113d640844d1cf8711f644d232ecab10142002c18382c086d7273447189cf0e9a31ec00d8aad14d2) (ReplayFast.packedGroup 6 0x458a0a3c2c502321dfc612807f0616099c3f784831dba0f343c0875d05aa329c0a38bf71d62195421844839dba0d8c2418b4f16da312c5c544839d3610ac2414363a1e62d7a16ac30b05aa37b457542d59dba0c2c0ea8c7b0e5e42a474d84ac83ab3b74185895112ea410430f80ab07022f94732836306ca28cc5a38b8b0a360b542fa822d045204040ea4147858a04643ae87810efe309403f830b04ce1fbc76e868512520f346538eb110d2390427683ef0a9e0b84284842b028e0e045748aed17862bca0a3ce4107de0c2c08c877f0f020134732836500ce3d1c07a80c71ac60eec0a3846388c6072c3fb881892531eac3e08ca717fa21a6616842b086310c428447ef984a04643bf8781058a318c70888690d0a1eac3e0880d084a313c1bf83bb19610f3603f81190efe1e04491892919d231ec47a83cd18c6384476e91630d0a1eac30f85c9112e127c5a343cd80fe04644918ce9079a24a447a892712a61d3463d8267061630943bf87810eba0b1436c86551c823b748b1868507de41048e7861f1eba02ac8558ea70b920b8475b838108f23d9a133c30b184a0b1402c8cb31e060bf413389230db21f043f98bd71c8221fc82286e50aea106c6c046d99da62ff44bf461f95d22bb46938af284cf01646128cb305fa04643c08f031bd60c2c03f877f0eba0b1441a861f084a110c009855b0ff22fec2b785751dba44143a18ed317fa25fc13389750702458c5df8aee84cf3b7417e830b0b7239941b1836504ce040c36c91e316ad1d0e3e08d808db30c2c7698bfd12fe20ac46488eb090624044d088fd17d2259c3a18a371e2a3a9c54e87cb1dee08b4579461f80b2309465982fd02321e04781877f058a220443f857d0dca200c40487f3036221ac7698bfd08da1a14475837f0776259c3f791e10db2187a03fcc2502321dfc3c0875d058a2c242928af1163e2d145bd8231070232745c1805919662d8c17e8b550c36133c10f867b12fa1f8403f4c9d858a04645bd878115e20e041188c9d06c610942158daf1665327616281190eba2dec3c08af1184a2dbc3bf8b451246249c4948c7b17e223d46f38d3f16fa3c746ea902116a9312e30d86ff099e290465186850caa2ff2612ccc703ad303657e8ae516322b2c4ff8b1697ab269458e49eb92ea124234ec34316f22dbc5a18aef15aa2cc45a98b1d0d3a2dc244acbbf112a18544f58b00977f2bd4574870113d71a1c89649a596de2d0c5778b0715aa3e8c5a94461960e165c581411988c232d408c8cbe91bb022c0448800912b080401f481b8cae0b1402c8d7889172b9c1868ae2818b0314041448395fe2cbc5998b3516622cac35d848a88b72c8458d8b17099e22bc651411988c20464402848308b621fa241c119060e0b1423087c10fb22f542418d0b023232d40c48f390f56319c61d8685103620f444a8ed31d320bf44d28b1316f22e4442b88dc934b3b4c17e84ff12fe268446e8b09161a2b8c5858afd0ec6379a46ec97f12ea185c46e8b5517de102c8bf48dd91922fa446e867513d523764798c8d11922fa430b90171892127c46e88971bc12376563865315d122565b68b0516a22bb45b18b651636445c5b3481b86122e641f3845b88b620fa30acf551611120e23081190fb2342c5ea82c50f821a143d5848d107e20f461d837f0c960e8c647845b1b5e2e646128c6117fa2e642418509960643cc28444838686120c5848b0d160e3274580448386863b4c24185970816325456b448396e62dbc5b891ad15dd046664784610232016424186150d6f004c37291948c2b32d40c78f390af7110c235450996ae2d5444a8aea890738f45fd41ef83122efc1f381ef053d046623087c1058a30ec41f87d91a1632d40c7818917aa3ce434287d70f56319c24183bb023112168908b2088633b4c63289d31892127c2424119823216fc26f4119907e11ac2189081084a20f432b861706fe04644c885090d7e2c1c5b8889515dd10c68cd8430823311ac21291a11276004c71e857b0b2636a408c86150ada303440d457b89fe3b4c65883090a4a0fac13e857b10f21214625830b16420a8458c457b93de27b44b589ad23de0c2c4d244838f820b14769883d0fb2342c65a818f17aa3ce434287d70f56191c32982fd1d321adc02488dd09fe11ac8d0893b084a004c2c6881b0fc215ec63285050612374c2418cde8d6f2c4c57d8b83171642b435b4cb189be13fc1a18ed312fe27b464a8ed1132221e264ac8c917d21cac64a8674994f2cd459582a1165932861868b2d13fe2b32089cb3d061a2c4a01dc113007532566508b0d15c62c1c64a8b009943328457a8ac70e02102a650c20119062b5456d8acf192b1c043b7900a98c331845af4c2595fa2c7c5728f2d162e023c58c44af95f62e0c5af8b91199a12ba5fed013166e216c5b945bf8b7e2d7a4d2cb0d18961e4246eced3221e2e6447888f313de323447a9177221e43148f788dd1eb645c45fe84fb88564492170cafb17062d7c5c582e10ec61bfc8bb8c2488c321ac4368c99107e118480342c58ee61f44162883f08c221b2162c7d10ee6207441e886b10da401c0ca8df500e213ec16289a4940b2204221801287bf02241ef47d58eea1f523e6c2d106fe32545638e8907160c743e6888b15f6326c6f5843f1409325664a82d08f930bfc3e44c95911a)))) (q (q (ReplayFast.packedGroup 6 0xad42c9888909bd127618282bb1e25121656f8b5d169a2c4457c89ff1701118656a8acf20162b5a1b1cadf1a6a2d721a5c85716ed0ad615a82f78dc21b7c6f58012858b0c2c01f42b590fa220422184410ff2004a138cab116bd07ce004834a83171c4c84c4119a042165c7f5407f8a263e32017ccb3031611840178c5d0c2e01fc15a8c2502321dfc1628b55167e2d4c5ab8b030dfe2cb442d830d03e63d0c5488b5083e7309403f8b5303162cb442d8461058a2d5408c87810cea2c0c5ab8aeb0efe2cfc5518a23005e317415a875d15a2206c1c68041061a1bfc75b88eb120226844c9891504c608bc396894717420bdc24e88b8831700bc0a3c4331b5d045e18688f281b3133c8178d26805f0364017807f184a04643bf8781058a1e4c6598b55167e2d4c5758b1916a21bfc267878b1a65036603f8146805f00bc06c807f201e2d5a017c0d9201e00ba02cc42b17a100be06c802f00fe0ad461281190efe1e041628b55167e2d4c5758b1915a22cb469d86ff070e216c18989bb17a22d4402c836281b301fc15a8c2502321dfc3c0875d058a036408b8f8b167e2d4c5758b5716322b4458186751a761bfc1c680410616097c492890119e21d344bf805910a609c208bc07f022e051e6598b56822f2e6406c807f056a309408c877f0f021d7437f8cb3167e2d4c5758ad116062cb433a8d3b071a010442d8c0481b301fc08c877f0f020b145848af1168a2dec5aa8b1f15ae13642618b6280ff11840c5811901b216ec15a8c250efe1e04162807f022e1e4c1dd8e991dba138c708886d10d62e641f7868505c2121474d8147161644c4580411780fe118406c85bb056a04643bf8781058a2b0408b8c0d03e62e641858c631c222c043428cc483e70b1408c87810efe0ad4230811700fe1bfc2dd80d9184a2f5434381f280ff118406c818b184a0b144c8807e83e70b1408c877f056a11840c587810b76137c06c8c2517aa214c56088f3189232340f986bf00fd118608c8781058a118208bcb7b0c3e2d1a077c37706ea316472d40d982320e8c271886b18ba16ec6128781095e3d0c1ef84ed1806153c06c8ead0c06045c3028013140e15fc404846c81b30b1408c877f056a12bc7a1818b0f0216ec1d180d901de137c61284e31c223a6c435868518ba185c212843d0d3a1f843fb8ed30ae2264430088f3189232340f9460189161afc5a18ca1160d15c674d887913de27b44b585c910ee07ce2dd849f03e62d0c8108b0089c71f5c4068c9918f211ba257cc250b760f341d18c5d031604643bf8e990dc6195c2578571026a04e408690a518ae004c271869d0fae203464c846e89c70e8c62b811918ba185c2dd82b5184a1dfc3c082c51b5e11a42368c9910222034601886b209a15fc3428ed317fa13142718019048e31144e98c4920b618022b8c4af074616ec61281190f021d0c43584ed0d3a153c2b88eac8e87317408c877f0b76195c65a81cd023220341d185bb0efe1e040268c691ae611ba34ec5bb184a21b443584ed08ae2652257cc5d02321dfc2dd8657184a062c74c861707460ad43c0804d058a1f84401880918623844436886b0d0a1a7422d87f51da62ff425787431d5a109422c887918d227bc06391d88e87185c07a813908da1094632887920c2467234ec2f105de315c09c837a88b7004c086843d1d59062e08c878100b237ac0c58455993628d44df87f90215062e08c8781058a11541dd818b02323c0c6128deb0fde004c3fc887f0b760f345fd85750e862ff434e80590efe3b7435c82b5173225fc22d8975028e29d222ac1190f023c0c6128deb0fde004c3fc887f0b760f345fd85750e862ff434e86b90ade016415a877f0eba195c4208ce506fe11547db8b9900fe21bc3d5868519291fbe02c81190f023c0c2dd82b5184a1dfc16290450886200c40487f311023b7434e8c3110d62ff435c81b117321a1403f846d08b631241bf83bb134a22540f9469d984a0b1437e8ed30caa1f043f987a10a9213b22ffc5ff1065187e5858af313fe2b6215acc2519660bf43c982b50b2e208408c877f184a32cc30f82fd00b21e041628bd5086200bc31a869c856b04646128cb3058a14243c082b50cea11861d7818b8832062c43642b5996604643c08c250fde208469d8b1914461dfc30f82c50a12120c17e875d0f2610c41c3804104be240467482b51bb230c42304821984a32cc17e8f43086204643c084830efe187c02087ef058a142402c85bf105220843ae883518ba0e8c30b80d907be03bc23083cd071a3dac100892915462d4c43485a50b460ad4480895113da236c12f8583105e0c94193899f165a0a7421788790fc23f843e087a2856b30946598b5314ce2a8c08c878109060b142848201071a1fbc3bf861f105220943ae885d19d21d3444b872d06720cf424e8dd9056a033c7088b2d105220943de88bb136e08ac46048db871a010446d890112a2097c2c1822522c230e2494c829011d21a635f8b528fdf2dc42cb8b568c3f2d0c2cb8b3e8a132dbc2cb8b5489072bbc2cb8aea88632b442cb8ad4879b01bc03586b1234503be852831d031603bc67542d5905220942ce8b4315de2b5458e89bb16e1099e58d859d163907565b6859d16f1051e659830b04ce04643f783cd00fe30943bf87810eba0b1424181470d0a195436c897503aa) (q (ReplayFast.packedGroup 6 0x2e0457c824f162230241c789d1014245dc5a685710ede2d743098c1d13362fa4646879316ba2dac891861b0b9a0cd4464424f95f202dc12a86eb071227448bb80ad169a0d0c5ae88f916d6186c1274257887610f4009425584aa02dc5c0841521cd09561bf80b7170210544e8831d003610fc5d7866b19a60dd40ba80f516d60954046824706de431c06380e914722d744ba8c7b06d10956507810b1105093e5c48b4d16d6133c5c0861304ae167c127825512de315212bc9a1134e33a41e58f7f04ae13ba20ad17717122d3476381d716ba23e45b5869d048a290209dc8f910422d9a05bc8650dd602dc43d8c87071a17fc18e839313a20dfc3d58c6718ba1d743bf86171da6162c8348c6b044a03d40e4880920ca04ec1ef840300c21eb43218b8516ce22545a441c980de10540e485f0827702dc643887b072627441c688650dd6319c3bf8b4506fe2dec2ff87ab0b1631ac07a9069044a3b4c62e86170eba0c74404906507be100c030864301de04ec5b148af8b3a40c22ffce351611162e21d843d0026317418e858a816f2194375837f0f562be456f838d07262c444e8831d195602dc83f843d0b1717c40f38d1518e6433403084570b1617742ef90fd0ab1079e18e821d20ca079c61b85ff023517c618e8415060a278c0cd40b795be2be41c68b1106fe17c443286eb15f22b7c1c989d1071a2c4463580f520d2089405b877f169a32ac30b875d06fe2e2418e873b101241941ef8403205a190c5b5889581de04ee267813b20621674335486590ca2be41c38ade90cb321c1c3887a90132194643887b070e0e4c743880913a121ee56d87ad15ad219657c8adf07260e1c4e886eb101341a48328d1483670c4c1c4835e817702ec0d98606817702ec0d9801683730e7418e8375186e06e469640558372046a01fc03f22ee01547bc803f091a2c5443d8b2d159a075c598802f16761a4402a803f10121de45978f3518762bfa01fcb3500aa3de443d81d716622cb40178b3b0d220cac3b98b2b0b2e18b44088acd03ca20fc57f8b9910ca0dfc01f870503ea307c59b487b80aa3de443448778c863172434cb1510d22b9c02a8b350ee6407441e8ef910ee2cac3288b2f15fe130c566487783ca0152434c3b91be2015240dca4d21fe35a426cc711010501566478b3516662b9c3b1881b00362cc426c86ff00aa185c32886430c9a2b345978b2b0b3a1aec3e28f5304621f8451a8b1480ab015462e8b1480ab1364420837f15ce2ccc59a8231203a2cac75f8ce5159a2bfc56280410986015459784930991136626c881b90362cf2432caff1732034c47589670b95206e444881a89b3219459a8b330dfe00bc66c86530c8e0cac596877f18ce30ec5cc84d890cb075c5988b2d005e2cec3488b331656127c2cb8b3510ca2b3431a82a10b921eb44b38b3711c6187c34186b9239d21960178b3b0d221e4c59788218d76290240dc02f167520461dd8f1a8fe31fc45fe432b96760cac00d8c3e8b0f128c4b2858690131aec2468b2e90070c1c21f8baf0ffe226c0d690788fff10fc1cf84668fe3006c88747ef8622033419e47c58dfe03622a6c54d0b9516c601085b088031874200478b8ec239ba223c7f1088d0da62dd83688bf317b42fc4109973a042231bc637141913ee42884fa8dcf16ec56046dd805e464229fc0e50a7d062e00c818a8d871c1443d467d8c3219f22d6c3270ffd16ae0b487c4888b021489c401d863a0072194c325088905d618e86dc82e716ac0ba40e3864e05ca041c0e3010505960b2808282d305a40414115822a020a06ec0dd0105036e06d808282df05bc04141758b5a020a0b9c329010502fe05f80828147028c0414017802e05ca00ac01502e9181e00a81728237005408d4451863a181c36e8111013a11442278e910dce091c36180828c0f20c4303843f06ed181e088860719351d0e42d89dc8dc7011c5d4469d96ee1aec5b5465d8cba410c07846839b46187c54286e101e1187e6d1887d11021ff422180f08c0b20ec07788808bf33d6c8ae85f71a4e03fc567448f8d3234d2196cd6901be0d3a195c98d1cbe2cea161c32b0659063e2ab846908ce063c161807086bf1db468e43239442041a0f6c82f06f207b45124151904e186c267859712ea268410f86cb0bf223443ab86cf015e0d7c16d88d6823f133c2ce87051382460a056c0e9076a194402681511b6e2af40d6848f11f2047c0568323097240cc6988350891f2af41da86511b6e06b42479095023d180e0748cbc8c030c2c37f83810ec63bca2f2c23107021d8c7ee45b782b22f2a2d8c6630cc205ec23a8bc08b5f0c2c1008f448aff10e423445718ca2210227fc687093e1dbc60c422185d208840378df489db22bc58d416b8b5205ac341911f211905ae2db8017011605aa26ccacd15fe45f4875840a835f11bc23381af140d028626c801b2186443c05081d7138a21bc3288fad10ca270a26cc4d90695138e2268012869739d41a58b8e89b32ff478184d889bf3e5c68587dd1e65136627f8b9110ae2de2257c02f056a3b5c2578773107e0dfc2d8882d0bca07d47bc85af0b4e00bc122859309b22b7c5ae8b270616320a26cc5af0b4e0ad42578f790b6220b43b985e503ea20fc1bf84d8858b2d7c1628b7889b3386c5dc8889058b2b841628b28895f323c2d3802f1f32) (ReplayFast.packedGroup 6 0x2d3a170c617007e217419880c116da0fd457d8b290702044c5c58a5503ae2d7c3ca8b791d32243432982e109262d3c884811f172115de3d187a70aee14b2367c1d71b6903e607e80f91765197631a865c8d5b250425143bf9f560efc4ba466b96da47dc594465d81a634ba09fcce918f604fc3964605864a3c3c2d489211f3627ec0b783290d023ad4009901b0f3d17fe4ac85188bbf1d7c5c5459f8ece27046c5441f883e086465485e7069e12c4072441f86a2107c1aa44d98d32320a034c31d00d1107e4178a2f01c9083e685841f041d08f638984d8841f1ab4685823d0432083c1a9882f01ca162e2588744841f342c10c86ad047a17843a2820f09b101e603787db00f112f649b8f27097a179a2b8ca6d15920e1c57e453396e62d6456d8b0d15ea0e344b14509893e1eb48548c851cd113f65be80b71785138e56a80d316a5079e1a38ebf18ba323c3218455228e079c4448afa83cf3afc1a38c8f18ba190c22a81e71bed11561d183df08a9079e1a38c671da63174321875d07463afc80e888917162b845b68b4f099e079c589916b071a264c4ce8c2111fa1d5c5388225007e136e219917283cf0d1c6338ebf203a323c1d183df18ba185c321888917162d3c5b684cf15c23b4c3ae80a1016e0c740ea858b087a20342f889e303ce066c88e83ef09b6089461b81b90236020a26dc4cf120e32ec4d08ba70de6219a0eac31d16da2e2c3ae83a320d231ac0778225048e078407a8e4b206235840ea43479d7e028405b8b1f16462c841a387610ec62c5c4cb8ae4868f0d1c6478ae4868f2c8480e8b1709b625d48d8801b163a34fc58d8643068e0724420803f17322bf41bf8bd889b72c8480e8b17049a1c0452d8a17152e33a44bd8ec50e52225c4508d7d111207d40fc849715fa2ca40e48e4b00362c6c276803f163a0b54760868b0cc51056271888086d3167436780fd0bed0b6e3ab82db0ea10d1e5ee8def0cb907767638ab70f0202b20e4c64319c9054606e814c8277136c2548a3081871b7c54c40b790ba02dc0a840bd8b3a189c5d640b7827602f43d5885d11121b6c00d866b191e321c05b81dd0746319c21f8c5d07be190c06181c906d200fc1928604839331743218c8f137e10fc63383a300360c740e490690dae03bc1238071110600641b787f9100e14cc2ee85df0ab1077609d887b017a217444486db203a105431d801b0cd6217c76986eb03ba17fc1d78ce50c86030c2ce86bb1e9621a4201831f087222941a741dd90ba1bac05e88890db6323c643901d082a006c335813b10f60c2c3ce80c3098614240ee413b9d7e02f64308ed310ba167c0eb866b0b2e0d1c8bb80bd082a1eb424f8b850ec218b46088975027634fc27e80c30f02411a1a3c87b0ae217fc1a3877f10ba222436d880199ca195c3cecdeb1bde3c940784571868e1dfc20a8781190e01042cf863510ba02dc0eb866b0b2e217c4308c4d0ae2034c4ff89630da215345be8aaf12ce25c437881c50f6a24f44708fed1a9204ac6688178868f167c42e81d70cd6165c431885f10c2222436d8c3b0bfe0d1c69a803f12ce25c46e68bdd0872372449e88fd0afa39b433182a30026054c37581bb15411a7e0b68bb68ae31edc3d98b7c85c70b8c009434790ba0d1c0a8447f902a38ec400434790ba0d1c2cf81d70d3e19aa1a3c3471d7e21ea1a3c85d068e15c433543478242217464780b7061a20d423f877f082a18ec7b58c8700823b4c3ae8331068e030c32184c918ba124c27b86eb01ea1e745388c2b21c11e765be8a73155e2dec3d98231124a354450a8923019e0324448845c8d3f11fc769877f082a217464780b7190e0fd4186862d1a3e258c05e887a88ff217464780b7190e0cc434f887b1012006c335836908fe030c20a8ef90c76258c2cf469f90ba02dc643869f208e030c42e801b06d219aa2b8c01b0d3d14263d68b8488ff45dc80e887b0b3e18c44b143698d1617fc1fa830d068e10548bb901d10f6019c2cf4347861a07743d68a71170a0d1c48a41dd8b3a2df45bd8d3f138225d209ac0d30a9902f641a885d13a20eec42e89d1017a30a442e850913a102f65bd8ed316fa1ecc3da884b155e29cc42e86170c96194432990dd0186167c0eb841508fe1654267866b06d204d4485897512f202a463d897b17e202f433085b10f1a07743ad45098a121d7470183428a1315c42cf885d03ae19ac348850916f63b4c5be884b1082185c32586531d7a0da4061841512ea1e744bd878d0cc1202642e869f91121b6a23fc6c51d7a006c36d42558a9e1642127d02b08ae419a05bc24f016e054644689d081872d9c3d68b62816f095412780b702420dfc05091770f261054769834301861bac056859f03ae19ac34881d705fa3b7409a8313007e100c1658bed14e62abc5b18b7b18f6054209acedd05fa3124479849f11ea0da2061c79318ba3b1c0eb80c31aca11fc09a918a88ff0c740f6883281870c7470280c284ab093c05b8c870bfe0e3c4e8837f0ae2167c8bb84150f263b4c1a181d70cd60bf4348847f16c6186c12a447f8f5a080424f847f16cd167e5ac87ad16a910565a487ad16890956769825512ce25b44718be91a860da675e8bee84ab1b442e48f5d195a1a7c06a849f092a2df45398aaf16c63af43da88bb11321c345bd822b01b1093e05b837f0e76))) (q (q (ReplayFast.packedGroup 6 0x136423c8c5f184e07d43ce847d12fe16742a88f7514d62bb45b38ba121a91366328864b0aa225fa26bc87f137e1ff40854489811a0224453447d8e0e22445bd8c1f170911e6198857115ca0e0c56344459ef22c721edcad107b60e3457543db87ea0c3419d8c27066229c477d867486830d04551888d1576024c04a874d061a111461381f5059a2a3c1008aaf0ee63de438c8ef9156e2a5c54f8aa715160f6c07f91850c5235ba166cccf0f020ee418386510c9a0b321edc1f500ee01d40398053009e014447b901d191e2a7c5478201155e1dcc60f8ef907b63bdc08f8aa688ef222456144459d7e323c545838d151d0d065d3884f07ea0c34222886708ee2aec44388f70b2e25fc23c8aaf06822abc2cb897f148e01dc03a807300a6280c027805118f61dd454f8ef70c661c1c4e087091eba1eec44c89b488f31d3439788370e3d0d0623b8abb109e0c345d38445110e23dc2cb897f0dfa0fd443387ab0e9a1d0439f81f509262ffc41b834088ef111463d85471556165c2478a8b077645dc54f8d4b1e362aba222c5bb0d222aac22281d715751116348888711ed0d0663d85c9110e165c47b42f588ee3cda170c4790cc23eac29b847d0ac2128c49f84d6834322c44598cd1179214ec2a081a10b9d0b3e18e809d1a6e158a162c31d1fc509c66b78d5084c7006c127cc8f00d1089e00d90e683ab20d487341ab80d22bec1c78b94832317842ed841e82f302142228f090d01058e381831911d504fe45188bb11d2226423a81a0825f02140ca819102c614ac062411b81ba179a064c7bf0e1e1d04064873e819f12d428540c994a212d42558576811f1de4628406980d2023c0648b130ef230ea064c02f011e01a466c8f7922ee12343268b2915c22db45af8a55155a3cd2047c069203a2e0c5c586ff15f61d8c0478b13040201a45618a43150e2d7c0eb8b7904e216fc0178b9722ee2b841c684d90c624084188830f12e625b44b884a109322fa447e88990eaa0d0445d408f80d2023c3238ce4811f01a48bb83af17062e2c37f8afb0ec601a4570808f16520e1c11880c90c9a25a2064cb6d01fe18941d78b8b16be15440eb827120623a641a28e5918f625fc7a58bed080600fa047c3af00d20c74047906918d61cdc059cdb90165023e1d7843d011e34b408d408f863a0ebc1bc8a250e6e36e2034cafb169e023c1708ae101922c4c1d780cf170633345c586ff0cd601a44a78c210a62089461b9069037210f408dc11b0a7d01a60648b1315f62d3c04782e1019e33345708b8b0cd60c741d7812f0dae0d5c5c186ff16da133c020862109e213bc2c08493005e12246338b9707be07540f38257087a34143fa824f0be201a403885dd0a3a1562097cb8317161bfc5a78b6d0c422d7c2a884ad02f204fc4ba40cf95c22d3c5c587691ef219aa064c2e115c2023c19880c90e6215445af8b6d169e304c5cb82c5091d032657d82e115c20e345a78041011e2db431080c9172200bc5cb80cf17063334100916b1326266c4ce8bbb19b6015c47e826305ea079c07f830b17ce04b419c84250355033e7bc8afb05c22b840478b6d169e2ca42618b8a819303246ea8b968193032409789510e9a033a097cafb169e0b845708041011e2db43108f832212124c7c084ee819f03243878afb05c22b841c68331011e2d3c3df8c1f221207d452884b10972309c01f85770b522e2c49087690cd5032657d82e115c20e345a780411586290c5c18ccd040237545cb80c91336241448e826304be0d047de82cf0f6e1ee445f872481932d3c0478b6d15f60b845708b83199a08046ea8f83172e01043108cdb079622ac6b584f109de153438e87b9169e16145cb838d00822db43108ac314862a1c37c8863025e04b406480cf01fa22ec6a4889911860c3c1138339184614c22a6cb4f15f60b845708041011e2db43108ccd07962e0c6ea8f8309e223d466d8b97071a0cc437c86ef025a3a2c07a8b290746256c5c5803f02263bc4525448998ba19ac5c542e19d7e023c2448b29169e2db43108afb16be15440178a5505c21dcc5c581d70ed208c42678e9901b20efc3828493052e2e42170c02f172e2db41708b4e8913023c7638b6d169e00bc7bc8b9705c32604162c96711c605e65c581d709110306074841e811f1e4c017875115f62d3c57080410c762e5c0478b2901820cc41858c610ee60b845af8ae101a62ca41c38a551586290c1e081d716f216fc6da82c5204215340fa81fd12ce25c40e286f1183e24f44708fed0cc22e4409581790a223d82060c08f0ea22d7c5a78ae10c762bec58981d70b7e36d41d78b4f03ca2e0c6668b8b01821bfc01f84030595023e3a8808f1ef212b2047c3a30ea229545af8b4f15c218ec57d8f79170633343798e6b011d1bce5af8b1303ae2e2c03085bf0de51d4643b85a70c861d443ca85e71b5a132411e87731b651e563a884b90962190c53e883c8ea3169c32187950ea2372c30881bb126e29623cfc643039213223cac751097b169c3218dcb0c2206ec25e4751898a2bec6668b831652169c32181c916262e2c6de860113411bce0fa86ff12e51bae3d588668cd72ca45b686290cd6209436dc829137519ae5b68b2901fe133c1188dc5206225f4413892b0cd50aee15d87a485c300fc57d8b29171603045b6883d05c22adc3268ae10986) (ReplayFast.packedGroup 6 0x25d44d086cd00e61cac7af8d17067e08bc3f687bd0b8a03341548f19079e068c1644073805a08c436688530b2e1d8c1858381040216bc479897f11d6323447a89611202248c48a83e10bca096c08e8339067a010c157817f0b8e0682029c7831fb501460178d02809f00bc5ba404d918a2daa022c6251c29007e016801f1f760112016c04d157600b46478a8e809b01dc03a807300a6013c028820905220524028805300e601d403b804f04120a44026802d151e0c1c4458ac311ee006c44680b3157e2a8c1e681350126165c3438a93153e2f843c18a8b20a629221e4c4091c8109c617782c0841300b45478777111a2afc10483070fa2401c64c886c809b00b4547804d153e09c40598aa301262abc4468abf04120c1c3e890071be909c60268a9f005a2a3c03b807500e6014c02780510eee0a440498aa3016722346598abe812718cc049404d911623dc059802d151e223455f81351966094c0268a9284a70c1c12942598efa085c1a6882f18da0392129c3b7145105960b28070809b01345454209911a107455f41498ebe2aca04cc9cf2201024e05980930132127c3b584f3107102ce0168a8f060e02cc5498391070a2a2c54b888b1586326c21f8deb10fe2e8c0618c34816700b454780b3026b106463c82528167223455f4097879208240b94095863a1064876402d805a2aec44580b3157e00b455d809506fe15041c7839315262a2c0838419206e21b204ac0b3157e2b0c6598aa311ee1a1c0168abb0c5e01cc03a805100ee013c0298ef70ece025c0498095013220e44ea89d71816263c13086fb04621ae464d8a96816700b44468aba80c70c740a4404d8126025455185970d0e18c409a402d805a00bc55f402d80e601d40288077009e014c77b8095005a2a4c02680b3153e1da412c8ff12082124c3c9879f15162a8c0eb80d3155632e403186d084b301cc03a805100ee013c0298ef7005a2a4c02680b3153e1da44a8895700d2015c54d8271152e0e8c7bc843322e60a44112825884e301cc03a805100ee013c0298ef7012e024c1c0891e816701cc03a805100ee013c0298ef7012602543bf9177091a319c5458a6d154e2a5c07f823104e1013630b8cd900e601d40288077009e014c77b861718ba2a5c1188a9306160e0404b8093153e1da413088ff18422eec1b380f50c422a9c3c984af0c2220f4262877319760a42016c85d049a221454f804d005a22140f2807300ea014403b804f00a63bdc14886ff0ec602cc54b8231153e151c0e48aa303ae11dc5558683016e13fa059c0b3087e11da059c07300ea014403b804f00a63bdc7bc82910dfe319c3bf8a9f18ba185c3ae831d075e09348348c6b044a151c0ba81c90165151e553907d099e24bc4a74541871e0e24549831d152d14ee3b6883884bb38c405d42598402025c049825904ba0e3c1c6876f15762a2c8bb8a9e805b18b431d862115462a2c0168aa68a6312a42f3452d96ee388c5b544ef8bbe2e0a110c62f16bd05c61dc83070f0205c45e7827b03c20882034c0a300d2436a208c6ff16c50cbe53f8a3b176503c638787f30f45028e034801b059a03c45d3884f07ea0cc4446868b16fe219c3d580a3065e2e3438787f30f4629441a0c7771fb50cbe5d383f5109e01a400d82cd0d16219c446830d0f661ed4277806900360b34186855b0ff20d04212832e868301a451d8a7f068224c487c8955050a055c2db40a3974e0fd4427806900360b343458867111a28ec53f834112620c340518b8d0f6613bc2ad852d084a43e44aa828502ae0564208452d8ff20cbe44186df16d20cbc5c344efa3e622045c3887f0ff639541978b6881472e9c1fa884f00d2006c166868b10ce1eac078888d16fe1c3c05187f322da1e84271c575147a1d1226cc777060e1d1c71d881d097212dc2c840f1803601a407882cd911a2dd2078c71b174e213c1fa888d0d16219c3d580b70fe621fc051c9310fe601a48f98def09b101a642780f1174e01a405183f510ce02dc3d589310fe61a0c26c40f18146098c72682cd01e21d340f38ebf191e0d5c23c8a710d162bba197c59d14110b3616680690d0a03c405189310e9a0fd418683310782187c75f8683203a1fcc647887f146a4114212832f08f21b9487c8a45067615d413e80c71f721ea2166c68500d203c4051893105991366271887c859b40745eb87f310fe10940de90f904fa1e942f985751e7e1ada034c0f111120b3403440f1911213640788069999e01a2078c263014624c45d3884f07ea217412288670f5602dc5eb87f310fe10940de90f904fa1e8c3d287150aea03c4296854521f5136663d88890146098c26c8ba707ea213c42e824510ce02dc34183f51112028c63d826309b221741228ba7109e219c3d580b712622f5c3f984e390fe10940de90f90dca09f42ba87a489b3185c5bc8b5f0b7e1a4469a85c915c2194c25642639112098a166c8890e9a194457082cd00d1028e444874d0172028c00d806903ae194457082cd9836309c0fa82cc88fb12e46fa40a38172222441a874d07ea0c347bc824f01462c7463e8aef0ee60e0441f8b7106760eec3ce84e315aa2d842618d7481471a2c3a683f5109e2e9c43387ab01461dcc41f874106fe3fea051cc7d174e0fd44278867111202e41278f790e360d043a6830d0dfa1c44389870f0146)) (q (ReplayFast.packedGroup 6 0xf441c92050ece05fe4468af8806f006c01e83ad0c9e03a48b7803706a205fc649902b0966179c2f5882d0b2605cc79c854920ea175490383131dea1b644e78839111a431a11dc23b1986075211dc83504760964873803d04db33ec6f1860884b320d45da423b875a20d432780e9006e2fca10bc64f02fd08265b58c8b16b905fe01b898482d32124421407780ee0e240a5c03d1922482a03bc03d0f9900de072883101d214c201ac7ab0a1a1e92019d195002500c6072832c801329dc0a5800914d600dc0188a730ec21d8c5318a8d14a500c60048a6b029600dc3ae8ef914ce00d40188033011e20fc41e8a6306fe185c3258769149e294c6908c5314b6295c1858bda806f0024535814b006a00dc03b86fd0e0a1bfc53d8a730f7e05a43ac87e10ee6307c40a883f04da07940bf41a190fe21f488180c282ff023c77c873f0e82349452887a480ef052c0048a6b231a26844d48ce900ae05a40bf81a114a601dc7ef838d208e293a0d0c17f231a05a453989a91256269c1e5814b001229ac10488450342298a104c37f074e16e20d0c00914d6052c0188037034105fe8c6816914e6269c1e5800914d6052c018803714ae05fc54683b314c60686657884114ce185c7a7417f8296295c8c6816914e6268467489a9001229ac529817f14b60e7465581a1195e191c0fa8a67183a298a0bfc00914d6052c47c8a4f1256015c01a803100660e1c1b3825f062607d41044169935224ac02b800914d6052c01a8031006605a452b8c5314a605fc12f81f50342296c1b383130413392c01f41a191f20e74657806082ff0024535814b11f2293c6298a5306fe0e1c41f88410e7a296a0b4c9a91256269c66d814b02d2299c0bf8a5b0b720dfc1c08df114a505fe0a5800914d6023c531803100663d0c6908a4f14a6034c31a90de82d324ac0a5800914d632bc1bf83a30b71058664d820b0185052e53f800914d6222c543814b05ee222c4408a8682970024535888b150e37bc00541498fe62a14005887e823b100c18f8dc905be030a08dc3a50b5902ce10b83ab060e1ddc6b4827b04e602cc85a917904b20bb4025813d115902ce1d58777042e0c1c13d8d692056105c3e98c150e8e1c4484d84b501b6012a055c2d30ead01463888ca48013046c537859d006600dc02886bb0bfa25d463d811d001229cc3b0876314c6294c0178bcf203a383c5418a5714ce123c5274009823629bc2ce8033006e014435d85fd12fa24ac4ba8c7b023a00240558a530ed2298c8bb901d149e299c8108c3b14ad02ae41f837f1a4236542dc8a5680a3046c537803714fe427c08e8a7f0ebe29cc08d8a6f0ece294c02887bf14f61c143e9859d12ea270418480ab0292295a055c21707563dba028c0b3150604743af8a730ece294c3b28a6300a22a1c08d8a6f001202ac5338fc71ee21bf410b8a57029200dc84f4149823629bc0598a83109a0144543859d006a00dc4ba897912fe01a45f8830b14be1d6c52d87e11a8902ae2f6861d01561a444ba8c7b1b32124c3a3821714ae405c0348a4f14be3f6c183843904a61fe45d18a0e816704743af8a730ece294c3b28a6300a22a1c00485ed006a00dc3e8886b1aba1bf40598a670c3a02ac4bc8bf10eb61f8443e8ee710fe2054822856f05c502ce7b882151a15014608e811b14de167401a8033006e1b342fe897917e2335c53d80b314fe1d943af8a6314e6221c0288a82823b046c537859d006a00cc01b811d15061aec2fe897512f225ec5f88cbb0eae1d6453986fd0e0a1f8453d87bf109a1e843459086823b047453f811b14de16740048035006600dc0a58a7b0e0a05220a5c11d14fe046c537859d001200d4019803705ba29cc37f8149847640c208ec11b14de167400485ed0292299c30e80ab1f5225d438286ff18f629ec539811d05ba2a0a08ec61d0d2204746cc4149911a32cc541411d89260a5a08dc11b19862a0a08dc11b14fe006c4438a868237006c54380b3805e22245414009806a00cc01b875d001229fc0598a731976269c47a877f14c6046c537801b150e188436285fa8237002453f877f14c600dc01a875d0166244c53940b380121dcc53f407794e61bfc3ae877f0f02298c5298fdf071a080460e8f728013188c0048a57106a0dcc537859d0eba00d40198037206201dc37f838f14e61ddc52940098c4620d41b98a6f0b3a1d7401a8033006e40c438286ff14f629cc004888d1505024e416807b8e261c4408d40779072367c7ec4075987e216c5bb407385360a4c0b481610a4201c2001c7c1005e30c4587807500e6000c43640758f8230c40178b7f10d60cdc16e8c990eee2842039c02f0f822d2c436802f08122ce4661804f10b637545ad85970f8230c4587830d093e2e1c37f8f770c5a3122001cc990f8200bc2c7805116fe2e1c0018af70f063c7a028c70f1ab9000e0178c990b1e01d45ca84091672330c027885b1baa2d6c2cb830d00a208043b1807311d6000a03ac41b193210243e087f31f7e300c826407384020144273802f1baa2d6c64c8cc3009e165c2048b39061a14d41f7878910aa01cc5b488eb122a0ce42878c990b1e00bc2048b39061a0fbc6ea8b5b0f82345c19f8add018e1924231814a80e700b40178b3910aa1d8c100830d16b628ec42e85ed0b2a3c5c03d88eb1d6e24cc0278993122a) (ReplayFast.packedGroup 6 0x1dcc41e879d1cce20fa027c835009d15362978c7d106a1c64794808f0ef22b545b08c3b18ce2c1c58e8479009e0c2c5a98b77048a019c79a83f50d7215266e4803e8a5f20d45ba824f1112013c5bb41f399ce07ca132c2650585148e18f8d88811b023404486e48a0f359473144f78a92360443f4421832610841a744bd870e2f92252c663064f25ec4ba412f850a0a0403f412988ea14dc2ff812e822b355c09484f680bb01744a24055864e0152071c0e3022a2892227c4b70a0e142c2b690291cfe34f221bc5531fce12f2060c651076a030215dc2bb1b01050e25b8a5d1f4a1de473f85eb0d92050a202c1730bd10f9e2d38ca483db1c4489581ec818303a4060907502e50e665b78817163d04fe1fb813e812f20c404b41af996a21cc6858305035d0bee5a0876916c9050e0a18048857b23340e64275969a18e432f869d2291071e3bb8399103505e617d90cc82db113c13a416b905a40040b941458e1e17543a2412f8a6e129206dc7110e26036a045c08b003205b400d84370d3e04bc0a28d0721461a8c35084050cee0af415b8179039605ac0e3846683e32e3458683851645071e873864d107637d20bcc43702da051468386a10cee07c48514145825e10dc34f808b003205b42d481b107ce071c0bc851f0bd2178c2a68fc50cee01ac15b8d01028a11921f3c1b1086e05b477586a10cee07c615b893a825f10dc045816d0b5214ac0e38dc11dd60a4c33b408b82da0b0c04590a3086e4052045c08b058616a40de81bb0cde04bc0e3408b8b520b0c045852f037a05b41f681f10b5504be0b683e7202a148c1a4812f00e1153600c80890b523bac14f81c720a2147c7e24547887e220a2a2c03311d515063da87b3037d14c65b490cb0d76006c5ba452191be01fa287c6690cca0be434681cc8a073a7457b91fd16491406300892289e7222412744e5960a167458341f39dc21dec0f944b59a9a2d5a257c41d0d56342c64c87dd10d910462088b64894f2c14580845d1591123e155833e890709640df445d8ed2117223bc44115f1118e16a84cf08c6130c8fc870515b5118e2678ac715ea03fc314870514c11176267823101fe18a41c38dc5206225f441385d288832dac5a68adf09862c42200cd3920d90cbe11884cf0bf22b3c2f791f4805b00b4197413f805a3aa2004c009005a04fa07cc009005a03e203fc02d001201fa1eac009005a16c21e6c02d18710ece004802d15510eb6016800908b909be004802d04dd0d86004802d06c1003e0168009001d0b96004802d05c900460168010874f00b400489b886e700240168400836b00b40da42c9805a0b22003c009000d0d4601687bc869b002484e433f8012342219ec02d00122ae219cc02d001242da196c009005a3b02195c02d00122a7217cc009136d0bde01680091ec9008e004802d00450bce004802d0ac90a2e01680090515009e0168009004d0bb601689e085c7002479d42d380123bf2157c02d00123b3a14dc00911390a5e0048910852300b40048ee284e700240168ee484db002444c425980122f1a11dc009005a2ec210ec009005a231a106c02d0012230a0e9c02d11450176016805c839b00b445d41bf805a35220ccc009033105fe016899e82bf00240168d0c829f00b45fa414b805e2c9a09ec4cf0c36242a02ac37900aa0dd209bcb7717022d3456f8b5d0b2e184c31a8972826706dc61a4077963a2c7c57284ff162d00de20790190c1100ce8ad8b38802b00dc3248f93029601dc01e83ad106a08ec12c86af002a40ac2018417006612d487392050292163c3ba81250faa14042ac8e7719c501d603a832a80670fbc41a90e702fe481455a9207046205246c8834b0066164c6f58bd10186074a019c83521ce48140a4834b240e0c4c55a8d9102fe08c477a858f048a192401986110c1e13140618cbb1f7e26845f887ab19d22e9c36c89d510ce1ca441c85bd16b900ce9038313106a439c902814902fe08c477a858f0c9203d408783671246249c49586d917e227640df8839098a2f7c27280c300663efc09b85550a0500ce41a80130f92439a00ac259047600dc32483ad106a00540198355039a13740a7813d0266183c0af86e121cd057e00987c90dd1053e106860f029e072c374801305fe057a106c835021e182c009919521cd07361d6803306aa00540e680370c921844099820d01ca0d32106c4a70a061514132834c80670734037803d075a00cc10e81d50e221f520eac0e504e500ce0f181e1006608ec01b81d505e6030a0dfc8251af6120a019c015006e1924148826c802b073412c823b006e0eb441a88310b660d341068015039600cc873401583c601b40ea80330886043c2da8015037d00ce6f78032841b0bdc0ea41cd806e0eb40e688310b660d341068ff8839b00dc13683ad052e030c220829b039a01c417c84668537030c22083ad08d10a5e32482918c1a0f5426e803284db08ec0ea4259847620d4113413182620d3a11dccc3007a00dc7c98258806f052c03b803d0476006c01b820904b31064136422d845a08dc579401780360eb4201831f135610e412c8e310396005c303827381b60d3a104c23b00ee08240a54259880615fa104c037003609640168009007a05fc7e88835048a2e741d692050ece19fc4468b7704121d0c90380c7080628b212cc835173a))))) (q (q (q (ReplayFast.packedGroup 6 0x42ac14541379a962bc2098c137026216ec62e81d90cad04c662e84f3075204c41f7843f08ce11a418382ff027226fa098cc5d0ca604c450f813716822d1c090861706b613cc00d804f109a165c34c85bb10ba050c04f8b45007e1bfc0b889751f5613440ae89e513be27c4478893d02c6029418688df069a41ba098cc5d0ca6185c09b835b09e61a642dd81b90262050c5f7897502e32e9c0b84131837213cc1f783a9013e00fc1fa8143161210fc5d78469063a04c20dcc13706b613cc00d804f109a165c34c871b1a96259c4b5893d13ca198c04f803f02e20f144758c971da611145eb41718036013c426815d90ce276c05b414387523c6a09bc16109e5029e053817b02b9049e093823a8193006c3bc80c8813f135c6bf407d99c22b3c5688ad708620186343913080b72b4456b86ff08c1016660788eb0f1e1e4418c804d8a2a144414084828097165c32e400f80961dfc2b1814316ba01343368b6b03ae0ef43ef82450a5e165c03e8b8117121bfc02586cf172e0cc402c8af918121d8c4b9849922ee2d7451f8adf06c6034c20589671216308447184d30da6003a02cc04d16d6050c0eb824516ba0ef4297859700fa2e045c486ff00961b3c5cb8e0f15be0d8c02d840b12ce2c9c18688e31676027c07a84ca809b016402586470286075c1228b5d077a14bc2cb807d17022e2437f877f0d9e411c4238adf0746013420540598096191c6728b10809b0c2c593404b80b2012c7a181b900fa050c5ae8b4d17020ef45cb8b6b009a0ab2025c14316ba0ef40dc852f0b2e01f4025806102e21212030cbcf03722d340a18b8900b201f45c08761073a1bfc03081f5048a04da0dcc14303ad01660a181d700b206e41de864b21b2050c5b5807d17022d345ae82ad848a29045c441b98286075c03e8b81169a050c5ae8b27191e2be456f8fa31622016430b8613077a2e5c2978245075e352c4b68be9171231543c581f512062cea02cc059199e2be202cc14316ba0ef40eb852f0b2e01f45c08b890dfe06e45cb8b270c261b3c126823112be2c44156838100b106e65938adf199e2d3403e8b8102862d746728af91f462c420a1d01d00fa2d340dc8ebf02860bde08a86430f3e10dc41e41b982862c9c03e8b8117121bfc75f8adf16d6323c57c86db08b9050e1de8b9703720d740a141b981423abc6d8808b864a181404585a91e1e29a477587f71f363414149816f0f4a0ca4294801282872e241de8ebf15be01f45c08b97147e325c62e8c67203a0e8c57c86430eba2d3483883df16d6436402082f711b2253c6b58583028625e45f8822f19760894115805501f20f345888c37037214fa0a1c3bd172e28fc57c8b6b1d7e2b7c5c482f711fe01f45c085f50a5a17ec2d080f501fa3ab40bf84250a9210041b08f0c811f0c2c2808be480fb01f40478b890ee63de46478c3b164e2be441f83bb088101f63b99047011e2d346478af917121da41de877315be3de461d8b271df22c441188b5d0d9e075c122830b00fa14bc2cb81f50816307c3828b8e811f023c0a1407b80f634f20a1c77918ce3ca45938b6b077a2b7c86c8cd90c9a075c5ae81431e6a079458841438d0a091432681428ab343fc51243bd8ab20ef46338b26877b006c2ac83bd107a191c32686530d3a2dac1228b5d15be3cd42b1cc3b162115663bf83bc88ef078412343bd969a1e745b586210036013c2ce869d0ab211dc63e8bcf17022e248a490710ec21bfc41f8c9712fa2f8c1de892b0fc222dc73044778ab230ec3ce8b89107e319c1dd8477164d15665a6879d16d6188400d804f0b3a1a743ae87810ee62be45c08b890dfe41c43e28be304621f8451a8b268a932be45888c09071a097a259c089089a1bd2190c321207d12a6484823a88bf061c05d4443819a0354241436183ae16a4738435b86b613cc35c836116ca0e96440887d0ff2002a1b0c35b00361aec027435b911a14c215fca6113420d6c65d427988862e8a13bc307174505363b383611071037606e91b90299039e0738276812712dc04990b882a3188c0a84277876e117a0a8c8351fe62e72086c10d0dc504ce02383a5026601c427584a904ee0904895815084ef09dc15f8278826712cc2c4850a823b0ebc4d58dc9023a04cc6e6404f8aca2c1c0178b770a5e15c456a856316c2013c5b98a1b1bae1fcc01f887f0146109480f404f8aca2c1c6478aef0ae22b541c6804f16de08040178b770a5e1564380916b1326267461088fd184e00fc2a48dcd09ae2dc43f08da1163915c63c9804f16de45dc5a18ebf16a6127c0178245191e2bbc2b28b07040215645b08ea121dd15960178b770a5e013c5b78b7118761dfc5a1856515aa3afc47c8b53048a2d845e18a41016e15b635c861e8acb14bc61d877f16862dc46478aef0242158c5b0845505aa117458e45638f3a14ba2b0d0a5163909761d1895b0866097467a4559991e2bbc0278b6f0ec62dc22aac8b50439045608a8f3e83db1c4c0f6454d84b2150226bc44910fe15f41058e4f037606dc55044458d06368c21f84d6809f111402781e5160d013e027854d168614bc63e8aef16e208c43b485550f7e187c34186b916c2188426184cf15aa3afc5a9824505fa0efc33d84930fc237345e64555809e0d2c5b8830b06ae15345a1852f18fa155475f8463056a2d822aac54d0a5e) (q (ReplayFast.packedGroup 6 0x1da425e83870082248c493893118162fc41e883cf04c233bc0ac8281067d00d605a8b8d170e47cc3fe8003006a1bf437f8b7f0f7e1e842ba83a4806b006c5c98e9316ea47cc05a8b8d150a2da42ce8b87087e14c43fe805f08722ce40198b25084a035c42d882b11e623c449a896113ca0f3c330886704fa00d206bce9316ea2da42ce853110b628ec1fc83f507ee25fc4798b0f12ea32344b084911b8619843318add1696056c10b8b5b173a042485480d70a6e0af205ac01b16ea10e459c885b087e00cc8f9855b084a28ec6f78b690a62167476a80b519662e4c7498101130626bc14888df02be198433183f710c61e442888159037e08343f38b868203006c5ba859d08722ce442d843f006623c205ac01b16ea2da42ce843f0a6210e459c885b00662c948f9855b084a28ec5ad824b173a25fc41588f311e2328c624897512c20a4423985f70a36047446f815f020202d446588cf041a09640e98233056222f205ac43f164a2da45ce801b16ea1674298843900662ce442d897f12ea17dc08088f312c2237c6468109084a28ec12588f10522311c43a80b501ae27e41fa888e816b2e741258b5b16ea2da42ce853110b628ec4bf88f311e2311c4ba8c8d12c20a442fb8109023a237c08081d307e2035a02fc05f016a017c22b843923e61ff45c386ff16fe1efc0b8405f88ae0fbc00d8b7508722ce442d843f23e605745c68a850ffa2da42ce805f17263a4c0b887ab10ce15144ef417190320aec2c68cec80bf326420d805f0a3a36020aed1f31bde006c5ba8b690b3a10fc2988457087200cc59c91f30ff2057464c87d720cd05761f78b7510b6109451d8b931d26050e4788290826f113422580130ff21f045fd85750f4a0f5c43640b59daa2e3201bc40f063e182401b911b0312078c05a413396b6165c4e0413186160b62091c133138e004a08ec5110d1e1982065c3b71c7d032663d882521ea17242e582f50936110c38687091709028e3208f68813711745bd407f84da257203bc3a3086609741bb8375080e02ec1a48329048d016e0ab80d70536233a021c5550085009e08e84f28003000444280010b76016c01380b90ee6026a013c5bb00b63b74098835b09e600045e7801b009e0d0c03f80a31da602dc03b8027019200fa013c0b7109a165c34c84470626328c18188eb11e6133c4c9896711ea25845a28ae9230e364c05288df004d0326279811d0001028e02d84f300022f3c00d85bb17ae1fcc43f81bd0d6e028c68280c90a0e04743cc40c9905e1c5c38a89a301be31ca051cbd70aea1fcc43f87a10f4a380438b82b7023a35da03fc4f300022f3c1a185bb00b63b741ad81310036013c42685970d322d945bd8b471a9614244b38b8511c624f45eb87f30bf2198443f83b50a1a06f435b807f0f561e843d28e010dfa20bc38b82b71aee0f5c2ae407f81461bf46f18d6c80b713cc341800109e623e43738007007e2f3c098801b009e21342cb86990b7601fc1a18ed3016e01dc18980a311e223ac02d86d913ca259c47f89231342219c2e583f7019204dc57440c9862608c41c384bd1b421d5c1b384270852159c091833f04c1028e5bd8af309fe2d1a03fc1e5000313cc3ce8000801324f47f6400797ba37bc06184148003001c000813109e6006c027884d0b2e1a640048b1b16c62c14208830b11d645dc4b38d4b16810026000800702620d6c279801b009e21342cb86990c32002403f80c91a7e29044ba85250146270401f8dd709f9032642685970d3221745908b7b0616352c24f896712d6312449e89e50dfa364433087f31bae14343d087870dd501fe03f9177168d01fe8bb801b009e165c5a28b17143e01f46478ae880fb18641c0814280132c2c584917714822c02003c811000304c41ad84f30036013c42685970d3216ec862807d00022bf45858a13160a0f8407f897512fa31ec4bd892b0b96172433080cb08ea14dc004871b18fa2b8c22e83870462001c18a8366801313cc00d804f0d3221341ad859700fa04c40008afd160a0f844ba897b0cc216ec8628c7b0b9214dc2e580d1019633a45098b0b1d722c244bf8f4b062a0024647875515c5000603e85bb218a04c41ad84f30036013c42685970d32034c810896712e23084471893d11c23d6c33086630a1a054c03f847912c6000401f8dcd087237243f0808d186a065c0ae83e1121619f47b18ae509a205fc0648b1f0ec641b2064c01b0b7630f4064415d96360c2c20587050fe62d9a064c01b009e165c1f0890b22ba131406486f50b5612ac132407f89e6006c027807d2042259c471813118fa01fc1cc8b6280ff13cc00d804f00fa40844b388e306b616ec0988699109a0ee42cb90c51eb61bfc2058d5f060e0e946e684391c2e30d203ec13109e6006c027884d0b762b2c56c8ac9061601fc0ae807d0f0a0c1c1dc8c9f074a002c70b86e482bb31f403fcac914162b4c56c8131159616ec862835b09e6006c027884d0b2e1a64563847902862b5c03f870515b6032432b80b880ff006c027859715962b645058ac9158e11e40a18ad704620c2c181897f105623c44758ca31892248c4ba898312ce133c197851b0cc23d7485580c90a6e001c1d68adb117a0a0c13f807e82870c2c18186ff07a608044bf88c9105623ac62484d3120225d44d08be911fa259c250851b0fde) (ReplayFast.packedGroup 6 0x3b4c1a180aa814315b4022c0450f1208c41268027007e006c01b83571baa3afc341800f15a62d0417d8387008202043f9904510fe4854212855b1cca248c493806918162fc4582826104be07941558411067e3f2c3a94045808a01de017800e808b011402bc64306ae02e40604045803600dc118824d004e00fc42d835716ce2d0417d8705008a2c140568ad3070e18ec02081e5016e01dc0408057050a1f9c8598cee81030c4c0e180fb085205641b38d5b0351015e106821d121e015a03bc6c30b060f2c4d94057944e08c4013803f06263f240f2890116c633a45048ec503f20be2022c7050462009c01f831300d20e044808923134235445f28d331f1e068c75f84cd041a2b4c48780411f91009e41a80770162093c04080270616323c017800f000201145a88b6516ce2bb480e8ebf04620bec1c08b4115a618ec0208889043e37246e687e1186a43dc0cb89a713520f2c02b892b0b06098412f8e13091d0116017800f004e0004647807701620c2c12780a1008a2bcc575901d1d7e09645744045810200bc007835b0002323c0138077049e028405883c1070201145c28b57203a3afc5a38ad90c42010413180ff006e0b54345849112ea25f44bd88e11256198c330812b1c7204c40cf80a70a26049a022c02700ee02c41c0802f001e00041858081049e0284118804503ae0bf401b8b5921ea25fc08f8923167e45dc36a4045804e00bc0078c8f00ee02c4185824f0142407475f8045159e09661318462808b3afc80e8077016208c40138381010200bc007835b191e0c2c1278625008a130c1a28b491412098c16a4027805e003c0138c8f005e003c0008077010202c466e8b0b16062b8c00d8ebf203a139425341e383c60ae2128c4a9051105f63b480d8810300bc00780070002386c246808100ee03063c982f68103020401780070465020604080190e2212c412880c102fa1dcc77442518c8602042d384b10bce36b43888f7b1a0102062d380810b4e09448ac86430bce0b0c3598ef884a3190c2d38c170c2215e438c84e0849f375c125c24f011700bc04541e78aae09420a3c59d101617da04fc4f3001d022e444800e80ef027c03b808b07463c6c03b8c25001e027c1ab81e680ef01dc0a3800e80ef0e8c78d809f064a0d5c647807703cd027e04f81470467003c0008e1a845b00fc59c421f849e2e5210bc5150a22120a0dec31d06f236e451241a58e2e2a5200ec39b063a37fc00e8c32830f19047d741718e26036c895839b0ab105a626e801282931c442c5407f80fe145a09bc7f3026e21fa027c31104d900de5b88171009e2dd40a48b77006e05a40b2c4090872220443f8c351e2620147084145881210e46e4887f0f2e30d201bc14916ee00dc6598b52806f013c5ba81650c7205145b78037160e2cc418685bb030e05c4835888b16c20bf458e8b79099e326c50d86b907b1061e0a28b6f02ca127c4e688e3139e31ec0278b750c7205c45b090a90dda087a0b2c14916ee013c5ba8037160e2cc4186814516de05945a9862f02e2061c5bc8b61034a2dcc5a18a2b14361f043f9838506e641ac0298427045a2ef20dccbbb1d2d05960d2816516e506960d2814919662dda0d2c789028a2dbc0278b75006e2c1c598830d16a618bc0d286d9139e222c0b8906b22022de458e838f072210fc5778ad504ee04020d2c17105f9051601b8b0716620c340a48b77009e2dd451581b916a618bc4458b79083a1f4415a868510da2d8417e8c991806154c2a7814516e61fc438288f312fe31242058c8d11ea26844e78f5d0cfa06945a181bd0eea20e478f838f15dd06963b28d4f099e27cc10f84950fce33fc0d2814f059106f60a48b77009e2dd43ae876715de1f44183886d04d232620dcc149095e2dda01bc03716e6013c1668c4116ed00de0dc8b6f009e2dd40b881510f120b345bb8419020e00dc807813506461ac459887f105fa2bbc0c981b30ac106e602782cd19f62dda0b8c04f16ea222c0dc8b79018605c201bcc63196600da0dcc04f16ea222c6f58b78830f013c4458b7482e30e945b8416991162de20b2c04f059a37545bb415d830e181a0a5c45f07d901ce14c829300e6004c28e852702c9048e21a84f8821b0c1c1d5846681130e5c18e825708ca278c0d6808908ee0dea073c64f01ce04343278783024504360e5810c8293013c16641439716006c5b8412d96de006c5c1405990ae25fc18d8058825302c45928cb3241504263d5837081f302c49058b248163285c0a18acb191e2b94590810901f22c7c37f876302522ca400d8b1d005e2c9c0b4868b025a185c321864d163613b41338b17099e34fc3e28041194625d44bc822b068e33a44bd89530f1235f433086631ad622ac28c80b100fd04b60178b2702d203e40948b2900362c8458f86ff0212050c5658ce5203a0d1c0a48b171bae2c6c27682670c762e647be40f981f22ca4094c02f11122c9a07cc10901f2407458b40f9805e2c9c00d8b1d0d1605a438d81090b762c846478ae502862b2c50b80410ed218ec3b9883f1df20dfc58d826709da133c69f897512f225ec4a98661115623bc09487690082133c31d8d3f12f2254c27888ab12fa23845f8870501b20b6c115851501f21be409641439d7e042658c80010295024e3278092820331c464d40b590ae050a02fc85b0462))) (q (ReplayFast.packedGroup 6 0x446410f42499d0a087a122ca01025d08ce1688130844f006c02b420d8ff221fa104cb0301262c020fec093096e193c3648dad024900060008eca806b000401a41f380023b52099c001026507c600081f083cb000428141dd800214c20ecc0010a8900ce0008032805b000401641d780023e720e4c001090d070e0008412835300044e841a580023c5a0d1c00121cd06860008f84833f0004872415d80022e7a0a5c001180104de0008a808263000457b412f800228ea094c0010cb1049e0008b8c822b000459240fd80022e4a078c0011695035e000865a817b00045b440bb80022e7205cc00116b502de0008b0e8163000456e40af80022e1a055c00116fd01ce0008a81007a2e7a022ce9f0b3a02bc7b188f312c2198a00dc00100e602ac01f87f3003600dc0228b9316fe28d415a8b69170e167437f80b10f5637340008b87164a3a4c0198b390a8a277c43383ef01ad02c60008073015601145bf8b870dfe006c01b82b516d2167429887f3146a00fc6eb8033016225fc47982a512ea25846e1808b169614342c6828d17ae1e9424e80128163000403980ab008a2dfc5c386ff003600dc15a8b690b3a1fcc51a803f006623cc4b0808b0a1a2f5c046904c81571fcc09b87c10caa21b420d84f7193101166eb8044813f2234588409b82a200fc7e8920524162ad42ce86ff20d60c2c82e4045a40e0ad40a887f3146a01cc01f801b006e01140948fd1240a223455a83130b3a1aec37f8f4b22ca25fc56f9071139e08248358b10808b0ad43f98a3500e6006c01b88750aa2026c8b684251fa21aec022409b90ea0ad42a881510fe628d4039803f0d723f44902920b111a2ad402286ff06263d2c51f8b5d084e459456f837320e20054588404582a200fc7e892052416223455a86ff06263d2c51f8b5d22ca2b7c1959071002a011203bc6ff0b3a02f431384cf12fe0afa015c001164a2da40158b3880eb00045b48b4b16b62f0c5bf407380ee01d43f987bf034a1c3c3d08073003610e41a089ab22da0924271407797ae01dc38787f30f7e1e8403a801b0aea023451e91da8117000400d803716d21674298803f17263a4c33040778e1e1fcc3df81a080eb1efc078405f80022e4c00d80370d72030c0a88e9f16d5015e02b8671064a112402f837d05ce3824265824680af0c94224805f06fa015c0f482e707ba1bd202bc05f0996001c192844906fa015c12382ef011a41ca02bc32508920fb400d8057036e35fa02fc449064a006c02f814b07c9017e02f8449064a006c03a82eb1a8901d637a829f00d602ea02fc449064a006c03a829500bd01d685f805680bf35fc0dd80c3186a351202bc3e502ba0fb201fc03f0696006c8614045870a2c4201fc03f00ea375c6da404180022e4c5b58151147100fe0008226805f1fec0094027800228ec59c8b8d02b6055c10b400f8c9e113a000c09f049600dc02080010156139c0ee8bcf03ca072422a80b1004e16740078ad701362bc2013c0010156139c02081dd03922f3c22a81270161003e017800f004e00fc00080ab09ce01040ee81c9179e1154058831319ca185c1ad81e5008a3d6c56c8af316ca25d44be838701fe1b6449583650fe622da022c02f001e000405584e7008207740e48bcf08aa02c4672861706b603f4013803f1b4a0112000c0410156015c01781e518762f3c672800f11f21d7430b81d700020d6c17e8b5516a22d5c3e282251a76018c2794057826200bc0078e1b0156139c4008041813e20d401b813101162c0c02b807700821ae435f86bd043e017c5aa868301fa009c01f802f001e09141fa80b70f26323c43389e907b5017e34190f516b2009c01f830d16ae02ac63e879315d62b443b4802f1ef2003c0588d3b00d20fd402f89a10ea610948e940778116185c05584e711ce3382020c13101162c0c02b8b5701fa009c01f804116aa00bc007824507ea01dc34180b710ce27944498897191e2baa03bc1310116386c00740418262022c581805716ae01dc58180370156009c01f8069120225444d08e1b0d061e4c63e853315a22bac3b48041071a160c7bc80b11a763e3c040826104be07f419f4057804e00fc1868b57006e02ac27380fd05fa2d4476e8ea31a4e25d44e0897f00d22d6402b84b4811700bc41a808b043e3afc05c8037004e00fc0078115016204bc5858b6515b201a44f5412f817220d4045821f1d7e003c08a80b1191e00dc05584e7004e00fc022859d1a7e25d403484a715c5045664b84548173190c05584e71d7e317477c84c9022a02e421b40ab815604bc59f8131800201da097c12f03b202c2097c13101561dfc8ef8c5110ea154461d8077218a009c01f800106b62d445688b03025e366a098c0ab005e08ca055d01d01562d04321824b18ba02c40228b46815700bc75f8c8f0bda003c055845509e502ae75f901d0162323c013803f06262ba40558acf01fe0e1c04f8037147225f4495836704622d1a04fc01b184a027a097c06912e9049e0228b6481fb009c01f883510b6215401b801b043d03ee267859d194502ae31080aa818316740a388f101fa26bc05040ad803600da055c625159d029e28786890cc902863c8812f0f1d015e0f9800e808b015c0228c8f15d9011602286b90142029c1ad8076814f190c60b8dcb01ea1314118824d004e00fc18980b90786) (q (ReplayFast.packedGroup 6 0x34618580b70f562f4c13540bf816e06144d581a28123014408a830b016e1eac0488c3101f9024642e826e80a30c2402280ab024e1eac0d482a3012209bc1cb81c71d1a06440bc854f02d622a40288ca5015305ac0e38049072e1c4411e8733083e204c06b8c7f0a0902461cb80fd06121eac0a582ad01a220b40488e8d02e640340bc409181fa02442d981dd025202442d980bd01721eac416889f009204c4058812f015e06f405480bf01e212ac3ba8e7e81a31eac18482ad02960e5c4138823025e02bc059813100920abc05c809100a203440bc902b02ee10341628bed0a8208b406f8967063211c41a6405180a2038a068c0b9016204bc05e81dd025202a40788775019f163c06740a99052209c3b480d9027a133c11580d1015208d41df42af872e0aba156c3970d161a6405c82ad055f3a340bc84b90bd2178c11e90b907ce035a151c1a90545052e30b81c902963f4c09b42a3816e0c34116828580ae068a137c2d504d702b40d14235892a15320d4c7ab1c2209ac11640098012259a022c7ab0e3606a40228e110459071621983e509b60b7c2338e090f85055615c8070822f2fac26381e2808b1c6c02281a90f56045c10f86bf029f21b443582b91931045e3d581270e3606a4022814f04d6087c0578001022e30c408a88510e0213ec4f68a19126227bc6948919085631944fa87b10f5e04bc05b91170262071416981bf07e63d7c39c82a3079e1c8c0aa80b1050a100467b822504de094c07841c58e020a1c0fd82351179045e38d81a9025e049c38087b1008a087c0a787ab0f5e09ac000828d015e214461880b7038a045c41591a91192319464688f511fa264c5f88425055e0b3c17381310ec608047bf906d1ebe089401290910fde0e3405842af8b7604bc05e80bb0cfa42ac15741c586ae04bc38087b1051a21443d787ab0b320b3c01082e305a624b44a481bf0d36071409882e710f227bc4b589191ebe3c5439383950c6217420e2c69b0b2a02f42cc876304023d7c48d8915123a2fa45f883c7131e3dfc60e906d19ee21e42de822509aa10942af90910df6071405842cf8e020a1c0fd82cf02621d8c1158fc3117a26a2167c28710a20b9c43c89ed12620b3a173c6dd057221aa167cd47079d0a3642885970d0e23c46328983085a10bc290866084d70c3461880b684bf03d40888f4d0179053e38d814f035108e60198c6e83a30b3c8a2803682af25ec49888df02ae09aa022c71b035201140a7ccb3017101162dd8045056a02ea022c71b024e06a40a7804502d9053e0a786b910f9053e0a7816d856a02f20a7c0ad0d0e165c42b87b10f5e1c0409787ab0bda21fc43e9045011a004c2b788130eba097c05b80af148203c43c1813100fa0a3408a81eb089208b2022c0ad0d0e186409388570f621ebc38085ed03ba04bc3f087fb0ff202bc009819702da25d44d0814f1c420114365813109a21d8c0bf875282db02b42ce812710ae04bc63d897b12fe07ac6c985c91fda0c2411680a907aa054c0e884b2829f1c6c05686870c321674093885703521ec438085ed03ba053c3908d991892259c49e86611fda05941168319004d053e05780ad0c3217b40ee89751c4213442ce85f701ea1b2c4d087f90fc21c040978753044a053c08a816d04710a3605685ed03ba25d471084d10d96215c3808687008a2684097828d0fc230d43a9819702fd0a3601a887e84bf1eac61841eb90ae25ec0f585150cc107ae4bd897f1fda0c641964059939e01644e640b583d62bf405b80ad10ea006c5868857111a2c446598165056a154457f8b0502a2120405a8b0122ce2c2a05ac0ad016e22345888cb316061a1c15a848102a22c140f5816517322bfc43a855100362c3442b8afd1426097c3ba87d119f235741f78c990dfa02d42c7814716160d6478f859f15c5097e05b888d16220ad42408151160a059457f887519661544056801b161a215c0f58afd161218540d98f4b15c62b2418382530f06327c13c8d1b141e229a104c0b704be18bc31c820883d702dc50980ad10ea10fc00d8b0d111a2c44659816519360ad4080887f0176154457f86b903d62c1458581970fc20dfc1cf870515c61d9c2cf883917c60c6418d89d505da2fc467741eb811a10fc10686e5021606c41bd837708da07ac1838246841b10fc106419586160dca00cc019051901ae0358194823b215c08e40e58e2203920b2c2b502c90b9632f86b485b7197c35842d98cbe181a16ac65f0d5d0b4632f8d64806f1a0401b42cf8cf200da0b7c16f006d0b36350803685931a9401b42bf8d5200da15ec673006d059e0b380368577147c01b42b98d4e00da15bc529006d0ac62958036810b021401b42ad8b5200da155c43909960c941be8c5b07d901de3b080768143215c05042a5874e32020a6c38902990a6e86288fa820310fc08041b390b206ca0f7c3a108b506560ca81ee853312fc07e42958eee15aa148c53d0b0d04762cb811c80430084221428d87360b3a012c02505c905c621d8cc881cb03940b840a38bda028a0c8c5d90321063e79c818e8517215c36142898d0e352a141d0a101f9061e2d381868503177c10f427fa18e03f213bc6c7017909b655a80aa84cf474407e4265a40e08b2131d205015d09867e880bc84bf46ec05b425da22203c212cd1150155093e88580b88497) (ReplayFast.packedGroup 6 0x119c0e58140829303b407e81f1015e092c000800b013a04bc04f83ef029e10ac38288510d7e13ec4f68931135a055c39c81590141050622c908108a621cc12a90fa827b03b40f2830706fe04cc62780fc8267092c08fc85d033d043e0f2809f01e6011206bc1cb01ad04160878b9b0209043e417871502de0faa082c2932286048c15e867681f71a6c34b83ff03a624e2079c0c500a503b604e838501c302d4065c88b1625027e022809d03ca02440658385013d032e0f2804506fe032c04e80b7061603b407080b881db032c02280ed03ca024407e80ad0d160dfc18380d901e2027405b830b007e09643168597226202ba076c1e5008a068c048c3070121038618380d901c202440d140e1815a006c65981d7007e0ad406fc0e3015d0366023878320aa0b1c13d4045813a15cc02280b681af043c3248986819702740f283070fa21f4c065819f0495032e1bf80b5070a00d40e0409d83ca04542b9809d060e1ddc0658b2904f200bc3e880f8805f0c1c7ed8e3b005d032e4458114813b0964590809d04ba045407c888b165202b465982b5049e09dc27686871481027608a809d1116092a062c2530f060c1c138409d822a15cc0f2804706fe0c1c3c1825304f2327c13d8a0f1c3207dc0f08fdb03821f4417440918fae32d464c80ca806f059c01b406f86620e3c119406d964e015c59d405d88ee1d12010c70b004101161c180b080431c34010401981721a1c2cb80af025e02f40ee81a5017602fc181898311d6038c7f6896709ce172c251817b00b9002e09380af0e0a027410f80ad10ae006402280ab00de02e42cb86870016217467c82b5193202f40ee80bb017e14d418180e3111e139c35689f68017027410f80ad00de02e43438597024e011400c80af0e0a215c05587ab00da1dd4048830701663f6c71d80b70ff6002c0098ba3081602c2048c0ab0eea139c07e80ad01721a1c2cb80af0e0a215c3d58091016e0ad405f80c511d6218c249822d122a1d1c11380d71bf5024605580ad10ae02bc382809109ce005c11682b5018903463ea8f6d207503163d980b90d0e165c057870510ae04bc05e81dd034a02ec05f83031306128c46f80d081231dd405680b90d0e165c0e48049056a02f40ee80bf02520504651406d824e027410f80ad00de011400c80af0e0a215c05587ab01e202443c6806d02621da41b5816c80db1ddc18380b31fb6062c40e8e3b1bea1fec005801319fa01b444081bb036e2e8c416882f0e2203cc062409181e202bc15a80ad017a022c1938d3e80df0114055809d043e12bc3d5803501be1ddc18380b31fb6136406c806f012238ec3fd8215105a20bc4408013037606c40db85ab0af60314070842281bf027410f8035008a02ac09380af0e0a02b442b80190f5604c406f803b21720ad4071c1dd01e202f40ae80fa807720bc3888713056a040410582470075037e0578705015a215c3d58115056a02f42ce811f11e603c447a8093092202c206cd0b90eee0c1c23e873e81a3250c0da40bf8176312201dc03b06f902763d580450156006404e80bf01b2034206dc14f0345036609380af0e0a000443a80b910a2165c35f8687026631944ba81a301660c1c3bb8e11016e11fc116840b085602c408a825f06d902fe05f822d10ea1eac70881a281af0454098837f070e07940588403063e3cac1a780db0fa902fe0938019013a02e40578001026202fc3d580d1829e067a05fc70510a204bc2cb86bf0d0e23c44158c65051a260c217842d05660aa47f6866102b61454289817f117a00b204eccb3033d025611891f681231c4c4cc408385ae0942037c71109621cfa028c2bf02a90076185822d00ae045200cc829104e01140558127025e1eac028806f0172020c1168033061a02dc072801901fa1ed43d98699113e09ac00e8091017a07740f58975147203d45d781a2812305840d1401d874202e431680bb01e205d404e87751ad234da00cc033045a0c3405b83a106320c4c18d80b902420c240978419214a025400e83b1018e08440ea8471052e006446980bd03ba02ec048808505760ae40e840919052208c3438d9312ce238c49e8f190cc6067408240838f5638440418115061602dc02880170345020e3d58e11050901be028804501561eac037808322de02dc1858115012221c41424091808a02ac028806f010645bc05b830b022a10241424083861208b4019830d074202dc81980e9205641d425c840480df014402280ab0f5601bc1168033061a0e8405b819101ca05ac652406f80a245bc05b830b022a011405584df0509014641483091046011405587ab0162014408a8033061602dc2018091017e1a14107808300de034408b406f8f56011405580510066045418580b7012202fc10780830612446c17287ab008a02ac0288033022a0c2c05b8091017e083c0418685080602c4414882300de154c45484c101a3054c06b80bd03ba0342041c2cd059201c410c80ed051e13d40a48082817f01440198115061602dc3d58bd304d6014408a830b016e00cc3d58bd301fa02c441488230d1602fc15a89ab017a07740a980d1894a124205fc051022a00cc18580b70f562f4c0d140918172014408a830b016e00cc3d5809117a603f434c8403016220a4184882301a202fc1a9811702a6035c05e81dd094a0f8206bc2b50345)))) (q (q (ReplayFast.packedGroup 6 0x2f45b68b6316362c1405681651966006c18587f116a23cbc08c821315a6020c5a0401f801a014c01b80650b3a012c022802f02a201fc0b28b990fe2007c76981831759007e0068053006e019403f81650fe22e6405a8cb3009600bc0a880450b3a0934273808301223b4c4bf89cf003d02465aa8b1f15122b5a00fc8392202007c5ab4083812203ca03fc04b005e05440298045001a00dc032859d17062ca45c88b13023e0c2c42b870111e625fc47a89cf23fe20e404880f3021d00be0068053006e01942ce804b043e077409381d7016e04540b28cb310ae0c2c05d802b012200ba032c04b1966310400d87c116be2c4c5c18b8b0d0e047c14d8a4101e62d3a01bc053001a012c056816d025a087c0d08a43165232cc0228b1316be00dc5c88b8b032a1d7c8358c771f1d00de0568cb316be05b45898a430096068410f80370502050c59e8839032a273411b84270371014e006830700960e7c0418b6d001a012c183839f0106087c5c18b8b0ebe048c08f81a100ca167402987f11da6027420c819b1966043450e8b5f04ae32d403f8e3b0f062d3a04ec0650fe216745c5821f060e044c589897f028e328c4e780f5099e20e41b68b4f07221e0c570809108fd020e64d843f1c2e0402029c307000632cc620801b00a62d7c5898b830fee1a1c140843d1746052203fc4190595014e3e08065060e20640298ced209e3bbc41787171c8205c420d829c80cb0e7c204843318e9003644580030156075c6598065015e012c05e80b90b2a000c093885100161f8c0ee80db1c22045c048800c80cb32cc05c800303ae02ac057839f009602f42ca8003024e214400583070fc6301c07881dd0f0609a464c8c7508de1094219825718ca08b471d830d196a287405b400d822a02dc0228851017a02c407f830b01724314069859512fe20ac6ac816312ea23f4076842b0a86003419d82a70105012e18382b5026a012c3e8877705ba3c7c028803901ed01463e88df50a9e1072025ccb3056a012c04880511da600e4032821f17062d3c5af84ad17162eac0c1807f00521fc4089814f00c3165c030407f97222c4c521821f008a2ca441c830b139e33a463d87cb183a35c40fd833d0d0a1a6c8ba81570fe20b4c4bf40659116014402580910072002c0938065015d00e601c80f280cb02e4055809101e2070c3b08e6913363234144814e80a3012c15a800300ca2eac0c1805102ce2c4c5c18b4f16be2e2c34382890b2e1bfc66a8c7b139e20e40228333005244c442d8b3c80a302440a7404b856a21740e4804b00ca3b4c07b87ab196a05dc0288b91043e290c5898b8316be2b845c5839101a61d7c88089cf139a33a43a683b3013a3c043e5833b0b8246a407d4051856a012c03280f70fb20c1c3c18269193201fc028886e81ef0c1c3c182691932014c23f887311ba0bc42a5407f90a6222c03f401f8ebe2c8400f8ad8813b0c440a5407f8096019476982b5016e02e405880f70232046c04e4065860e1e0c1348c991c81012e15a804b043e2c4c5c18b4f16be12b45708b8b030618fc31b87350722034c37f89cf0b361a1409e404b82ce012c4458ed3025e02ac05b80f10172070c0058127016202bc00087611cd2197442880d317f2264c4cd859b0b3213346108c0f191a175c3c8878f00ca076c29c807e8097059c4458ed3015602dc07880b9001602c405787610095059e4458002827b33a43a6814b178a21ca095c409038903de05b821f0172075c08a80b110a60c2c08c401f81a60c2c479882b0816323466d88fd0d2e1a6c2e689cb04060bcc00f80f70255048e0a787d9196a014465f411b873e102421989fd064a2a9447690571be6479c14f40d796aa035c56b410596ae2b6406bc68717c1030e3178166810b2a146d180c3140901c621990568073044401c80d706da05a201cc11b0c9216cc5d2403780e2102401b8039027a0212038c409057e0ae43e7807105260c041038104806f10244388039006e0ac415b879b0586048c82b4189a1c608ca0bdc5971c5d05d62ce835e82c743a43c840df8d7a037a02cc701139e273463d897b12fe238c0b181410b92172c3318661063638840f5849f02f6056423d87b100b21f9c1764117820e103c18f8749196a446c0c4811682df1c043d881ff0e55055e6b8815682db041c46a805082cf080442b85970e0220e41af89cf061e0c446748c7b0f961cb40aa802482bb20e468789cf0d0a1d347f2887282af1f2c0df41558b2e1a4c82c414b8f5632d4395872902ee0bca0a4cbe115c105062cb84a11fa904f60b389bc809f0c3c0274133959a1244597411f8d761afc5b6410f8ed62d3a04bc763015d01562d38173012e090402a40ed834e412206fc6c10475027e3c4800b005a037c143809f1341037e097821d005a05fc4a58fc30eb61da426a404d90ae1e24005812f0f1e01343c840a18172165c42b8789001604bc46488f118ca26c44c1842f0f220284349815e81b7045411c822c813f26b41f1409d861a08b2022c09f008a02b406d404583ca027c02280f301da043c08f80fd000607c40f98857013a02dc18580de823f03b408781e5008a027c04e80b706162134099802f860e006c13c802f0eee1e0c0eb80de821f0ad4076810f0006068a087c24b021e04f408f80ed01fa08b40f28307013e01141bf814908de) (q (ReplayFast.packedGroup 6 0xdc056801b0b2e002c006802d081623ac0588993112e04c400480f2805b0004002801b001a002c07e8227045a0fd443389e502c2069200ec0011c6e0004136888d00020014017804b175600b45a686130ed62e2437f8037003a0184056404b8002012c022837f005a01bc1c88783060e00dc21f87ff11da3b0c524888d15bd012e0008e37005f0004136802d005e02ec01fc2b5006d00be0028001006e02b400d85971da600bc4bf809904c500be000830b005e089c07c40378002068a017c001061a0992016c001016a068a011c005067627a44334021800203f4056801b0b2e1a4400582a0803b20a4199833519110036186801c80130c1c1db80d8800b00fc000ccb30001000e189823120da2f9467780810fca0ce419f829703f2096a000c00119f60084001802101720004004800d024e075c00280ad18620ad40b2859710ae32d40ee80bb1bc600aa002c02103ae049c055821f10a2008405c800d0262002408a812f0002048c00286870b2e1afc019822d01b623c446487eb0fd2260c08e88df02be1984331851502b6056401680230452077a010c001083200240068123188200143f8802110ea041c61882b519f21a1465a81510aa2378c744802f006e2bc457a8ae715da2b1c38080438d763d2a01bc00d001200040918c41000a008415a841919f2041c34288750aa230c465a8de31d1200bc0a887f1006e0c4c00f4037966604cc6cf853a805f05443f88a1715ca2c8c58f8b19162a2c6c27680590a750086006802111162bea010c001001200840028c410246222c5948b5f17222cf41c485970626167c5c54021839200545d540059882045a000ccb3000a000400181268003000401080ad10ae107400280b700120454185800d056a1f4467c8c99083602bc2a980510e0a1dd40714001800a000c002821f016e002408a830b005e08b409186bf000100be01087d11c21008600280b9016e00340988009022a04bc0558021015a1a1c2cb802f010a051405780bd03ba08b442d807c805f02b400280ab016e002408a800d0262002c09381d710ae025c2d74021800a000c002821f015602e405b8009022a00340988127222e02ba002ccb3000a1f447088123006e003401080bb04120ad4017402181c2001401b87d11c221fc40048b99024601140068043056a107467c817b0d0a0fbc64c841b0a6a154c02580510eba1dd441c89cf139a1d344bf91f1226e3c1c19d90f5019200845a440518e7e086c3a3404b966e2b9c2cf8b348087012c00240118fca10a402140059966048c0048045001a00140a8817b0022059400d8b990fe2007e77a8ed317590046002817b02a20024022800d10ba047c4458b8316da290c5948b1315f609245af80510a760c2c10086870f82273c4e68d0f054a322c00f8ce918f61d3447184a11c8e127c0c080a50782004440f8198800b0ad4002888b044100160048045056a01943c4800d1dea217441c89cf19d231ec3a6800511162e0c5948b1315f62d7c5c5830b02aa050444b8f0506a101960068ef5111601465c18b9116262bec0618b5e8013002418e839700a205b40838c310842155c16d40518832261474681ae801332cc0288009024602e43438065017a167405b87d11c2208b41868037024e1fc400680af0e0a038c08c80bf0eea02c424983a103da1cfa032ccb300a200240918161043e1afc05b87d11c2208b418680370003049c05780010e0a0282028c0e1001212bc0048051006e1f447088123001a00bc21f841d19f200ec64c855300f20b444e4405182c2032c0048cb300a1014e2d185a5052e09cc10b80df014d01460b0804b806e1f447088123001a00ba01bc00d066e19545088c98805f01bc4458b9115f6044c5af8b8b044200a62cb859e80130034004802f02c2012c01b8409086627f419280710052048c6598df30392062468c846b060a0a7c704908b05b201ac8ba87ab1dea20e44e78ce90196222c5c18fbd15f5012e1e48037996600bc0b08009001a048c065806f11162e0c57d8249167a044c5af822110b61a1c2cb853b139e31ec3a690090e5e245c0aa8f5d1e0e0092017c02f006e102421989fd064a01c409583a1040a37cc1be8d1908d607a43e14037824600bc0048151001a1fc401b843f211e32cc51a80b5020205ec3f087f900de065c7698ef503de20e406b8105139e27544e6824512fe2fc4471919d09160c44889906d0ad205fa01bc00d0fe205444458b8316da2e4458981ab15f6044c0ba402f801232cc00d87c102460f2400fc17b02a200344458b8316da290c58981ab16be2bec1248b3d02261aec10086870a76057442d8c8b139e273424f80d5019a25ec2e1872f11c60ecc1704009801a04c400180b70156002c09381d70012087c0b08c9b017a007c01740098006049c42881230d7e00dc025822d13fa00a46598153016202e481086870011012e2f686bf0006002c0068131061a049c42880af0002225c4c983c71842303c4758879045e0a2c2d285a3085e027a01bc1230006049c42880bd006e08b44fe83251966054c05c812b0d0e0e8447280b10976260a01bc123017a167400681310006049c00591a9005f264c44b80ae803f10fc43f857d015a17b42ce8101021646a40db82ab0459003600687d10eee3c7c183805104d2326467c400d801a012c0298135003e) (ReplayFast.packedGroup 6 0xc4c03b401f8d2a008a00ec007096e03a43278faf0bd605cc0b58f390641000e0318baf000e03a41b78fce80032234038803700720004001806a802b001c00d80830e0a02b40318baf02c2089407a806501ce22ba001c6390eca02b441c89cd11c634fc15a80648003001c00d808300e202b400a807d01f6000c0598047009200440408313003a00043e38064803b00a403c4011800e02cc0b0801d0021000e038801501f601f400d80830e0a023c05680610ebe44044e789d5139a33a46058bf11776007c023816f004202040d98da106262f942d285a30fc2109471380028043001c1cb806307be091c23b80211b7d007e00380fb0036020c05683071006007c04080cb00860c4c086889b00ca270420b81cf035a164c2cb8e830c1e190403c4015800e00f400a8047175e058464d876701ea03740468c4300bd00b6003839b08a1008e1fc804a8043001c18e8397087e018c301822507be43dc3f0854702c203ba00fc783193d003e0038baf087e0e5c18e88031136003c04380550272079a00ec007063a0e5c74681790972049400c90b90b1e02a2008c775003204a402480cf000e00640248775072e40ac0bc90cd00621c44255850b09d6004439f4019800e0e5c3ba831d01ca0342008c80f011100361988007800e011401b801b00ae02d4056801100de01fc00680af024e002c116868b0e0a0fd40b0804b017a00644f24011800e01141bf843f0036015c00840198b3a0272008c3070ffe11b4064818d01b64624007c30702c2326c13c8e010dc900063ba8641030e12dc05181930a16163c0004007806e02d4003800f007e0044056807f0d1602f42ce801b0016049c00681150e3602bc38289c101c602744ba877513062794248808b0202012c058851102a60fbc1fa83fb019a006453284b70c9e01ea008c03f001e00dc05a801b015a001c0a8801102f6223403280790102020c18586870d763cd403e807100ca1aec040808f0e0a167c04880a7008e039c2128777060e0edc07980c51c32036a008c03f02a200dc056888d00ca1aec0388037016a003c040830b015a00fc032859d0036020c00387051382167c01780911246011c41c80e70e9e07f406b400f806e02d400d80ad06ae015c007803f02f6004403f812f017a0034093800b045a02e403483f50d2225d44c58067009627944ef8c9b12d6027449e86b90176366438280851d3e38847ae80e109d21bdc37d4011806e02b4007803f02f610fc00d8057016a001c44680710072034c041830d0e0a02642cf8975008e0c1c1cf846708da0104064818d01ea3b3414a400f806e006c02b80b5015a0ad4007807f015e02f40068127001608b42ce870507ea026c4ef868b0095003e0038037016a0ad400d8057015a2234038803900ca020c186859d0e0a00bc05680650b3a01c400d80830e0a02744c1809912ea015c01c808f087e0544076859f10721aec1fe8c2f11be003c023874b01ea01f41cf80c11d9a0422007c3a10eea024c007818f129900267a080a0800f002405b801d006e006c00681d7024e002c01a807f015a1a2c055801f000e02f42ce80a1013e00b44d8896113be0404025815307de0fd401080cc800f1d7400d800d024e002c03f80ad0d1604bc003822d015e0fd404b8761009604c407889e513ce277c0088919013a26c449e80b1184e16941458e250099007e00d800d03ae049c005807f015a1a2c055801f017a1674050809f005a2fa44d8896113be1cac3e5808b0202012c0fd8153004e0fbc010c3e910fe09f43f08050803f006c006800b015a01fc09785a7000e08b41fa80230096031c4f288931232008439484930c8a016405886411c4a007c078404d840607ec02987e70099007e4498d7d0e561ca40e681fb092e0be4027809c800b001400f4053800a014a071c00501c500660028018817f001405f4101800a2392000c00105c903f6002916681f700041414077800a01da015c0050055022e000808a80bf000402f404180020102060c005018103e6002814681ef00140ec40ed800209d2073c00120e1038600282e081bf00148b240dd800209fa06dc00103810366000873a81af000414c40d5800a0c0a069c00104cd03360008264819700048f440c9800242ea061c001033d029e002832a814b00147f640a1800a232204fc00511e5027600288f0813700144754099800a25fa048c0051945023e0008a3e810b0014331408380022e3a040c001164d01fe00080fc80fb000456f407980022d72038c001171101b60008b9680d700045a6406580022daa030c00117010146002879080970014433404780022be201cc00116750026004800104d900463208307008e0edc12980e70276012a004c00104c6000437f875f006e02d400e801b00a209944468b8f007224044d089cf2202185c14181510c7218f40b085a7169a03e47c7800915f217946d08011011d00e60008037016a014403082648013002401c4061800a000405686ff016a0c344bf859d056a098202cc5e30bce1a14063802280a3000405682b5044e026a025c2c1047e0372021c001000a167439d804315bd00be0028001171e273c4e6897f23520c2c036402d800a075c00688ea80430fec1019010803b007405c80ab005a03c43168037004202ba016c01d0172000400280fd0d3202dc05580af0dfe))) (q (q (ReplayFast.packedGroup 5 0x16743828a0901c6248c00e80950161001e018800c80070014000803f017a02ac05780370036049c38280ad03ba1a2c00180b90176001c09887630012015c00b8043022a02c40a9803907c100260008005005e077405e800b024e02b41168009006200d400980f512ee2792003c005000200dc056868b007e006c00580af000601d405d81dd017a16740938705002a00f4020802a800700140008037015a1a2c01f81dd017a167405580af0036049c382800702621d8c00181150012005c02180b1026e054c6cd8327020100260028001015a1a2c05e859d001600cc04e8009130607fc0fc8101004e022a001c001015e02ac00381310ec600fc0ee80bd006e006c09380ad006a000c01080f5026e269c47a8e9e800f000401f81dd006e02b405e859d015e006c0938705002a003c0038033005600f4071403992ea25ec052402f800204ba002c07f0003001444680710ece00040234019811a4652000c0190072000200cc0051dea000400a8019110e13bc0024019800a01843af8070800b000401b8439009e010c01180050032009400d82b5005e061402680290076344c24481e2805f00dc00d80010872013c0218005003200b66f98023004a11ac68c83051c0e078c014802d1b050016029888d00e2015406c808300c2006403e808f0002008c02c805708720ad4040802f00a20194023859d0c5603fc1188005029a14ec8188315062e1f9c4e682ed11c60da202cc88d111601b2029c88d015a014a02ac88d0036014e061806c800f01cc0034051821a001a027c523000d013619080068093018c00340458166001a00bc017000d010e4d580068083200c003403d807a001a01dc223000d00e66fc8006806b2ebc0034031872e001a016c0eb000d00a61a98006804b0c7c00340238806001a00cc0070002005c01b4015800e0c1c20189ab0872457a009c6910b2e007c02583ef07ee005418d83190026009477f8982802b001c004809b03ea259c8d3835480270fdc18d8319078a085c333400d800e018c21f831d1d1a05e409284b900760172000c001002600344468028801b004c01b8001001a22340238031005a054400c806b0ee20054038400d800e04840098037015a0004446808f007201840188baf000603d4088807902f6034c0328687185e1aec4ba8c7b0b921264006801b1da5000e00180068027001c05980130002008c446802e8047001c0098037015a00f415a888d0072018403880650102008c0354013800e00dc4018037000e0c741218cd3041a004a018c04707120202017c081071601f2014c047072601f2006c00d18f625ec04c8a79014a0c6c18c805a8047) (ReplayFast.packedGroup 2 0x311c06f80bf013a03e406a89df1312134c14889830206007c02586fb023a04fa004c001007e001c05d8037015a02f42ce81dd0006011409880af0036049c3828011009203c4112817c800f000401b803f0032000c02281310036049c0578007022a00240198017008610e4016804e801302b40028001017a)) (q (ReplayFast.packedGroup 1 0x2b401f8019000e00240028025002e008c0218439009e06140f18028800b0004002802f022a02ec05c80bd0b3a077434580af0e0a08b401980f701fa) (ReplayFast.packedGroup 0 0x80030e3600dc00d800b024e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2447587 : (runProg 6 (evenMask 217) (s2447587,get4 s2447587 0) p2447587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h48 h58 h59 h64 h96 h112 h115 h120 h122 h123 h125
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2447587 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2858 u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z860,Z3898,Z860,Z860⟩,(R Z1507 u32 32),Z2201⟩,⟨⟨(R u71 Z303 71),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1013,Z3974,Z1013,Z1013⟩,(R u65 Z1673 65),(R Z2327 u125 125)⟩,⟨⟨Z490,Z3509,Z490,Z490⟩,⟨(R u96 Z1200 96),Z4051,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1846,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z653 6),Z3735,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1377,Z4151,Z1377,Z1377⟩,Z2011,(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2924 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z896,Z3916,Z896,Z896⟩,Z1526,(R u48 Z2228 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3325,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1054 u69 69),Z3992,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1710,Z2360⟩,⟨⟨Z527,Z3572,Z527,Z527⟩,⟨(R u121 Z1251 121),(R Z4071 u115 115),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1884,Z2553⟩,⟨⟨(R u7 Z701 7),Z3786,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1407 96),(R u57 Z2080 57),(R Z2747 u125 125)⟩⟩,⟨⟨⟨Z161,(R (R (R Z3101 u122 122) u123 123) u128 128),Z161,Z161⟩,⟨Z926,Z3936,Z926,Z926⟩,(R u96 Z1569 96),Z2251⟩,⟨⟨(R u65 Z411 65),Z3380,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1097 70),Z4012,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1744,(R u48 Z2386 48)⟩,⟨⟨Z566,Z3633,Z566,Z566⟩,⟨(R Z1295 u58 58),Z4103,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1924 6),(R Z2589 u122 122)⟩,⟨⟨Z739,Z3835,Z739,Z739⟩,Z1428,Z2122,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u64 Z3172 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z976,Z3952,Z976,Z976⟩,(R u96 Z1624 96),Z2297⟩,⟨⟨Z454,Z3439,Z454,Z454⟩,⟨(R u71 Z1142 71),Z4031,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1795 u115 115),Z2427⟩,⟨⟨Z609,Z3675,Z609,Z609⟩,⟨Z1339,Z4123,Z1339,Z1339⟩,(R u7 Z1971 7),Z2650⟩,⟨⟨(R u65 Z821 65),Z3874,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1468,Z2161,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2892 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,Z3902,Z873,Z873⟩,(R u96 Z1511 96),Z2211⟩,⟨⟨(R u71 Z311 71),(R u64 (R u48 Z3267 48) 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),Z3978,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1681 65),(R u48 Z2331 48)⟩,⟨⟨Z503,Z3519,Z503,Z503⟩,⟨Z1216,Z4056,Z1216,Z1216⟩,Z1850,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z668 70),Z3758,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1384,(R Z4156 u115 115),Z1384,Z1384⟩,Z2038,Z2700⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z900,Z3920,Z900,Z900⟩,Z1546,Z2232⟩,⟨⟨(R u1 Z376 1),Z3335,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1067 6),Z3996,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1721,Z2365⟩,⟨⟨Z537,Z3578,Z537,Z537⟩,⟨(R u121 Z1258 121),Z4076,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1892,(R Z2562 u58 58)⟩,⟨⟨Z709,Z3792,Z709,Z709⟩,Z1411,(R u121 Z2096 121),(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z188,(R u57 Z3106 57),Z188,Z188⟩,⟨(R Z949 u115 115),Z3940,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1573,Z2258⟩,⟨⟨Z424,Z3386,Z424,Z424⟩,⟨(R u70 Z1103 70),Z4016,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1749,(R u48 Z2390 48)⟩,⟨⟨Z575,Z3644,Z575,Z575⟩,⟨Z1307,Z4108,Z1307,Z1307⟩,(R u70 Z1940 70),Z2598⟩,⟨⟨(R u96 Z768 96),Z3841,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1444,(R Z2138 u58 58),Z2785⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3204,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z984,Z3958,Z984,Z984⟩,(R (R u96 Z1636 96) u128 128),Z2302⟩,⟨⟨Z463,Z3446,Z463,Z463⟩,⟨(R u71 Z1150 71),Z4036,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1800,(R Z2432 u112 112)⟩,⟨⟨Z618,Z3708,Z618,Z618⟩,⟨(R Z1347 u59 59),Z4129,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1978 7),Z2657⟩,⟨⟨(R u65 Z830 65),Z3880,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1478 u125 125),(R Z2168 u122 122),Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2904 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z880,Z3906,Z880,Z880⟩,Z1516,(R Z2220 u123 123)⟩,⟨⟨Z315,Z3317,Z315,Z315⟩,⟨Z1037,Z3982,Z1037,Z1037⟩,Z1687,Z2335⟩,⟨⟨Z510,Z3546,Z510,Z510⟩,⟨(R u57 Z1226 57),Z4061,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1860,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z676 70),Z3763,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1391,Z4161,Z1391,Z1391⟩,(R Z2059 u112 112),Z2722⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z2944 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,Z3926,Z907,Z907⟩,Z1552,(R u48 Z2236 48)⟩,⟨⟨(R u1 Z385 1),Z3351,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1074 6),Z4002,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1727,(R Z2377 u112 112)⟩,⟨⟨Z554,Z3591,Z554,Z554⟩,⟨Z1269,Z4081,Z1269,Z1269⟩,(R Z1902 u69 69),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z721 71),Z3806,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1415,(R u121 Z2104 121),Z2760⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z3116 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z954,Z3944,Z954,Z954⟩,Z1579,Z2265⟩,⟨⟨Z434,Z3422,Z434,Z434⟩,⟨(R u7 Z1118 7),Z4021,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1760,Z2399⟩,⟨⟨Z579,Z3653,Z579,Z579⟩,⟨(R Z1319 u122 122),Z4113,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1947 70),(R Z2615 u59 59)⟩,⟨⟨Z792,Z3860,Z792,Z792⟩,Z1451,(R Z2143 u58 58),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3209 u122 122) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z3962,Z998,Z998⟩,Z1640,Z2307⟩,⟨⟨Z472,Z3479,Z472,Z472⟩,⟨(R u71 Z1156 71),Z4041,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1824,(R u64 (R u48 Z2445 48) 64)⟩,⟨⟨(R Z627 u69 69),Z3715,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1360,(R Z4134 u115 115),Z1360,Z1360⟩,(R u71 Z1994 71),Z2667⟩,⟨⟨(R u65 Z837 65),Z3884,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1486,Z2183,(R Z2830 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R u120 Z2909 120) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z889,Z3910,Z889,Z889⟩,(R u96 Z1520 96),(R u48 Z2224 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3321,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1045,Z3986,Z1045,Z1045⟩,Z1701,(R u48 Z2341 48)⟩,⟨⟨Z521,Z3566,Z521,Z521⟩,⟨(R u57 Z1234 57),Z4066,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1875 u5 5),(R Z2537 u115 115)⟩,⟨⟨(R u7 Z691 7),Z3780,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1403,(R u57 Z2072 57),Z2732⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3076 u58 58) u59 59),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,Z3930,Z919,Z919⟩,(R u96 Z1564 96),(R u48 Z2240 48)⟩,⟨⟨(R u65 Z403 65),Z3373,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1089 70),Z4006,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1736,Z2382⟩,⟨⟨Z560,Z3602,Z560,Z560⟩,⟨(R Z1291 u58 58),Z4087,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1914 6),Z2573⟩,⟨⟨(R u71 Z729 71),Z3821,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1419 96),Z2112,Z2771⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u57 Z3123 57),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z972,Z3948,Z972,Z972⟩,(R u96 Z1616 96),(R Z2272 u112 112)⟩,⟨⟨Z446,Z3432,Z446,Z446⟩,⟨(R u7 Z1127 7),(R Z4026 u115 115),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1773,Z2421⟩,⟨⟨Z596,Z3661,Z596,Z596⟩,⟨Z1328,Z4118,Z1328,Z1328⟩,Z1952,(R Z2619 u59 59)⟩,⟨⟨(R u1 Z802 1),Z3864,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1457,Z2148,(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3237 u59 59),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1002,(R Z3968 u115 115),Z1002,Z1002⟩,(R u1 Z1650 1),(R Z2323 u125 125)⟩,⟨⟨Z478,Z3500,Z478,Z478⟩,⟨(R u96 Z1191 96),Z4046,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1833,(R u64 (R u48 Z2455 48) 64)⟩,⟨⟨(R u6 Z635 6),Z3721,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1372 u123 123),Z4139,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u71 Z2002 71),Z2687⟩,⟨⟨Z849,Z3890,Z849,Z849⟩,Z1491,(R Z2194 u59 59),(R u120 Z2840 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2886 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z863,Z3899,Z863,Z863⟩,(R u96 Z1508 96),Z2203⟩,⟨⟨(R u71 Z308 71),(R (R Z3261 u125 125) u128 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1017,Z3975,Z1017,Z1017⟩,(R u65 Z1675 65),(R Z2328 u125 125)⟩,⟨⟨Z493,Z3512,Z493,Z493⟩,⟨(R u120 Z1202 120),Z4052,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1847,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z661 70),Z3737,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1378,Z4152,Z1378,Z1378⟩,(R u48 Z2016 48),(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2925 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z897,Z3917,Z897,Z897⟩,Z1532,(R u48 Z2229 48)⟩,⟨⟨Z368,Z3327,Z368,Z368⟩,⟨(R Z1056 u69 69),Z3993,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1716,Z2361⟩,⟨⟨Z529,Z3574,Z529,Z529⟩,⟨(R u121 Z1252 121),Z4072,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1886,Z2554⟩,⟨⟨(R u7 Z703 7),Z3787,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1408 96),(R u57 Z2081 57),(R Z2748 u125 125)⟩⟩,⟨⟨⟨Z163,(R (R Z3102 u122 122) u123 123),Z163,Z163⟩,⟨Z929,Z3937,Z929,Z929⟩,(R u96 Z1570 96),Z2252⟩,⟨⟨(R u65 Z412 65),Z3382,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1099 70),Z4013,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1745,(R u48 Z2387 48)⟩,⟨⟨Z567,Z3635,Z567,Z567⟩,⟨Z1297,Z4104,Z1297,Z1297⟩,Z1926,(R Z2591 u122 122)⟩,⟨⟨(R u48 Z746 48),Z3837,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1431,Z2126,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u64 Z3173 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z977,Z3955,Z977,Z977⟩,(R u96 Z1627 96),Z2299⟩,⟨⟨Z457,Z3441,Z457,Z457⟩,⟨(R u71 Z1144 71),Z4032,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1796 u115 115),(R Z2429 u112 112)⟩,⟨⟨Z610,Z3689,Z610,Z610⟩,⟨(R Z1344 u59 59),Z4125,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1974 7),Z2651⟩,⟨⟨(R u65 Z824 65),Z3875,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1471,(R Z2164 u122 122),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2897 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,Z3903,Z875,Z875⟩,Z1512,Z2214⟩,⟨⟨(R u71 Z312 71),(R u64 (R u48 Z3270 48) 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z3979,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1682 65),(R u48 Z2332 48)⟩,⟨⟨Z504,Z3522,Z504,Z504⟩,⟨(R u57 Z1220 57),(R Z4057 u115 115),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1851,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z670 70),Z3759,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1385,(R Z4157 u115 115),Z1385,Z1385⟩,(R u120 Z2040 120),Z2702⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,Z3921,Z902,Z902⟩,Z1547,Z2233⟩,⟨⟨(R u1 Z377 1),Z3337,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1069 6),Z3997,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1722,Z2372⟩,⟨⟨Z551,Z3579,Z551,Z551⟩,⟨(R u121 Z1260 121),Z4078,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1895,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z714 71),Z3801,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1412 96),(R u121 Z2098 121),Z2753⟩⟩,⟨⟨⟨Z189,(R u57 Z3110 57),Z189,Z189⟩,⟨(R Z950 u115 115),Z3941,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1575,Z2259⟩,⟨⟨Z425,Z3412,Z425,Z425⟩,⟨Z1105,Z4017,Z1105,Z1105⟩,Z1751,Z2393⟩,⟨⟨Z576,Z3645,Z576,Z576⟩,⟨Z1312,Z4110,Z1312,Z1312⟩,(R u70 Z1941 70),Z2600⟩,⟨⟨(R u96 Z771 96),Z3854,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1445,(R Z2140 u58 58),Z2786⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z3959,Z986,Z986⟩,(R (R u96 Z1637 96) u128 128),Z2303⟩,⟨⟨Z466,Z3463,Z466,Z466⟩,⟨(R u71 Z1152 71),Z4037,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1803,(R Z2433 u112 112)⟩,⟨⟨Z619,Z3710,Z619,Z619⟩,⟨(R Z1348 u59 59),Z4130,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1988 71),Z2661⟩,⟨⟨(R u65 Z832 65),Z3881,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1479 u125 125),(R Z2169 u122 122),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u120 Z2906 120) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z3907,Z882,Z882⟩,Z1517,(R Z2221 u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3318,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1039,Z3983,Z1039,Z1039⟩,Z1693,Z2336⟩,⟨⟨Z512,Z3550,Z512,Z512⟩,⟨(R u57 Z1229 57),Z4062,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1866,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z677 70),Z3775,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1395,Z4165,Z1395,Z1395⟩,Z2064,Z2726⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,(R Z3927 u115 115),Z909,Z909⟩,(R u96 Z1561 96),Z2237⟩,⟨⟨(R u65 Z396 65),Z3352,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),(R Z4003 u115 115),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1730,(R Z2378 u112 112)⟩,⟨⟨Z555,Z3593,Z555,Z555⟩,⟨Z1271,Z4083,Z1271,Z1271⟩,(R Z1904 u69 69),Z2568⟩,⟨⟨(R u71 Z723 71),Z3808,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1416,(R u121 Z2106 121),Z2761⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z3117 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z958,Z3945,Z958,Z958⟩,Z1586,Z2269⟩,⟨⟨Z437,Z3424,Z437,Z437⟩,⟨(R u7 Z1120 7),Z4022,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1763,Z2401⟩,⟨⟨Z580,Z3656,Z580,Z580⟩,⟨(R Z1320 u122 122),Z4114,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1949 70),(R Z2616 u59 59)⟩,⟨⟨(R u1 Z795 1),Z3861,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1454,Z2144,(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3210 u122 122) u128 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z999,Z3965,Z999,Z999⟩,(R u1 Z1644 1),Z2311⟩,⟨⟨Z473,Z3483,Z473,Z473⟩,⟨Z1158,(R Z4042 u115 115),Z1158,Z1158⟩,Z1825,(R u64 (R u48 Z2449 48) 64)⟩,⟨⟨(R Z628 u69 69),Z3716,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1365,Z4135,Z1365,Z1365⟩,(R u71 Z1997 71),(R u120 Z2684 120)⟩,⟨⟨Z840,Z3885,Z840,Z840⟩,Z1487,Z2185,(R u120 Z2834 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u120 Z2910 120) u128 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,Z3911,Z892,Z892⟩,(R u96 Z1522 96),Z2225⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3322,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1048,Z3987,Z1048,Z1048⟩,Z1704,(R u48 Z2342 48)⟩,⟨⟨Z522,Z3568,Z522,Z522⟩,⟨(R u57 Z1235 57),Z4067,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1880,Z2541⟩,⟨⟨(R u7 Z694 7),Z3782,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1404,(R u57 Z2074 57),Z2736⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3098,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,Z3933,Z921,Z921⟩,(R u96 Z1565 96),(R u48 Z2241 48)⟩,⟨⟨(R u65 Z405 65),Z3375,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),Z4009,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1741,(R u48 Z2383 48)⟩,⟨⟨Z563,Z3613,Z563,Z563⟩,⟨(R Z1292 u58 58),Z4088,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1915 6),Z2579⟩,⟨⟨(R u71 Z730 71),Z3823,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1420 96),Z2117,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z3124 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z973,Z3949,Z973,Z973⟩,(R u96 Z1618 96),(R Z2274 u112 112)⟩,⟨⟨Z450,Z3433,Z450,Z450⟩,⟨(R u7 Z1129 7),Z4027,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1774,Z2422⟩,⟨⟨Z599,Z3663,Z599,Z599⟩,⟨Z1330,Z4120,Z1330,Z1330⟩,Z1958,(R Z2620 u59 59)⟩,⟨⟨(R u1 Z804 1),Z3866,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1460,Z2154,Z2796⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3257,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1003,Z3969,Z1003,Z1003⟩,(R u1 Z1653 1),Z2324⟩,⟨⟨Z480,Z3501,Z480,Z480⟩,⟨(R u96 Z1194 96),Z4047,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1836,(R u48 Z2457 48)⟩,⟨⟨(R u6 Z638 6),Z3722,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1373 u123 123),(R Z4147 u115 115),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z2003 71),Z2688⟩,⟨⟨Z854,Z3895,Z854,Z854⟩,Z1499,(R Z2195 u59 59),(R u120 Z2841 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z2889 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z866,Z3900,Z866,Z866⟩,(R u96 Z1509 96),Z2205⟩,⟨⟨(R u71 Z309 71),(R (R Z3263 u123 123) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1019,Z3976,Z1019,Z1019⟩,(R u65 Z1676 65),Z2329⟩,⟨⟨Z495,Z3514,Z495,Z495⟩,⟨(R u120 (R u96 Z1204 96) 120),Z4053,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,Z1848,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z664 70),Z3739,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1379,(R Z4153 u115 115),Z1379,Z1379⟩,(R u48 Z2022 48),Z2693⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2926 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3918,Z898,Z898⟩,Z1534,(R u48 Z2230 48)⟩,⟨⟨(R u1 Z370 1),Z3331,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z3994,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1718,Z2362⟩,⟨⟨Z533,Z3575,Z533,Z533⟩,⟨(R u121 Z1255 121),Z4074,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1889,Z2557⟩,⟨⟨(R u7 Z704 7),Z3789,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1409,(R u57 Z2083 57),(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z164,(R (R Z3103 u123 123) u128 128),Z164,Z164⟩,⟨Z935,Z3938,Z935,Z935⟩,Z1571,Z2253⟩,⟨⟨Z417,Z3384,Z417,Z417⟩,⟨(R u70 Z1100 70),Z4014,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1746,(R u48 Z2388 48)⟩,⟨⟨Z569,Z3641,Z569,Z569⟩,⟨Z1301,Z4106,Z1301,Z1301⟩,(R u70 Z1935 70),(R Z2592 u122 122)⟩,⟨⟨(R u48 Z752 48),Z3839,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1434,Z2132,(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3178,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z978,Z3956,Z978,Z978⟩,(R u96 Z1634 96),Z2300⟩,⟨⟨Z459,Z3443,Z459,Z459⟩,⟨(R u71 Z1146 71),Z4033,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1798 u115 115),(R Z2430 u112 112)⟩,⟨⟨Z612,Z3690,Z612,Z612⟩,⟨(R Z1345 u59 59),(R Z4126 u115 115),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1976 7),Z2655⟩,⟨⟨(R u65 Z826 65),Z3876,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1476 u125 125),(R Z2166 u122 122),Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2898 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z876,Z3904,Z876,Z876⟩,Z1513,(R Z2217 u123 123)⟩,⟨⟨(R u71 Z313 71),(R u64 (R u48 Z3276 48) 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1034,Z3980,Z1034,Z1034⟩,(R u65 Z1684 65),(R u48 Z2333 48)⟩,⟨⟨Z506,Z3524,Z506,Z506⟩,⟨(R u57 Z1223 57),Z4058,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1852,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z673 70),Z3760,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1389,Z4159,Z1389,Z1389⟩,(R u120 Z2043 120),Z2703⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z2942 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z903,Z3922,Z903,Z903⟩,Z1549,(R u48 Z2234 48)⟩,⟨⟨(R u1 Z379 1),Z3339,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z3998,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1724,Z2374⟩,⟨⟨Z552,Z3582,Z552,Z552⟩,⟨(R u121 Z1261 121),Z4079,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1900 u69 69),(R Z2565 u58 58)⟩,⟨⟨(R u71 Z717 71),Z3803,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1413 96),(R u121 Z2100 121),Z2758⟩⟩,⟨⟨⟨Z190,(R u57 Z3111 57),Z190,Z190⟩,⟨Z951,Z3942,Z951,Z951⟩,Z1576,Z2263⟩,⟨⟨Z431,Z3415,Z431,Z431⟩,⟨Z1110,Z4018,Z1110,Z1110⟩,Z1752,Z2394⟩,⟨⟨Z577,Z3651,Z577,Z577⟩,⟨(R Z1317 u122 122),Z4111,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1944 70),Z2601⟩,⟨⟨(R u96 Z777 96),Z3858,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1448,(R Z2141 u58 58),Z2787⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z988,Z3960,Z988,Z988⟩,(R (R u96 Z1638 96) u128 128),Z2304⟩,⟨⟨Z468,Z3469,Z468,Z468⟩,⟨(R u71 Z1153 71),Z4038,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1820,(R u64 (R u48 Z2438 48) 64)⟩,⟨⟨Z622,Z3712,Z622,Z622⟩,⟨Z1349,Z4131,Z1349,Z1349⟩,(R u71 Z1991 71),Z2662⟩,⟨⟨(R u65 Z834 65),Z3882,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1480 u125 125),Z2170,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u120 Z2907 120) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z3908,Z884,Z884⟩,(R u96 Z1518 96),(R Z2222 u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3319,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1041,Z3984,Z1041,Z1041⟩,Z1695,Z2339⟩,⟨⟨Z516,Z3563,Z516,Z516⟩,⟨(R u57 Z1231 57),Z4063,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1869,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z679 70),Z3776,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1400 u32 32),Z4166,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u57 Z2067 57),Z2729⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3052,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z913,(R Z3928 u115 115),Z913,Z913⟩,(R u96 Z1562 96),Z2238⟩,⟨⟨(R u65 Z399 65),Z3353,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),(R Z4004 u115 115),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1731,(R Z2379 u112 112)⟩,⟨⟨Z557,Z3596,Z557,Z557⟩,⟨Z1272,(R Z4084 u115 115),Z1272,Z1272⟩,Z1905,Z2570⟩,⟨⟨(R u71 Z726 71),Z3813,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1417,(R u121 Z2107 121),Z2762⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u57 Z3118 57),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z959,Z3946,Z959,Z959⟩,(R u96 Z1614 96),(R Z2270 u112 112)⟩,⟨⟨Z440,Z3425,Z440,Z440⟩,⟨(R u7 Z1122 7),Z4023,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1768,Z2419⟩,⟨⟨Z583,Z3658,Z583,Z583⟩,⟨(R Z1321 u122 122),Z4116,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1950 70),Z2617⟩,⟨⟨(R u1 Z798 1),Z3862,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1455,Z2145,(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3211,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1000,Z3966,Z1000,Z1000⟩,(R u1 Z1647 1),Z2315⟩,⟨⟨Z474,Z3486,Z474,Z474⟩,⟨Z1163,Z4043,Z1163,Z1163⟩,Z1828,(R u48 Z2450 48)⟩,⟨⟨(R Z631 u69 69),Z3718,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1370 u123 123),Z4137,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u71 Z1999 71),(R u120 Z2685 120)⟩,⟨⟨Z845,Z3886,Z845,Z845⟩,Z1488,(R Z2191 u59 59),(R u120 Z2835 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R u120 Z2911 120) u128 128),Z35,Z35⟩,⟨Z894,Z3912,Z894,Z894⟩,(R u96 Z1523 96),Z2226⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3323,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1051 u69 69),Z3988,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1705,(R u48 Z2345 48)⟩,⟨⟨Z525,Z3569,Z525,Z525⟩,⟨(R u121 Z1246 121),Z4068,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1881,Z2547⟩,⟨⟨(R u7 Z697 7),Z3783,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1405,(R u57 Z2076 57),Z2742⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z922,Z3934,Z922,Z922⟩,(R u96 Z1566 96),(R u48 Z2242 48)⟩,⟨⟨(R u65 Z408 65),Z3376,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1093 70),Z4010,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1742,(R u48 Z2384 48)⟩,⟨⟨Z564,Z3620,Z564,Z564⟩,⟨(R Z1293 u58 58),Z4089,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1918 6),Z2583⟩,⟨⟨(R u71 Z732 71),Z3830,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1421,Z2119,(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3158,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z974,Z3950,Z974,Z974⟩,(R u96 Z1619 96),(R Z2275 u112 112)⟩,⟨⟨Z451,Z3436,Z451,Z451⟩,⟨(R u7 Z1130 7),Z4029,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1777,Z2424⟩,⟨⟨(R Z601 u5 5),Z3665,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1334,Z4121,Z1334,Z1334⟩,(R u7 Z1962 7),Z2647⟩,⟨⟨(R u1 Z806 1),Z3868,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1462,Z2156,Z2797⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,Z3970,Z1004,Z1004⟩,(R u1 Z1659 1),(R Z2325 u125 125)⟩,⟨⟨Z481,Z3503,Z481,Z481⟩,⟨(R u120 Z1196 120),Z4048,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1837,Z2488⟩,⟨⟨(R u6 Z644 6),Z3724,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1374 u123 123),Z4148,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z2004 71),Z2689⟩,⟨⟨Z856,Z3896,Z856,Z856⟩,Z1500,(R Z2196 u59 59),Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2891 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z872,Z3901,Z872,Z872⟩,(R u96 Z1510 96),Z2209⟩,⟨⟨(R u71 Z310 71),(R u64 Z3265 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1022,Z3977,Z1022,Z1022⟩,(R u65 Z1679 65),(R u48 Z2330 48)⟩,⟨⟨Z500,Z3515,Z500,Z500⟩,⟨(R u120 (R u96 Z1207 96) 120),Z4054,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,Z1849,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z667 70),Z3756,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1383,(R Z4155 u115 115),Z1383,Z1383⟩,(R Z2034 u56 56),(R Z2697 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z899,Z3919,Z899,Z899⟩,Z1545,Z2231⟩,⟨⟨(R u1 Z373 1),Z3333,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1065 6),Z3995,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1720,Z2363⟩,⟨⟨Z534,Z3577,Z534,Z534⟩,⟨(R u121 Z1257 121),Z4075,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1890,Z2560⟩,⟨⟨(R u7 Z706 7),Z3791,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1410,(R u121 Z2093 121),(R Z2751 u125 125)⟩⟩,⟨⟨⟨Z187,(R (R Z3104 u122 122) u128 128),Z187,Z187⟩,⟨(R Z947 u115 115),Z3939,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1572,Z2257⟩,⟨⟨Z421,Z3385,Z421,Z421⟩,⟨(R u70 Z1102 70),Z4015,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1748,(R u48 Z2389 48)⟩,⟨⟨Z574,Z3642,Z574,Z574⟩,⟨Z1303,(R Z4107 u115 115),Z1303,Z1303⟩,(R u70 Z1938 70),(R Z2593 u122 122)⟩,⟨⟨(R Z760 u32 32),Z3840,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1436,Z2135,Z2784⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3183 u58 58),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z981,Z3957,Z981,Z981⟩,(R (R u96 Z1635 96) u128 128),Z2301⟩,⟨⟨Z460,Z3445,Z460,Z460⟩,⟨(R u71 Z1148 71),Z4034,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1799,(R Z2431 u112 112)⟩,⟨⟨Z616,Z3707,Z616,Z616⟩,⟨(R Z1346 u59 59),Z4127,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1977 7),Z2656⟩,⟨⟨(R u65 Z828 65),Z3877,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1477 u125 125),(R Z2167 u122 122),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2901 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,Z3905,Z878,Z878⟩,Z1514,(R Z2219 u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,Z3981,Z1035,Z1035⟩,(R u65 Z1685 65),Z2334⟩,⟨⟨Z507,Z3545,Z507,Z507⟩,⟨(R u57 Z1225 57),Z4060,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1855,(R u121 Z2519 121)⟩,⟨⟨(R u70 Z674 70),Z3762,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1390,Z4160,Z1390,Z1390⟩,(R u120 Z2049 120),Z2721⟩⟩,⟨⟨⟨Z88,(R u121 Z2943 121),Z88,Z88⟩,⟨Z905,Z3925,Z905,Z905⟩,Z1550,(R u48 Z2235 48)⟩,⟨⟨(R u1 Z382 1),Z3341,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1073 6),Z4001,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1725,(R Z2376 u112 112)⟩,⟨⟨Z553,Z3589,Z553,Z553⟩,⟨Z1263,Z4080,Z1263,Z1263⟩,(R Z1901 u69 69),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z720 71),Z3805,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1414 96),(R u121 Z2102 121),Z2759⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z3112 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z953,Z3943,Z953,Z953⟩,Z1578,Z2264⟩,⟨⟨Z433,Z3417,Z433,Z433⟩,⟨(R u7 Z1116 7),Z4020,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1754,Z2395⟩,⟨⟨Z578,Z3652,Z578,Z578⟩,⟨(R Z1318 u122 122),Z4112,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1946 70),Z2604⟩,⟨⟨(R Z787 u112 112),Z3859,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1450,(R Z2142 u58 58),Z2788⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z990,Z3961,Z990,Z990⟩,(R (R u96 Z1639 96) u128 128),Z2306⟩,⟨⟨Z469,Z3472,Z469,Z469⟩,⟨(R u71 Z1155 71),Z4039,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1823,(R u64 (R u48 Z2443 48) 64)⟩,⟨⟨Z625,Z3713,Z625,Z625⟩,⟨Z1356,Z4133,Z1356,Z1356⟩,(R u71 Z1993 71),Z2663⟩,⟨⟨(R u65 Z835 65),Z3883,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1481,Z2179,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2908 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z886,Z3909,Z886,Z886⟩,(R u96 Z1519 96),Z2223⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3320,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1043,Z3985,Z1043,Z1043⟩,Z1696,(R u48 Z2340 48)⟩,⟨⟨Z519,Z3564,Z519,Z519⟩,⟨(R u57 Z1232 57),Z4065,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1874 u5 5),(R u121 Z2532 121)⟩,⟨⟨Z686,Z3778,Z686,Z686⟩,⟨(R u96 Z1402 96),Z4167,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u57 Z2070 57),Z2730⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u64 Z3071 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z916,Z3929,Z916,Z916⟩,(R u96 Z1563 96),Z2239⟩,⟨⟨(R u65 Z402 65),Z3372,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1086 70),Z4005,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1733,(R Z2381 u112 112)⟩,⟨⟨Z558,Z3598,Z558,Z558⟩,⟨Z1290,Z4085,Z1290,Z1290⟩,(R u6 Z1912 6),Z2571⟩,⟨⟨(R u71 Z727 71),Z3817,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1418 96),(R u121 Z2109 121),Z2770⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u57 Z3122 57),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z965,Z3947,Z965,Z965⟩,(R u96 Z1615 96),(R Z2271 u112 112)⟩,⟨⟨Z442,Z3427,Z442,Z442⟩,⟨(R u7 Z1124 7),Z4025,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1769,Z2420⟩,⟨⟨Z590,Z3660,Z590,Z590⟩,⟨Z1322,(R Z4117 u115 115),Z1322,Z1322⟩,(R u70 Z1951 70),(R Z2618 u59 59)⟩,⟨⟨(R u1 Z800 1),Z3863,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1456,Z2147,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u64 Z3219 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1001,(R Z3967 u115 115),Z1001,Z1001⟩,(R u1 Z1649 1),Z2317⟩,⟨⟨Z477,Z3488,Z477,Z477⟩,⟨(R (R Z1187 u32 32) u56 56),Z4045,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1830,(R u64 (R u48 Z2451 48) 64)⟩,⟨⟨Z633,Z3719,Z633,Z633⟩,⟨(R Z1371 u123 123),Z4138,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u71 Z2000 71),(R u120 Z2686 120)⟩,⟨⟨Z847,Z3888,Z847,Z847⟩,Z1490,(R Z2193 u59 59),(R u120 Z2836 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2923 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z895,Z3915,Z895,Z895⟩,Z1525,Z2227⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3324,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1053 u69 69),Z3991,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1707,Z2346⟩,⟨⟨Z526,Z3570,Z526,Z526⟩,⟨(R u121 Z1249 121),Z4070,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1883,Z2548⟩,⟨⟨(R u7 Z700 7),Z3784,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1406 96),(R u57 Z2078 57),Z2745⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,Z3935,Z925,Z925⟩,(R u96 Z1567 96),Z2243⟩,⟨⟨(R u65 Z409 65),Z3378,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1095 70),Z4011,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1743,(R u48 Z2385 48)⟩,⟨⟨Z565,Z3632,Z565,Z565⟩,⟨(R Z1294 u58 58),Z4102,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1921 6),(R Z2588 u122 122)⟩,⟨⟨Z735,Z3833,Z735,Z735⟩,Z1425,Z2121,(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u64 Z3160 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z975,Z3951,Z975,Z975⟩,(R u96 Z1621 96),Z2276⟩,⟨⟨Z453,Z3437,Z453,Z453⟩,⟨(R u71 Z1139 71),Z4030,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1783,Z2425⟩,⟨⟨(R Z602 u5 5),Z3666,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1336,Z4122,Z1336,Z1336⟩,(R u7 Z1965 7),Z2649⟩,⟨⟨Z814,Z3873,Z814,Z814⟩,Z1466,Z2158,Z2804⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1011,Z3973,Z1011,Z1011⟩,(R u65 Z1670 65),(R Z2326 u125 125)⟩,⟨⟨Z484,Z3508,Z484,Z484⟩,⟨(R u120 (R u96 Z1198 96) 120),Z4049,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,Z1839,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z650 6),Z3733,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1375,Z4150,Z1375,Z1375⟩,Z2005,(R u120 Z2690 120)⟩,⟨⟨Z858,Z3897,Z858,Z858⟩,(R Z1505 u32 32),Z2200,Z2847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2447587 ok2447587)
