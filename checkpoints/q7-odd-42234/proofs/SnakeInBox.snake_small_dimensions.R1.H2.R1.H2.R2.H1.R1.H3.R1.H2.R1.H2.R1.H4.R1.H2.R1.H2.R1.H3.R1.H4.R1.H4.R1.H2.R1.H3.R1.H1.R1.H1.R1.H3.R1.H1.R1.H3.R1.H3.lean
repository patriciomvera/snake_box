import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2461640 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 68726792364093) (lf 548869) (lf 548869)) (node (lf 97318121824421) (lf 12215001142) (lf 97318121824421) (lf 97318121824421)) (lf 140200551866543) (lf 14967038111)) (node (node (lf 1450129) (lf 3277077) (lf 1450129) (lf 1450129)) (node (lf 12819226791) (lf 14631256122) (lf 12819226791) (lf 12819226791)) (lf 56630687883331) (lf 1062977070777794724)) (node (node (lf 1270031589472165906) (lf 3391829) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 11437260579666835947542) (lf 14966972619) (lf 130307900137643)) (node (node (lf 11208532131) (lf 1105925) (lf 11208532131) (lf 11208532131)) (lf 855787295844221082) (lf 999917878962077846) (lf 140203907735759))) (node (node (node (lf 303109) (lf 17114579134) (lf 303109) (lf 303109)) (node (lf 58827831861283) (lf 16643981329) (lf 58827831861283) (lf 58827831861283)) (lf 106115691389105) (lf 14832836817)) (node (node (lf 46732801122323) (lf 3309863) (lf 46732801122323) (lf 46732801122323)) (node (lf 7084346957107568115856) (lf 138551351017536) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12101460473105837752328) (lf 1044962122311188646)) (node (node (lf 6241624093) (lf 3391845) (lf 6241624093) (lf 6241624093)) (lf 66524279136309) (lf 5839151171) (lf 62129722662989)) (node (node (lf 88253503491431971867082756) (lf 1785989) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570810909) (lf 2040025) (lf 7584211053))) (node (node (node (lf 756683911430455428) (lf 3195139) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1417261) (lf 131952670539816) (lf 1417261) (lf 1417261)) (lf 13624713411) (lf 7181459523)) (node (node (lf 47830836371475) (lf 3522869) (lf 47830836371475) (lf 47830836371475)) (node (lf 12148170899) (lf 136353804124246) (lf 12148170899) (lf 12148170899)) (lf 1053962173398221003) (lf 62129454227497)) (node (node (lf 4228112407) (lf 3342701) (lf 4228112407) (lf 4228112407)) (lf 12416639145) (lf 46734814781461) (lf 132507057823949)) (node (node (lf 1368103) (lf 12080021511) (lf 1368103) (lf 1368103)) (lf 139100905971885) (lf 68725718556749) (lf 1085498367919390896))) (node (node (node (lf 1302673) (lf 3227913) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486564) (lf 139650057355316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042086981) (lf 13134568226422340206628)) (node (node (lf 12416458903) (lf 3350935) (lf 12416458903) (lf 12416458903)) (node (lf 11363464594523139899412) (lf 128658296356966) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906480325) (lf 136905372803241)) (node (node (lf 106113677910173) (lf 3473785) (lf 106113677910173) (lf 106113677910173)) (lf 94902964506261946789871642) (lf 48934106587159) (lf 62129856897071)) (node (node (lf 100617059360931) (lf 15435874311) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705591) (lf 16980353229) (lf 136904835801273)))) (node (node (node (node (lf 1335429) (lf 16980476092) (lf 1335429) (lf 1335429)) (node (lf 97318121808009) (lf 14227767313) (lf 97318121808009) (lf 97318121808009)) (lf 7084410014100092207262) (lf 140202699612375)) (node (node (lf 5570207763) (lf 3162395) (lf 5570207763) (lf 5570207763)) (node (lf 1450033) (lf 131953878499386) (lf 1450033) (lf 1450033)) (lf 127008023044291) (lf 13208364209916567371814)) (node (node (lf 102815008776339) (lf 3359063) (lf 102815008776339) (lf 102815008776339)) (lf 105015777091735) (lf 16040845519) (lf 1071986469458493610)) (node (node (lf 12013854883) (lf 1187973) (lf 12013854883) (lf 12013854883)) (lf 1548349) (lf 66526426882133) (lf 131407411994799))) (node (node (node (lf 1351813) (lf 8523849841) (lf 1351813) (lf 1351813)) (node (lf 102816082665643) (lf 17046683665) (lf 102816082665643) (lf 102816082665643)) (lf 106115557105825) (lf 122060556402848)) (node (node (lf 10537312403) (lf 3522857) (lf 10537312403) (lf 10537312403)) (node (lf 3959857203) (lf 125358553464916) (lf 3959857203) (lf 3959857203)) (lf 12101532535098593280008) (lf 62129454243941)) (node (node (lf 14832345243) (lf 3539301) (lf 14832345243) (lf 14832345243)) (lf 35737953542185) (lf 14295916739) (lf 110016382146554406048989228)) (node (node (lf 125905424130211) (lf 16107044869) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187741) (lf 121510733373595) (lf 132507192107241))) (node (node (node (lf 1286289) (lf 3285391) (lf 1286289) (lf 1286289)) (node (lf 7315234853) (lf 100067638165556) (lf 7315234853) (lf 7315234853)) (lf 15235342531) (lf 15369789635)) (node (node (lf 10256777031044682629126) (lf 3473719) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824099) (lf 15436824678) (lf 12550824099) (lf 12550824099)) (lf 6241787981) (lf 8121098345)) (node (node (lf 10805829783) (lf 3457393) (lf 10805829783) (lf 10805829783)) (lf 12953526453) (lf 12544182333624451366932) (lf 139104127590605)) (node (node (lf 56628003282983) (lf 12482723847) (lf 56628003282983) (lf 56628003282983)) (lf 9298023808194401697948) (lf 14832853205) (lf 1007699))) (node (node (node (lf 1433735) (lf 3260685) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 117659958689846) (lf 7449485359) (lf 7449485359)) (lf 125908377247941) (lf 130307766132963)) (node (node (lf 14563844233) (lf 3457347) (lf 14563844233) (lf 14563844233)) (node (lf 846777897163571364) (lf 139653412798566) (lf 846777897163571364) (lf 846777897163571364)) (lf 6376005711) (lf 1117024664621465768)) (node (node (lf 12953329821) (lf 3219847) (lf 12953329821) (lf 12953329821)) (lf 94905178115550791936065562) (lf 47834326425623) (lf 69826438324303)) (node (node (lf 6715398561535624495238) (lf 16107044871) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691405495) (lf 9298154428528259072156) (lf 136904768684216)))) (node (node (node (node (lf 1597575) (lf 2089087) (lf 1597575) (lf 1597575)) (node (lf 6789194545579406164104) (lf 1785873) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371810785588483047582) (lf 140202699579599)) (node (node (lf 10134659219) (lf 3211553) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783085) (lf 116561118134336) (lf 106114751783085) (lf 106114751783085)) (lf 1035945575395639430) (lf 131407277777123)) (node (node (lf 837756402579759250) (lf 3490135) (lf 837756402579759250) (lf 837756402579759250)) (lf 855785096552530086) (lf 14027448525) (lf 62129722712165)) (node (node (lf 29139809902627) (lf 12214902838) (lf 29139809902627) (lf 29139809902627)) (lf 33539064504349) (lf 136903762043093) (lf 140203773452463))) (node (node (node (lf 319495) (lf 8523751489) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 102265856147496) (lf 129205167038635) (lf 129205167038635)) (lf 869299194305052832) (lf 1859683)) (node (node (lf 117108525670547) (lf 3211569) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691405347) (lf 136353669906516) (lf 3691405347) (lf 3691405347)) (lf 129206509478091) (lf 66528037642343)) (node (node (lf 12684861589) (lf 3457383) (lf 12684861589) (lf 12684861589)) (lf 11511308769138242404392) (lf 14430134419) (lf 132507057873101)) (node (node (lf 125905692598437) (lf 16912449541) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021045) (lf 120410684874907) (lf 132507192074417))) (node (node (node (lf 1417349) (lf 3416479) (lf 1417349) (lf 1417349)) (node (lf 12684992683) (lf 117659824472116) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 15504007331)) (node (node (lf 12282224791) (lf 3211577) (lf 12282224791) (lf 12282224791)) (node (lf 31339638579237) (lf 16913219708) (lf 31339638579237) (lf 31339638579237)) (lf 14027432139) (lf 136904835916005)) (node (node (lf 12819095707) (lf 3424627) (lf 12819095707) (lf 12819095707)) (lf 16711622837) (lf 121510330671253) (lf 8855504637150434525356)) (node (node (lf 88858040197222780681601030) (lf 14227767303) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1564735) (lf 121510733455565) (lf 1666398938913718322))) (node (node (node (lf 1695919) (lf 3211535) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 128655075131446) (lf 7449600047) (lf 7449600047)) (lf 8412670172895966150788) (lf 125909316706469)) (node (node (lf 972878685320429716) (lf 3490121) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 846777897163456660) (lf 139653681234026) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989319) (lf 59930565173291)) (node (node (lf 1335331) (lf 3441021) (lf 1335331) (lf 1335331)) (lf 105016045559963) (lf 12617996333166656798742) (lf 110621361578709332567638062)) (node (node (lf 8486322024707295297670) (lf 16912449543) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691372719) (lf 1576312102153994270) (lf 8389615675)))) (node (node (node (node (lf 873787397950718084) (lf 14093884496544365527102) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118009301034107016) (lf 15436226662) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 96716463925156082222497824) (lf 14967087265)) (node (node (lf 10403111059) (lf 3260709) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607919) (lf 126456722931776) (lf 132504104607919) (lf 132504104607919)) (lf 4765294601) (lf 128108608413863)) (node (node (lf 1946378261) (lf 3318163) (lf 1946378261) (lf 1946378261)) (lf 855784546461073558) (lf 1728595) (lf 59930565189677)) (node (node (lf 29140078370853) (lf 14227767301) (lf 29140078370853) (lf 29140078370853)) (lf 35738221977645) (lf 16711885015) (lf 9372026984762365821102))) (node (node (node (lf 1368199) (lf 8121098305) (lf 1368199) (lf 1368199)) (node (lf 129205167022243) (lf 14631108648) (lf 129205167022243) (lf 129205167022243)) (lf 5033730115) (lf 6778806307)) (node (node (lf 14295670933) (lf 3391797) (lf 14295670933) (lf 14295670933)) (node (lf 92484965266054652776169490) (lf 125358687682646) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 129207314800843) (lf 66527500754985)) (node (node (lf 1302559) (lf 3391851) (lf 1302559) (lf 1302559)) (lf 136901614297269) (lf 1744981) (lf 130307900350637)) (node (node (lf 8412490009117514285188) (lf 1105937) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557138589) (lf 999920078253801626) (lf 132507057660081))) (node (node (node (lf 1679533) (lf 3547567) (lf 1679533) (lf 1679533)) (node (lf 15906250925) (lf 128654940913716) (lf 15906250925) (lf 15906250925)) (lf 55531042021443) (lf 1876069)) (node (node (lf 118209782210711) (lf 3522875) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339638464533) (lf 131956697071716) (lf 31339638464533) (lf 31339638464533)) (lf 14027432133) (lf 136904835915945)) (node (node (lf 14966841503) (lf 3252619) (lf 14966841503) (lf 14966841503)) (lf 16711622825) (lf 990909030104334484) (lf 1957999)) (node (node (lf 127004935774371) (lf 1785863) (lf 127004935774371) (lf 127004935774371)) (lf 35738356211743) (lf 139103053766813) (lf 15168323762))) (node (node (node (lf 401425) (lf 3326223) (lf 401425) (lf 401425)) (node (lf 16040468655) (lf 139650191573046) (lf 16040468655) (lf 16040468655)) (lf 6912794691) (lf 1062977070778040516)) (node (node (lf 1269787) (lf 3342667) (lf 1269787) (lf 1269787)) (node (lf 31339772698647) (lf 138555109113976) (lf 31339772698647) (lf 31339772698647)) (lf 14027448519) (lf 109412288176133265261609002)) (node (node (lf 3422871587) (lf 3408255) (lf 3422871587) (lf 3422871587)) (lf 105015911276715) (lf 122609976533143) (lf 132507192090799)) (node (node (lf 31338833174537) (lf 11275477032) (lf 31338833174537) (lf 31338833174537)) (lf 140200686117023) (lf 17114587355) (lf 2072701))))) (node (node (node (node (node (lf 286739) (lf 14020088513050138345532) (lf 286739) (lf 286739)) (node (lf 128105521160359) (lf 12483436602) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866527) (lf 17114587343)) (node (node (lf 1712273) (lf 3162391) (lf 1712273) (lf 1712273)) (node (lf 16040452263) (lf 125356808634426) (lf 16040452263) (lf 16040452263)) (lf 56630687948871) (lf 1892455)) (node (node (lf 120407194837147) (lf 3424597) (lf 120407194837147) (lf 120407194837147)) (lf 11437233557518980268054) (lf 16040714443) (lf 131407411765419)) (node (node (lf 11476967587) (lf 1089543) (lf 11476967587) (lf 11476967587)) (lf 855787295844155546) (lf 999917328870719638) (lf 140203907735727))) (node (node (node (lf 565253) (lf 140203706269886) (lf 565253) (lf 565253)) (node (lf 10994520702001000833058) (lf 16644186232) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691389089) (lf 14832836769)) (node (node (lf 46732801187861) (lf 3375401) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855234388183685070992) (lf 139650862661696) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 12101532530699875680264) (lf 1071984270166769830)) (node (node (lf 10805813403) (lf 3424613) (lf 10805813403) (lf 10805813403)) (lf 35737953558569) (lf 5839151123) (lf 62129722662957)) (node (node (lf 88255274378863047984037892) (lf 15301910628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 95509714830349899919622172) (lf 122610379350219) (lf 7584194665))) (node (node (node (lf 630789) (lf 3219847) (lf 630789) (lf 630789)) (node (lf 3020251173) (lf 136350717116456) (lf 3020251173) (lf 3020251173)) (lf 15235326147) (lf 7181459491)) (node (node (lf 47832446984211) (lf 3359031) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550856883) (lf 138552827412566) (lf 12550856883) (lf 12550856883)) (lf 5167996997) (lf 8121032805)) (node (node (lf 6375596055) (lf 3285391) (lf 6375596055) (lf 6375596055)) (lf 136901614297257) (lf 51133264076869) (lf 132507057823917)) (node (node (lf 30239321546787) (lf 12080701492) (lf 30239321546787) (lf 30239321546787)) (lf 139100905971869) (lf 68725718556701) (lf 1085498367650955440))) (node (node (node (lf 1433745) (lf 3178765) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 102266795671606) (lf 1433647) (lf 1433647)) (lf 117111747289283) (lf 13134550210374361710628)) (node (node (lf 10805747849) (lf 3408193) (lf 10805747849) (lf 10805747849)) (node (lf 103916265447603) (lf 131956831289446) (lf 103916265447603) (lf 103916265447603)) (lf 15906611405) (lf 1117024664621465828)) (node (node (lf 12953329823) (lf 3506553) (lf 12953329823) (lf 12953329823)) (lf 94905178124558541550665770) (lf 52232775720983) (lf 69826438324327)) (node (node (lf 127005338427555) (lf 15436144742) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705583) (lf 16980353181) (lf 16712007896)))) (node (node (node (node (lf 1597573) (lf 16980345020) (lf 1597573) (lf 1597573)) (node (lf 128104984289445) (lf 14228267092) (lf 128104984289445) (lf 128104984289445)) (lf 9371810785588751548590) (lf 122610245099679)) (node (node (lf 1812127763) (lf 3244315) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446953) (lf 136351925076026) (lf 62126769446953) (lf 62126769446953)) (lf 127008023109831) (lf 13208337187768711561254)) (node (node (lf 120407194820755) (lf 3408215) (lf 120407194820755) (lf 120407194820755)) (lf 101717107859607) (lf 8781650092566125297862) (lf 1062978719843958954)) (node (node (lf 15235080355) (lf 11275378728) (lf 15235080355) (lf 15235080355)) (lf 35738222026805) (lf 8120901719) (lf 140203773485263))) (node (node (node (lf 1613957) (lf 8523849793) (lf 1613957) (lf 1613957)) (node (lf 129204361732267) (lf 17046839422) (lf 129204361732267) (lf 129204361732267)) (lf 7121298999747529801888) (lf 122060556337312)) (node (node (lf 12147925139) (lf 3244331) (lf 12147925139) (lf 12147925139)) (node (lf 3557187619) (lf 126458065109076) (lf 3557187619) (lf 3557187619)) (lf 1663051) (lf 66527500755045)) (node (node (lf 10805813397) (lf 3359079) (lf 10805813397) (lf 10805813397)) (lf 66524816023605) (lf 14295916691) (lf 110016824881924623630434348)) (node (node (lf 125905692565667) (lf 16107217008) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472891) (lf 122610245066955) (lf 132507192107217))) (node (node (node (lf 1417361) (lf 3293443) (lf 1417361) (lf 1417361)) (node (lf 7315365933) (lf 102266661453876) (lf 7315365933) (lf 7315365933)) (lf 14161633475) (lf 15369789603)) (node (node (lf 10671546515) (lf 3506487) (lf 10671546515) (lf 10671546515)) (node (lf 12550824083) (lf 15705260138) (lf 12550824083) (lf 12550824083)) (lf 6241755205) (lf 7584161833)) (node (node (lf 12819112095) (lf 3482023) (lf 12819112095) (lf 12819112095)) (lf 136902151184565) (lf 12544200348022960848916) (lf 139104127590573)) (node (node (lf 56628540153895) (lf 12483354682) (lf 56628540153895) (lf 56628540153895)) (lf 9298023808194401632412) (lf 14832853197) (lf 811091))) (node (node (node (lf 1695879) (lf 3293453) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 14631223350) (lf 3154468903) (lf 3154468903)) (lf 954875284410613892) (lf 128108474425541)) (node (node (lf 14564139157) (lf 3375433) (lf 14564139157) (lf 14564139157)) (node (lf 846777897163571348) (lf 131957099724906) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449747535) (lf 1117024664621449384)) (node (node (lf 1319069) (lf 3375485) (lf 1319069) (lf 1319069)) (lf 94905178124557991190806554) (lf 12617996333166656897094) (lf 69826438324271)) (node (node (lf 8486285992611741450374) (lf 16107233392) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691405487) (lf 1826911) (lf 136904768684216)))) (node (node (node (node (lf 1335443) (lf 8523735135) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123428) (lf 1786001) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9371806279240076607646) (lf 140202699579551)) (node (node (lf 10403094675) (lf 3244321) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849709) (lf 117660629778496) (lf 132503030849709) (lf 132503030849709)) (lf 1035945575865442438) (lf 128108608643271)) (node (node (lf 981871590655615122) (lf 3539287) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552530070) (lf 16174948559) (lf 68727060930667)) (node (node (lf 55528088969251) (lf 12483338298) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860085) (lf 14564384981) (lf 9372026984762366017742))) (node (node (node (lf 581639) (lf 8389599345) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 105564391079976) (lf 102816082649251) (lf 102816082649251)) (lf 869299194036617376) (lf 6913040483)) (node (node (lf 117110136283283) (lf 3326257) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691405331) (lf 138552693194836) (lf 3691405331) (lf 3691405331)) (lf 120410282221763) (lf 7584161895)) (node (node (lf 14832345237) (lf 3506535) (lf 14832345237) (lf 14832345237)) (lf 106115288719541) (lf 14698569923) (lf 132507057873069)) (node (node (lf 125906229469349) (lf 16912523388) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021037) (lf 999920078253867210) (lf 132507191877809))) (node (node (node (lf 1679493) (lf 3449251) (lf 1679493) (lf 1679493)) (node (lf 15906218155) (lf 14631206964) (lf 15906218155) (lf 15906218155)) (lf 5704818755) (lf 15772442819)) (node (node (lf 14429708439) (lf 3359035) (lf 14429708439) (lf 14429708439)) (node (lf 31339638579221) (lf 17047437438) (lf 31339638579221) (lf 31339638579221)) (lf 13758980293) (lf 128108608659625)) (node (node (lf 14966579355) (lf 3473779) (lf 14966579355) (lf 14966579355)) (lf 12953526441) (lf 990910679573217476) (lf 9298240007368015970476)) (node (node (lf 88859811084653856798556166) (lf 14228185172) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356244535) (lf 139103053766869) (lf 1859795))) (node (node (node (lf 927837191354318982) (lf 3244303) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702699) (lf 131953610063926) (lf 11879702699) (lf 11879702699)) (lf 1026937276964839556) (lf 130307766132933)) (node (node (lf 972878684649324680) (lf 3162443) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1499191) (lf 136355548954736) (lf 1499191) (lf 1499191)) (lf 7449731143) (lf 59930564976683)) (node (node (lf 2617548835) (lf 3473789) (lf 2617548835) (lf 2617548835)) (lf 103916399648939) (lf 122610110882003) (lf 132507192090855)) (node (node (lf 1384489) (lf 16912539772) (lf 1384489) (lf 1384489)) (lf 106115691372703) (lf 1576329145188204574) (lf 8523833451)))) (node (node (node (node (lf 1089541) (lf 140203773386943) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 15704662122) (lf 1400875) (lf 1400875)) (lf 106115691421881) (lf 14967054545)) (node (node (lf 12013723795) (lf 3309861) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766697) (lf 128655746220096) (lf 106114751766697) (lf 106114751766697)) (lf 5973270537) (lf 1071984270166999238)) (node (node (lf 6241361947) (lf 3342687) (lf 6241361947) (lf 6241361947)) (lf 1515577) (lf 5839167571) (lf 68726792478797)) (node (node (lf 55528357437477) (lf 14228168788) (lf 55528357437477) (lf 55528357437477)) (lf 35738221977629) (lf 16711885013) (lf 9372026984762097385646))) (node (node (node (lf 1630343) (lf 1729451534196801600) (lf 1630343) (lf 1630343)) (node (lf 837765199746654370) (lf 125355600674856) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570601027) (lf 7181492323)) (node (node (lf 117110136348821) (lf 3424565) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 126458199326806) (lf 12282405043) (lf 12282405043)) (lf 129207314768067) (lf 7047274537)) (node (node (lf 2214846487) (lf 3441003) (lf 2214846487) (lf 2214846487)) (lf 106115288719529) (lf 48933972369477) (lf 139104127639757)) (node (node (lf 8412526037914533249156) (lf 1187975) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139101174472885) (lf 990912328639266970) (lf 132506789224625))) (node (node (node (lf 918828892453732484) (lf 3383707) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12684992677) (lf 131953475846196) (lf 12684992677) (lf 12684992677)) (lf 5704884293) (lf 59930162520133)) (node (node (lf 7896026205551422750854) (lf 3178813) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11363464596172608782372) (lf 136354743648356) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832771277) (lf 136905372803301)) (node (node (lf 8191210140627843104918) (lf 3375481) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9150449853405433594024) (lf 990910679573102740) (lf 62129856929895)) (node (node (lf 100617059377319) (lf 1785991) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956087) (lf 14832804045) (lf 2039929))) (node (node (node (lf 663569) (lf 3178773) (lf 663569) (lf 663569)) (node (lf 11745452199) (lf 105565599039546) (lf 11745452199) (lf 11745452199)) (lf 5839118407) (lf 1062977070778040484)) (node (node (lf 32437673631771) (lf 3178833) (lf 32437673631771) (lf 32437673631771)) (node (lf 30239992635415) (lf 139654620758136) (lf 30239992635415) (lf 30239992635415)) (lf 14966989007) (lf 109412288176132714901618730)) (node (node (lf 3422904355) (lf 3441023) (lf 3422904355) (lf 3422904355)) (lf 105015911276699) (lf 999917878962176198) (lf 140203907735783)) (node (node (lf 89464347826477860678582308) (lf 12080021521) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 105015911309487) (lf 14967070879) (lf 8389501021))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139104127525053) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104447402121) (lf 12885426193) (lf 128104447402121) (lf 128104447402121)) (lf 140200551833775) (lf 17114587295)) (node (node (lf 1543675923) (lf 3211543) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 126456320278586) (lf 16040583343) (lf 16040583343)) (lf 118211393151171) (lf 61029808365607)) (node (node (lf 120407060603027) (lf 3473749) (lf 120407060603027) (lf 120407060603027)) (lf 11437260579666835849238) (lf 14966972615) (lf 1071986469458690250)) (node (node (lf 12013838499) (lf 1106053) (lf 12013838499) (lf 12013838499)) (lf 846779546229620890) (lf 1777753) (lf 140203773485287))) (node (node (node (lf 1122437) (lf 140203706269886) (lf 1122437) (lf 1122437)) (node (lf 10994736874783114616866) (lf 16912449553) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691323553) (lf 14832771233)) (node (node (lf 10182836931262867980292) (lf 3408169) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1466419) (lf 117661971955796) (lf 1466419) (lf 1466419)) (lf 12101532535097922191368) (lf 1071983720075411622)) (node (node (lf 10537361557) (lf 3457381) (lf 10537361557) (lf 10537361557)) (lf 66524816023607) (lf 14430150867) (lf 68726792429645)) (node (node (lf 95119098552483) (lf 15436128358) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187765) (lf 122610379350171) (lf 7584194609))) (node (node (node (lf 630829) (lf 3227907) (lf 630829) (lf 630829)) (node (lf 4094042157) (lf 138549740404776) (lf 4094042157) (lf 4094042157)) (lf 13624729795) (lf 15504023779)) (node (node (lf 47832447049751) (lf 3408183) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388643) (lf 139652339056726) (lf 12282388643) (lf 12282388643)) (lf 7315497035) (lf 66527500738601)) (node (node (lf 6375858207) (lf 3309935) (lf 6375858207) (lf 6375858207)) (lf 16711622839) (lf 12544200349672429731908) (lf 139104396091597)) (node (node (lf 56627600613411) (lf 12214255623) (lf 56627600613411) (lf 56627600613411)) (lf 7084401006900703232156) (lf 1567303803253391388) (lf 1085497268139327664))) (node (node (node (lf 1695889) (lf 3195149) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 105565330604086) (lf 3288719399) (lf 3288719399)) (lf 125907840311491) (lf 13134568224772871192612)) (node (node (lf 12416458901) (lf 3522881) (lf 12416458901) (lf 12416458901)) (node (lf 101716973740197) (lf 136354877866086) (lf 101716973740197) (lf 101716973740197)) (lf 8707854109071898132676) (lf 1080992019110461608)) (node (node (lf 1319071) (lf 3539321) (lf 1319071) (lf 1319071)) (lf 94905178124558541550665754) (lf 48934106488855) (lf 61030076833871)) (node (node (lf 127005875298467) (lf 15704342535) (lf 127005875298467) (lf 127005875298467)) (lf 69823216705567) (lf 139103053717709) (lf 16712007864)))) (node (node (node (node (lf 1204359) (lf 139104060407996) (lf 1204359) (lf 1204359)) (node (lf 128105521160357) (lf 14362001425) (lf 128105521160357) (lf 128105521160357)) (lf 9371810785588751548574) (lf 140202699612367)) (node (node (lf 5570224147) (lf 3277083) (lf 5570224147) (lf 5570224147)) (node (lf 91880723694654925561987088) (lf 138550948364346) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 963883583311200390) (lf 13208364209916567142438)) (node (node (lf 120409073901723) (lf 3424599) (lf 120409073901723) (lf 120409073901723)) (lf 105015642841255) (lf 1712209) (lf 1071985919098699946)) (node (node (lf 8338730055520019054755) (lf 12080021509) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723839311931) (lf 8120901717) (lf 140203773485231))) (node (node (node (lf 73735) (lf 8523817073) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 98967321215016) (lf 102815948431523) (lf 102815948431523)) (lf 869299194305118384) (lf 122060287901856)) (node (node (lf 14295408787) (lf 3309867) (lf 14295408787) (lf 14295408787)) (node (lf 3557187603) (lf 128657088397396) (lf 3557187603) (lf 3557187603)) (lf 1486230763086635074) (lf 7047274597)) (node (node (lf 12684894365) (lf 3408231) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 14698602707) (lf 132507057873125)) (node (node (lf 125906229436579) (lf 16643981317) (lf 125906229436579) (lf 125906229436579)) (lf 103916399665325) (lf 122610245066907) (lf 132507192107185))) (node (node (node (lf 1679505) (lf 3326211) (lf 1679505) (lf 1679505)) (node (lf 11879686315) (lf 105565196386356) (lf 11879686315) (lf 11879686315)) (lf 15235375299) (lf 15772475619)) (node (node (lf 12282159251) (lf 3522871) (lf 12282159251) (lf 12282159251)) (node (lf 6863008549520194945170) (lf 16107913328) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7315497029) (lf 8121032745)) (node (node (lf 14966595743) (lf 3359091) (lf 14966595743) (lf 14966595743)) (lf 12416622761) (lf 12544200349672429617172) (lf 9298240007368016167116)) (node (node (lf 56628540137507) (lf 12885426183) (lf 56628540137507) (lf 56628540137507)) (lf 9298010295745849426076) (lf 16980353243) (lf 811059))) (node (node (node (lf 1433759) (lf 3326221) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 125356540198966) (lf 4228243499) (lf 4228243499)) (lf 1026932878448541828) (lf 128108474425509)) (node (node (lf 828750302433935496) (lf 3408201) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 828761849185206420) (lf 136355146301546) (lf 828761849185206420) (lf 828761849185206420)) (lf 5302214727) (lf 1925227)) (node (node (lf 12953329821) (lf 3391869) (lf 12953329821) (lf 12953329821)) (lf 105016045559987) (lf 12617996333166656897046) (lf 69826438291535)) (node (node (lf 8486322021408760414342) (lf 16643981319) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115691405471) (lf 69825364418639) (lf 8523849851)))) (node (node (node (node (lf 1597587) (lf 8523735103) (lf 1597587) (lf 1597587)) (node (lf 8560081976655523119240) (lf 15301640209) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1581121) (lf 14967087321)) (node (node (lf 12013707411) (lf 3391779) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783081) (lf 14631305280) (lf 106114751783081) (lf 106114751783081)) (lf 5436399685) (lf 131407277777095)) (node (node (lf 1286173) (lf 3277149) (lf 1286173) (lf 1286173)) (lf 828762948696850582) (lf 16174948557) (lf 68726792478821)) (node (node (lf 29140078338083) (lf 12885426181) (lf 29140078338083) (lf 29140078338083)) (lf 68723570860077) (lf 16711885015) (lf 9372026984762366017710))) (node (node (node (lf 1122439) (lf 8389599297) (lf 1122439) (lf 1122439)) (node (lf 129204361715875) (lf 116559507521576) (lf 129204361715875) (lf 129204361715875)) (lf 869298094524989600) (lf 7181475939)) (node (node (lf 12147990677) (lf 3309875) (lf 12147990677) (lf 12147990677)) (node (lf 3959840803) (lf 139652204838996) (lf 3959840803) (lf 3959840803)) (lf 129207314784459) (lf 62129454243881)) (node (node (lf 14832607389) (lf 3539303) (lf 14832607389) (lf 14832607389)) (lf 101717107974313) (lf 14698569875) (lf 139104127639781)) (node (node (lf 125906229502117) (lf 17046683653) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021021) (lf 8191345281055680184474) (lf 132507057856721))) (node (node (node (lf 1417373) (lf 3482023) (lf 1417373) (lf 1417373)) (node (lf 11879686309) (lf 125356405981236) (lf 11879686309) (lf 11879686309)) (lf 6778560579) (lf 15772442787)) (node (node (lf 14429905047) (lf 3391803) (lf 14429905047) (lf 14429905047)) (node (lf 33538661834773) (lf 126459138850916) (lf 33538661834773) (lf 33538661834773)) (lf 14832738507) (lf 136905372803303)) (node (node (lf 12819095703) (lf 3506547) (lf 12819095703) (lf 12819095703)) (lf 136902151184553) (lf 990910679573217428) (lf 9298226494919463764140)) (node (node (lf 96218610196643) (lf 14362001415) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956091) (lf 121510733455517) (lf 1859763))) (node (node (node (lf 139273) (lf 3260687) (lf 139273) (lf 139273)) (node (lf 11879702695) (lf 136351656640566) (lf 11879702695) (lf 11879702695)) (lf 1630279) (lf 130307766132901)) (node (node (lf 972878685320429704) (lf 3195211) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 31339772796951) (lf 138554572243056) (lf 31339772796951) (lf 31339772796951)) (lf 7449862223) (lf 61030076801067)) (node (node (lf 2885984291) (lf 3359103) (lf 2885984291) (lf 2885984291)) (lf 103916399648923) (lf 122610110881991) (lf 140203907735787)) (node (node (lf 31338833174565) (lf 17046683655) (lf 31338833174565) (lf 31338833174565)) (lf 140200686117047) (lf 14967070935) (lf 8523833403)))) (node (node (node (node (lf 73733) (lf 17114710238) (lf 73733) (lf 73733)) (node (lf 58827831877675) (lf 16107044881) (lf 58827831877675) (lf 58827831877675)) (lf 106115691421873) (lf 14967054497)) (node (node (lf 12013756563) (lf 3162407) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607917) (lf 131954281152576) (lf 132504104607917) (lf 132504104607917)) (lf 7047159877) (lf 1071984270166999206)) (node (node (lf 4093878293) (lf 3514795) (lf 4093878293) (lf 4093878293)) (lf 35737953558581) (lf 5704933443) (lf 68726792478765)) (node (node (lf 55528894308389) (lf 14362386518) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311925) (lf 1777877) (lf 9372022478413690945710))) (node (node (node (lf 1122313) (lf 3162371) (lf 1122313) (lf 1122313)) (node (lf 1053937981860438178) (lf 126455112319016) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97322144410151951708749891) (lf 6913024067)) (node (node (lf 7822230220957683957892) (lf 3473717) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550840499) (lf 128657222615126) (lf 12550840499) (lf 12550840499)) (lf 981897982156300482) (lf 66528037642341)) (node (node (lf 2080595991) (lf 3457387) (lf 2080595991) (lf 2080595991)) (lf 12953526455) (lf 48933972369429) (lf 139104127639725)) (node (node (lf 8412526040113556504708) (lf 11274616839) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139101174472877) (lf 999919527894007962) (lf 1085498367919587536))) (node (node (node (lf 385055) (lf 3178761) (lf 385055) (lf 385055)) (node (lf 15906218149) (lf 136351522422836) (lf 15906218149) (lf 15906218149)) (lf 6778626117) (lf 59930162520101)) (node (node (lf 12416376981) (lf 3277117) (lf 12416376981) (lf 12416376981)) (node (lf 11363464596172608782356) (lf 138553766936676) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906513101) (lf 132506789388457)) (node (node (lf 1318945) (lf 3408249) (lf 1318945) (lf 1318945)) (lf 1531963) (lf 1761367) (lf 69826572574827)) (node (node (lf 127005338443943) (lf 15301640199) (lf 127005338443943) (lf 127005338443943)) (lf 34638576148527) (lf 16980353237) (lf 8121032761))) (node (node (node (lf 1187977) (lf 3195157) (lf 1187977) (lf 1187977)) (node (lf 12819226795) (lf 116560715481146) (lf 12819226795) (lf 12819226795)) (lf 6912860231) (lf 1044961022799544484)) (node (node (lf 32437539397651) (lf 3342673) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638307581975) (lf 139654889193596) (lf 34638307581975) (lf 34638307581975)) (lf 16040730831) (lf 131407546245323)) (node (node (lf 6644129827) (lf 3473791) (lf 6644129827) (lf 6644129827)) (lf 105015911211163) (lf 999917878962176150) (lf 132507192058063)) (node (node (lf 89464347826474012186542088) (lf 12080783412) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 105015911309471) (lf 14967038159) (lf 8389500989))))) (node (node (node (node (node (lf 1204357) (lf 16980476124) (lf 1204357) (lf 1204357)) (node (lf 101716705222821) (lf 12886089792) (lf 101716705222821) (lf 101716705222821)) (lf 140200551833759) (lf 122610245099727)) (node (node (lf 1812111379) (lf 3277079) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715651750) (lf 128655343566906) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007486173379) (lf 13208364209916567371846)) (node (node (lf 120409073885339) (lf 3490133) (lf 120409073885339) (lf 120409073885339)) (lf 11437260579116744491030) (lf 16040714439) (lf 1071986469458690218)) (node (node (lf 11476983971) (lf 1089553) (lf 11476983971) (lf 11476983971)) (lf 855786745484361882) (lf 5973401685) (lf 131407411994831))) (node (node (node (lf 1220741) (lf 8523849849) (lf 1220741) (lf 1220741)) (node (lf 96218878664867) (lf 16912621692) (lf 96218878664867) (lf 96218878664867)) (lf 106115557171377) (lf 122060556402896)) (node (node (lf 10182981046450943836164) (lf 3457321) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691421747) (lf 14631469140) (lf 3691421747) (lf 3691421747)) (lf 12101532535098593296392) (lf 1908841)) (node (node (lf 12684861595) (lf 3506533) (lf 12684861595) (lf 12684861595)) (lf 66524279136297) (lf 14698586323) (lf 68726792429613)) (node (node (lf 99517145063587) (lf 15704563818) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187757) (lf 121510733439131) (lf 111225344864161882050265136))) (node (node (node (lf 9887797121271134814212) (lf 3260675) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4094009381) (lf 139649252048936) (lf 4094009381) (lf 4094009381)) (lf 14161600707) (lf 15772459235)) (node (node (lf 10256632915856606773254) (lf 3424567) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388627) (lf 15302606948) (lf 12282388627) (lf 12282388627)) (lf 5436448837) (lf 7047258153)) (node (node (lf 10805829787) (lf 3441009) (lf 10805829787) (lf 10805829787)) (lf 106115288703145) (lf 12544200349672429731860) (lf 139104396091565)) (node (node (lf 30239724216359) (lf 12214919222) (lf 30239724216359) (lf 30239724216359)) (lf 9298023808194401697964) (lf 1567320846287601692) (lf 1007715))) (node (node (node (lf 1302663) (lf 3244301) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 116560447045686) (lf 4228259887) (lf 4228259887)) (lf 125908377182403) (lf 13134568226422339960868)) (node (node (lf 14563942549) (lf 3547567) (lf 14563942549) (lf 14563942549)) (node (lf 103916265447573) (lf 138553901154406) (lf 103916265447573) (lf 103916265447573)) (lf 1695823) (lf 1117020816129425576)) (node (node (lf 12953329823) (lf 3187075) (lf 12953329823) (lf 12953329823)) (lf 94905178124558541550600218) (lf 52232641470487) (lf 61030076833839)) (node (node (lf 127005875364007) (lf 15704580202) (lf 127005875364007) (lf 127005875364007)) (lf 96114251527134608588390430) (lf 139103053717661) (lf 16711876792)))) (node (node (node (node (lf 1335431) (lf 139104060407996) (lf 1335431) (lf 1335431)) (node (lf 128104984289417) (lf 14362484822) (lf 128104984289417) (lf 128104984289417)) (lf 9371810785588751483038) (lf 140202699612319)) (node (node (lf 5570256915) (lf 3178785) (lf 5570256915) (lf 5570256915)) (node (lf 91882494649641645491191824) (lf 139650460008506) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1035941177349128326) (lf 13208364209366475784230)) (node (node (lf 120409073868947) (lf 3473751) (lf 120409073868947) (lf 120409073868947)) (lf 105015642742935) (lf 12396716465226540220432) (lf 1941613)) (node (node (lf 1351717) (lf 12080685108) (lf 1351717) (lf 1351717)) (lf 33539064504365) (lf 14564384981) (lf 140203773452495))) (node (node (node (lf 188423) (lf 8523817025) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 100066832859176) (lf 129204227498147) (lf 129204227498147)) (lf 869299194305118368) (lf 120960776274080)) (node (node (lf 99516339626131) (lf 3178801) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959873587) (lf 131955623329876) (lf 3959873587) (lf 3959873587)) (lf 120410416455883) (lf 57731273498665)) (node (node (lf 14832378013) (lf 3424615) (lf 14832378013) (lf 14832378013)) (lf 66524816023593) (lf 14430134467) (lf 139104396091627)) (node (node (lf 99517413531813) (lf 16644087928) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665309) (lf 122610245001371) (lf 132507192074449))) (node (node (node (lf 1286277) (lf 3350935) (lf 1286277) (lf 1286277)) (node (lf 11611234469) (lf 116560312827956) (lf 11611234469) (lf 11611234469)) (lf 8338874188302428700867) (lf 15504007363)) (node (node (lf 14429642899) (lf 3178809) (lf 14429642899) (lf 14429642899)) (node (lf 1482805) (lf 16644784248) (lf 1482805) (lf 1482805)) (lf 7315628109) (lf 132506789404901)) (node (node (lf 10671579287) (lf 3391859) (lf 10671579287) (lf 10671579287)) (lf 136901614280873) (lf 119311307415701) (lf 9298240007368016167084)) (node (node (lf 56628540203047) (lf 12886007872) (lf 56628540203047) (lf 56628540203047)) (lf 9298023808193998979228) (lf 14832853149) (lf 679987))) (node (node (node (lf 1695903) (lf 3162383) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 126456051843126) (lf 7449468967) (lf 7449468967)) (lf 1026937276495052932) (lf 130307497681093)) (node (node (lf 972865490509791368) (lf 3457353) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 846776247694688404) (lf 138554169589866) (lf 846776247694688404) (lf 846776247694688404)) (lf 6375989323) (lf 61030211084331)) (node (node (lf 1581217) (lf 3416479) (lf 1581217) (lf 1581217)) (lf 105016045559979) (lf 12617969311018801217558) (lf 69826438291503)) (node (node (lf 8486322024707362447494) (lf 16644104312) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200686117051) (lf 69825364418591) (lf 8389615723)))) (node (node (node (node (lf 1597603) (lf 8523604031) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123400) (lf 15302008932) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356260913) (lf 14967087313)) (node (node (lf 14161191059) (lf 3178789) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849705) (lf 125357211287616) (lf 132503030849705) (lf 132503030849705)) (lf 5973270597) (lf 131407277777063)) (node (node (lf 2214830107) (lf 3277151) (lf 2214830107) (lf 2214830107)) (lf 855785096552431766) (lf 1080978823360118928) (lf 59930565189709)) (node (node (lf 55528894275619) (lf 12885991488) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860061) (lf 1777879) (lf 8855513644349823500462))) (node (node (node (lf 1237127) (lf 8389533761) (lf 1237127) (lf 1237127)) (node (lf 129205167055019) (lf 117659019165736) (lf 129205167055019) (lf 129205167055019)) (lf 1597507) (lf 6778806339)) (node (node (lf 14295474325) (lf 3375413) (lf 14295474325) (lf 14295474325)) (node (lf 3959840787) (lf 14631485526) (lf 3959840787) (lf 3959840787)) (lf 120410416439491) (lf 8121032807)) (node (node (lf 8117414157133615939732) (lf 3359083) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416639157) (lf 8043744303020015894674) (lf 130307900350669)) (node (node (lf 6641602578041397330052) (lf 17046741118) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557138605) (lf 999920078253867162) (lf 132507057856689))) (node (node (node (lf 1679517) (lf 3514795) (lf 1679517) (lf 1679517)) (node (lf 12685025453) (lf 126455917625396) (lf 12685025453) (lf 12685025453)) (lf 55530505150531) (lf 8634112179769926238370)) (node (node (lf 118209782145171) (lf 3440955) (lf 118209782145171) (lf 118209782145171)) (node (lf 29140480991253) (lf 128658162139236) (lf 29140480991253) (lf 29140480991253)) (lf 15906480331) (lf 132506789404841)) (node (node (lf 14966579351) (lf 3539315) (lf 14966579351) (lf 14966579351)) (lf 16711688377) (lf 972894631594852500) (lf 9298240007367613317292)) (node (node (lf 100616656707747) (lf 14362402902) (lf 100616656707747) (lf 100616656707747)) (lf 35738356211759) (lf 139103053766861) (lf 1728691))) (node (node (node (lf 270353) (lf 3293455) (lf 270353) (lf 270353)) (node (lf 12819243183) (lf 138550679928886) (lf 12819243183) (lf 12819243183)) (lf 5839052867) (lf 128108474179749)) (node (node (lf 972878685320413320) (lf 3293515) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 34638441930775) (lf 139654083887216) (lf 34638441930775) (lf 34638441930775)) (lf 14027448523) (lf 109412288176133265261609034)) (node (node (lf 2886000675) (lf 3383707) (lf 2886000675) (lf 2886000675)) (lf 103916399583387) (lf 122610110881943) (lf 132507192090831)) (node (node (lf 22542605918217) (lf 17046757502) (lf 22542605918217) (lf 22542605918217)) (lf 140200686117039) (lf 14967070927) (lf 8255266875)))) (node (node (node (node (lf 172037) (lf 17114710206) (lf 172037) (lf 172037)) (node (lf 58827831894059) (lf 16107315312) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421857) (lf 14966988961)) (node (node (lf 1220629) (lf 3227943) (lf 1220629) (lf 1220629)) (node (lf 132504104607913) (lf 136352327729216) (lf 132504104607913) (lf 132504104607913)) (lf 12101532535098593296452) (lf 8781695141208057757862)) (node (node (lf 6241361941) (lf 3375461) (lf 6241361941) (lf 6241361941)) (lf 31339772813353) (lf 5704933395) (lf 68727060930661)) (node (node (lf 55528894341157) (lf 1785861) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810925) (lf 16711885013) (lf 1974385))) (node (node (node (lf 9740061023700435124228) (lf 3187075) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1053944579064422562) (lf 128654135607336) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13356277955) (lf 6913024035)) (node (node (lf 1237015) (lf 3506485) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 131955757547606) (lf 12148170915) (lf 12148170915)) (lf 1053955576194228418) (lf 7584161893)) (node (node (lf 6375596059) (lf 3309933) (lf 6375596059) (lf 6375596059)) (lf 136902151184567) (lf 51132995624981) (lf 139104396091621)) (node (node (lf 8412526040113757855876) (lf 11275395112) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139101174472861) (lf 1810525) (lf 1085498367919587504))) (node (node (node (lf 9961593105864873607174) (lf 3211529) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906349229) (lf 138550545711156) (lf 15906349229) (lf 15906349229)) (lf 6778691653) (lf 13134568226422340206660)) (node (node (lf 10805764233) (lf 3309887) (lf 10805764233) (lf 10805764233)) (node (lf 11363446580124630417428) (lf 139653278580836) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14832738501) (lf 136904835899561)) (node (node (lf 1297054836638056464) (lf 3449251) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 33539064487979) (lf 48934106587207) (lf 69826572574823)) (node (node (lf 127005875314855) (lf 15301927012) (lf 127005875314855) (lf 127005875314855)) (lf 34638576148511) (lf 14832803997) (lf 1693419987324829752))) (node (node (node (lf 1319057) (lf 3227925) (lf 1319057) (lf 1319057)) (node (lf 16040452267) (lf 117660227125306) (lf 16040452267) (lf 16040452267)) (lf 6912925767) (lf 1062975421309026468)) (node (node (lf 32437673615379) (lf 3375445) (lf 32437673615379) (lf 32437673615379)) (lf 11437260579666835947558) (lf 13893198023) (lf 131407546245291)) (node (node (lf 87650737709102135901454371) (lf 3211649) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 855787295844221098) (lf 972895731106496662) (lf 132507192058031)) (node (node (lf 89464347826477860678582280) (lf 12214255633) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551866551) (lf 17114587351) (lf 8389369917))))))
set_option maxRecDepth 524288 in
private def p2461640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x330e22f859b141533061538300898b1bec37c84c5095932e650d86ad19721c3c38a8cbf944e32f665b88069937020403f832b0642326c5034cbb8ba6284a65cc921143618d432f845f0b3a282a65bc5cd142532d64178a0699671a9c35e8a1f19622e660418081173132c64178a2a995f218c0234cad8106020435386bd193d32ae2f5881899531b0c653c45f0cbd32965e1865e965b18ac2fc8a12907f20fc5964ca38bea284a650c47f0ad5326e64d8a00993f1f1450f4c9d940228ac64dc3f5086532663ef831b0869325e22f865f17821512479c96711e50f2622084d308e10f1e1e48055078d0c2e0c0830b05d9325629385b697db324c5e4874517d9324e40588090bce3062648c6330c6a2b943b98aec9837145460d4bc9877e2f22647c4dd09b219e2646c52d0a4a17a2645c77f03c61a72643cc87191317843a48806990f2fcc6414c8582da178c3144c83900e20242f18bc89903207441083f916dd31562458c5498ff137c2354c7d8a5e122463e869b0b061dfc3be80d900e531f600b84890d361a843bf81e898f7137c2384c6798ce1b2c35f8a3a98f31dfc3e14c77806e00ec2c189d698cf319c56c4c6d98d21d243a58c6c98eb1a9c014802b0d761b1c639c9a5134631c6322867c98df31a43a3874518db2cdc02d8c6b877e202a634c80710120ef459b4c678d8e2902632c6ad0d8e28f259bc5d9166d318e1fa882098c30d4c0b780f498bf0eec1754be58b262f925abcb570fbd31762fe862697bb05bc5ee4c5b817216740784c03825e138c6014c59852e1f0a0ebc1d70629315e4a588ee98ab1df434d4c5383ca0c52628c25b00b5313e1a887e4989b1dd440e4c4b92ee247a486c95f1219312659d856a988f25dc4844c4586a21f9a621c351188316643f34c3f9712247a61ec51109c930ee3a383c1101130b61e183c1185930e631d86b1186f11fc3434c358c8e1f62619c34717dd30c61a38bdc985f16fc4054c2d8e8a016a615c2bd074a0ba243cc347053e10aa427c05f109e21e2424c8751092245c2f84c2987260d92495c92b12ee23aa603c52d180d309e21f848e984b0a9c16f4c2387622032610c10f070d307e3a0805a983b0eec40548a990b222a260dc7410f8930663a28c02982f18cc3434c158c661a2a5fec3e917f9304e0ef869c9823141c3e14c0f8c222d7a5e5c81f17962082606c28100e5302e19c87e691b7236c1d14c0986961f9a45cc96f1171301e2fa857c980b25bc4904c038e8e016a451cb23114530063b1868e9113259c4444bff8bfe20825fec2c306252fe6011801f17f12fee3c085130f812fe628d854897ef0aec19c8312914f21544534bf58fa222dc4bb894c97e71d2c02d4bbb8db22eea5f8c77b103d2fbe14f843297db17944034beb92de25b25f4c5910fcd2f9e35387e497cb14942bf4be390a224b25f0c5950bfe18b42be858109f214bc2474bdf8bfe15f25eec29f08692f6e35b87de97b30d0c3f24bd38a4e2f4a5ebc4bb0b792f562f1805a97a717242db4bd185be230642c88c0979f0a7c10b4bcd8ef620725e5c6130f0601ca5e4c3bd00b52f1e42b8906978b198c5e1c549178324944a58904977f241c5dec91d117d2eee1aa87e4977325bc4804bb7968a22f24bac97712e92ed65c4895a97672d643ef4bb18c12160a5d7c47d0d0d2eb62cd87e2913f256444f4bab867e1f92469c85b11a52ea619f87e6974f1b443f148f190ae23c25d2c83f111204025d1c73510112e86241856b09ea1a1a5cfc34b0fc92e762ca87e2973718043164b998ef61f0a5cbc7df16ae22e25cac3bb08692e4e15d833906292e4636a87e2971f0eec4044b8d85520e4c16d4b8b854e0c7c0e582df0d1622dc5c4c97712552e1e22f8662970b18cc3304b838b421f9a2a7c4690a9e0bbc1dc83b700b52d9626a8b64970314942c8857c96ff19f433d84e10e86016a5bec67d0cf613842354b6f8a0e2dba5bdc7910a0e01ca5bcc2390e192dde31a87110df12dd60ec86d90d412dce3b9870c96e318d438a86f6926f25dc49b4b6f850a01ca5b6c4d704a6016a5b5c401103d2da626b85ba96cf0c7435487c70516072c0ce868903f624ac4bb88a296cb135c4034b638fae0dd42db4b6186f620825afc78f10392d7632587d896b71e0440e4b5992422d5e4b7895c96ab03140618b4e96a70bfc3448b51919224c64a58930969f07340e78b15962a00125a6c50310392d2e0c7867e96930e040ac85b6968f043c2db4b4590aa24925a1c1cb05fd2d062b6854716772cec4844b3f90a222e416e4b3d8c9a1f6259dc85b11fd2ce633f86790dbe06da592c005033e2c9259bc5d700b52cd61da8b1c96671c1c386825f09ae016a438c281031921964388843808e210c4324b318eb61a22597c83f01422cb641e80049657194c25d870a9653028c593c005164b011c41e896710c523ee00288fb12ce20f2591c97711852c8635e8660963f216c23f892b0d0d2c7639e873b00b52c6e25c860d0b652c6615e83a507012c263ea8b08962f12dc2274b1580be21044b48870962721c402f485390a625c2588c94d12ee256a587c44308821c12586c1d90d412c2e06a857e9613077c3504b0786562992582c58b14d12c0e5808a6506562922580c321064a293257fcaff15b62b943548af295ff2bfc56a86b115b12bfe35586bd15c5) (ReplayFast.packedGroup 6 0x2332693c09b010601fc2cb862c9a4b02740884d238f0a2072690c2bb0fb1347e319871f194d34761a9842a9a3715ac3438d199262243a68bc2cd0fb134560ec869c9293252c4a44d1385821f62688c73f0106020436d87c4977b14942bd4b578c8a06cc369867c920f241c5de82dc92032d5c4804d0f8e22342a5cac08100fe0d2c5ca4d0d87122022685c6350cc10bf617e868c9a130c045aa82fe90e721cc02f4d0788fe15ba682c6cf0cf1340e1fa8822993b00540878c9c9a03020403f83f5067e10ca67fc77b0eea286431d8a1a99fb166c3f3409b813633ee2e48a1299f318cc66a4cf78f361c1267ac2bd070133ce05c80f699e31d6c677c63b0d0d33b615382da99d3027c6744ceb81660bba674c4510aad312e0ce8b849187312c4614ce78106020436a87c299cb1b443cd4cdd8e1e197a651c1cb0d11026e651809a97c7072c3e8868917c6253a463c95f118d33664bd892f92be24ba658c19d05b62edc5c34c9b81aa0cf407a4c498c9a1c125a0c31b19352cee488891d1195215e485896f129d214628d847f08be15ac59d85448137282c50785bf00fe01f430a809b10ae2d045118a070b1232c4624895d10a2240465c809f01dd31264178835145631245134cb180fe01f418d80f49893020c04087df0d4e20e450f87c30f8a1dec39f8a190d56285a5a0ca0b141e215c511809b0b7e162403f807d01ea03bc1a9831b013e27e465c890110a224264ae8cd090af1f9c04d85eb0b7e01fc03e831b06a227f4077834506b2027c50089f9054e1f8c5058a0f1212285c0ce82df117e215c48385871971242628d86d11432161c23f8c491971216e14581fe813702fc5058a0f0a3617ac2df8083010201fc03e809b144616242b68b411212027c42d895b01ee0c6c3ef86a70d9a1b2435b89f9143e28641a987c3140e1dec658409b941616fc2f58cd913fa01fc03e80491312026c0668345017a03da04dc0bf1416283c28d807f00fa01844dd8a0101b60a9c00980910132026c07b831b06b20d5c4fc8a0719ba232c42b89110b0e15b266ec06300960c0c18081cb07a20f6c1e98a191456280c40f83870f0a08f266cc07f00fa336466e8a2306a203da66ec0bf141e146c03f807d0b1215b4484885b12b603dc18d834d0fbe1b344fc4cd9817e283c03089bb013e024406d8c0b144616245a0c51b1681335e623895a99a31b343ef4ccd90b624242b64ccb8fce106c03180610762302c2044b2d8b7e2cb2663c5f90c5532fe28d8544924b14d408848e58eb2207242ac2e7143618d42c2809f0b3a282c65f8599141e146c22f8549120a2154492866511ca2e1a65fca1b05ce1674505809f0c6a16145118597141e146c361845f178932e628d854691e725743ef4863808e12b4479886299672d643304b118fa22c443ef4cad83ca1a9264fc5cd1015327625f85bc91cb1c4450f86a7198d216642c88e499331d8c34342e785ce24862d08a2291df0abc18048539006214c49142e78b0a0b9c42888c5125a25744778a07031e286c31a808100fa248450c86ab0fbe0c6c19789f90422165c0e08a0f173311fc345492199661f7c18d8325065e28044fc808100fa077c10848ef831e286c477892113f218d4040807f00fa326418d834706761f7c4fe8a010d4e1aac35e82a7042a286450f81c117320bfc51583d107c210c41d58a029933020403f807d042208640e086a70fbe10d41dd89fd0642326c5008a2b03be28644b6c7630d112486040807f033a1b144fe83bb193123be0c78a1b0c6a1964026804b144e1d5447789f9195a020c040807d0fbe0c6c41982110432287c0e086d70f8228643ac868891df020403f86c50fbe0c6c193882719390b9e50d86351242253c4b68cb913f206744fe8c9f14461b146668cd111de0e241738cbf140e0ccc1dd83a51402289c50187ef0e2a332c32f88030a32336265fcc9f14463334041807f106a289c4178a2b0bba2cb2477cc9f1446161466e8cb913f21b14668831b0fbe258442a88ef12b6216c4618ccd033a27f44a7818f143618d405c833706920bbc5008a07054a1f5c15e8cbf14060f4c41a8a1306020bfc513856903ee174c66b84a499c7117432f4ce18a4220fa668cccd19ba157465c89f9033a27f40c78cd099bf0f4c1804cd180fe01f403089bb01720bb407682c10576036a666ccdd197227e40ce89fd129e24040c78a1b0b0a282c666845f19a1333650d894f197227e40ce89fd193e33744908a23141618d428d8cbf031e337c6668a2699bf282c31a8cda999b03ac19b82ef199a280266ec597141d336e38a8ca899b316fc66bc4510ab133560e5868a9987147428f8b26997718d438b84610cbd327e65c89f9033a27f44a789211202063c6618c9f197616645074cbb8b0a286c6688a0b0d8e32ea669c6d50fc932ee50d86350cbe1c3c38a8a271976201a668c6350a3632fc2a4809f05d9327e50d86350fc2327c363865e993f020c040870f0e22327a667c18b03d533361d88a0319971fdc15787d0997f0a9415e87d10fee280a65cc18f010201f465c8a19197e288c36c8359043133262e68806998f020c040870f0f89331631a87110d7a197a65fccb91432063c65f484192d22102432c86500bd32fe040807d197e287c36b8219173228ac4178353140d32fe32c804d00961e7c4198751197d)) (q (ReplayFast.packedGroup 6 0x66c5c2496f8d5e352a4b4c64f18f921462c38850803326ac00c4967933a25a24afc99b12cd25664cb895e92af26444ac49559366255a4a9c9af12a925464db8952929f269c4a8494d931e253a4a5c9a51299250e4d1894a923b262c4a1491993262472488c9a1123101ce4c4807291ef262448848e1930e23da01ac025006901d600d88e080830094020401d80ea00b400e4073930a01ca008c01100e5003e0078072801b0034039401993d600624b4c9d70031259e4e9801892bf273c00c4959938e00624abc9f3003125564f7801892a727dc00c495193ce00624a7c9c3003125364f180189297277c00c4943937e006248ec9cb003124664ed8018922326ec00c48f793720062034c0690031019e0338018807700ec00c40398072006201ac035003123864c0801880d701ac00c4037806e0062023c8e1008d0016470800491672384459405f9232017a425c919109523d648c88f690d3250c434484d92862132423c943108d22664a18898908b2564422487f92b221fa430c95910c123a64b488f490fb25a443e489d92ce2272441c967110521de4af887691cf25bc4a7417f92de05fa46ac96f11a921d64bb887491b3239c46c48b5923a244221ec94b08791f464ab87d0912b25543e8487792a21f4243ac94d0fa121b64a987d0887b23a421e42b9916a0ae20bfc89502fd017e43b805e90d321d402f404790da011a433c867008d21364348046800b2134002484b90960012423c84700092116422800496f319545bc454f8056153a658c6c7196134f63198d3c98ef1ab463b4c7d802231f25aac02f16a92d3e0188b4e980701fc6014d1f8d66347a64ec5351939320601d8c80907b008441e4c2d8e7e30b2185c2c5061530e63ad8c38980318ec6004c8b8076355a625c2c51ab92dee19e8d5096eb1abc6254b738ca2322a287c03b16f5032601780c8851f01e4147415f8c9a2dca03bc07702bd029e00f80a6851b01e414641a1804206820d1c0210345031e01780c683a700c40e941d18062074201fc65116e9007600e803e80f701ec28740a5803e02925b8c7ef16e136a61a58c2a984f00ec6134c7f805631fa63dc02b18f5123601d848c892300ec24844938076124a247c03b091d11be015846e808300d402045178106145a05ec02701790a8e04082a2854302041504b6f80762dba0f7c03903dd07a601c81e881b700dc06d446b805611aa0dfc029037d07b601c81ec83e300e40f841eb807207aa238c02b08e111b6015846c88e700ac23941bd805206f20dcc029037106ee01481ba836f00a40db4d79804e35e269fc4d31a7d0f2601583c89b4f1b7c3f4483d8c6618f431f8005034620f44b388969b4b0b0c6b04da3897216ca6d0c48b0d49367e0b7862e9b3b05bc3154d9b89721c126ccc1690869365e28484fb0f8536563df84fd0f89364e12c84349b2312e432687870e09363e1aa8d66927b252c49e48bb92be22ea49cc96f12713636091842e9b1708a41434d898a2a18aa601c8091806202a6c3c7310e66016a437c86f00bd12c625887049b0b17e44104d6388fe358a677c47f19dd09c6138826f05fd2126424805e90d7011c48c886a9b071efc26e87c29b030534219484182da10c2133c84100090996133826505fd35fe1d48169085d35f604f82dc9af70eac4044d798126049405e4d778312061c1bf4d7588ea1a6a6b9c24f06fd35c60e6863f0d1135be11c837e9adb18244124d6b8a5a1f626b1cd630d0d35a637087e49acf1b7c3f24d6590522aca6b1c7cb0add307e1c3837f024e2cca3a7c743183d1d363a680590e9d35860ef83109abf0abc1f083649abb079418c4d5b80ae01543a84d598a4e174c4058c95081b16cc12f812716ca016a205c40d00da102a6abc3fd16dd35562f385e500b52f562f08bd49aa7015c02c83c49aa30fcc068831296fb2df464bc02b0cf931de3198c96809331dc4ed804897c30c8c5e5c2af07a60bfa2bac2a50fb101266888049179615d43c18576929f253c3e84575809234442ba8be100e5353e31d8b5299cf072c698868698ef3444024855d0c1214b4410881d189a31dc3c1807302a205542db85bd0b06175c6734d4d8db62e722bacd1100921dec5e68b910daa207c30985750d46303601c8c0c96d71e0c5b54d118c222d6a680c0270056155a673c445097d2f860a5815517c1333e4ed807299971b6c3404b95880e20822bbc5ff103915ce15482a714c501262ae8049009602040418d271a22201c4058a170e1e0e246a68a031a9e207440f8ce70f86286435386e113f215cc4fe83c5055234046a5831f140115ce2ae8d271016018c03089bb172a332c20487e10aee15cc15d8315199e1f626a6c55d1a4e202c1c488070e1e0eac1d88a0713fa35346a7c7a9173935366888a170106020440f8ce70f860ffc50c86a70dc228044fc82a7063a352e0ce8d41189535264f780729a8f05542c1444b8b6e16e422584be9a8b18cc31a8ae09a87049c2dd486f92ce21ba6a0cbb705b534fe22084be9a7b1a1c61f865e9a77009c0988c1890af1f4442b856a985b268c6168a549a73009c01585589a6f017c06388751286221a69ac2a905b534ce2a28bc10cc534c65a882fe9207257c4814d2f810601fc3164d2d85861f62491c95f1245349e6938a0e9a5718ec3b18ca29a530bbc4fe48cd91ce) (q (ReplayFast.packedGroup 6 0x3c00880369e6305bc07b4f2f82620f32796c7730d393cae013802b0ab531762898c5c9e53166c5d44f2785be2edc74e4a1388d234124d0c5cd142626845ea4f258a2a18ba791c16f067a03da790c29d08613c7e14e87c09e3b05d412182249e3705dc0fd4e2982de0cf47144f198a923c5e5e388949e2b05bc3144f1384be0f12788c43f08d93c3e29385c90aa93c363608d0e9e17202c784c5cd13413c1e22284ff09193c162f1880a9e0718a431784fb0a2d343e0ce8d0e9e032efc2a44ee99bde178c7744eff968a21b277ec02d0062277477dc19d03f9349e03f80831a4e18aa5f9c74917e53be60b78ef7867a10ba77acedf1596269c6364ef388b6127a76fcedf1a5f191c39a8029005619fa04dc09b1a5d3bc6013802b133617742ad409b80fe020c04d862e9ddf1774776c5250aa93bae0b7859719353ba66f78d59077a2f52773c033005e15ba772c63b11cd3b8e2e685f50c513b86286862e9dbf2e8c1df8c869dbb2f24405408d8b160232752c8ad01163a9276dc32d06522a7a76cc9bb158d3b5e34387cb0ad53b560e58de29da718fc0e286889da31104767c4d308d93b3623f849e9d9719044224ec188ee3b02764c08501913b1e29385d30aa93b1626985ba9d8711ac33f4ec18a4215aa75fc51b0ad53af627f84be9d5b3ab42d94ebb8e5a19e275cc67f1d6f26043854eb58a6a0b1c3ec4eb38d9e191439f867a9d632bb431a8ada9d5f19543ec4ead82a616ea755c1e70d493aa61c882dc9d4f1cd44064ea5844a0daa1f2c01d094d0f8e1f283e3162538361578e0c9d47116c2544ea193fa0034008800f12993a7e09e808b02013a7631986af0cc517162e2884d12293a6e007891c9d33003c4a9408d8ae215ac04680c69d2f027c1704e958db62eaa749c29d08653a463b18ae49d1f273464189d09d1b03540794e8b9562149c2aa4e899a6a385c743c191164d3a1623385529d0722340804d7d917235f42aa4e818a3e02842a34e7f926221b273ec633196139ee279856a9cf31c945934e378ba6201c40585271c6e103273bca5b0ebe295a73aca590eba296a3a5c80b10121d2c59b4e7388be1292474c4ad11d22c4a738c6390c6e099a737c6470cf539b60c3823a9cd7222c0804e699ca22c746344e678a362b12732caa307a629e2731c9071971398643a891f0cc1397e2cc8e009cbb0b1416389509cb714b472d81e50b06181c7204e5b83ca122c7204e5988be1b1c2a287cb170d09a6134826f03f5395e28c88749cab117c3334e53878a202a728c5d918d5393e1ab8c409c9b147432088769c97195411787069c93146c43b4e4785520e44722c0a305b9390e0a684309c83004400680389c7f191c39c867e9c7b1914367867a9c7706743334e37877e2f245b284e10b7638dc2ac440d9016201c20685b69ab32c744044d438ba6202c403825f0a4e34e46ac8d430e6a1d2402d8127026216ec2ac8e398a0234fa6a1c5d31016201c12f85271a7235646a1813100b62d942dd8e37812636f26a1c25f0a4e174c69c855909c211b402d84411a8538d61968e178552385a719c2df0a831f2c2a086629c6306440cc8cc29c5f2edc16f4e2d8a3a147c41f4e2b8d8e2e1a714c0d501e11cae3958047128105fe110817e9c4f16443f14ce9833a301445c866319d20b7a712c09f0aad388e06a857c9c4307240e28b149c3f164c2a94e1d8cfa19e412e81b69c371d745664e1981aa0c4a70bc38f03320b6a70ac1e91c27005c0c08b7c9c2311fc68d4e0f86ae1faa706c3e10601382e283848c9c131914368869a9c0f14a4233844e90cb0f941f188649103029c42388809c0b211445582249c07167c700c3450fcd37fe15280bf0625320e2cf8df68bcf37bc2f385e5163a320a667ca13199d37f646682fe9bf718cc31a8ac90f0a2b2a6fcc2a911cd37de1ab87e69beb21144454df3868a1f926f8c7f515a537be403880b077e2c726f6cb65089e138426f88069bd711842a24de99bd20cbc1958a2c9bd328cc1968a4c9bcf379c193832d1491379e5168321145d26ee1c589ba9bcb1fd45404de3855e0bfa6f0c22b0e11377e11c8c1e9bbb02ec1dc82ea9bb729c438a8a6c9bb3054c0894dd795be1b145234dd58e9e016c234867e9ba709fc141818c9ba3078c3524dcf8472361c3834dcd80e214046e5c70d130a08ea6e4c7f10fde2a1a6e3c03b006e15fa6e2c7ef159525b631d896c9b870f541f08a649b7736ec6e0caf10e2a2b7a6dfc75b0ded36f60a981109b772bc46d98ade90ab215450b4db99a8a36de38a865e9b6b253c4a18db38c6a197a6a5cd4b15d61c5456c4c978052325a67ccadf148e2ba467c8a789b6300a401382ec9b5f195415f87d89b5b1fc43f68a8e9b5714a432987d89abb055c06d4d578c9e1a6a6a8c2eb05e20afc0dc404180fa01026a5c7130e3e2b5a63ec00700120b324fbca6d139e29224f9c6530caa00624f7c2c10a561f624e5c09b0ba2272a4f5c0d70625279e3f88a8093c7093438349c780260b044e349df80ae04424edc029004e0bc24ebc03b00721a922b4c8e70d1615a418149d38e0a26143ab4981830626024e7c19d1719272e2d185d5130a016a4e3c0b313870bb4175825b037126fe29384bb096a168c236855293770aa419489b9833a0b6a4d9c4bb089d261638282530e19260612781b692ef) (ReplayFast.packedGroup 6 0xcac1928f769ebf08dc3834db58fae00ac013800b0012001c28d891112be0db62e98558829b05341b689b7103a325e0058009000e23a62fc891086db3dc47cf42e387b60bfa0a6cf71132e002c00480070796254c7e0814d063623a47b88997029a002c00480070796254c028804f106a25544048fb505c60db41e248e98f061e0403981390eea269c005800700121dec4a5863b0796254c3ac87d5004a00a438787a90f5a325c4d186ab1f421f7c4ae8961180a24c46da8b850d12070410a891d11d206743fb8f5e91d3002c00480070796254c3ea8c9713461aac31d8fa10fbe2584498868912ba1a1c49c898713063dec37c86f7087609ac27684c311d13e860058009000e0f2c4a987d70056009c2c285570b1a266a7bdc00b0012001c1e589530faa325c4d186ab054a21b443a8f3d1262256c34384970fbd3dc60a6800b0012001c7bd89b71f2e1e0c3c0807307f23dc44104f97903e0d2463e4f7b8016002400383cb12a63e843eb8f7b1a72266c7cb800b0012001c1e58953029a0a9460e880710162534387873f0e5e3d744d189a7067624743628fc49ef7002c00480070796254c4138f7b12a93e5e0058009000e1fcc3f687f5129e255448c872f1af539e65dc88e70cb615126c0cc9713450c362e48910829b002c00480070796254c18689b71f4200240058007029a257c01580270fae3ea2186cf971f6a3ec47de414d9f2e3eac18689b7029a31f440f88210f061e043d68d8100e531f61f783f518f905367d5830d136e05344048f5d07ea3ed20a6c14d0faa00ac014867f13460c344db8fad1f560024003800b1f2e25341e5895300a2013c4aa8e79065a0c844c58957053e0b0c1fa83cd085939e67d3800b0012001c1e58953054a261c4c18025003600a43ef895d12c2301445c893105b60b740ce8197033e0284051898b053e3e9436b82111296070422f86330d16197c23c8e78829b0c344db8fab0012001c0058f97129a0e244048955072624641f78b6b103e20842178781029a01ca186cfab1f4e002c00480070796254c7cb894d104e2554186891d1f923dec4034fc98016002400383cb12a60a94387872f134e1fcc7e28fc78e7e268a7e2c32d033a18d4330891f12522d1443a88c112c20b7c29e87de861b002c00480070796254c41389551f563e9c7cb894d0faa01440128029053e3e9436b82110dba252c0e089a30b1a117c319830d0fbe25744b08c051262197c4b686890e1e253c3ac87071af609ec11d430d8016002400383cb12a60c844ab830d1f8705bc2194fa5804a00a47d24fa78016002400383cb12a61f5401280290d4e325c4d186c51f4d3f0641789b69f7f05640a983829f573e5c4cb8fab136e3ed47dc8fbd9f7601cc5b5840518f93eee3018b5a9f73009c01281651f6f05540764fb5903e20843c187811f6718140394fb18806101c63e4faf9f2a20727d6c00b0012001c1e5858d12a53eae0058009000e0f2c7d1c82f12a53e5e7cb89b71f463e7a7d4cf730ab13e8e7cb89b70016002400383cb12a63e8c4ed4fa793163e9614f82189f470eec7d0c82712a93e7e0058009000e0f2c4a98f9d905e265a7cbcf970bfe3e5c00587d7104220743bd87830f0201cc0aa8f9b891e160a7cbc00b0012001c3eb80531f2e208440e87830f021dd403984bf02a23e662de89109f2f0aec0138025000e3574079861d01d93e563c1878100e53e4e48885c90ab13e460058009000e3dc27c7c59518113e3634d86a10efe07a27c5c6370c7220fa7c4c19d1e4d3c0622f8b8705be1f2c7804907920e15327c3c5991f0b0d643f34f839ef6202a6a0cd411c7532063eb85ff19013a3601380251d193df6414801896c718dc31c8b2687970024003800b079625347c1899b1efa2d8c4aa82a50b422e0c1ab8997073a1f8c7b48f8500313da636d8f6913453e165c18009000e002c5b1895506ae20dc4cb43cb96c6009c01285a107960d447984f838fae166c6804f818b4230227bec31b17052d8e5b18b829e1311fc6784b6380160024003891116c63c24405800700120b8c7be82cd06ea3d744cb87d70016201c02985f90b7617dc4db84bf0e5e3dfe418801896c7001c0048f0910160b8c7be82cd00162d8c4884f7d85c6014402782c3067e0f127bdc5cd12213de60058009000e1a9c36886d50db2268c00c8d0f12393dde4ab82bb131d3dd639a8ec29a67117c0ce8d329ee7174c4884f718c1e24427b7c60d12213db623f8ce69ed70fbc4104f698016002400386d50dc2252c73e891c8797014402782bd06a20f2c4ed4f6788c211645934f658f0e372a7b1c5010b753d860a884089ebf263c15e89189ebb002400383bb07560b327adc60912213bb62c78eec9a17067c6854f598e721cdc02d4f57839618f418180c310893d5605c82ea9ea7015c02a87549ea315bc68c868a9e9f0f041e1805a98a32024403867b026a31427a5c3b3076a3d2a7a6c8cd0fa13d2e6aa805b09c2201a6a1cd430ba6202c40383b3076a138402d4f49925a1a2259fc301167e23127a3c38104a20e1a7a2c26b02ee088a7a1c1b30cf5343e31a8eff1a1d3d063308f3f8f9a0b6a79eceff0cbd2c960cb8b249e7718e415588e6990332042bd4f3985ba2efc2a34c2b869230aa79bc52108ee15ba598c63b16613cd633a867709c9372e3ea8dca9e67)))) (q (q (ReplayFast.packedGroup 6 0x2442686c70f1a193d260e58f4887970f2c7ae4f01833a1b1c7804fc983d21a927e3c19910853c2e3b4886e990300ac01486a70d72320232bc4ff0d490f2e1e589b7104e195a6c0c02b0052267636e86808caf195c0058009000e25541d58f0a91bb149c2ac43a38746213446e465793220f2c4c986571cae267263ac8cd12ca1f7a4cec9b700160024003895312aa3e5c4a683211f8a05bc3fa82af004e00944ce88c5119a25947e389670b2e03dc1a9891d18ea36027e3c02b0052162428d87df11ce20b43538631135619f44d186c513160d4c7d2499d82de0024003800b1f2e253419087f507c20abc4c38983004e009400d830105fe02fc07680ef06a616142cb891d133a31d40e181c70a36031406187df12ba256c4738975188e20b44d58fc7103215ac279847716293f1e4c389830016002400d80070bda244458985cd1ce23f1c4034fc5800e002c0048d0f92be17746874d018a4a340272bc5a11cad3ea631a863b13462e9c4d24e5786ae3cc232bc9930796264472b898f1f52195c4d74fa98796209c4db4e57936e002c00480071cae3e4641389529caf16844db87f50016002400387e71efa002c004800706aa24747c882af0fc60e4c01580270016002400386db1ed21b544d1895f1296273c2ab86331cae22da798c027004a3cc27b7c5a11e610f2e0058009000e3ea47b783ca9f570bb420d82ee887310e425643cb8796207a7b7c3f707f23dbc0394fa9879620727c8c3211ebb34e44d74f5b884618a269cc3571705343e48885271a71320663889a498fb183c41049478d0e1a3431e8b5491d30fe43d3c60510411b063608d0e8caf0534013802918f90f2e1e58f910acb0fe441043cb93220f2c038878304fe1e343c882790506195c3d3800b00a612fc47485190056009c0058009000e15944af8d010c2a15623d3c9a71eba251c00580070012252c00c802500521e9c6408669042a247461cc6b5187132067ae89470016001c004894b003200ac01486810d4e32040058009000e20cc7ad89549ef721d44ad47a78016001c004894b134e3d744a3801900a200ac02980290f4e00ac0058009000e00a433e86a719023d6e353863b1ef6239c4ae8d819f061f7a32bc99107961e0c13f879104f20a0c005878d134e002432b8d811eba251c7ad4f5d829a002c00480070fde1fdc4aa8fa912313d6e4d1800b000e00244a5801913221aa401280291872262c1a982109b03053428c87d88acb002c00480070a363d6a1e5c99100a2002403987810a12141c281878f0f1607c411e83cb11d2002c00480070032252c35989a70eb205340288053128e36043a98fa913261fdc00580070012252c31d88210eb2002c004800707a22d4c4c58d8f12a63dec3e888e7119a24b44ae83010d0e1f7c05f85650b0a16044b34b5383963d745a94fa987de3e661d5837e9f2f0534013802907760bba7c1c5850b1a3bc27bdc14d06360c846da4f718b0a1f7a7aec14d06360c7c6dacdb1131d360631d802b004a002c004800700521a043538d8112aa20241d583bb1042264c4a683d1083a106c108891d03960c7c3448b511bc53606353800b0012001c3f78833190326bc6c78db498fb0d2c17649478016002400382af18fa0fbc48c48e9809e001c47447a78ea619fa1e5c0730f16269c004878f03e2002c003894b0f02006428185090eb2264402789a3079626bc3d388e9904223a41f781108f4f20841f78993055e1fdc38886a90c7600940148c3910ee239c79e898b128e24b41aa868704220a2424ac4950f4d0f2e03985090796208263ec14d0016002400382af054e24644c789db874a0dfa1e5c0730f161e0402980510ea21e3c00580090cae268c4d381f1000e252c00c899107de264c15787f707963ea2474c519001600240038f9887971aa40a6802500521f644048519083a106c61c821113150536028800b0012014c00383cb12a6053400c8839105a25644db89db11d23dc46408d810ea20fdc1fc878b00e523a60058009000e0f2c4a9814d003220b44db883912b223a463149db8016002400383cb12a6053400c882d136e20e44ac8fab13123b7c4d38f5d0576318c63e86030c0a01cc3c889db12953d760058009000e0f2c4a9814d003220e44ac8fab1eba3e0a6dacc39123936066408fab0012002c00383cb12a6053400c883912b23d74405882d136e208430186050c3201cc13c84309903002c00480070796254c0a68019105a26dc41c89591f2e207a61cc75b0c762f8a4edc00b0012001c1e58953029a00647bd899b0b1a20b44db883912b23eac6c082a50c7630e4496893112c21f7c4ed89570586318c4c985ff0fee26746da88e69873002c00480070796254c0a68019105a26dc41c8959131230e44b3859719013f0613c82a298fb31f440f4fbd82de03b265cc58919713ec626384c9197d3eb60058009000e18d4319894f0f0a26927b8cfab1eba20224edc2f31f56002c00480070796254c18d8f71064225644c78f5d13b53e5e7d58c7d1eba3e5c4ed4f5b9eb6259a7d5c00b0012001c0a680190796254c7d4c83312a93e9e0ee8295050d3e861f78d849f3f076c1f883169f27165c60389109ef7002c00480070fae00ac0138f929b03002c0048007029a00641e589530faa1a9c35e8d809eef165c2be4f718016002400383cb12a6) (q (ReplayFast.packedGroup 6 0x30b44a98053029a261c4c1802b003600a469789a7185e26ac1e5873f123a19fc71e8c810f4e18c44a5880907123e0c4c8895910b20f641d58c71129a264c3ef82a90fee25744b0895b11722354473893112ea0b7404486890d0e070423c847d062238841e883f506ca26dc09f8818932330bc4d58053105e2642039c405080e01ca638c33d00a530be029814d001600240038839105a25644db8c6307ea224440f8283067a0c42616c05316a70d145c149a5867e2e0a4c8c9b71126101420388911f5d263e14081ea9127014c0a68009103e20847ca878302ae07ac18c43d98eb2014c32389a70ec60f644db485980a60534013802906660bb23d3c14d06360cb46da466980a60cec36e8fa487b30fd440f43cb8e7e36020bcc17902e60b6a1d8c6cf18e1014e4d289ab112626440058009000e21644a987a70b0a0f64029898f0796265c0a68027005220d441782ed12aa26dc1d88993069a247463987df12b619a45918ed512950ace159851f11cd26960058009000e21644a983cb1072265a42cc053131e0534013802906a20bb23d3c053131e0f2c4cb8991001600240038859055e24641d88955106e20ac4d587a7136d0ec60a6802700520ec41774859912621624c4c7ef1dc9224e4c883cb132e0f6c44989b69123180c7d9485980a6263c0a6802700520bb442c8351135d2166029898f029a009c01483d905de0f2c4cb89890056002c0048007105e20d441c89b712aa26ac778853710b21f7c35386c3134630b4340485987b20f2c4cb80070012002c41c89ab105e26dc0a680270052014c4c782ed1322256c59182ff0cd2252c0e5834d131519a664b8bcc8a6f002c00480070b12259c1eb84778bfe3eba1ecc053131e053418d8db0832b1b6c3f1405393220a9c1e58997063a002c0048007032a259c2cb805312aa0e7441a8837135e26ac68083d913350f5e2cb8027004a059406980ee80a7001c0058009032a259c02985f512210c360e58dfc80a70f2c4cb899100a626dc1ed8007001600240ca89670b2e0a9c18e830d017e0c04464893107ae15ec23a847712963e8c0a6800b0012001c3f383590fc61f6448e86a70c62335223bc14d105e26bc3f186930fb10f5e003800b001206547e58966861b001c0058009032a3e4c4b34265913e074a029c007001600240ca89670b2e009c7778991054e17fc40e882111260a14029895304ca0c3407080d31fa218b2186c5971312009c01280ef0b0205945b74265800e002c00483cb132e3ee47ca88390031014e005800900a6001c0148b8306b214dc48e419593220a9c005800900a6001c014855d061a06542d08fd906b2247413289b708ee224c1eb881d0a6f21643188fad1f52268c7ba894e87af2644153819500160024003855d0b423f641ac891d04ca26dc23b88910fc60c344cd851b0796265c18e814d004e00942fc8d5d0a6e03bc1eb87d90c323f3c4038f690cd21b92449c3cb132e26440a6804f0016002400383d107a6208440f89190c0618142fc8dd891231f1c64b882107a22162430c23708020e1a42cc5a10fc61a9c029881d10421d641428b53134a2e443c780730a2e059431644778016002400389550796265c1ce81950b420c344cd8991054e0c7441b89ab07b33da43f142658016002400383cb132e0994415895484cb002c004800704ca24421ebc14d0016002400387e31ef22cf44a74265832a0f2c4cb899107b6002c00480070aba16847ec8359123a0a9c18e826505fe072c4d28b911efd09962e688071f9e002c0048007118a22e416d819d13461cfc7bf4195861a266c4c882a70796265c18e800b0012001c4a985891f3a26dc63987df12ba256c4b288b9164621641cd8215032a0f5c13283d900ee2244449886108ed0f660058009000e106441c838b13561e9c48c4215854e0c741ec80c5060106561e5899713220c74153830d1336002c004800712a6162410a8c730fbe257445c839b12b6311c4b08c570a360b3c4c38983004e00940ca885f162611ec2b5856f09d202fc061849f094e116c229801d03e60d6c0768623185e3f3416d4c2f930e260c00d839983323a1a0cac3cb132e264418e82a7061a266c0058009000e254c2c48c730fbe257445c839b12b6311c4b08c570a36261c4c1801b08ee2174430886f08f615ac2b784e90186127c22d845310ce099c1cc819505b50e6e1cd8e4488ef16243ef895d1772261c00580090036001c23b8389073a0e644aa884308b630bc65f4c73805600a435386c30d6e31ca729c603103911de2c487df12ba258445c8c5705ba0b6c05089871306006c23b82670322065400e8e5288ef261c00d845308ee32fc24f84a509923f1c00e4f9d80160024003895307963e72751c5ed08f615aa729c8431f623a8a10ac2cf079615747ec835b001600240038953132e20e44178835135626dc4aa821502ca3e5440e8051009e18643d38e52842b009c0128009000e00a407780db1aba01b40aa8bcd0c5a208c0f887af0f6608527edc95b188e258462b847f1942127c2f5850d0c4d3cae42689150b8d0c360058009000e16741868f2a9fb3009c01280071faf03cc07b8fd58292036a7e9c6d90fd11e9e7dd8b6b00e6100c3d34fd189fa01ca6eccdd900e609fc1c34d018b2234027e7c00b0012001c7e6c389073a202c4aa4fcb8a5a) (ReplayFast.packedGroup 6 0x1bdc2b787df0a8e200c22d845302f60d7c27784ad010a2d0417a88f5057132de36887e4996b10440c38386968f14cc3ec4a0f909e246c2f944f589ea39ea501c535168d27f60d682ee90ab12ec2d942e7996e020c03f807d013618ac2c285eb197a1c3c7ba8a231e0228ac4fe831b0b2e16745078a0b0a3620b450f873f0e5e285c173885508be1b0c0768667017e333448f49fd93fa3dd45118f01145632f439f8f7893fb32dc780880b1eea288c5158a0313fa0eec65a4a039eea288c65b8f0110160e245158cbd0136280c1d58cb49407161450b86c30fbe257445c8a031a6a20b4173872f143d3de64168a1e9eeb168404d44498892123a7b9c10f07093da638a86609ec717d46674e118b1638427aec51b1c213d662218470994f1afc6534f4f821e16ea7a5c5eb1e67311c6504f3188861a7a780c06300c2019465b87ea9df32d646544d27941e17fc6934ef19aee07a2774c0f701ea024406d4ee58172155276ec29f0f7d3b5e1df889097b31b845ec4ed58e221bda767cb0f1d9d263e18a898f06253a3611c870a9d0f0af41748e79875a0ebc02d4e69857e192c17682e90cf619f409884e104be016a438c6550dfa09744388b249cb72e246238ed6994f1c446534e458a4a391272bc64b0cfd39162c885529c8314d429989569c6f138c09a805a8227048c0894dfd9bbe178c59989af1bdf0ecc4044ddf9016201c1da89ae878722441e1880a9bab248c45d8f3f0cc5373e36b8dcb83ba1a72671c72519c5371e3c883f7103d3696500800f001a00444ab4d87853e1f126acc5c91dd935566a18aa1105e2bf26a1c827106a2a8a687c2c10c9a0afc4eb82bb057a372c26b8441088a1a6c35281e916ae1b5c3ab4941808e25043944cc78cba3cfa64bc5271ec63252649c2a7063a0bfa643cabb1daa29fa003c0071a8531be0038f4a98db001c7a74c69800e3cca5f9c00717e531460038f58985f001c6ac45e7800e179a616c00718a11036003840c8e97001c3a54c1f800e39a260cc00718d1300e0038e4097db001c72d4bd5800e38da5e4c0071ba92ece0038dee96ff001c6e74b6d800e377a034c00700d1272e00389ca80cf001c0334037800e00da035c00700d500e600380389673001c6e3403b800e00ea4ebc00713ad2cde0038c02966b001c6aa474f800e1d3a599c00717a92c960038c1e963b001c6c349b7800e324a4d7c007183126ae0038bec9347001c636499b800e321a4cbc0071791264e0038c6e9323001c59b498b800e2db24c1c00716fd24560038b3880b7001c02d48f7800e2cca448c007163921660038b348fd7333c041807f198d1f1e09a81290705006e2ce801a8b8f11b42ac401b80363dcc2e387d70aa61a7e270846c80371a7c00d859b12a51a7e00385c711ee2fcc7b987d70aaa04c4405401b9ee6171c3a4873f003600622e3cf73100d15b609381108a6f177440343d7849e08ea134c82d12a10536095843080e71934352405390622562027c0071dd100ae2308459164900a632687730d3d009e2b784f10ad900960e482690d11006e00388f7106620e44aa8edd12b1002e19d83e91b49002619d8316800f013c0058009000e343c0058009000e30b44a980530036009419e8958804b30bc01289aa8037002c0048007185a254c61789ab0036265c012c82f136e3eec0398fb480370024003800b009e3e5c4a68c2d12a630bc4d5802b13461b0c29b8027004a05bc0768029123a0cb45d9801a8053014c0128029053e08441878432803700ac4d1800b0012001c61689530d860f5c22f851b009e1fe429b8983003606741968e3b18e62e1c69787df0f8e1f3431c80a1014625744238e79122a133c2e3404f80160024003805312aa013c4cb8835135e0d140038009001625540278997106a26bc41b89ab132225340a683291316168464b414d8012001c0058955009e265c41a89af1322253441589b7029a264c154839d19fa266c41b89ab1ed201462d087ea809f001c004800b12aa013c4db88271eb9013e029800b0012001c0288019185e26bc19f8991009d014602983f5000e002400589550a6e00ac4d18859129a395c4a9804f06360cec48e86c5033a1f7c4ae88b9171a24645b588911041013e02983f500a2013c0a683cd1df10f5e0058009000e259c00480070016014c1eb8019185e397c4d743d780a600940058009000e0f5c7758958992f014c1a184778dc21faa1ebc053004e00940058009000e03542cb83d701e60d144a9882f08ee26da29bc0530016002400385851bfa254c64b89671d1a0cf44cb8835107220bc4aa89ab136e14dc7e24c97801600240038dfd12a616244af8fc512aa20d464b89589bfb161470080529bb320dc00c4c9780a60cf464b4db58c9a1e247af4db18f0a207a6c0c7ab0c55357636b8c129a5f1b1c22f8bc3190134061c582a912dd335613a8432992f16747984c81833a3c043e68b8698e7115431b866280e701cc0294c718a261ef24d3c85d00390536029814d07fe207c1888821050622424c8c14d1b61261e28d88e69127146c2b747a790660062334c5b30a121c121ecc33d01aa2ff21e5c0d50763165c603402b8056002c0048007005230b44a983cb12aa20cc4d583b1001600240038c2d12a60f2c4aa8833135620d44ac866900a6209c4db83f511250f2e0058009000e))) (q (ReplayFast.packedGroup 6 0x2fb25eac04b17a92f260258bc89767012c5d94b7f80962dfa5b6c04b16d9003e025800e801b012c00640118096004259ac04b16691d3e025874e9917012c6454b2580962c9258ec04b163934ee0258d3a92d3012c4b449b7809626da4d7c04b135d26ae02589aa9347012c4d1499b8096266a4cbc04b132d264e02589929323012c4c8454f8096153a287c04b0a1d262e025898a9307012c4c14b6f80962dba02dc04b00b523de02588f69123012c44848598096216281ac04b14560034008800f00761a8a819c04b0baa174402d50318a4a164c2ab502f817204b40978f550fae1552683c58b1a0d3da631a8f68a05b096c0de4e998096004474c4d49809618343078d48a05713842718558a0532bdc1ed8a9c86072e2459190050f9a0c0a813c6290c5a136c28b4e79809639e2812c25f04ba0bc26a8c0b506923542811c04b11221c1a74dc04b00223a6a73dc04b062a1a8473d869ca043140c29685bd07ca16cc46dc1291f25105e41988351539091618f81cb0d5e18cc0ce8663123e24a45c48b231152230404d868b05fe0c0c01281fb05b60b7c2798141048a105c08e886f11b5407e14181e897bf16545ef501d8096176c2ef805aa03720c4550501995a61fb4568501795ea1fb457b50118e161c1413f823a9667012c007800d002224621e0c04b078640441e08b32a02b1c143848655202709f411d501180960f0c2f18c2e8787012c1e18806a01f2a6c4178aeca01b355457c500b94f620bc54550098096209c0278a5ea00f0d543f3500583961aec345447786aa11da68ccd190ae1400e27f84450979400602584b500b6173c08185b69fff1e444124f93829e3e4a7fec82714bd3fee367869c9ff31634361845f093d3fde08383849feb1d8c52c4ff38a76198a0d0c1cb039a06827f8c16f0c593fbe31a8b109fdb0a7421a4feb82b218aa7f4c04b0f7e1ef414e85151666265c4074fe78e1e14343de4fe587c20abc18340cb8196019a7f1c5170c4d3f860b386289fbf20a452d4fdd905629827ecc04b0c3e05b458e87c09fa316542bd4fcf905629327d2c45f1f493f360f3869c9f97239c4bc88189f8f12ac5b84fc588fe1d8c69e4871809612ec25a8107021e016c43880689f73117c2c3851b0c6632847d9890a9b6f18d46db4fb588be161c28d863308fe1ab47d9890b125a328440986869f6730145dc865f0ff615127d7c7151a793eb622f8fa988fe3e963568d3c98ef146c2c38c769f47292c1578a489f3f135425f4cdf863a337a7ceca83033a28c24fbc9f7145d3e5e18e8329145d3e562de85b3025204427c9c09902213e0e02588211cf62072634c04b001a31a27bfc19d142d3de628e819716513dd6069857c99e339fc6784f4186860e1c0c381ea9e6310147774f098c223c063c5881c9ddf1e3440f4ed5850a1e5a746c04b001e004400689549cf705545b74e6d850628aa718c0d90af928ae0258a2a9b731bb46dc4d0b8e32342a4f5c2c713d51e56025812500b51e4e3c980710f2932063638c80805700840154e21804238c2708c0311c41381e35b8e109ba318d476a4d0186523402509c741142525de35789769b9b14246e64c998c7632626e7c6b31e11329e31a8ca69abf1dfc6e74d298ca23742693c7f51abd33fe32a8e8c80e71e140394cfb86763e7a676c58f1ddd33363248e06997b09ec736406589fe0192337c66f1e610f5e0c183d6981b012c007800d0022252a601c04b001e003400889589763012c0068011001e275a5a0ca4303be2b92596c04b181928ae0078c02944f0eac4054a2392ba22e469a4a1f855e0c0a50dc3e11bc528661ce8a17863a33b2505c2c90fb1281e0c0898e94030aec06a8337062927e636d8b9e91eb1b7c47a492181720d3417648f58b3e0d643f448ef87b6324a123c247048a07ea451c18903d11fae18f819d1c762edc69a41b9830606e233ac09f05e112b611c870687cb14b45d8435f802602f219cc3d311dd0bd660288b91e810b9e37087e285ab0ce43f242b9854e0c0a0b9c63902e619820bdc303114607f204dc6330d1102163918cae8107086410b818103790196222848e80c71cbc40340618f361c1a025c0830096282c1738a2700c60184032809b0b36288c41387eb1455020e0258cfb1415012e1738a27009628ac4138921013502062e0845b0a8901fe04f807d817e03ba025c2e7144e026c2d08a23009620cc50f404d90ba0f92025c07f1a4e026c2d08a230b0a0b9c51380830102012c02680850d4e01f450c877b0d9e1b5c3e08a170eaa27e422f8db1197e2ee441a895d140e1f7c1fa8327140101f6042807f013616845118d270a3616141738a270106020403e87c10e1e31dc0bd8a170c761cb450d407f810601fc596417b8102020c3e0870f08fe1a9c28d8c77142e1cb436e8675143627e40bd890b125a2574650868b0fbe17ac0e5832f104628041fa8a0682f71fbc5dc8beb1312151c40182a5013e0b541c48d2880fb026c693847f010a1a9c2d08a230a361614041807f00fa1d6467f8d1b0d0e17ac4968933126218ac5dc88b512c216fc2b787df0a8e02fc18d809f01d90216693809b0b42288c28d858505ce289c041808100fe1f143e1870f0eb21dec3ba8cff1432286c23f86b70fde346c34385eb125a24cc498862b17722fac49c8989116a25842df85450df2) (q (ReplayFast.packedGroup 6 0x4516119818ca2871004201800ea283443480dd01b15e94436414910ca2372bbc3888af4a20f441c88d51218406448289fcdad0fea2a3289ec28504fa1c1a89dcafd22732a8c41b8af6a237446c57e50d9a1b22ad2890c01708de11ac325867700ae134c890913782b205442dc51218026003c596811104fa16ec3eb818ca1ff101c202800e824b04940884203840643fc89091370a4e01bc03884130c960b143ec513780de080c8908017002611b402b8111192d44d65628b9915d143fe89085270c1a43fa614c2a9185144ce1c987eaa263295c5288dcf14b144be35281890fb1448600b9121095e11aa095c0f301ea04ac05e512d8c761a22895caaf0a362afa894c52d0af5448610185f72241449e832912586660ba2891ca7f0a3629f2890c06f002e004c882d1050b7116d600b80130a5a16d4882c11100ae11aa5aec60d0b71080e16482030a4e2d74101801708da134c882511d9a8a447288fcad715722b5423f8c98a23b198c6dc8a59033a28fa88dc7ed0fe62bba884c4210f8143ee5ac8dba9d233a44576469995ae1d8c56a42038406005c34c86db08dd1a662fb820321fa1a6400b846b09a61b3c36e86770c960b2403890fb0b720df40c681ef07d24036861900c8d3318343c091090d3144665768db915b5445e15087c0a22b2b744f88a2515ce291453b8a5f048b0a9c12251138ca21f62888c47f15c5443e0f7818c9a8b351456b863b15a9443657b882b1539441e3f687ef15e1080e16491070c9643e42fb8203220d442e67f87930a15080e88486770c96080c164801708d61a642698cff0b721e4c1be86970319442632582c91ad5441e00b9107095e11b2883d0fd220b149c881c5f70b65440657a8afd105a2be2101c2c900e2005c1ff860d21f6080c880864b0cee1b4436f87d903de149c0c6846b06fa134c2dc51018c1a43f429390ff969a16ca87ec01708dd43ee87d84af208d43ee2dc90f786e22032101c2c921ee192c10190f98a4e1f62101d0f70c1a2d7c33b864b07de0ffc16480170d4e11ac37484d319fe16cc2dc85190a5a0df41b8818d04060ba487c90fb15ea2a8441c8af8a1f7105c53a8ae515da2bcc56082a708fe1fbc67850f994be105c52e46998cee192c164801708d6134c26c85b90a160df42488699031943de3068b5f0dc543d6293846ea1e7136423550f186360c8418a8da4a1df041c0988384969f2d3c17f50ed857a1c1c3988b1d1fef39e47fb50eb82aa053c1c350e9829e026406d50e78e22439631a8f3ca1c711fc28d849f11e22252870c05700b20f3286fc0f71b4e010286ec19d065207f286dc2cb070d43662c485f5158921562998854a1af0f741ef8b12a1ab06cc1a382f09e0b24e4496499b9e0a266a869c7d30c8a15fc2be8505089143460e487670d11433e0b785970692433c21a8c3105320a7486886290c5a1454020805b026603da868c6010bfa424a867c3490b2e05bc83283b70a2a3c943168e370c0217f48498299086642543e05093801e424a678c63b19e1433614a90cb87e210ca7bcc45f180a2ee465d8b871d0215347bc8544a193149c64b8d3f0b75431e2e985270e96201c39a8bf3024e04c464b85bb1a7e1562862c83910662a8c4d18afca187350c860ca9f10562bea85fccbf156d41a602d906520d142f634390bb976a1f7a85cc785104942de3ea82eca16b14b453550b383522df246fc1af05e10f9e02f88df07cd42c605c9030a15f00e418c50ad867a0c5a855c783103d42a620284070021429e20390a581a20c5a851c489007542568489094a14339b4350509f89121a9284ec3e90701426e28b862ea133265c407509790662bda84ac1590a120a14849c00d00222542848c50902b20a14007508f87e62cb415d833307e231a418a508d8f121e1c634508b954620e457b508985760cd46b05087802200340078966a10b20d4573508382660974271805aa103016c2348552a0ff19443278036a0fb13e4246507b8b3a40742aa5079808203d283bc52d159140062fd9000a0eb0d4c0b780f0a0e70b0415f8950a0e31aac19087dea0df146c42b4fb186aa10b4217829b025e016a785c76b1e153bce7d88ef2a0db1b5c6c3506b8ec618ec7035069816a0baa833c1df062941961dc83b700b5418683085b6a0c7149c64a90618b66041c25a805aa0bf1f4c38689851979417629985351295416e3728c4ea0b316445de50578bba202a82ac7f7150141465f986730262156a593c9b720a2202440385e518d90e5e7868bb7139d0e56068815a86cf0dac1b382b5056e0e5c1ca8b26a0a7202c40390518e8a31b25fac9bb0c662fd2705c69d1c161a8211ac235001d413e24686a4a09b1e4440f504b8a4a149c55b504987520e9c02d5047901a41161da83b300b5410e3e9878f104a1414352504188fe215a81fc5dd0ab61554294846ca07b0c8c15881c305c540ee40f882104fe142400650398eee1de40065037a06e28ec35c8ad4a06f1aac3628a3c9daf2b743628a448097012c76b4e37809638da743c04b1d0d37f60258dfc9bbf012c6ef4e69809639a2027c04b009d001e025800698df012c6374c6d809631b25f9c04b17e53bd60258ef498a3012c6284c2f809630ba2f3c04b0bcd3b7e0258ede985b012c616440d809610323a5c04b0e95307e0258c1e9833012c60c4bed8096) (ReplayFast.packedGroup 6 0x46ba4d2c3ef134943f6038827d04ee456c69f8f4f0b7601a41b8810708ca46c27c8c00d0a023d3e29a8f4e934b46ac20089a50c1a352460188351d19269620091ab140646248b98c031d1a20d474c4423900e45d48d590f9220a26942348f910db63ca420980710a2e166c2114f91a20a440487c89a50a4e119c88291ab04063e44209828504ee01a487e9195015a1552675d065058233aa87ed1ab2322104a7c8d10522ea46ac10183f122de3e427d5cf1f00b53e4687c89a50a4e47024d2d10522ea43e433b866b04061a9c4d28f910db61b4436f8dc907a243f47d585f522713eae8d5841300e234fc8ad834b1f5545765778a7715ce34ac52250fda356104c8ad90fca27345748df8829151a2bbc53b8ab315862b9c522913914bd46fe5758a89157e29cc5718a4114b64444154863b0ec645fe18f8ce6a2bb2a3c5788ab515ee291c5308ae9158a29e489cc2a922b93e4688289a52356104c13b828521f2080c22891bf227244042f58dc90d4e1b3c2fa87c10a1a45fc8e18ab11582161c7c851c3904e4734577517fa38e45fa89cc20321f245d488289a52356104c0388d3f239244e48ad86770dd20d1c7d5d1c320ca119403482c101563eaa89cd1052356269420980711a7e080c8ad917521f219dc89c8349238547365598ac315ce472e28d906aa3870bc404985baa37f46ac209915b237d3e465588a8b15da2b945608f9114b945fe5478af1156a29845748ac51f230aa431d90e2934b45d44d291051f224402884c79917613e4687c9175220a3e4410185f50bd60fc436e86cf03d6442428c85330a6a41744b3895112a641ac4a75109a38a0fc48d59109058e16ec088805722fe11aa884c3f10bee004487991089f23441410191c30a6614d47c851c98d9e44028e3d1b5156939d673a8a60a38b134c220846aa38743e48e0c203237f19ac87e51afa31216ca882d0f90406441429390f90cd6080c8d75105a35619ac88291ae990f29a46438a36a37b419417751058a6614d48c485f9220946ee78b8cbea2eb201c8ba51b9951629741548364a363098402d5175a2ea43e48d891b78db6406a8dac587158946ce5788af7158a2ba423f851b0c761d6c68d51b1a01a45d687c866b040645d429391af8bf243f28bac5f922e946ae0378d3f226d469e154838b06c945d61019175234e14cc29a915b00ce10228d3c5b70b66054469f917980e210228bad0f90cd6080c20390fd0a6614d48c49104a1fb1f642db85b3013a462287cc20321fa149c8a891792192043c1b8880d231216cc87c83eb07de320c2fb9175212543e687e852722f2080c864810f231216cc1b8880d06f645448d391ab082201a422190f8a35b1d8c40c51ab8a4e46a62fc85b2a34f0fec1ff85f7234b424c746919b9056300a2c8c5911671462669f844100d545e640390fd22a2149c8c491792202166c8cd519385760bb27cecf9d1495035e2c780d69247248c497865f223d461e29391870b713fd67fa8a56a2f343f48a8918922f2464c20951a395b62bb457c8ac115ca3f1638a8fc4a33b29e41908a60a30f024c2aa5179a33a462487e915107e23ca48bc9186a3432b7c57e8ac51b822ba48cfc47f1a79035e2be8bbd18d2035c242803aa33b462480d90fd22a246242079193a32609dc1428527232a466e2aa80932191466654b919790562b7a8cac61b0f81464e87e91918a4e01c48c7cd3f0b65463621f848ca233209c88c518b95de1d8c57351898bf2461e87e91858a4e3b442d951838a36346a7e4c6d91f9146060068018a2ff17dc008517d8a6a45ee4aa8f7d12a143f687e83c9226e11bc2999103002145e62fb9093001a45d674688271d31459e2998f9192aa3e444a85141802211ba598c1cb166143f68b383c904060a1414083eb080209dc8ad85bb0b66043c1b88069101e43f2583cb0714ea0c7454f4b0796022c1a87ec443228e43f422886a70f8217d4352914115e22bdc8a68ac515d2247c5c48dcea2cf080c8b39174a2ef0aec62f5175879244dc8ba89df22e2440a8bac3c90b7614cc23751738c1a16cc8b8c5330a6a01aa4efc011001a277c238510998d21e748848314a2df17dc008800d22db424c7c88e8ca2d745ac3fa87f3150d45ae54787f715e145a656f8af115ee331457d516780da0f24101915b229345242dd41258a361b02049c0930249459646c87d0a2c344ac8b09163906e2a428b0d12b0a36457e41b8a929b93372454687f715dd457628d8c38a2b714cc29a806888471f9c211862ea2b32b7c55a8ae91f722b12880d101212f425c57d915790522bca8aac58d155945366dd8afca29311bc239801513bd451e26c8472a27309dc1429065224313643e050fd887e11ba101c20321fa45440079121228e452489c51478c9619dc8a35139a242080c87e9151001e10048648371101a0fac13b8285002e453480dd13920362bf289cd10d2271454e56f8a6114f2291c5748aa31b820a9c18f839d12dd45363e084d908d9448610190fd22a2003c13e82852242192c383859d2299425e4139096a2a305640a88c94a29f05b402d514d8a4e004c2aa81252191446e6a5911b15b9452e13b82850f81448689091498caa44f2890c06d21fa005c00990c90222015c23650fd8406005c89090fd0c9619dc8a3800f021a05642dc8d3f096a11aa8a3c2c90502))))) (q (q (q (ReplayFast.packedGroup 6 0x48060d782e8a3ff17d45de51dd905229ca767c51b1e7931ee2388ecf18f546a68c290c9163e15526d1c5031a7d31ee63d83c923510df61be91dd1b46018a8fdca7b07b6298a8eed0f508e247748f4ced11d5947768f4837d23f6477414f805709a611bc8f285bb23ea36f42aa9039232947f61c98368a2db003c8b651fb98920df28fcc655046a1c1a725c1030216392c02d51f780b608ec0588068a3eb16cc58f85ba98933b4437387731891392e7258066a3e72b0c6508ae69f4715cc7d1437da1ea0df28f8c313062200dc0f08c68a3db0f845334b1f82a6024a1bed0fd232247942fa85f70bf611c42f5916b04061144353846d00ae13648f691f10dae35141be900d053e1f043ac91f3104e44645728ac1163e247a8f9cae715863f5461b8cd999b220621bed1a121261d641be51f18bee17ec373900d0c2e47be007916e8c2f1dfc30b51ed8bee34fc2fd91ed0dce16ec7c983c719f640328f6c5bb1f2634941e381e706313f5654683e114ed36de8f683e11b6d271e07b89c71faa03ca6dbcdb7150547b68f68a6c9b6f36dc54351ed94e2376c6d951eb8b1e301a8f4d19120194796768846d09be16ca8c8c2031b0945060ce8a5ea1fb201c6d1c5d318f5277e3c1861785321f021e3c00d02210df614b87c08407080c26f83c706fa46442998441088645046d189df0cee1b6c30b91c123ca00442fb90fca3cf479c3af875d15c1479e571876315d547961f591df0766406a8edc5f70a1545fe153917e88e3137c2e48470a3a70af48ed50158db611b21bec3c7040640548e99191078e14cc8a08da3088611041be86172201477e13e827704c1185e29991e521f90df680a8677078e464429991411b4610fc220820309be173c02d86170a6616f41be837104c21eec8ef514188861104299870b227a2c3c1be85bd02b2450280ac203078e37bc1e3901522020fbc8c451e58802183400851e394da0c8452a50158406172480a51e184621c2a80ad015078e080c6f7cdef132140561e391910882110c299901521fb43f42de51df84c2452c3d8850b002140561e39191088210fc8a391df02b217dc80a8010a3bf100420180110c1a1e0428551dd8dba11b26d1c1591b452ce63ec82cb05922ce28edc2c90375476630491d916de20728ecc6092251373615e8dcca3af44f411887070e1612e43cd51d582aa31a28e9c99123a30ecc3a551cf8b9231fa8dfc66b1b221b4c59e8785231a228c352436f8a660dba753c7d91b5e0b04033436f802a12ec1b743c793be19dc10184df1d4e05648c891bf239e1b7c02085f50bee173c30c85cd0c2a004402d827d04ee09848e883c707e2106c77451d19816419420551cfa37e464475382030b9a44040ac86178bee185c8a58010a39b20bc4168a9ca383173c02d51bf8bf23a9a8d8cab30a362b0a753c203232200542998ea6a35f2ac4560858715622a2c5768ac115ca297428d8cbf0c760aa478b51aba24e4032762c06f1d89464610185c9232144c68988a5aa327419486a519198fe080a893c2bb224d45d64808cbe969b2d3469f4417882e45d28c4d16715f245d65798837153d459e20b8aa110722bd219bc337232545062848010a12b0e4c1c68a4c86f3137c1bc847293bf080c2e489de9f23419417543798a4e3b441bc846c9d8b01c42094ea788820dba6d1c06f02a234fc2de4ce5850a20724efc2030b23137c2394423829618b21bcc01506df16f409481510221080e101842313be1644335913d06de3394233852722a20de46d18f9100d645bc36d86d10f363b1438343798a4e368c40d870706f21f626d1c527192a0dec61a436f9d4e0ecc1da836f00b6134c3854ce59b4605644ef84230b2219ac89e9095040647148b3850919ca45ba84ac5910cd6277c2118da31036459c38385ab1d8b0de461a4da393be108c8e28da29b9b39e4177459193be37342938591101a0ecc1da83711d8a016a2c8d1891b9a277c8a091750846080c35391511f2217ac29383d11da2459c2dd87590a1242541be80111d1a1fb4385916f0c621934606881912f624bc61b8591210d46262fc9140a2eb277c21182851da2459a8a0d1851b9b277c2118203079244dc7a78da31b9a459c2849140a2cf1c1438487d306fa16ea6e6c285161e01a26d1c5b30b721f4c1be870a93bf201c4ef8dcd08ce080c8a884230cd644f42348da322ce37348a8842313be19ac101846708d217e46d1c527227a32542d98da3022212e402a81270246404c406870712aa45d44a8882712a6339636d8ce4a2eb16cc25c877522af145c3154dcd8846277c335913d0406455c0ac8dcd002237828abc42313be19ac10188551bc1368e29a8da3001943e64aa87a712a537868e290f908d5277e40382030846277c8c28de10406108c4ef915122ae459e209840f1e5245ba8abc2030846277c767c5f92309378621182851d9e378280ac277050a1f048804f5995f6455c57c49df879244dc6f089df22e216cc6e685091eb2016480a49df8792277c00885bb08e21f4c87cc0592021378614289a59bc24052211c80721f2108c33589a50a4e432487ec37b0fb1269610190f90cee108c87e91ab134a1b6c8e28f4f22ce45ec29980110bee44128b3cf4f07de45cc89ccc03002237666ec8e8c934b080c87c8677084643f48d589a522de280c8b391059406) (ReplayFast.packedGroup 6 0x1a9c40386e912a6253401c803700d201d4470895500d641744b390f108fe0c643ef8e4112ba25844ad82a718ae24c46238989093e3284683894f09d21c143ac89468dd308ac33b852721e6471440391870fae1f4c10186e91b0a488c6ce900c8dd3149c8e2822b0a5a124410186e91b9a17dc410910a9fb714d47ed86cf100e43e47ed8697900e149c8e286cf0cee08ac1018cff22021f5c3e9921b0d2e35dc82191448d2f1f5c3e991b7070e06342d6869710493f6e33b85350a5a149c3eb8519184608ac22886a7238a201c8c3923912a6257c4a68039006e01a4035905d12ce161c8788fdb0fbd48e61158527238a461c23584d900b2015c3eb87d31846080c91c923d079e488c6ce523d8fae0e042d68626a473149c8e2822b230e11ac26c86e9247237363eb87d3247935ce11c8386984708ac10182bd1846490426f8551206639e46b98dcc80a700640298950a48719ac3ec52419846149c91b523f952e1c5454d4da9857a1f62134c95304d2006263fc5f922dd308e63f8da90b42080c115846f0cee30ac6118d852019488e2fb9222a47b003c0ea91449b5336a4237521b821a183c90d5223801e45146e982750f81485e2d68386a30f04342fd85b89b5308ac1018677230e1b6c6d451b786ee08cc90d8b5d236d36a66d48c23242d48768ad823ca42f361480d52099b0a44028a2d145001d46de307800ea30f08ac6118677230e30ac80651b38b162aea8caccff00d6464638292070f35461e23584d9226717e43134fbd8a4e47d42aa447183ce0c42115c22b1f7a166c78780e708e2149c863ced123e90246048898e9f7b11bc073c0e7218e039c63f880699d746cc55a40e781ce172407384690a4e08ac36d866b19d644cc2cd8fbd0aa944ce2cd85270cd2145c6cf5095945a328c5244fbd8a4e47d48648d3f00de024a67bd2070cd233da675c22b232246da073c22b0da21b6c33b866b2322080c7618c7f2412136402c8057238a31fc3358ceb236e039c3ec86db0da21e4c36f80410a5a14d424880bd23b648b490e80db06ae3ef2073d1c519d61b7c36d86770cd60d2c17691f5188a039c21982a304e609d40c6915a9dcb1c7c8994ee195aa28f454c89bb14ad35f645b8b2317c134961a882e899d71f5c2dd8ead1a4908ae8e7822a99cf33ac8de82bf12a52f860e58be08763425490b8a4a86fb0344634422b900e08aa19bc52d0bea16ca115d19106fa1144353822b232a488c36786dd066e0ec4293918723ee35f45458aed14862b9453a8ac108fe1d8c31d83e1055e40346738ee1063e16147728a5c9afb48dc6be51f795f62bc45748a4714f22b1431d83270b1642f623f91f6876347142358057217a17d42dc8f930761484e413915ca3ef484c3ef50bd8d4e08ac6e4837d24461b3c36e9191066e16d485e91ab95162bb45218ae5156229d456082af1a5618ec28d8e7ea17b11ac26c900d23863a4e2f58d9c8b6b2a3c5788ae9148e29e46f082af039618ec8fb886c866f0df491186cf0dba46541158203066e461c2fa846b00ae471429685b50b723e4c69285830632123c03881ea866f46441be92230456080c19b84690a4e1b3c36e86770cd6114435391ab201a35f457d8ee10b0a155405b833d02de3a4c5e44ee195da2b94560847f193224cc478849f0b3a05bc7704d7d9afa209c5738ac3148a297c57787630c76162c196847f217935f65478afd148e2b14530832d0b160e4c15487df12ba16746be523b8f7610ca91cc5f70c4d48de2ce8ee4866f0df4911846b09b247148c886cf0dba46541158dc90cee19ac1018337121240346ce85eb23862a2c5768ae515622b0452e82a9246b18ec919c51b2463161c8204909951e2bec5788afd15d2291c8e38de114c20aa4196898912110cde19b80930b7217dc80682bb066648bc14c87c11cda374c0488316a45f28ac63483169e672ba455a91c7158a37842a48f3311fd461e2fa858f230e34fc27f8bbca41f0c6c1785195845601bc69f920f232939967328a8ea41f149c75651f7926244d28cac06f1a7e11ac26c922c9ccf0f6c53d4de19cce2ad2115c37d0cd637842349191244619dc101922f0a4e19a4806916d0e0e47e41158c95232a3c7c128829d0c3e10c28cac23b23ee0a648ca8554a2db1de481c916c8457483c5e4822b078d48be1be8de108d2488c725c5fb192a392c0a387af0c5537861be92230cd647142358de10e0a1c2c26c8777046a48b62fd85b9028e18aa915c0b720f519a625c8668a4530a44130522794c20cac551522585760cd41745223a3224402910c257079948268e2846b1bc21c14385920700ae004c904806f0f35487e0938d24a20712e4881521d8fae0cf48f841e18fae0c6451581e10071486e4128da30b7109b61b4836504da08928fec7f123f94866101882098f717e463d5217873a29ea90ac77510453a0e4268e829b1b049c6c6521392c224c4802435b86b603b2643ca7f14d22a4c1e98c869d9b3b3453741e18fae078418c521188fe18ec1578856829b04c40a6520f80aa0414034823aa41b0abc53a50fd976234a44eb4091812200da1bed0fd06f9482e1a382eca413044411a85090b71481e382827f0e153df60068e8d001e3df4849520594e6296c19082dc8217042c033437da1ea0df2901c5f9220131ee4128da30b650df61be8c7b2201)) (q (ReplayFast.packedGroup 6 0xd5414a84330c3a401a092d01b1906422c22184510d4e04946f08574824b406c8728c832036441c09250e5857a0e941a59104824b422c88d844308a21a9c3ec82a521ca20a45778ab3148a2b0c56e812514bd4396575912b21ca2b626ddd10b1b6629622bacafd1b762d1456f8af10c6a441c2ba886ca21736cc71d8a3ea20b0dfc139842ca11719dc23283c9a0920f2402d506b853210c280acd8d1b793f6e1ba91d304c105c640380610882110c2fd85f70022481c10686db0a6605c48a486db0a66166c8d44cd98ec633646774c7b8a66155407287e682e3018422084430bf617dc00892070bea080c1068d850daa1b8436d85eb0a661a9c2dd810718f6187c0b8816f1adf35bc8ac8afc9adf35147e28aef15662b9c6b78ac29f8b20ac54b8a9115263ee454c417182e20d74221801708a2118c696805b19060a4c3e092370eb206ec88a91a104c220ac1c48a971536299454c8a33149a1c5418f82a712dd31ee22085330b76041c2fd85f700221b6c63d91471ba716843174d8b90562a5c5488a931f6a2a6263dc6d50dc2110c00b859b08c634b4317805b03da1eec3d78d8a841b018422085330b6601842208533002a083463d85bb1d5a15b44074d91a01a1a9c33b846708ca1b3c36e8d731212449c2da4d73a3862bb45728ab1158218ec6b7c76317e131ee901820d00c211042998015040616ec7568dbd0ada17e40918c7b201933ae558851b158131fe0c7912698f717dc218829900210836403820c98df308c57d8c4995e620c454f4c23a39a422a5f8c47f0b0e460a4b3d00f105e2a4454991cb15312566527819d146908360308441088601d429985bb020e3ab400b8203240617e4806916f0532083430b84d90c3e4124218420d92b217e42fa801722de480c80682990bd61144353820d228e1f043ac91a12386468a106c959002e17e48b79203201a0a6410184630dce016c824894d041a10b24acc5f9002e19dc232805b129b40348b79049079119a61d383c9845248a21bbca7507b62a7a115c51b194107560ce8a4282e309cc114827f2242016a03ac5331d5a19a4903801080c3080c115807502e2201c0308a030b6631ec41081d5220a34fc76882c9222608b403886771891075611584d3202a080c80d894d074e0dca030c2031b0a08ac03a8171100e018471c8ead1e9e080c22883770592444c1e4901b0f2617dc007823324861b9414a81d4879f471c67543c9845601d40b884511846201c0308e391e9e0ddc16485bb020e3ab410186db202a11bc02c83c906fe320c1e743c9846617dc00743778d4e253c4aa89511052006436d86d50bea250c4a58fc512cd01861018d85040608ac5f8817112b201841bb83c892b31b6c80a8ed108de13647a7895512a220ac4ac859b1b3d312633586df1a5a443a5e8c929054e0c7c5e8494d89a640548bd4061840608ac5f8806107933d3c8bd40619da2080c1158bf102e201d433586d10cd2018461a43778b5e0e04165917a82e301d4115820302e20ddc1e48dd320c2442c1d391888793203c904437782e201d4115820318920ddc830910b074e48548064377840608ac03a817118922fc44a683c91e9e16ec756806906ee1c24403877522dd0f2626983c918de41242fc900c929b080c115807502e2312433588070bf2253480684d3209131261b9880f1892280c4a98955104e48544a84c4986e631247a78ead00d231fa624c3730b5e0e041c182cb046e1c0c033881f22dd2fc667f85af04d10dce1648d6e80c30b2c1b9806900c125362dd83770e1509a61648d7282e3201c11580751fb638e42dd81071d5a17ac4a6826918922fc416481711b22080c22886a7201a17dc2fa800f04660a641bf83a700b613643e087590dce07cc8d091a3104e26c44f88ae715862bbc835858b19de11fc29185211266099c478885f003a12927edcd9100ea47920eac1d5050d36463358d9117e113ee27d85090f8136461158075141531ee2d985b709a6041c02d4c4980ea080c63d4bf180ea08ac8828e391e9e3ab403485f9100e45ba134c22b04062fc46c88db51fb6312413482c90472003c8a2c10d070d312636b8c4884d32fc48a2864d00ea08ac13491b785961f62885c0750456442c8305145840636c27edc80700ea2fc41158db50c9a34b48e482030f0a35b48df4bf180ea08ac1018fdb129a11bc76891e51e9e3ab45f89145232b0b24889514580d245bc637880e929b01d41018c7b1299450628285090d49410e1648651228a078c0074fdb80ea08ac33586cf1fb6410c864510b8766203287ac22d0319410e08787d906ea0b2440690f89fb701d436791c50b66374e2fc894d900e440203ac52700ea11ba4a3ca2913ea2b7c5238a61048a29e203ac52700ea238429a87d30456080c36d91c5128e36148ca4947900e1f4c03a85270cee3b0c26c852d11c212448e286db0fae08ac61182030d4e251c4a68793203648b48ed800f04660e1c2d68d9c9b9b2b8c4148ae8929b1b6c33b87d70fa6208440f860d1ba61e5a4a3c5350a5a1f5c28c894d007200dc4aa905d12ce00644a7831908fe1fbc72082a719e12386368846e80eb01d487a46e9a282291234bc06900d6019c88440758a6a01d4367880721f21a5c03a44e9a05229ca03ac22b0a4e3f6c8e2852d230e161429a87d70a321f4c611820308a2) (q (ReplayFast.packedGroup 6 0x2bec5238a61065a3a24484895d0fbe162c1e58ac492132bec5308a47065a2bf4547839305522bc457488b913120b7428c809f079615644844e898d4e403469891f70bea4052186c30d1d122be45778a4514be0cb48b987df0b1642728b9cae70ec625844988cef21393a26744852721d134c669885c922e60f2c48451739b923a245738af9151a2bbc5228a5f15660aa431d832d0b1a33444ae88e70a3642761e58ac29d13209c5728aed14ba2a2c5588763055242744968cef1d1142764c4851b1d130f2c5604d318b7e37247d185c9061a28a44da89f515d22bec5478afd15e2291c5308a79233a2ad431d83930b1a33444ae8beb1172262415988031c8e147438d8e88861b3e8c6988de72426209c49a8ae7148a29dc7ea830c9a633e8c5728aed1486297453a8a8b063e34ac0e583e11a610d6e1ad9100992f412484e435b86b61cb436e87430e821d3c3db87b5020e40348249173192e4276161909c992f4124083884102b20fac8df8527206616ec64b8011097d46fe2f586a70bea35cc8fb5173a2de36721bbc37715f512de25b9172a35318345ad51a188fe2b0a8c8c7810f810d6e664835a87f70ff41fd800ea307072c69582a716a20b8a7b9c2cb1ee543be29984bb089e1c14283919086b70d6c8804f5f8a6616dc2d981070966016a587c10f14063d1c8b749c3874e35dc87a435b824a1b74587835b0c8e381c7af909321de191c7038f5f212604348c18269138619fa8c1c3ed2019270e4c089c3036d0d6e1ad9183161d41a61a49068a307191c7038f5f0bf647ba1adcb0f0c8e3d7c70386dd024a460c74c835b21df0af433f81ad23410d6e3238e071ebe3a6433f810d0c8e2604595870b235212d40db805b059209a487790eb07fa0fb40a5835aa353096c0d583850596254a74cc00d1d31460e5878647024a460c33f81b5035a209c8b78a0310aa25528d0cc350a6614d40335183961e191c7af8e070dba4034413900915ce2914746832d021a0fb40b38bd302b62acc05f858d19a2256c0698c47158645fe28d8d069ebf1de47af516f8b964702896c5971fe1443e03285829f3700446348f9a9c0f12e43bb8704961f1b7409286a7161e17ac8968ae915e22bec523863b201a17dc2fa85fb21260a647038519221e3782703cae9158a11fc2c58ca11c0e243c45a875918ae24c44b187c1226a1f7c28681f9094d42b61f490aca2b30fac835512da25a2c3c2f581250d4e35cc293910ea28f17242a9512d8bea2c3a457c86f115e0a3a587cb0f0a4e0494887c5c921d316742a944b7896e01aa7b6c4b700212c3e36e86a7161e40348748d9d0a2a144c22581071eda016a874d00d161e40562cb8f14961f1b7435385cb0b9e016c8068b0f1edb43a4806901507a20fa48fb8d7310263db47fe8a5c9edb443c4138de715ce2bbc5228a77158618ec1538f6ca21f2b945218aed158229d431d847f22fd43a60da8c2a961f14b42e585cf00b6165c2bd8c0700ca16f408785a30fb20dec80a44858a5a16f4087822d045200ec24284429387096c1c145a38c92192c01b43c995ca326457642038696270a092c0e7024a018426f85c90b450496092820310420f222c8ce8d0f4e3a62221c533002204342de43c980c2173422183c90b2201821e4d1c901cf110c03084df01ce11ca094c7831045039e03085cd0406361403084df024a110c1e480e70a6611045878d91002a080c2de81290222016c03781472036409c3f0842f04ae10ca587c0610b9a2c3a6e1cdc31cc90d6e020835a961f049490c8b0e9a2f28dc55d8abd14d2072c8964b0fa2020f2407384410a6604942de801500c204a4088814709be016c00b86770cd6080c68b8b0f16561ec412884312019345e2de81290222051c03684df00b608fc806829d08660984832833d1a2d0f26092820310420f222d3c7d70b4e3d1a1e4d10f0cee19ac221812500c2137c8a386df1d864714299843f1a5a16f4094810d00b647848a485cd0252005405e879300823f44874901b0792004428586210c4a03ba8a4ce79057a34928a3c0610b9a443c88051218c4a10c2887c12504061b6c4108443024a018426f91c508d614cc2de812900b64744221806109be4714092846b0a6616f4094805b04064054806510b946a072c533508b90562a6a80ac29d2092401e0b784309b7b11fc34646158c6630da231c03b006e1602092c06109be049422184630b471b4423944638406361403084df088611cc092806109be110c6c882030cd619dc36f8ec3002e168c2e686150b9e17dc30c85752036016c8c8879308c5364636d84729a3309443854c7b95d2291c5788aa314f22a3c5988b5117c12536824838288cb33bc23f8d1888c70a445d4843103da0944143420d84fe09ec352412580c21734901806109be110c2398125041a17e488385f50bd6364403084df0b9e016c09286770bf217ec00b894c88871724030420d824a110c03085a3240e15d2092d1cf00c301842998441100e04942d941718b3618a2092c2031b0a04940b88061041a080c2318575088214cc232806d2291248e6a2892288cb15d403884410a6600542328517203616ec6de901502461f8431744638aea01c423185170b3631ec31745758bee17ec008412580c2110429985bb020e3ab40b8844300ea08341018d850bee17d4008901b024a) (ReplayFast.packedGroup 6 0x45bc14f80c10c66117c12081a515de462c68d906514be3de4496895d186e41c456183cb14ed0696060829f151a16fc0d28a5f05520d4c0b7843306de34c4561851b237534c6296859707963b14247857a834b173c58e829f22de172c74b906518620dbc0d28d3112a938ce60288b91c66239a769c5cd00c21b9c80685cb053e412468d4ea5868e06bc1084d638a4e154a42fc85f1ac53a6e2e483371da217242938e1e89e713cc2758ff885af0b5c2a44e97853e0d1c832842c923b145448e4cc38a9a15140518cc29d1301ac25f4e4ba2de05ac3154e179c2e003a33ac18f0ce9390622f8a909c2f1de48fc4e118a4e01642e48bd310aa392c04985c6834b069411782609c0f419468d4d63803a12a2698c1670c4a40e43e04d1b86a633760b784349993194c25d898498b704b43154c49896a33fa5b6c2bd1fee016a5a5c65505922db2587ccff06e612d48244a0d85962c3a241c76d09061a1a4d9d03320c526060068e9a92c744fc3f68aa11d1a41243bc829907d63f64218491d8e62049448e49538ca626ca4a5c1c90ede026a48ec731096a172c272424f806600c434540e78d4e114466e80e68373093c0dc446188c21c9432f491b8b9a414a48bc4ef087123ee15388e6910f06747b4486995c625b4575484f8b0a45bc314862702da211e28a805a8ecf163453e45f3950a1d8c543406180c217cc57d90c507ce2bda2f9c06113460f9c6118c488be301bc2fd844a87cf1cfc664406180c244021cac0cd006d0dae50689d510910d9e05a82f086b718f434342fd8e1e2d2a0fac58b08fe0bf46b140c7949e0c84533406186b60c3403086470e5a031c0fa867f036a06b480884bb20e6254429a87d883eb2bf454786dd0e5a191c1868a6105520e4c33f8afb148e29841968e070d4e063c4c082db0e0e22e43d7877912ba424c3ef85fb0b0a3fc480640c780c21cb4323835b061a031c33f81b5035a404425d81f507ce254a0fac30d018e018439686470cfe06d41ad81ad202212d402d84bb0dba07d415d900d104e0ccc8328955015e0baa0fad011097607d41b3836b072a24741f3c5351a250e561f086a7064e072c6f1900d104e23344b280c10fbd0dae82e8d1312950d9e7208d1312ad07d64138a8c818f0d6c89f80610e5a191c36e8041061a1a9c0638ae515f2290c52e8a8b07260aa480683e706ce17c45608767072a22ec486892f06d605bc0fa87590e0e260433f41f5863611fc6b1868d017e07d474b80ec872b297454582a91c0e235c4bd91b906c603e410d87070eb21de440c8e990bd60fcc0b3839486cf29745458af90e5a191c70383d1102e20542f98ac10ece0d9c18d816f086610bc14c829d079a3a6409385fb07291d9e2c285871562149c8a3436788fe396c45b83668be71cb42f8c52d0c8e19fc3ec8981030a0b1c5958952898f213c47e84c687cf2a2c52e82a915f20e4c5218ae513da26b489f8e0714ea072c1f0831f1bc6231446488c711722354498897b171a0b748dc83630322021c10d8b2b0e0e1d648b6868d103204e423f847d08f217c4423891686d722ec1b3cb4b1719031e1ad913f00c21cb432386ed0dba1a9c8069009104e26c44f88a2515ce2a3452282a9065a03043ef895d12c2256c45c88d512622c8c6238e17018e0f2c561847f06ce1d6440a88130eda1c1c8f985711d82086c3e5852306d61a2c09e8e1086cf11fc6238e5b1da630dc6b1868d102e17bc2f6863d0392017c7528e10818f29dc7ea8b428183162c2c68ac3156617d42e4901481230e4c1548362811b18fc7ab40618dba01043cf835b0d4e3724030900d18b628a44da89f515d22bec5478afd15e2291c31d8d3105e60ccc0488ac508fe162c06387650ece0f9c046816f1a422ad46f085f3017e050c09e80c101da328442b809f12160ad47998bb911aa114c22d8cb9107e0d9c2e1821d195d17ce2c5847f0c76341c7a8890b121e22d40e28bb91312315c4b18081056e1f7c0fc84a5094e114c47d807a811b2b142c58ae908fe27d4514884f10d223f448d88870be60234690890b121e22d455a8bb918ae258c77987df00f6129c49881f92269131e25284a7098e01ea1f3cac50b162ba423f833305760bcc4fa8a29082a0f441f38145028215c44878931226a070418840c7958a162c23f863b13ea26d4677892d12662ee445a816f1a422ad46f089891a0e346c15a82b7017e050c0634d31a19e47da62dcdc90dba01043538c5b15f22a3469882f3066602445738aef0ec62b0c6778933116a24b45dc8af90b1618ec4f889b102de34845598d730a3617bc6838e8911cd031e06380ec9a6329145468ae7242629dc7ea8935064e072c4668de298b71b7402086a7104e316c1998091104e45cc5728aed0ec62b04677893112fa010462d833305e62a2c6e48d31213a46ae2f78818a2e72b042c38d21156142765728aed0ec62b046778933116a24b45dc847f13da26b4020816f1a422ac428d89890ade3a2615a80bf01da0adc063c09f018e1524442845304cd34c640b8d211ae5316e5458a4315da2b946e48a75055e34ac0e583e1126a233417f8307063602fc0b78c5b01ea165c8d54d218a4e172491b4091857614b469086490c9619b404890b6921328c41938a62861b19cc07340618dba0d6c3538d31061a19cc030430d8d4e0d6c36e8d31061a)))) (q (q (ReplayFast.packedGroup 6 0x43263ac8783181a003c0068011210e18544a150c595561854552509d80de01c43c08409104541ce40e87a9100d3c5629686091e2a46a4410878320123e6a82ed1a920b9336e5418a8719b629f2831c405103d417640e88210f0640562038e8ca01318240aa8151221e16f27fbca3b152e2f845364ff38bf2173c7ecc16d0c553f0e1a984329ef310045a580689eaf149c2db80930ab101d632984bb00e93cce38387d5070d3c56304881c9e0b0fe4307882292a714cc4a94ed38806450c008800d12bd3a96067803682770e241d582dd05522a3a060c0a1005501de09d807680c3018406086e297ab289c5ea4e5b8c66396a74dc8910bb221644054e5b970a00ac32f4e4b84623dca721c27b030e07c2702c10f00d537e63fa8df89acb09ac7024d31897601a2690c0b71e1d06be1a383bb0bae26440d7829b1d4a449c17482bf03e20a0421649b3930a26ca67dc2390319258e6b28aae852f2afc4148ac281830a5c4c9829705ee030414b896315d22bec35390d9156a17ac48d85f5244e2b143ef8cd70455336669d880692cf0224053429781823b4c57e89630bd6018456f8afb15d21a9c2fa85f70bf62b14849858b1f722ad414b8a8f201a259c3ef831b1a4246740b790cc92cf172429385f70bf6424c57485f5158a11fc2c585eb12ba256c45c8c47194215c43e780bf246e33ec530919d07260b7404f859d20e90a5e76980c112c617dc2fd9093052e2bec2fa8ac50b1617ac0308adf15d218cc353900d07d6259c3ef8c5b86363f0a4b3c3eb15d22b1423f89b5145225844ad8931188e396c89a8ec10ae21d640e080bf050e002411b8a7915e21d945aa496392ce264c4b149bf901e10d40b489ae92c7258c708896692c7258c0608ab518b62a3c57e8dad12ce018456f8ae90c662bec353858d08be26fc53082a9202a3de456249bf80c2259c4b186e7137e31267fb9064937f40e44b3496381822ad462d8a8f15fa36b44b3806115be2ba43198afb0d4e16fc6248a6107260aa44b18a470b1a117c66c829f15be2ba4353916f02de346c128825f079626fc53c914d16b241c266ccab5158a37848dd4c4992ce172c8b79065053a312262dc96700c21b9c14f8e4b1a35312668d8ed2972f1cc46244967a01a2e5c64f900c87930b2487a40df85920e12060c0c115ca037c1e489930bd61a9c54f85cd0bea2b044b38a8b0fea0f540318cd9201d0f261e480df172f173440389a58f6a316c4d749678b9a377a431c663176e285a1e4cc9f01bd088e0ac8e42842309f41c040df80c2030456d8ae50c661a9c8068af90fda259c43185eb0bea17dc2fd8ac11d32098c14c86e71f7211fc55889a515da468c1e487150ec611544968931180a24e44be8f690df220640c7824302ea0f441118a8b07c229d419d81db19f610cc06f8210844727b44d6835d074a088c52e88ad1096148c156886c934b17ec2fb89a51d312cae154887490c7259c1c480c115f21fb4806806115b62b943198a21135a1a9c5958aed0e2a1d8c5cb81671c962a2c4318ab10b923a6c56091a319de114449688dd1272024c6984e4b874e41248b78ff6972f03045728b2b15da018456d8af9201a259c1c48a21135a1a9c5cb8a8b10c62ac42e4859d0c5134c637b84ab0b71218e3b187150fda18cc22f8fa5223211f423c891f168a24dc4b986f70df2200c10e85c30b82218a5cbc3a7209245bc6c44b2ba01a05bc0608ae500c22b6c806896715f22e5c5588fb5158214b448e904916560cdc2db8065024e418a595c0c115ca018456d900d12ce2be45cb8ab11f6a2b0448e90490dce173c8b78b1d04a226fe595829f06a634c4219492585321de47ec44658b92149c56d8ae50c6616cc74d84ab15821bdc7828cee834b16cc49285b88183069406082f78ba626dc0318807135e34ec09390c911b903060d2882700c21a9c8068ae70dce03044b38e4b0bd617d42fb85fb15863a3423f89bf220e2bbc8c58cef08ca396c49880bf12b625f467d87df10320bdc53b49bf8bf617dc74689a5923a412414f87791fb217242ce83530c5e26fc21987b51349392e80681a51c2317246b9c59d1e292e5e48e8bd32092419409383cd163a38424b3d00d00c240e43734963833a0cb416d8e33117a22dc4ae8b4510ea3fcc3ef41a592c6264c0d2484f972e34d20d2c84f0bea258c2f581a500c6259a4b1c84f0bd61a9c2fa8d73201a213c2fb88270bf63a3414c8ab30bea2b0c28d858900c22b7457386330bd620bc48e89630ef23f6474b8a8d0dce11fc42b82a920124194618484f909e069479988070f6a392c4d74f338e8e201a427c1a500c2209c8068ae715ba2acc799913f151a3d5c769884f20723fdc82e50639f26160a82ec45f0c661a9c02d906502da297c31582a90a1a438c80a8ac2a0730a7c68d4f57904e3ccc546913f00c22b745738633156640340d286a700b23b4c060845f1eae419452f82a9202a2b0c7bccd9d0a1a438a7abc29d1a353cce413900d034a3ccc7ab8f791fef14546ce4f7980b6041c725844b09ee16e27abca03123a2154830805b209225543eb810704720e12799d00d1da60a7c1d38d1a9da7018437341a58b9a06942f585bf00c2209c5738add156617d44288ac29d2f41241f58430834b173403086e71da616fc41386a7201a26c44f88a2515ce2b74559913f0b96) (q (ReplayFast.packedGroup 6 0x257c2ebc47f0e2a3e9211fc061047e175c62685cd0dc627fe39a880692131e2c92b425584aa096c21845d780c2175c8c4823f1e02242492b8d849213018411f85d71e0224068c487671b091e9e2c48aae8ecf0fdc1fc9213001e003400887a68baf08fc62680608ad320d4549440d8b12240465c42fb8a4e174c206423f847e018417d856c88cb1d242eb880685f70184839823f847e018423291d116aa0bec92e86e6847f1194353806123a23c545aa82fb047e37245468ac315ce2bbc87a8a77148a18ec19385690fbd08fe030846523a22d5417d86e7061a3c546e48835047e2a1451e8aab157629bc54c91b3064e146c15791e5103a33443d887af0f021ea44ae8d9d181a239c8b783f902ce18c4218825b0cfd08fe232806123a22d5417d8f150d4e08fc55e915514e228fc19381cb103a1f7c3ac8961126236f211fc06108ca47445aa82fb1e2a1a9c31d823f14fe28c44848767217a298a11fc465106a01848e88b5505f63c546e486a7047e2a4c6ed8a64847f018423291d116aa0bec373830d1e2a1e7c6e486a723ca491440e87590f621ebc3d48d9d22de08fc6f38fa313fe345c552858d217527fe6ed8b0514ce27fc4e28a2f0a363b3211fd065036a08fa766c47f0c7621b443a898910ae315c498895b1216434434587df1742341c0fc8143098d376e31d82af1bb6146c2c4886d10ea2624498895b121645cc3ef4ddb946a0c9c2b4858b0fbd2d5682e88351bb50bee17d91d10dba018429385c90b663b445aa909d19b61e0c3d791c899b7490c4114b558b92149c8f291190f5e1e048e442fb88ca474436e8d4500c23c546e486a71d9a2d5453f8a85151a448c66d8a83106a247c23f8ddb1712311c43a8a63182a0bec6834ecd8dba351478a86a7155a2b845778abd22aa2b5c28d883508fe117c6ed8fb314e2242c496895d1a0e305417c87de96ab11948e886dd1a8a018478a8dc90d4e2d5456e8ac31362289482e8ab321ea29dc904845f0a360abc48f88ff0cc615142a48f3d19760924703c11f1e552d5623291d10dba35140308f151b921a9c41a8ddb16aa342656a8aab157634245374ddb98c6473c41091a9080e300a5aac465106a474436e8d4500c23c546e486a716aa2a5c5498a651522342638a845f055e3b3a5aac46523a21b746a280611e2a37243538b55160a376c5338a6914da32a463b845f124e16fc4788d9d0a1a3b325aac0611e2a491414f86dd055e2d545528ab90b1a1c546548b4512c241c47038a5096ab018478a9245053e479436e86a716aa146c4c491a9125a43225aacaa9133228242c58b550a42498c3ef896112b624c48628759164626644118f0507a2488c2738d08a4c7381c06352458a2a172c6ce4b5588fe162c38a89891e7a242c49684551a0e2e845aa8c14a2e711fc8b98d06a3a311946e48061231249149258c6324be4744930ca8910662a3292fcaeb10662bba8e8d2590d4e474292dd2471e094966571883315cd474631d91d110662b0c5598a770a360abc92c51d1957e29cc89a8aaf225644442c4890b125a25742b791730fbd11966e48aed24b611948e886e700c2497618691c3903a1ebc8e151ef863e29728e8c4651486018478a8ac115ca18ec558851b00c23c545608ae5151611fc8d491d114ea45b61578e7f200911960308f1515822b9431d8af915161a9c36e8adb0e2a47bc55885270b922f4c23285b30eb23b448b651ef88fe146c22f8fa51e7a1d6415791ef14e9496e57c8aed15163724030841715e6318c53a924524b6492e925881ca48b0184371830d248649149238822a4b72b041578ae50d4e2ac428d925988fe33c246dc5b311b616f2060c0a301812cfe06180a1167d495e1fb83f91d3139267248ac0a4ab06d433f525395c62a745398be1148115b62e6881d248e495429a8c9f104215b49298ed4a4ab173420652538a0616e2684caab13a228245528d0914cd45e60379178a4a3049c02d524f8dfa201a926ca9d0716296a925d0211daa2ffa924c5070a06113c035524780de01b43cb52458b923d5a921c5c9192948f662886fd0b9e48f26cdc78b1b3549068b790010b6548f608185b8a043141c8105239836238fa336c7d50cda0ba28d1c647234548de0d680669b7f18ec6df49858972261211fce3f0cfe08fc1305229850a0fe4911cb33181a00440079087001a36943f8895f12860abc28d92228247048c0d252238c6621d280ac821050a405290dc4b913a548661a381a705e148561a38f90930f0abc4c35135a25644d4539521387ee0fe47465185a30a3d5a904ca8d15662b0c53b851b055e21d28fbc05709c606928f7d147103d45368a68ae4a3cb1e0c1fb8822a3a711fc8e651d1a39e20842038e98a39f101441051cd97c22d4480251cb8806283403351c98b6e18ac1e3c14702460f1a8e1c5c917a623743158093828e024a8e0c14b081146fe26a85bc81231fc40484c95992a23740a88092847f192c11f51bb8c8e44f48d1c70707ae19fa8b9c2f90d1526ce25c89b286f30de48c2516d904605447ab514d97c229d28a3c407080a46a474c4b2b8fee2caa89ac2af11cd43263538821103a0fe4864456992b62c8c4b0893112ba0c9c0e582af0ad144667828f56a21f0cb44e750f59566162456150d9801e00444a149778e3225da867c68b05f621d2839c5cd20e5) (ReplayFast.packedGroup 6 0x1e6c2da823f1c0e0c343238ff51b0a20743c6878b0926254c69c8409247a3a9c33f8535246d29be00791808f3731fc11f45b59e921e6c11f8e070dbe16d45618aef0c762d4c7c08dbc8b6b1e6c6e4823f1c0e1b7c04986a716a616d48f3882915122bac31d8a6e8f3708fc0498e07061a1e6c62883510b4202d40b590de8f37191c33f90ef036a06b480884b90f36456c68980688f371e6c8d14f519042492c40e90091e120a147cd4f49812608fc7c7901a9e0b20743ac86998a36117c2c38615233e24b439187210d31381e11f8b71069e2e0a6ffc71f08be467c8af45658aca48a4008800f001a247c00c8d1f12bd2e4e02b8059096a172c92081a496e3024c3724a6f948229cc89a8f488ceb208440e83f707f21e2c273c00d21b105c64148a88812708fc04984e715ce08fc0b88c4d0cea3fd411f8ae91bfe256233ac23f09ce2b9c0b88c4d15d23fd463f8bf712b1139e11f8093047e1b6c0b88c4d14de2b7c3198afd1b5a2a3c3708a470d4e2ad448e8ff5238e37842738b9314c1139e562847f1bc22ad456f8633148e31fc33a84e694df08fc049823f0db629bc56e8633151a05c4626913f0dc21a9c559891d1fea2b0c28d858716e231fc33a8dbc96e3297c37482a916e129be11f809314dd271e05c83510b3e271a537c23f0db63fd44158a6f152e2a447da8a9294df08fc7fa8bf71f0229ba6ffca6f17ed36de45b89ba9a7b28dc5498a5106520aa46584d1790562a4263fc5a1181519d61a590650ce92fde370804106ae05bc2d080f50c5a3ba40aa923a97270aa40ce8b7190ea247c5c34a6f867e1b84020816f0b4203d407b8629019a173c05e467588be28fc1528875123e23fc5c386750a9128fe22f82eb05d2027c0c78bc489cf2a8c8e68a7882e308fc0b885270b92166c31385530f6a04920b8c17114de139c503cae915ce25664158a9889cf08fc36d817114de1a9c7fa84e692970e2c65844e79a8a0dac2738ac315fa2bbc4d88a2515ba146c2c3847f2316117c69e86870e2e1c6449686999772381c65f44e7a3320dac2738af11f6a2af2273c4e7152620ac56244e788be36e449388f10b0e11fc24f850d1e090dae5598a9110562ad2185c82b152d080e2738ac3157a2a9455c8f9108be345c61f8db882e329bc11f86e10db61a9c7fa836b012605c45628abb15862af45528ab91f221c5422f8db91246247c49d8b8916e2345c4b684ab067e070418b83110fae236a0b8cd451b921a645428ad515c22aac5738b5508be1c5428d8587067e3cf465282a50552027c189831114ae0c2c10140938a4e17245e9859b02e2024c2aa46999a8a3724273833f0d322a3457e8aef1566462c677851b0b0e11fc496850b1bf202fc5fb8a5e8d330cfc6a2847f0d3230dc4968933180a22d44a5851b0b0e239c6ff856e92972ab45548f691f02256234cc47f1a8a3b3434c851b0b0e117c28580bf17ee0c4c88e82a51dfd142e7a8856f0382242c18882a511cd139e6a28dc9130e16d451f8fd5186e24b44988c051b6e0de428d845f1f8e21b21bcd1ed14f90dae537823f1fea372437086db0d4e0f441bc8b9309ce142c3ac8a07158a29fc51b8abb15862af45528ab90e2a117c6dc8923123e235c4bd8b891032252c1b5813f18523e045284a07847e29bc35386db0dc23fd41bc8b931d8a0cfc6ed8d451b9231fc353823f0db61b845378ff506f22e4c28587591bb6144c7628a0715de26c45128ab315ba33bc28d858708be24b48cf8bb90e2e1c642a28e079c0e1522503c23f0db61b843538a071a8a41725c9cd4517262aec5618abd154a2ae47c8871508be197c48f8b891a2e0fc41f990869feb16542968c070af6019446d4b9387a235142ae8b93130e2d525c9cdc907e20fcc8478b331d1a003c00680111d42257c4a1894f0552146c22f87151e790de636d85c906f232524c3c55d1a8a37242da8a3f186e2e4c4968a8d1566261c53b4b93986e24b449a8931119a25f440c8b930a363ed44738fc794da0abc5414b9394fa299c88582af060e159c4364a3f9d9a17cc3b1851b08fe28fc8b68a708a1729bc11f86db0d4e3b142898f2917263fd45628ac3157a2a9455c871508be248c49d8abb157a1c547c88fa508ea3f1c2854ff58b2a14b4603912909fe236a7c8cac50ec62af25c9cddb047e1b6c5378ec51e520cfc6a28dc90d4e2e4c63fca8515aa2b845558ae70e2a146c2c3845f1e7a329415282a9013e3e4452b4b9394de376c11f86db1d8a3ca46a286a717262a3457e8aef15662b748c58cef0a3624b46fc8c0514be31fc5c34b939bb608fc7628f290a261b6c6a286e10d4e3fd482e8a078aba0cfc6a28adf15522b5c541911f08fe146c2c3892d126626246fc88b5054a29542b79127017e281c5c9505d9e5230dc782892d155a30147b4818f224e25627fac23f1d8a3ca428986db1d9a3c1434c4faf9fea2982782cf050b7e3c562d086268d331a6456f4f0598ee3ed46e04ecd955a1d8c55a4ddb80de015c2e584af034936f65468a451542474c53b4a6f903a1ea409291c3047e20743c1875923523c5441086db0d4e29bc6de905d080e43fc8548c0d210e00344a1894f12be11fc22f8fae9b7b1ebc3c184091a13052c2d0862c96ab35146e48a8515c234245734b0590da24c461b4a6f87f2484c6069087001e00340088943129e))) (q (ReplayFast.packedGroup 6 0x21124bfc8991cfe024c16785bf0b9e45bc3a7829d1b2a1efc0b7879d235e0a14228843104b61a0241dc8990f3e39fc5588a8b05522b0428d87f110da24c443a88ff082a2b944f689ad059e204485e8a751cb616fc8d7881d08fe161c229875910761a3c740897f039a099a72dc16f217a29d4560862b103a13f43d9847f24ae10cc8028353148503fe44c8e7f1516024c0d280fe8a8724f443641a5834a306207fc65905522b04558851b15ca27b451089ad15f21fc41c988750fa221b4473891f12d6233446c893112163ee45798f5915fe1c7c2308b850cbe200c63185c30a8629d44218e5b1742435c0618307039e30a407f8b129f732ac46788ac0913322642e68e7f153e2b0455880931f722b6c1f3880715e61cd4418856d15f53ee63fc8a8b15ca28844d68fb915e620c457d8d630eb21a627dcc2a9218a33c244cce7f15ca226431886330c762b6c576900d23121cb43ba88230e0a47148dd48999cfe2a2c560809315620aa457c87f10a361f4446c88cd10ea22dc54f838b15ca40348c48fb9217a29d4583914d07a6285c5f68c93039a0244614824303462264723888d1d3d3ee655882a919e13546473890b08fe15bc0a1886d12622e84582868b04de283a5c2c723033e2e120fac6b703e92fde6348bf69a271ab47dc4b318772354230ac6ad0c291ad635a8b3099131e7c6894c3b98762684829499b933632244cb50f18f0a20742fc864d0c06207c0ac8b2d0d4a2ec413e870d227a135c8014b4f860203140618b4e8d331afc34c4ef38b0e3bca5fbca2b21e126965fb8ea6915f38dc4d2407980f222ba882c329230543961f5910493870b244e150d18b1245d206bc52501ad3df60088f7c90e3194489747018e0221c2181c1cb0605354602a8d508ecf1d9c8b3505187d64392668c58d19a12016402905099bf18ec8684bed854e337a0f3c1e717d934862ce8d208457161c1154f798f1a3de2689c6831a2544363a38f1ea2170aa48fe50ef8b1e47fa1b7c36f10a930a63f88c28995b194465650cd86764332871c6ab0fbd38a62cb8e2896ff19545bf4dc386ba370a782c5f51e09358e2fc881c922f174c6b144c38986245a583c2cf160d437e1999176a1b320448864439898610e2509c645142543261ba921e828f204489f4113828e044a71bc25f1c6d43163fb87f515da313457d50bda28e208282ec73f100d3d467a8867a98f71f4c2998b7c985b2ba463d86b5148d264626b875091cb16643f441af8b9a06bc64f880704be06946a988e507891d2e3a5873f185a201c324899104b6095c66590f30f8930b6232873f1859416e5a8868c9feb1aec3598a409fe7135c33c4ce18a463382734c1ad1cd13e6e4148aae9d6f3e6c323872d0cf219ec8e28eb69fcf16843f14f9b8c8e1cb433c867b238a06c40d490109ea3471490383d70e153d261ac87e49e2f45e44124f058a5a16542be8f831fa13a9e2d08e0e99e3161c6784e7f8b42394604987e299e318cc6784dff90562ba2678c51b1cfe33c26c9d1651a4d347e12d805a99e3146c319886d168a117c356861521c6197c3ac8fe698ef1abc7b44c6d8c66117c2b24b7189c6136c3e24ad78d7628ea1a7d05d15c5024e049834f0b9a327c23288070e6a2fcc472c127025a112c2dc84f70c55214e3a5846518d90d3e049834f0b9a327c40389a504be06946a983c50ea2049c09685b90c5612e428b41a5993e1734728899716ca137491681a48acb3c5c2a2434f812606be2e68c9f100e31b426b84dd245a47da074c34f183230740d78991188a03a4812423f9236416a049c23f0aca2b9c0498ae3106e34e454c4565812608fc2b28b5310a634e46c94853847e361440e878b050a34e442945658aca3fd411f4565847e159436f804101263a9c80d86758b4205bc1ab902700de3ba22dac63b160915962b2823f0a4e172433691e9230915960498b710aca14b47a8456596e2024c35385651362289457a8add15663c14561456581263d242da8fa316e208fc353856515b22aa45418ab90fe211fc28d8cf115ae19d46c29179103a1e34429c40902961684813456596e216d404986a70aca214c8b188e51bfd214e47290bc8acb2dc42da80930d4e20743ac90bd0e3e159453f8fad14f9159635380930b6a2dc440e8759217a1c7c41083f907ee3d243f885650a0613f47f981a50b7e3e6c63b8a510726214c68f4f9b8fe2293c8628393125a2fac4014f4996e216d404986a718c63e6c6c2881d0eb23d24203840521922b645548a8314aa2ae43f8847f0552146c6788ad70f1642a487f800d128543263ac90bb217a1d646ff50bd8c662a2455f912b14b61fc430a82a91cfd42ee8b18aae9f3714b492588211e623c242038f9a9f4b3e9484ec82915b13e9614b882912c644447d2507388be3cf282ecabf155e31dc56c4f819362289457a8add15863f1c34c4b71812608fc5b8901b06aa3e02804c28103e13f1e57a875f15f93e065c1823e9e9326c45128af515ba2acc34c8ac29d4f2d4c11f4e0789c61d5a2dace070b6a0c34336823e992b32544104e078b6a2dc411f834f19f9364e410881d22f23b52689d1e70eb62bc23cdc1250cdb149c2e4859b0aa516d62da823f1c0e0c34049879b1a26361440e8ed5248e13f428191791bb63fcc1a58c0920ca016c0d2866d036a188c6c9867e9a27) (q (ReplayFast.packedGroup 6 0x2ae484386ad0d0a35a4101468585321de4492843520ca24746c143cf9cfe03a42fc8a070bd6146c1bc822b0b0e242c489890d177223344bd8bf9079e0abc1f088e7103218cc31e863f0d0a1db43b78a1513ba3f9406280c316290f3e53b8d1314d90de656f91c714f218cc43d4051869625fc14c80511752423c30e843280a32aa43568ab5154a0de402886e1130e010449283c38b423ba21b5c1db1cfe17e453087f506d6268c52f8fdf03b6293c5288a571cfe17ac74a89231f4648d452c436b9cfe17e45308a4f14a2295c4fd898d03b617ac52a836b14b639dc414869886d729545278a5114ae264c6898a5e83b7076c5258a7b1cfe17e4547836b12363b321b5cd9f151d076e0ed836b10a639fc2fc901b0db6313a1b5c1db1cfe17e41b58a9915d20f0c573891b10622b8a1e1ce7f0bf237fa1b5c1db1cfe17e42f5836b0f42246c2e683c31a8a45ac1e791e716a628d428d8dc3103225e489a8dc3103225ec43b82af106229921e7cadf15ee1aa41e747a19cfe17e47408e7f0bf2281c49786330f412a1e8cb8adc940f1fc43fa8afc925f39fc2fc901b06d639fc2fc85eb18fe24ba4cccd1315bd24be28d892f13322a8453b82af11ce23146278be10dc229124ccc82b1a262a5a497caa314f20abc62788e70dc223145f08a4686d739fc2fc8a91156a0dac48d899886d739fc2fc836a83b7293473f85f914c20f543fa8a510bd62a1c55585cd07ce076c503881912f624bc8984aab949a20ac52f4a879cfe17e45308a4f14ae29547e78a5f0b9a201c3878fad140f29847d780631ced24264108909103927fe4ff91a91a92495c85549ff904246a492b423f8c8e3aea074c9a301d208fa43dc2af20811e868cc8adc814b21ec05241718e1e1efa0a6c405215503fe07f814715622b9454585fb0bee17e474c8061029a05c4319863b15b62bb477a92030e970a6439687790f7d05c65608ae50bf22bec2f5851b1b3505360a380ff0bf22a2c5588ac10a362b942f5814d0c6618ec56d8aed03b640320a6cafb153e0f543fa8df912f2206480688310ec61734579806315d9051e07f82cf0bf2051c0a68a85151e18cc31d8a83150e076c546892302e1142e547882b14f5076e2e689fe829b17e42fb85fb0bd6076c6be814d0a162b9a0a6cd7d0f4205344408d8f008205bc1ab874a910318cc440414d859e0532440d09d15b91e861678d7d1dde18fc31e863b0c661f2c56289f5136a28a457e909315be2bc41c98aab238e08ac4858bb9117202043d088810e6e314428b816d1ba52206318920700ea12d48e28ec30cf2063c36f8f3f00820c6c0b7874b8b42380477441db8bf2076c2e688070e9622045718ae910622a62440c6330c7622045708633140d1d2e3a580631a892b8639a8aeb10622a6a503ca9710622b62440cadf0e6a2bc20edc5f9140e17e416786330c76406c55581db0db63adc4404aab95be2bc4491c6db1d6d22068458aee83b70c2c56e414781fe17e42fb85fb028e2aac55d8a8515d2146c15487f510ea247c45b81db0a162b9c4d18c1f13262b545708ca715c5142e167814d1b99076e1678a99106220ac5718ae70b421d2c1738ee0828f03fc2fc85f70bf617ac4408a7f14fa2a3c49181471346307c60c8a830be61c3c7d6414794fa2ccc8918a7f059e051c23f858720de0a947d1833f07e20c4c18880bf03b6142c35d8a3092472a3c53e8e5b0b9a201c115890f12623d64544875f12453d663878a7d0e961cbc54185f31f593b364188a889cb729ec6cfc82b1519220607f85f90bee17ac72d85cd100e202c440899709ba16846cf48818b9a201c405825f059e354c1e2812d1102145c6e94a35952620c455f499990622aba491c6b3186d22062e6880b059e201c12f83c5022a0e2438782a90e961cbc8b5888124662b145498ab91f220f5422f86ad1032248c4bd488185522a44552899913a22ad45548ecd1a020f5451a881917b225ec53388bb10ee148429188809cb70aa407f85f90bee17ec2f58e5b1dde3d645618afd0a361fd49184f598bf617dc2fc85eb1cb63bbc15487f11eb248cc5628829157d3d661678e5b029b3a9c0b783570b421b840208ee901ee03d40668c69017a0a641f8814c9ddf2acc4bf8ab510522abc14c8ea702de0d5c2d086e1086601041f88ee89cb70dac72d8e81958a2a4c4158ac29cb7146c72d851b05521fc49184e5b95fa366e6fc890b045535f64d18c1f1a8935461fb8eee92ff0034008897e9a7b35f44dd4b2986b2359a4bfc00f12bd220618e8a1705ba065c44048998c8e1cb489e483b871634f23a5c6db0e951e8e3708f4881ff024c73f8ae5113203fc31886330c762b6c5768ef50f4644040b7883b0c56215487986790e6e145c27e881c9077173c8b78c511b36495c12a867a8f4718cc31d8aed15b60b3c75b47a18b7e45bc2a38e8104822ca207fc8991cfe03fc56d899b1cfe22645608ab115ca2be441d910115e62a2c154851b0fe2239c485887512d60e4c4f68a21102205bc3d086290b0a08ac3598d508f4316fc40187a10f462c1241dce7f01fe2b6c04982cf1d6e226473f8ab115160aa4560851b0fe2239c48587d111b203fc56d8ae513da28844d68aed10762bec4bf816f0c5218ac92285850a2611fc1158ea30ade205c2f78c29012203e40458221043e16e443984bf086e) (ReplayFast.packedGroup 6 0x18cc34285f31eb90a4628985f70f860a74212916f0c550a1e632829283db03a40f687a300822d4c4d285fb078507b60748dfd05220a846c582bd03da1de413f82851a8a0dfc73c85150b963c542f58c4f0d4e254a0f6c0e905222ff46c58b53057a0a846fe81ed04ee09f414386a7075e247428a87b51cf22db48ef818f12da268c6a2830b1a2e2e1c48f8b891f8a20ac4098a99186e2a4a4b6cd4515662b9c57e8a77148a072c4b6491d81d237f41508d8b05222ff40f6827d04ee0a1c1d786a722961c3c48e898b0bd626624d1cae9156a37848da8adf06a228d24c5c2bd1316349412e8a3e931739e41b88e3709ae16e248ecafd2316399a1d7c9a313f624743298e791ee601a2143cd830f7e262c5b641ed80e2124c1d78e790a2a07b42f58c4f0d4e0a1c6b7495392a626667e28ae9156a2664562495395862acc5738afd23162fc21d7c2bd075e0dfa149cad715a90a1e11b891d050e3644799810f12a50a1e3988b1d08e6041c86d895283db3c548b7822905261f041438e371aee0dfc16181ec92a72d2c4a98068947f45bc78a42a197fa0a440748dfd1d5e3f9c6c582bd16a60a843d78cf508223c542e58e79147e452267ac7a9024a1ebc0378dcd09261e740a589fb123a254c3158e7900ce392c8b742a181d20a445fe8d8b16a637f475782a10a2a144c8d28e79057a04341c283af83723492150c2bd075e10441508f150f82172c8b7898b84ba45221d7cd09021a0af41508cf51e8e0e1c3e083af22de262c8c34d8b81d237f41488bfd06ba2d4c6cf8d8b15d22ad45518adf14f22984523839d18fa0a9c73e4d8b86ba362c6cf4eaf8bee17ec8d24e9b95222a645498fad152d399e5618ab315ce3eb456e42a18542093412b837e9b9b01bc70c879c97fb1e8c0744b0f8f86186c3f143cf84ba06f21b5d16f1ebd0d3e00b8e1c852303a40f0c6db1fcd03a63ed81e1028e39fc0ed85f70bf6083c1e7829100a203a45478a8910522a32148c7db028e076c73f85fb161d083e1b58a4a83c307842fb85fb069e083c30c85cb0b9a45bc7be82911d2d083e0f085f70bf60d3c3598a2717fa3df41f58ea706ae05bc2d08ee90dca083c2194bfd869e07842fb85fb0d662c3e753835702de168477486df00810f0e1ab816f07851e4e0b681368d672ea41f4833f0c3a10cc4928275245d0d3e1a785cd203519d6323823118a21c2a1a7c34f0b4716847c284f78dca1f8a1a7c34f2035119645b8a16869f119440541e19d02078475385a11f0a1b9214bce770cf2135c02d420386ae05bc2d080f083c33a046c78041040607848b78e811b1e010450685a70b4619d20f0ce811b1e01040f0820387d219d20f0ce811b1e080c3c98e9514060b0c19f85a303c224945fe853300ce061c87542039d02243414b8b0f0406399c2df85cb22de41247258dcd07da0fac7be834f0fa61954359434f8406475c90d870f0eb20d3c41484f69b9b45bc72583730b4e1aca587c90d052e3a04501885522f62c3c1f683eb1efa12e45bc84fd1b392c3e501885522f608e432a82c90406399c5878b250e1e1d6427b8fa51b990a5e74082971b1e3a5602086749d03243480d476fa2de4182359d17b0ca612ec42a85cb08e6274c4a99249092513de5748ac51f5a2b7a248cac31566146c3598b0483c314cc24887d7140613dc08385b103c21dbc8ed851100b611ac11681ab06fe097c72b476f8fae0d148f841e18a6645c40f044f78fae16e47a38387243a08cc0c3800f0ede249427b80e10c55168e50582c31a5a19242d190ae83c300dc0f04e778cfa097433c4e6795ce2b743568f8115cd386670c810d141a09a40334e1980da01bc43d4dff86b2369a486c5cd193e243482284dd1e2937be01d80370b052b8606a834515c23862207c40f245d366e5738add0c66366a505c64b1415084610883849ba71f143de82790541367e5598add08be44526cdc6ad170d30fe1648eae92db2b7457786ad170e30fc4b64d7d86b223926b4d253151135261808e0d1ccd335629e82dc99833fd457186cb147931fe2de8f9f0b6d31f618e83231459306618e8cc097f306c43404be7a20a2baa5cbc25b037d2da6296857b00ca16ca4c6c25f1319075e06a81d696ab13842394b479d362432570cb2d06292aae01b8039062928fe0dc837e946b18cc3568a3e852f191c1f482c3067e0a5c75a8bfd062200dc6bb8b0f0752314250acb6b2352248c84349fb857a195411c89a321da1ddc007810d070a2e5c73c49a38ef208dc876498d8eae381c5b4475380ae01543a9498780aa06d44c149519e9e25424b1c67f024a19ea497cf4704792496161831086b712041ad49238c1e244e201882088cb119482247a196d646a43d08c7d12fd24366f7880690c3100c486485390a60b2c0878860921b0434134806d0c1e21ec8e548818802100c601487b8976110a429c78d046e3de432984bb0e191e862008ed28edf0b0c1898f4106310a5e3298b4680a339fc2fd85f7079e03a42fc85eb00a20a5c1bccdcd15cd0a5e0748379052e1dbc1578203140e2204919476fa3ba29da1bcc0e9140e2b146f083788407258c55a405181d239fc2fd85f7079e0d2c0288c0d0d0a2f9c5aa40519cfe17ec2fb83cf01d217e41018050879f0d2c5d482bb211e0c4430e8cd5245d080e73f85f701d217e41a585fb079e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e246e54375891a07ba0dbcb7d1c3a06dc02c846a84eb29ec544883715190936225844503dd08f63c4870c81d3014c491805303c203a436a8b6b23521dec81a40e981d23e840294233802e003c24687911a5108a632882c9001e450c3c885d6830f1004826414788023ffa074c05303c217e46c28b5f121a0eba029c1e1028e03a432786510c9a014c0868159030d014e0f081bb00a607840a385f50bee1acc5dd80410785014e0a385f703c203a43ea8053021e0034108901b0b9a41145b28f4e80a71944327805281d3051c2fd80e8830f01b403382cb04f503a60f0814701d21b541148186845b2dcc0074229852608a4007822c84531dfc14c8c791b06187c74b420f849a08f2074c1470bf6061c0a380e90b5a14b429a85330fae07842fb86b3046600d41e140e9828e061c07481e1183e17d42fb82290db21b441078041145631a485683c2845317dc4fd81ef0f4217dc13a822c81d3051c0f080e90fae14cc29a852d0b5a1a5c2fb823281d3061c0f081470bea03a436c80410fb20b0c1e140e9828e0784149910913f6076c07487d7242d03a60f0919503c2051c14989fb2212076c074822903de061c01d844506ea10c430e87e286eb061c82485cb0b760dd43ec4187828e07840c386d5052611bc5b985fb001d11be0f08147030e17ec36a829313f611bc01c800d03b603a2237c6d5052600443bf8229161d0a4e28285090d35061e0a381e1030e266414980170592444c6b585ad046601b40ac82690f321234242429383c2406c4cc89a32036051c2fd829288872bdc35f8ade874f2afc895856a85272d1c0f089990fb21a5c2e68c9f208a432425985ba8467003c1198387050a1234694420f9b6a1e2411b870d0b5e12ec4c6820e84f724bc1c342758f1208dc38680e9097600ea116c5fb0aea003401c422984f209d434e4203956a2bdc5788ca715bd076e13d827f0d39061e0a381e100e2450428285090d361b640c387d91a5a228a0c3c07100de1f5c8b885ad03ca32d20a3c1e1037624340f081470c9a194432787d31d022eec0c38ad722f5061e0f0829300d628341f48e94828f07840a381870daa1df428987c30f7a096451f418783c2051c114806f121a076c00b82030a5a3a045dd81870da223843a68041045a0fa41e1422d88860e9c824822c8887169c8b741878592005c0f083ff0fca06040c38c7b08de1d34221841b084209841c2916f020e0e9c02d444387fe060422589c322de254a1d3c4af187908b6164837f070208b408385b1187a016a101c20303b50a4e2458fd083b707840a3822900e224348b88e8103b61b443a6812512da1a5c0878a0d0b7a0fa42818b1683b745c403881e107fe112c2d985bd0b96043c824806b090e113c23981db1b1e34b4778422996d212e43c3898522e245bc2d9414783c2051c0ddc6d51fcd060e11887330e0d051e0f081470376005c114852d1d022eec14986d1091a0e9c007904320a22e5c0c143a78592005c009806d07da1e642424293891a22020c1c2c90302060c35289f906fd08a60dd82038592444c0f041bb828e078451a890d028e078410186d10e9a1b646d48ad703761a5c740836b00b219a41d39109021a325c56b86970db21b446d481bb121a1d342de85b7088a45bc2f9822923be0e0a101c147121a078450a88811b522b5c01d898b087e11142e5916f088601b44fd8e770e9a3a0433490491f6206ea0a3c1e1028e004c00b91950a5a1234101800f0f1243f2101c1e1028e24341018e190f41080e1f6901a828f24340a3853322f9051e0f086850da22434149876f1b52145c02a814717e202f44e98b6d211a080a5f8ca031c96003471b8db496db274c3c4913893a7275c25d89d2828f34240a34685921a078450a82930ede1a140a383ed1d011a164fd8a0d0d0a00e439c84bb00221e244e94ad7821e2b5c5014b6989721e1c5bc4b1789fe3f2256bd1bf193928d629985350d2d28562998535007127ee0f78b2d16de1a724fcc2850f31268e2998b470d2d266629a91b6807300e401d86a0931716cc2db810d03de111401d496d890e2c5a4a9c3ff1aee412427284fd09f21a6a48ec011001e37ba342ca0d1c3236d4008800f00761a12440c6a10d360a0c3cc47a196961e240074685a14243f22f9c7991f91175e34e81e3030e451481a44858d4a43f40c3914483df1a84736869a807f1b64246803f03dd112e28184ff0d350ffe34e85070d410f262dc844b09a63fca0f7c48d00721a820f0c0510bf239fc486881d0eb2361420184011e0a07840f787a12352313450a91430022139c0068c0d1d1a175c4a741ef8b4607860f081ee86f70d445c141ef80a217e473f85a103dd076e2de810f06f6076c3ec41ef8bf224346c283ff08023dac40e87e30dbe0c340f7844909fa189c8b784850fa645c40d583c8890b140c50585bd021e076c924444988060ebe2009143110200440068dd8861713e431642a1a09210ba149c0590b964182028c0511c9e01442fa8e7f121a406c2fa852d0b2a15f47e887e30fce2da403286db0dc245bc2de848501c218b428987b50f7611247ed87d8841f08447b982c900d107b6532883114e5076e324864b00d5051e2fd8e1881d30b2c61040518fb603a40f681471cfe076c10785eb0bee17ec1a589f900a229fc5428a7d151e2ccc54185870d5a) (ReplayFast.packedGroup 6 0x9043fe871b043e08841b28027023232ba48dcbcf130124362fc8c630c1e300a480d08711d22a4a0d2c5f9104204443fc81a5103923d64bf88e9152123762fc8f6b11b6044424888dd11c346a420b48dd92463e846014491906a04421f3c011001a003c4a741118bf204445ff885307cb165c8ec411182222bbc1f28ae707ce372446e91a90bf22a3431d800715ea46243ad8c6314ee0abc24848dd82220f9c6e488db000e0f945778ae70c7643d4746860f14ee48244ad86c911d22a82364c32517b5139e92d918887cf044446d89231d1a46a42fc8f6b23110f962fc8473103a20840d2c77b0ecd044646d85f91ac6173441085f116de04441f283370a0631a2088c5f111b617e400381a511ba15b47dd83e7123630344bf90870022003c27386c91d42162408886ab12b61f5c5fb87de91bb17346b183711bbe1e5a0d2c5f10bf211cc5e6800d0022003c00c883918063dac0d243718bf220842e68d630a062d741b88c9e8be317e441085cd02a244dc5b285f091b717e46b182851041228e6728bfe8c1f183c5ca4881a2562a24575888115b1224e222848c8223003463f8f95001a044425f48818fee18d443dc5430ded21c645a856e90c31914367869a86c30aa41c5836090a714b40aa815108de0f923b0c00d1239026e3b0809a907729cc1908a5a86d320fc4228caf111608741c7810106d120966fa81008137073c04d4799880e43fc85491808ee300cc017889313a9009e437883f0186009a364d087001a00440078b3309ce3a8428d8591129d1a463488a9a86df0dbc57986c315b10dbe364836e8ea7117c56d46eb8c8a3fea348cca7152d1a164a287708ce7260c0d8805a8cdf191482746578da219140f7460d805e34da304c6b70d862b522d7c83b14a1164631a8b2a80e7202c039880688df11bc2de450f965a3c4435244ff95ba305c57344b7960e2c0c52e44af8362084a237c4ff088a31fa088c0570966019c08842fb835a395a04cc099150903ae577863515b900fe327865100d1001e01f85af01d617e401f80070a4e2e4c2e482fb1636145c8c491c908930fdc3c6882281d7112401f800710a603ac4308e98889317e401f8c4d0bf20bec01f80070a4e172458d8900825306d471f40eb8f1612e45bc866e812b3384473403f8bf200fc07581290a4e17242d98bd323ca3e840498094825317e42e480eb0a4e16cc01f925b1f421122075c5270bf217242d98bd305f6001c8c480eb0252145428984bf1a7e336c3c18f6d02a220821e3d0851531025623787811b460f1c8e48f570a2a1ecc08183f900b610c41db809488df149c2e485b319b6208c1488d3e88932d347ab412997a6043429385c90b6603ac28a8513097e3db4200812881d717242ce9132812b0bdc29385b710461e041e38f5711ba154c08180eb012908a632581ab0cf5051e5f9805b101a096c33d409994ae0e4c5734095885e488421940739ab63c4a01fc073007e18246914073807e182429391eb17a643bc04c814f09161224287803b012a450c6b6403f807e1e1440e803f0f0a1934306860f0452051c25d848d00e62cb46d841478c9a08f413e8db0807f149c2fc8147007e2f342e482fb0b660a5e322844b1a7e19e43a98296807f17e401f85270b9216cc7688c9486df1afc56d42e58c9e194403341478b92051c11985f9007e3252119c6730249051e2fc8bcd0b92149c2fc85b30b6e001c3b781470dd611cc40e88210d2205440068232828f17e417d403f807e051a114c60d0c1e2ec20a3c1470ef6358a0a3c0070a4e17e40a382290c8a282c3ec82cb06de174c40e878f05ca43e21b7c5270fb22d842db42298452001c37585f9028e149c2e48bd30b66280c0868f6d06de08cc348881c84673db4224823303b21e3c32b4449896e16421b7c36f0fb219443488e89104a135c87b436f8592006a172c92300210b36322846714160b943ec42298bf22f342fc8147000e149c2e48bd30b66280c0868f6d059a08a425f801916ca3a644198e8c85cb0b2c01c42cd8896194425b420d82c634720c2caed15b61c5457c409d93762edc7864007800e18245c08f8320b1025646d84bf18fe015c7c94007895e11bc2938e03000e19343c28449013a18343078095176246341068e090b5a1c1a04ec7850c9a42e43cc836f091a01cc34d887105023f2204ac007089212bc2938b3d0f0a1934306860f139608cc5d8855923ea0254698403f8a4e2cf43c2864d187e214c165866f13ae1a1443d40079c0612bc237852719fa001c32286d10fb222040c28467059a1e6463f918d06ea0274350806d007e228a166c60d0c1e0dd20c2c5271cee19f481982e5030a156404a82cc9103149c25786450fb21b448ca8da9059600e423388f51c39001e257859b172219b45d68125000e1d323f4c4451aad1e86246869a8f331e3c78b476f8f222072359c6d90fc91a5e202904c8d0b183430780108cdf149c306878b097226cc2de86531c0919a600680110069187605685568baf04943f444af895e1874224cb470bae11bc6c28d630f16112230ec59b0bf239422f9ced10b5a1c222ebc4af0b5f17e462645ad9da219bc38645a78b3e3e12257c4af0c1a149c40e85030b9216ca282cee1150912be29385c90cda17e48c74485800e245a239c60d16bd11be2e4859b0bf236147ad8cfc875f)) (q (ReplayFast.packedGroup 6 0x44007800d105a209c07f899312a900ee008800f001a00ec00c80351346424c41888291806255448881a503c1103e42c8752806b01440078011001a00ec00c8811106220a46018955009e44243ea803512ae0cfc55540358022003c006840f006a0bcc1e1446385522fd2207c5950022118a028c9a3212500ee01d8011001e00344e189a3212601448cd403b80761b544cc403b9e920044007800d0cae250c4af80511806103c6d2803b13020c8c488800703c2014c46d8f8d12323a847d186311295195e0078011001a00ec32b899880a3268c641876700a1103e6348a2b081e0cfc18b83f517561b54794805180a2333a4e1c95505ee333a207c3451346103a4d9c5dd00c5103e008800f001a2aac161840e9347001c667499983c2333a231c00d001e118a4c6c0b702d603ba4c5d0570bba097c40349858bba1552231cf6308c525fe02a8231204525b60068011001e20b4417882701fe300c4aa8993199d254e290864111cd254626c84df0c55253e2ce8e84806f034c067822d006d25162bc815703dd24be3228e091247407c350491d9c6e04d4329867f09be110468c805a92371b143ef8b591ed1243603a8950921328440038a28920329e447ac00714d508ce119866c91c3166c78748df800e2a523f4c8530f43001c38a42e5843e0d8a01fc7e9007e112c3d0403f8ca20b9401f806b206923766f0800709f9236e36a8c4e910339946e191fa90a7370457e4715958e2b4438a8aca901b117c56e47dd88be329227ec4fd154d1e664158a948f2f370c6f1465790c21df432b44e989d22a7452d8c1914e51e163f98aca8e43480402d461d8b3e14ac30e40858e4202123b3c6d51d4d1d865a98e4f1f0a29e45518f7f148d1d4e405873d13411ca679f8b868d230784569412b81aa04aa337ca7915d2072c15c4669836a016a23ec47908fa2c521d9c809100e0ecc4d0460f9f16190439445f98c86239a25fc44b097d17c655a8de10a9115b65698ad10ad320a45664061800e0182281c3bb101913f628d8ab689cf419446f805a8923005406d447387ee10ca224c1550825105e27e85090c5910266aa8c3b18450f9e05d83510b3e40bc07b43e58afa034c3b043c9857a0bac74380bb04ba016a015c02b0a910f1e32286d107fe19ba1c6c1e115010a5e0038a80831306243eb87d507fe1a743c486fd1d5a003a13ac78b0f0a123a0d7c3d102de3f0a0d2c5cd17a9048e54985891521044655a845f15bd009e3a98ab0800f001c2fc802703c203a48788d85035e2f343b78473103a044480a890d106e1e62088c1a5000e009c0f084730bf21dbc5e680e921e206bc6c28f6102221b440914111800e17e401381e1179a06940888f0522c23614074876f081243c40d78275103a1d646e4911b052e2bac54e8a7315b20e341578635110221dc2558971226e16fc4014297800e009c07485f903c243c40d78bcd034a044485d8f0522c209d46e488371536299454b82af0c6a21d448f86908223009c6c285f9000e07843b781a501d23d8487881af179a09d42398dc91e0a2acc5618a770a360abc0888123000e009c07485f903c243c40d78bcd1e0a2acc57a8aef1b9203ac56e9209123e329a0d2cd39004d048e3228297079216f42e5916f0a6611ac73b411195661a9c368911b01d641cc56e40278bf2009c78081230bf2009c484881d10421e343ba8e9902224622091c0270bf23c042fc8027034a048c62685f9089223a407f4123804e17e40918c4d23110dc639989e30f7d06962fc802702461e7c3b38820824717e462688db1042044407f8839009e300a088c5cd1ac6493c89b40ff802229ba049c6d31e85009e0138111012646a45794093804e01bc04983e517fd024e08880270f3e024c57c85f901fe318c20b40ff800e04445588ac10a36009c2398aed0f3e024c57c8ae514ea03fc54582af131224b46e740ff8f3e0444013809315f23e8420b409388e617e41b8856c804f044446d85f91d32009c4298bfe804f04440d2802713fe2a7a013c1a50222236c74c89231516183c53a82af0be237240038ab11582146c576812315ca18ec43b88d715f2262446280ff14ba17e40498139144227b44d683d3071a2f841b28a4301f2161c6788adb0366207463d8759004d069608888db1d3217c427381238222236c74c85f115f217e440e88e90ef6105a088c5f911ba069408890211039044646e85f9034a11cc049811102460f1c24887f924bd0f1e09183c70221048e46e85f9034a11cc04983e70922048c0888833157d0f9e09185690221048e46e85f9034a11cc04983e7024612463c082911045048e2fc83e718c623740d284731bb604443fc8dc9000e20cc92c926114e618ec89a895d09220c841938a5b1482419468d8123053645ba248c007155e16245ed41238bf2048c40e43e7834a2384088412389fa140c03785f916ba048c31541a591b617e40d2852d17fe214c3b041a58222236c0d283e711d20f1e41a8a9a834b236c248890111ba17e40d2809311b612444868111000e1fe46e4881d11ea1d643cb851b0b120f1c4748b331456003c6068da5055e19a44c4895d17b60c6c193891a878f0f1c53d8a650c760abc473892d12ba2f6c3ee8cee804f0abc28d88771276235c43a88ff11ce242c2fc8c7f0b7a16dc21b84ab0b7e45bc37b86fb0a8e) (q (ReplayFast.packedGroup 6 0xdb20a7c2c319160c640a7827a8817005c3288e0a869f0ffc3508e0b231a0d3a1a5c7770ef200a218ec31f0a150b5613384571085026639687330e5e1c3c1e887590ef21bfc3bb87730f521eb43ba802902a2052c58782d501322b745738a770696297c461840b1542037c18e81f1079e142c52288bb0425230e0a5843507a22b745738a7714be0c6c28583531489142e1538b7511862d0a1a5c63314ee2bf4285840b151a30c452286af194624c421a834b1192103c57c450b857a0e1204cc7750ee61cbc58e87330e5a1de43bb802905aa05643d580990a16102c7ec916f15a5142e397872d0ef21bfc3b987a90f5a1dd43bb802902a2052c587850b06362ba456f870f07da0e1455182a5057a29841ce896f148e22ee1ac900c8a1710d44fb40998eea1dcc3978b1d0e661cb437e87790eee00a458782d50f52026428588ba93ef1f9480648bb9fce4032285c7ed029605640a887ad07a20fb421a831b147a3e8c52b850b12e222ec4638827145a18cc43b85190b7a27dc1aa8ace93ef27dc58bcb43147128b618d8a6d15b62d0c1aa8a3a8a171fb43878a2d0a162952516c31b0fda1eac3878827145a0d5452e8393100616fc7ec4a2d8eb21c3c51686af162d28b63f6870f145a142e1c9850a962f18cc58b9095072625ba58bc92d126a22e44668b4313ed295e4138357151528f63d6814b086a05643d5834b104e3f644acd16f159d0ff61578f4d1bc502660a581590f5a2b544ac83ed086a2a141fe80990696209c57240998fda1c3c04c850b900616fc6c043fd863625c445d882715ca0d2c1aa8a57139e28f216ac70f0f520fcc1fe8b170a162c6c57482d515bd142e1fe83f30a150b561fe870f0f520fcc58b8b1b05aa2a8c5308d01148e2f648064b1b87e6052c0ac87ab0eb21c3c41590c31b0218b480e85951d350b5616a900c962f2b745738a8d1542403416a8a5f1a022f645224b0f82960564584ce371b012c0e3c38da089af1f4c297852d0e0e1c3426b84bc955714c429780668bcb056401444d3a08a17946ef40f38b3e0d4405c80f2828f33dc26981471da129be58490668c27303c3098403080200a2309cc0f10424134309802893af166c35285551d0a02c60588066937f2ba45518a79148e2f8454749218a662f5a06fc23901bd236e1fc83f700511d5e8608af88e43193c24486d38af617f42bf89450af51a9680e90808b5b19ec33c81b508d2016a273c0bb0bbe1552178c9a10c5d07be14981ee8417404c13e820987da00a20d3c347077616b4273873b11221cf40b480b520d20bc490c82bd0582019c21a842f052a082c1048fb7034d16b61dd8347053e26bc618812f137d077685186a503ba2cb2273c3bb183a138c270813321aa356a270c05b0536346a126c82d15b1080629a853300cd07760ac8d46834f1934014824d1ec901ae0b38feb085d01a64168acc80731d74579401b803600e427084e300d601a40d3892082c31b5c14f821280d702cc295855880d3006c0338529017216b2033c06700d100e61a38ddd20ca1c8200dc3470faa0afc160801b00720584100806b08ce13847a981dc80d71f5c035820102c22d5c7a9834703b9080600d816105820afc3ea8039068e26ac1008b571ab607742718c1c84030d1c23384e10401006e1a386d70da6139c27087570402236c00d47578da61b5c0b0874c89cf1f5c273806b89c602e42ac406980d601a401444e78da61b5c1a381610403356c0eec0b909cd058605c801b8c9a077410083af003640ac0b045ad868e0bac90a8e37079313842ac42018fae14ac294920b034e00e20b0c347204a464c90a87570ee6343a00dc1dd068e409432687351122012c39d8b3518be0bc490c83c90fae0b0400d83d70ab210fc2d686a10f0e08047368161026e054421541dd8bce077436986d7068e40943268e070eae275c27087870ab200a44f787d70a52482c0d3806683bb1b4c36b8347204a1934038878903ba29bc703875709c215642948525209d29be812864d0e762cd462f87d70d4a3c442ac49d78da61b5c1a390250c9a381c3ab8d0f09c2482c2ac81a70a5614a44eb4a158e6214543de415f8c9a29bc88087730dae1a745379101201a1dcc36b8edd163a0764399829f1b0605b43e1851303ba00a456b8cbd0c9a1a6c0af864d200628545554ad7a0920fb42184aaba002400a537c64d14de1dcc36b83711342018a537cafb009e308a51fc1df0dae27e251ac3bb128523961ab88e49457209c5694a0d8efe1df40144a0387c646ac58949ff932e10ba4fcc64d1e59278e0038acc93a7001c56749cb8bfe208a0f4c18103d1270e6958b51081d184630986110051268e0178031057227124ccc35317dd26064748d5112db00a43018f0092bf06742ee89850aa6027c2288f26914725545ff85ff1146266c8bc8957a382409a4aac3b317e6178c1da880a9297101c01449439016178c6174709952a3b6451c444d8e1223dc3e0844d0a2612f248cc8070e0e1c242f08653097924468bc881f0a12208246dc0bb112121662ff88a28ea71b1444343a385be0b6c08e824b0745195e3968706881f0c9c0e58a1a83eb1cd43238eb880a3256c59181cb064e258449886b90d121f3417f8c4703e900a6014805081ff103c1d94029807625b474c400d801a0142007c6d700510036667803b1d32) (ReplayFast.packedGroup 6 0x2a747fa8a41061207d45f38af6825710fc26982750a5a2b34341812b0b322e7436d87e709ae0b8c5238a45105628ca171c52d0d06135c80c85250a320b8c5488a4d152e0a9c22f8633033a21d448f8e9c85c71a0c26b82e31fba297a171c52d0d06135c80c831b0a4a146415382e308c60d2c3d781651735118e28c852506361a0c26b852d20320a9c171852f0a0a123c23180d30c021602282c5fd0a090b8e0e586831a8a239c4628be105c6454c6cf45058d06135c292852d0a5e14142c0848f09f201c4283862d0c4e05ac2f4805909c6445a282c1cb06361a9c05f82b910a22a1a26bc52f1f7617fc42c848f0052034c2c0412b95561f5c1a2812b03ae010213ac27509a73e1c020812b216909d62cc8f8504ea0bcc292879f087e1a0c2cc852d0a320c242d181f512aa137c7d18c2d106228cc61c8a9a83eb1f8c0fa86e484eb10fc3cf86830b3214bc3f384d30bfe208440e82751daa105c28384d684eb17fc7848275204e135e070858089a71e7c80d443f8a5a134c21f8ac889a714b472784d300922b34184852d09ae2a52184cb9d0092184c18486e489af14b44188ad289a7393c26b84d31022406a269c52d20ee134c56944d78a5a06ec564412b8b32149429883450255134e0dd85990fc617fc5c18695181e0384813414b8296409a231caab046a135a226c78b0f1a00a21e1ca5b147a295219fc64b21650c8e36f8b9c829b378c5404049829a01247f386e10082393c1ab83c30b4226940ab892e85ef188c4ab414d80920cfc7f3814d048b202440382078bc2265a0a6c7450f6e265c59b843480930c8c6fe814d187601220a6c323029a081c4108b5b1295081e191814d06d90126024844d05ee3f9c36a86e10d4e081c1228fa30bd6207462687591a8a137c43a8463116e2c14282432398762d4c17b8fe70daa1b843538207158e28e45358ac915a62a5452982a703960c8a226c2f71fce1b5437086a7040e1f3c22684fd00922b4c51c8ac71592134c53581cb1c9e310c54a8a5306470c8c42882e289a70bdc2268e5f09f905fe0e2817e889b2c9c2cd87cf0a320bdc7f386d50dc2081c3f3831b158e28e4529895f1591109e1a587c0848b0bdc1038245158d095e1288257089909167f386d505ee2b247f386e10b5e01243fc84270e12251c4e68a05146629940e5831f0f2e29ec12284d31c81251e213870905ee29ac7f386e11f2e1b542d78049040e1fe44db8a47137e2f842698111128d26de15382f71fce1b841ed8b168e130bdc529442785ee294c4628c050c663f9c35386e10e1226dc2138a2f1f4606742698b8714cd1c264648931114e23146028633146629940e59005033a0c7c38481fc884f231445c8c05040e3f9c3708f97136e28bc2138d0d16e926de17b8fe70dc21a9c51c8851919224c445388c5180a18cc0e59005033a4374384c4991d3916be17b8207158e16bc2698fe70daa1b843848a7f14a22a4c5348a371a7a2aea384cfe70daa0bdc56482f714d6081c7f386e105ee16bc269870908fe18cc8028a388e1324b445c8a530e122a022d7cdfd05ee13f47f386d50dc2081c7d189b70b5e29f453f8851150916be55384fd136e3e8c564863310a216bc54948518b0e18cc23f885110ae16fc03184de936f2aa45418ab915aa161c7fb8b3b1941118e55c8a7f14a22a4c51b846315750bde7f386d505ee07824c2c9b70bba33644c244d389a626da599cb2b1b6d2c3e7dd8b0f029a252a58dca0d18b200a2587d0ab14db0db44104a57903e056440e4a4f87f210c24dcca8f0552298226fd0551595136e1f091ac884f292453689b9145d081e36d873f149e1f944038809026a095c213805b09be136c66582071ba5293e39f86db0f8a1f8c3108806947b329c52746958bfe207434a85809403409c02b812f1fc5079e15d8a0101aa2dec0f34a2d829a22ea4ffc259134127de0038a3888e70a64239495793ee2682497c16f20f1230e6f4816f1bce0c6c4618a47104e20b45228a41124624bc014851313ee26844ab862a93ef0ef47f649578bee28e227dc80f083a13ea497c16f07e627fc2f08745100d248e14c90ca923b21d448f88ff05b32e1c16c8548918705bc1fa88c3086522ee63188e91175230e1fa8c6311d2207c30182790051140e0b78349077630c421a8b31053a26bc4d0850286cf248c34d434d869a0d9a45dc6030051228e0038ac68613165418488a283eb07d42234895800e294a438c1e115a11ea63228d048dff1b3c37f4779857e0b0403346ff80c22b3a350c9a1100d02be057806686db180c1b6461397fe16542ff88590c26303c18489568a17142c55a41b78c8a387449781b7090e4632184cbff0b2a17fc20387e7103a0c245b785808a17001c5534457885e10d413b82a2888f191c39a8ba3100e04d402d825b123a3b0a21fc6d91af907d639d880716ca137c0fa436d8c0a00a2165c2cb00cd0cd6246907d1821053e0a78e5d06820332106c871112903360ef86d71ac2419c73d80cd20fd053e0ef86d70c9e053c19a82bb1cf642220a7c6d703be193c3508489158a1a74506843f088e357c00b8a3f15be29841068aa317b22bec2c58afb0d86053a13dc341214908360ef829f06760fcc0b0902d0419053e5788635082a0cac6a187df15fa25744ad88b9029e2a3c1548b2b0716237416e8ad3013e)))) (q (q (ReplayFast.packedGroup 6 0x2ce16280bc80cf02cc03341098212019a054c0a900cd02b60568066815702ac033410f821e019a04bc09700cd036e2958066817b0b1c0334015802a02f2009c01301b509ce53d8839151105265948148834f0c8c0a4cb53034e052439a803f20320dec3968cc106f209cc57e8a5f14ee29147e382a7063e072c5a188c9118e24c44bd868d103211d423f85eb158604ac7e842738ad22b4a0d3c2e905820f440d3814906f600fc62887350e5a05b416587390e6e1cb4323904906e610c470e82a31f8209cc8e2870c85d30f440d38149007e1ce462887370e6a1cb4165904902da115c21887e1054609cc03887c721350b2e56985691fa90b060d38c510e6e1cb42ef859b050705b478141a78e6a069c0a4c259029209f6798840712d905261388259130200fc62887370e5a191c488816b0b42010450081490bfe0db4302881b026609f438680ef092212f2138c259080610044b6418d835a063212cc821103e1e341b641e393de36ac03341a78e5a406a082c10500cd02be73480af05d506265038dad151900fe39a872d000e440401ac73922de314432380350026005429a81050b6e440c4eb85f50bf607843688374806b1ce48b78647006a019c2998855097615d44eb81e10da2076c11e4035807e1ce48b781a718a21cdc3238795020623840f086d103121f642d880350f0e417c1ff403f8e7245bc32381e30a4e14b40f086d104b216e437e803e84b317ec2fb85ab006b00d411a823c83c71ce48b78c510b7616dc88190010dfa17d401481e31a4207820f1c01703c60f1a0d3c259034e03a212cc0070e6a1cb488041b784d242445bc41a798a2041c39c8527206616ec25d8c3503170b2416541138316044c52d418b85520a9c5448a73025f0fa41d58a27025e2022089c113034e29cc15290df0776062a0d3c2a5055e0a9c5448a5b0756317c0c5cc1d1012420c174411395e60a9488080070316069c53982af054e498452d8b19074a10bc1bf81672076044a0d3d10103160a94188881f050622ea0c5c3f507de29cc1578a88825f138c217842d025e096402d41478d8a3fba092c3bb034e2022079c7d5062a062c4c7408d816a437a028c32712c2256c02889311646311c1819005018a1f2c3e6808d09ea09c44394019836e1c240db859f0032320c54e8acd000e149c0798af7028e0494186869511220b020a3cc83153a2b340038af7028e0b064158af4828f167c566852701e6001c00c81b71d8e014c2e98891015a27cc0a341498c5218bc301851681e702dc2ea85548033167c16085a7008206dc5718ff50c3a03cc52d8e0314e6167c3fc814905da119404f90310aae156c1f38abf0fa6146429485bf06ae11fc00c8a9d073a13a44b588b710060bf450b44e9953a29cc5718a4103960a9c5c48b2310ea1a346b48c930c761d641e88b4b15d511962d382ed0ff205240798a5b1c0629cc520831f0082187415381b715c6167c23285570ab60f9c28c852906ae006454e839d05ba22dc80e8875035618ec71f8aea88cb03cc52d8e0314e6169c520831f036e2b8c0e58ff5054e167c2328c830fce2a7406e839d05ba22f445b89311646324c1e8881f0eb21a3423a911117ca2afa232caf71056320c54e43e7a0623f5a176c1b70b3e13da160c46515e905264f1901681e70d4467e40b981720d442cf804107ce33cc079814909d2310c06d89c7058211a47aa8d1f05d913a607983510b3e33cc0a4861d2162036a232c91715990e9e1538633063e1abc674434583960c7c3578efa842b278c57b41b796a6278c57b8579157e28744f489a914e61edc54e9029036e2b645c1831b06b20d445208a5b054e06744158af50082319c2d0834515121fd492689bb074e22f445b8587168a25d459188d3155e31cc274903d0f2e08541b180bf0186158c2b08845038e086c4c6881908ca21cc3ac87690c62408c57543a7935227a450e8af714e62a7452d819d10562bd455f89bb117a22dc5a28b23188e31cc274903d0f2e08540618845038e21cc23d85ed074e121456647b78af22afc1ab8c83196e2abc8958ad90b0e16846048ea714b61b645208041063e3dbc04f8d2e8f172f0471d4465854e067443a84648f0b0a9c0ce8e608d271b446f981b7974e2ca436886450b3e313c0db8e13069d15e64f18578819f033c83f45798b3237dc2bc8c408a6314c434980cf0afd15e657b8a9d0b3220ac57a8acd1dc6038460343458a0a2b320eec34501aa07743eb8c53155507761a285991c462c2c245857902b207743ea8ae08af327ac2bc41dd8b322c2c2458e2302b22b845b782c5058e07722bcd0a30af2312a3b7c15913f51c260f08acc8d2b175c372462389a6166c17385d789a6014c3a680072036166c33683550bad17a62f484d28c27283435145e98b3e135e1ac8fd289a7135c0f040538b9a012426981e1000e014c2d08ba70fce31141ab80728b5f2bc454788dd14f20abc221caf708862b7c08890e6867f005c19f45318c9e194403342e385c6001c883850522d5141e54d87f31545141607484d38b3e1212171c4df04ea0c24171843f09a641341b644d786b21aca269c4df04ea0c24171843f08c710041b6443f90422d7c3b7840300510c266e28ad085c7137c4aa80490b4509d63c28ad28257393c2cc8f8509a609d421f86830b321494095804914b6) (q (ReplayFast.packedGroup 6 0xa5c2d780dd1f1e44ea185c0b70ab509c627a84710051096632c87db1bae1aac0af8ae883eb07d410885b70b76140401441f5821a2d220f6c7f30eba37420a5d18902931fe407041338c96100a095c4670cfd03965f9880e81bb2bf456f8a7914c23b9457b408b8b2a311472780190b2a04ac06e8b9d0d4e04cc5a987e70b463e1c18d853101ca05240a58fa30c0a0a5c03988810d4e20c454b8995139a28cc5328a9101160e2464f8a948117117c0ce87f50fd632c469a8dd50e461c443d286390c6e22f445b88d7114e2c8c1b2836303f635240458d64829716541d9850516aa03fc59c84890af637b40a541498b2a3e1c0958e4f00e62a8c56f8a61148e067455a81491caa24a4460876113760e245478943193e0ecc5aa8b3910161224271857b0297113c2fe84c0829301cc38788070b9a2b4a072c59519da1774072862f06463912099ce4f01c301cc80d40dd8b2a1f8c36885951bfe010409580731c9e03742be857f21a617f4613848f002e0384099816b0c32052433f891504b6203c80d414997e6406a099c07301de18bc09980150bba406a070c51709ba016448a40dd8b2a1f9c09580e101ba17ac813862d09f23f4206ec5950fce037407080bf16a6393c3688dff003201cc0a489552035052603985950fce0c6c14b888120363b8c6768df103ea30b48f3881912f6231c70681ec80e7168403981950fce0dec0a4812b17be0384185414982920b8c0398b530b42065400c837b0fce0d5c3f186df174e001c0a5825904e2118c5648fa30d4e20443ad863b09b20e5c41b8dbc89b3237458244638b421f9c1ab88de872f14dc402905684e316843f38357000e2a542d08073032a255400c8007072d09660a485aa829705242318abc829301cc5a985a10fce0d5c5d3819504e209640a48647122244f40a5446380e62d4c53485a10fc61b7c51b8ba715761f9c1ab8a93032a006418d88370d6a2b0c49a8955119a321a185c5ff0af60c2c813442380b6407431384d90aa501ce03985a108461dec3c8878f087e052e1b6802900de052a211c0730b421f8c2318821050a168c3c087af084600a2231c07306da1e0c2d14397906e2b420c3c28523a901ce1bd800700e62b2469c800714a616843f18073030e1b842d14187914602740c38297000e29ac51c8d3d1529061e40f8463103901ce0c3829700e60aa444a407380e602767298a5720c600a2039c8f500e616843f186d913ed01ce4518073072e061c14b90f10b422e442bb8abd157e394c52b809d0052371c54943978aee2942039c1f300e631f418f8d39149901ce0038a530aba061c14b90f105c6228c0038811072e012440e836d1b8e01cc4f185bf0bba23743608aad1536117c2c389bb177e42fa1cbc187052e43c445185a1000e2e445688acd072e2b2a307c16700510d3e70a834e887f41345364187887e061c1b64605906229322d8c3e9124915e63008e3084df1a2c137868689d31fe427485788b57001c56544e98ff213a42d581848aeb40746b945618d5e0a9c0ce82db117a22dc4988b23194620545a144e9990613a46a587f90b62061436a856110a63a9c2ba460386da20722fcc1670f66145456b45798ac215e22e9c5fd0c0200a22d8c7f90b57209c3f4457990a615d6415923e8ac71efc6ca879c8ac31fe43d044e98ff213a229ac8b90fde0e4c1548953165e0b72297ca0d18e213da295c5fd0c0213de506802909170a643df41ef856217e2067c48b0afe15ec06980cf03dd122e3e98b0d155500de244848b006d13d61f883f3005113a60f0871489bf4194217842d02da136e14e805a8993163c245857a85ab059c5274085995e02140cf8666808b011426784c905aa38ec42f44bd8b2e2c2a232c76d175d115e36b8edc880f16742ad43e782de26621c6c72710cd0a5e14b83e7080e0a5c2d0838d0daa383a223c6d517590c8e26c8322880f2a24540800710522a3a1ffc16d1f250e361c683ff0b361f8c1198a808807192403343ff871a166c54085271e1e19b42e490c687cf2a3406d8a8086eb065c1ba8f3a86f305bc19e843284fb161c4938bc7197d09ce13e827306e70de426f427d951a062400389e684e70ffc0278a7b06e62a3c12b827d07822a245318a4b04e62a2c40390f107ce17842ee8a850eb2111c5418b67146216847c2427386e62a3c027825704e50dce027837314f50ffe0278a7b07fe09f41b98a8e87ff29ec39e89a10e5e2a2439d889110622a3c12c894307ce244440d812d22ad0f9e00389e7151a095c5448a7b07ce1cd441c8a8b21e2168a1f3c943000e1a841288e531231095e003872f0eea018c2f189a10bc2095c4a1400d9fb205b4284822308620a1400643c798361cfc4cb8e3d101e06c44d04379800e45aa1bac7c90f961f3c719427d84fa3cc4536429794f60dcc14b8a8e86e7105472d900b1062012454443699142074a16ace710cc2197c0cb82d4828b04fc0a291b885cb0abc422826710e6435c17242c18b3a155416080ac8647145c27c85fd17790c562cb8e2286231fdc1b441f5809207d2000c0010c1d0c36003890c86071b1c42842fd8fe6136a176c0bd13ad0bae1538b3e858b1ae44e141d7858a075a174c6a917090b2e2fd9240831b0afc0c642c78a5e1c8204dc6a901350b062948e848547001c6fd40db983e014a05ec52901b5) (ReplayFast.packedGroup 6 0xb860108e8283ab2b3c0dec3290646075456d40a7814e15a41aa82a9072622e469a82e1013e165430190c3063605bc0de8a430cfa0c7c53a892301a200a437f8618837b15a41aa90c302de029c15487f1072622e469a82e1013e165430189ed003e0c6c20c88d517d60a7c36e899906620f440488c290232021c0b88029165a0a143a584af04261efc57681a90e1e0874110880302fa2ac405e907a82fb007c2e0853f0a82219a0b8c21b02de26644f6813902aa41d42ce859715622b0428d88e70c6205f473588450c7a254c5728aed0ee6195a053c56906aa0aa43f88393117234d4170809f0b2a180c57d89ed2186007c18d841911aa3014167835d15b60bcc53a8d27063e04640438a43053e05bc2198ec5014e04e40aa90750b3a165c5588ac10a36239c79d86371049029e0b7829f0866337456d809f00522cb414280a70c6a18cc0de8aed15ca41d400786d709ee05842cb848d002e0f3a053cadb013e007c0b885390b3a029c43f86050d4e1984671838c8c0b084c3df83cf1c6e005c34f855a82e32b6c5588027170e19943538170837b2b6c31a863315da2b9400786d709ee058401b825f002606f2179c2a90fe20d542b48393117234d4170809f0b2a180c56d90c306362fac60282f302de248c33e80d10052144c30e86050d4e16fc7b4880315da1c3c1a58f1f12b119f602080ec8c3b0d542b488b90726430c69a85950c060c6c30cc51306620a744ac860582de18ac2fb8ace866305bc2d78cdc85e70d542b490c30b2a0a7c0f982f305520e4c45c8d3505c2180c4f68415003e0c6c46a8c050b4605bc66e833107a213d446788d1185216bc43e8119010e1a9c0538f8b170d180e861831b059e0cb441388c3233a0a7c2f4c5a302de337427a85af0baf0c8c56945af8a2636543e18d97161116ae167832d11860c841f38a648b470a7c1bc45958ad20d5484b457f8c8e258a2b6c3550ad21fe43cf91008ad3001c1aa8acf09a7001c269855790662b322a0cecb11cd14c68f287810c1e3602269c00706aa2b3c26987810f0600a400388350a620fe454a453189a614063c18a6c89f327b44d68b148983130456744d386aa11c40038acf000e130641a8a9488e3207c1fb8602873b1b7476e4355898211c4003808b0bd20d54238800715be0e746028ae903c218cc293859b0aa6039c3f1435588e21304003808b06aa166c269429385261dba260c47100e62b4a1aac7e306aa1b6c0a4435586aa130226ccb430396416a260c47100e6022a1aac3551b4d11c62388829003111c6238882b0982136424c8a9689b311c441584c10b3622e43d18a33139e0c7c7008a648983320c23844998b360652238c49908e2078441483570fca1b5400c449988e2078423bc1bb029111c64158a9508e220443fc8ea70daa15b2238c82b08e22b1c54a8ea70db615a2238cac910561fc41c982a9105218cc47384fd152a2a9c56684711472165423b4471917230140ce86af0a820b82227c1e1154d017678e805d0201106620c8a051056242220cc44f141210646418a2088c701cc514444f889e1064510444f942214e40f08909105620a45028767143910664138908878b001c4ec43c1899a132c40143a7853205bc66e84331c6e452a1cec5c9000e134c045437d8116291c1968afa86c329e41938a4686531b3c03043238dae018215ac639056a21d2189c89b03450a2e238837d0625089605685568387096c098805a816302c42aa41ab8ee61c1a0aec6d513f1045e0d5805a81ff0e9c496408b8116166c07f8c0b017103fe523807715ee022c2238ae90d76012457e8a61175a1b6c56f819d01fe2b1423f8b5314f2320c67c8aa3125a22e450c40ff94c2022c292807715ee111c5748bad0db62b7c3198a47033a1aec2cd804915fa320c5a98aa314f20e741d38863114a24b41a2849919f1022e03b8af70b422e44348407780ee2b7c191807715be16845d3869080ef1e7c17186ed148e1b2c02089b513ea113c57e80ff009e250c1e0829715460e24530828b033a0ca44dd88bd116e22e45a288a71646234c4718c7303f62d4c2d0808b14f222045628bed0386071c20c80bf01860574077883f109604c444788ad078a01dc1208117044a0d82227ca470f3e05242278f8f14c206742ca871f0d960104641835717522ad47b78a791caa027c5e8444f8f3e052438f8659148e1b2c02085a119060d5c08891c71ede027c60485f10f162982221c16715ad0ece2288659046e17cc3ac87891f522ba21cbc6d117390c8e2cd87e304662b4a171c44f1a72052210ac6d11d4d0376231814b072e0c8c03984c105e62bc410a80dd0eb20b8c5d68b9f1cea0a9c46e84430c8a38246c7869d07660d3c038918c898301cc19180dd14f22eac231814b8ff2052a231c32300e6113e569800700a62bf21d9c67d030238721cbc0dd1739085610a83230806001c56482150646100c0038396842b0854191c0190eba113c02983b31599037606e805315960c8c06e80531c350ece3ae8aca864701cc06e805315a5037619186d10766118c5a980dc88c7118c3ae801888c72bac227c44f15dd0ece1d98aca889f20a40398af0876701cc70d8ad28647479c1918403000e0eca201cc8915d10ece56483978eb62b2a191d1e704290376029874d0d4e1e6c00385d7148e014c17180e90222))) (q (ReplayFast.packedGroup 6 0x20bc4f489931399039e41689e880ef01844f68007104e27d2030c0610d062eb40f040618d0600c401986a700c227b403b89dd0c6630544968933180a22d410289d113b2039c336407780c227b436d89e90dbe1a9c018803300e601dc3af868d126622d410289d104662762102c55d0b0e1dc20dec1bd0d061b920dec9dd0c661a9c018802d0dc226f486e819d170e3a3a030c6830fb601844ec41b18c96192411241af8fbe335c77341ab8b16163455241a98f3e264c0d1cacd00922b3a07ec2170432076481640a78b8237aa045c0fd144210645128049143a029c04540fd81fa24220ccc51520d9065632882248323176c792417d8e8a265a07ec82f104e20b45028a2501fa28720bac6c30fbd05c628a847307f20db4014862b09c646420abc6dd1835046e15d83bb224903f64c98a1081b7177439f9098814f20c423140958d8a1f7a047c72d0c9a06aa045ca0501b6284202ecafd231613fa01fc1670c4a109a01dc34919b900d611883848057022c1ac808b0d661a44569859b00562b7c01d8035007d00ee04585c90076166c2bf803f832a0b8a01dc1a903620bb2015c66d0a4e17242cd808b0cb2188c76891031f7a3ab419b803b158a0ecc3878cff061900863a78743245500061c982a9117215a4015805d06fa0b7404f80011c8e2ad42ce80fc800322e41c982a90ad200ac02e837d05ba027c1aa8afb148e443c56f856d15ee029c0c78beb0fe22b4c00080211006170455a859d1e1d008638d838d15e100062b4802b11720d5457d805d148e443c56f856d15ee2b4c194839305520df416e809f014e064471a89f50042063c20c8beb0fe232bc01f88030e1e000455a8f0f0b1e19ec562863101290006010886b127e32bc0c88e2d0142239c0008398807f029c01088b90ad20d540158afb00ba291c71a8419109a223443588ad195e443c56f856d15ee2b4c194808f07260aa41be82dd032227d446a87f10b8a38b405088e7073205f431e8af104da2ba401f8101027214ba047c3550ad2430a02ec56906aa430c2b4856d00562bdc14f835515f60b3c02e808e81fb3c3c569408f8ad215b40158af701fa2b7c36e8393014e063c45c82a905ba027c14f808f03e6008420c88d5177205bc1a983e70662084c1e88b2d012205540ba824301e2068c2c2859d0b2e226c55a88dd010221aa07ec56900560e4c053818f06aa2bec2b68af711720aa416e809f053e1b0c2eb816f06a60f9c198821307a22cb427a81c102aa29e407882ff0b0a31d2047c5690ada00ac57b835511aa22e43f883930552430c14f808f05ba04640d78364811f15a42b6802b15ee0d54861829f15f60b3c02ec31b0bd24672015c56906aa430c0538021031e15b41aa841911aa2fac5dc87f107261fe4167835d104e2bcc0b7805d14860a7c1a9899919ba0f448708091185205d4121815700562b6c0d186dd112e226c1988213165a056407e886b0782046c0478acf1c222ac42e0854a823705bc4cc829f06a61b741098331165a04e45d240fd93da045407e874f107e2b3c340843708d617248a8402b91aa0d542b68af302de290c4cc83d1185203e41a9829f19ba029c0c78beb0fe20e4c3fc82a9059e0d7432c81710056045408d83cd10062b3c12f81850cba06f4473833104261efc0ea84f5165a061c3b9907502b240245e9835e82e323541e88091043630a41aa80a7031e15b4579829f0fe20aa404788e7159e18c431a8c910c6606f457682910e0e2b941098b2d04be076410082ca8057055c05388d506aa15b4579816f148626641e88091048630a42b489ed08322fac5dc87f107260aa41ae8171033204e40ac8205100616fc3148d730b0a07540158ab0840b1c9417041d58b3a165c675419982de290c4cc828106a60a7c4f68b2d08260cc45a0830f037a081441e80f51dd6239c2ce84fc82af029c46a83550ada2bcc0b78a4313320f440488243185215a40c7802108321fc4154835d013e0464043815702e20a040cc830f0891066656d89ed177241d42c2859d0b2e2ac40138ac1197e146c2e08b6311cd05c61aa8a4306a6029c0c7856d15e60a7c0ea821282af021c08c809f02de26641a9829f0dba05c41988b2d042501761aa882713da029c010841911aa22e45dc8393055206640c884f706360cf416e8a751a4e0f8408c80870122055c2c2859d0b2e2ac4560851b010221344358caf111a22b429a805c82af0e4c20c83550ada029c41388b9055213dc18d82dd013e235419e8a751a4e04641f080910436021c0b787f105e62bb4567819d15b6191c579872d037a1c1c0ab834a85e7027c0c8819913da2fac17988030b7e05f47458ace85e727b438d86f106463884473415783e60104077819d15b6063c5f580d302ae2b0431485bf10061c3c340845105e606440cc89ed00422ee41918587198513de1aa80a7104e07cc0b7841911aa22e45dc8393055213dc53a8d27063e0b7404f8119010e19f405f8e0d119622d40f9867d017e27b4010804101ee16142ce859715622b0428d8f3701020e6227bc355014e15b44138af303aa0d542b6882715e61fe40f982cf06ba010430c816f124613d40148379085e034414e8f2f01d90f3e0208eea871b1cb42bf42f38e1e1c6c1794323956206740cc89ed00422fac1cc8acf0b8a35644018ac112a62502179ce6f15d9) (q (ReplayFast.packedGroup 6 0x146407f42e78606166c039802b05ce43621abc07308d50c0e227801980e600ac4148539003213dc1818cd2863f112c449430386ae11da119c16501a203d20ddc0151d49057616f88b7117e21d45e3865b0a9502e622f86c71b65014e1e18a58809302e40d185a10fce0d5c1bd80490b9a014c2828c9f100e354c448816b0c5218bc2fb85168213079c45540e982120e0205ccb530b4208cc05c84d7148902e605c80e9060608cc53b829702ba37dc550415d83762b7418f82a700e62bf405c8ab3071626ec65888b701d62c8c4188a1b15ea07040ae4303988a297a119c0b909ed03fe31980ff194502e62d38e030171085680e855a8173320c10a80b91542291453b8ae7039601cc57e81bb15ba297c18188ee842b320c5d686d501c106ee10a80e1037608cc24c88708467085407040e981d2068a10ac1a3042a08cc5d64215842a078227bc1e1034513b60c081ea888319242208678857f0afc4fe44e388be2f0c72a42e38142028c171436983fe0da20d8c7d30361131e5678a95105e2c3c56944858c660c7c2b044438f82144c28a8443005111ae415802a81e7192c32280f2834701cc015846b152a1f6c24281a315a11216039802b08d61e6223ec1dd073111ce6318a6a88d71f6c69c8ace88c70af44ed41d1835e227c0e840cb82ca032c07744498e8a203a0f8c06f00da123c00b81f081e719241ca80f28817019c2aa41d9817a0764205443790fe069220cc669224d1036202894a87c702ec099925500b50f6e05f8e0c879731545068fcd00510f1e32a870a878b163c56140dd89da36fa01cc0dd00710f0673c821087672bb452c832114e100e601c8aec8747080408785ba87331c7438d817a872f379c52191ef14e90e36752857c86b3256c62389611262433c2b7422f845e016a1aacca11591068e41881a285c707740bd408b933e0b8c5634045811613e2016c02d01160112042c08b01090b96016808b05c90146016808b00a10d0e045802d14050cde016808b08f90ca6016808b1ecd0c8e04583a28623022c0168310861f00b40458a0e861b022c5a7430581161832179c02d19c10bb6045872a85c7022c34c40c1811600b406042e181163caa03cc02d00f10b2e045802d10910a46045802d098d09b6045802d1985099e0168f8a849f00b40458f0a844b00b47164219805a022c1f14205811600b443241ff805a212a002c02d000907f6016826683cf00b442241dd805a20fa0dec02d01162c4a0d7c02d011621ca0d3c08b005a21ba02fc02d0116017a023c08b008d069604588668333022c421417b811632ba0b1c6bb186d046e36186cd1475039e3c189ca81cb407477640afa41a2a2a046c16301a603c203bc7a7157d0186561840d156500ce5598827156900b601989ed005a27c4413826c80631de4057402d805a039c4e681a513b100be14f86d7078d00b601689bd078a27d401989ed00c227844168827105e27a44f889cd053e346c4cb8745033100b601680330d9a27b2016c3c513ea274401989ed005a27542c4851b035e20b4413882f06360c9c19689e913e227344e289c1011a0eec0b7850312ae0392016c03313da01844f0802d064e0cb419789c5138227340f389d8805b274401989ed19a200cc4f6806113c200c4016895d12c2229c0fe818f005e271403b89c11dfa046c4e6885b13d23acc41a89f0823701844f083c513ea00cc4f683d91392000441689f11d6627a203bc02f138a00b40188961114e07f40c783c513ea00cc4f680e7139a046c03b40e7878a27d4019882f13d900be016803112c2229c0fe895b16460f144fa802f1fca0ae418289c107b6063c4e48c2b139900ce0bd89f101ce00cc6418837139905ee019859f090a2762073c03300c2278422389e88067039c4ea802d006627442c3817b13ba117c102890f18ae129436386bf137a1e8c4f4417b81ce018434989e081cf01844f080e713ba00c4016802f03ba166462189c513820a9c26b89bd063e1b1c0ce817a81cf01841cb89e080c3039c03089d50d06069c3538e270449069e03089d501ce1a0c0188033037a18c431d863313ca27740d381ff0d1a1d6410c89f50ebe35344f44219903e207489e8610837b039c03089d5006200b4127892d126a301445481ff13ba086414889bd037a437447289cc8523086412781ff13ba24d4466893311e2039c148831b0686268a148c06113aa039c016803317d21f9c4e885851ce5086607389c100c2310c4ea41ff80c2275407381ff188627020ffc935119a039c10c89c513460c6c18f8d671379039e4f6826d01ce08644e282910d6e00c401782cb006200b401988a71262300460a868d13ca27743ac872d0f821ef414486dd137a0c9c0ff429180c227542cb8219138a00c401680330a1a1adc17088a718ae24c414884a70946300460a868b0b1a11444f289dd0c62274439690b1203a19fc4e09239031e0c840fe89bc85c32714018802f059723247f289c9104e37f44f842918d6e0184016803318ae129c251858d08a22744825855283af0d040eb421980c227541e589d881c706cc1a3829f0dba39a410c821301564354912900901c621e2055c3470dba06cc73483b91306192405590b684db0f144fa422583c22762030c06113b1085e39f87451a7640fa03bc82713e1018603089ed000e27d403b89f1105a) (ReplayFast.packedGroup 6 0x13f45694171801a1092017c33d05860a2a006c069005e00340b88ad0801b1eac3d68745135e265c2f1800c84eb0a14120c1590a1200a20b8c069005e1eb40d18acf104e2b4c3c1878106da00a42988e3705a900be12e8a5303462b3c0178ac70d860bdc56883bd159218cc1f781711472067412085dd154e2e1c5ac8cd084830974529802f158e05c451c819d077a068c37382f715a20fbc56786c3101e42641c483ab0a2a2a043e28d35085222e4792895d1ee105c61f3802f05ee2b44158880f0756426414f8069050a0fe4120837b083605c40ac8412848301a4142802f05ee2b441f78ac704ba294c0b3841f069600a44078acb0f0209d412043f9805e0bdc56883ef158e01a412e8a53161e13d41f48ad30eee14246f28acb0482203c20f837a87df097452981a3159e0c841968a6b1472168c0b782b109ea13ec1bd43bd80d2097452981a3159e28341de8321065a29ac51c83f30b450ef60348773159628340b3877b04ea00bc17b8ad103462b3c56386c304ba294c120880f21320e241d585151e4a2a04836858514721f7c0ce8a228483068c56786c3133e16fc2ee89a1154e09042c6845f0fbe25746028bb906ea32ec136437b9b12426217bc1a3159e2b1c3618a2b00d21dec3ba8ac9077a2b2a017c06903462b3c1bd86cd0d6e28e4564877b005e0bda1bdc37b09ed055e14f815686f70dec565806903462b3c1de8ac90ef628aa1dec50300d2068c56783bd0fbe209c2c58ad3156e17fc3c088db10410ef6034875903462b3c12e8a5312ba25840008931150233bc55b882708950dee03481a3159e3b7c3ba82f794562b42034c06915a2068c2388ace80d301a44cd8ac680d301a417b8acd06f60fbc1fc83bd0c3e1ee421843f987de0bdc566806903462b3c12e8a530292203c387872f135e2b2c0b68635085e10c4317831b053e161451c83f5812a1b140ce8cb287df0bdc56681a3159e097452983890756265c54085e10a2a1d143de87c10d4e0a7c2148a390c5e0cb40ce8585109d0dee1bd89970bc214543a2862b08521f021bdc37b077a26bc3dc8840877b14547f490990f7644821bdc149101e3f644d742f780d2068c567882d103e2b4a0becc051e1a2b1a045c82d15a501a60d18acf04ba294c04584f906420cb45688a6b14720fd427a8ad302fa01a2158c5e3134217841de84e082fb0a7c28987c1029b05f481c408b83462b3c0458ad305ee022c569814d07a2068c56782b106f62b343e087c302921cbc39f8745135e1a9c5658275158e265c0b68fd90c5e17ac2c284210fbe28e44ad86d712ea46b4564437b8116150456942b181162b4c1e881a3159e0ac427a8a6b06f6265c28a806886f7150456689ab154e097452982a703462b3c1bd858d1fd2203c35385bf0fbe25744ad8c0517722c8c1f78ac9168640e451c43ef83462b3c2c686cf0dae2b1c51c819d1cb108261f582088563068c567851300d1022e0a683ef07f20fdc1b68a8100520ac43fc899b009e2b1c2bb84fd15962adc564841d159a1c443ad84d30a22265c0459057154d134e27e8ac90aee2adc4cd8ac709a617747d68aa689a70fdc1b6862b083e202a20ec51317f61f0c0a488af10150ac60d18acf04ba294c56884d312ba107415887c30d4e1f7c2c28ff0883b068c56785130aad05360d18acf04ee10740a6856907f200a428985348ad32b4c0a681a3159e10943dd87b91fd20bda0a6c41d03462b3c0a68535959a14d44198ad08a6b202c4ff8808884b150456642b185622b320a6c425083a09dc0d18acf053e28e40a6836d15a6108456382f702921cfc407442183462b3c12e8a53033a1b144138ad10292203c317870f0e5e161456580950c6a32ca17bc82715a1053614f8a39084a10840d18acf04ba294c316862b0b0a0bdc5688a2b07a2068c5678d0307de29ac5408573000223144ae814d168602540e08ac90dd62b1a12ec1a3159e09744138ad30a6a13f456445358a6a2b340d18acf04ba209c5698a2d14d6140c2b487590f061dd43c0836d1596236c014863b02ce30cc51c86b9194624c44b087df0b0a18b428a87b320ca0b522b4c1a3159e0974238c82708e22b4a1acc3590fbd05361e883ef0299158639281988a6b0ac412e44fd88e2371c47483bb8f1e00a212ec1a3159e2b4451a83bb1596266c563825d0a6a1af460e90570b7e2a9c27e8ca708be249c5a28bc712c215343ef809f241d15060d1882d159d14d65688c3b159909765688c1d171e09744d0450582de16740c88cf320ca30c4020450389f20c6c0d18acf1066209c2608acd15a628b45358327147205bc1f3829f186205c483244fd8346163456744f994a6068c567832114d60cb451c832b152a05bc0d18acf104e433445d8ad28897112c56942b1834620cc567417382e60ac417f44d789ae001c54a84f793362b4226bcaa313362bf2164c2c919f5126650686ea890b0fc4218440b817a102a23bc6b719dd078e3bc81e2889f1bb431d8eb110c22b92225cd1116d600a430889128787274c861437b8b1a1c3c397873f15962b1c36186351df21f7a1abc3f707f200a420e8e3723210c7614e8ad686070d4c6cc42e783ae2aaa143c3330a2a144c27a84de829344344d040ff96a601cc015835715320c0c2cd87ed14ca0b9c519814909322a5c1438633090a1ff418e8785102a))))) (q (q (q (ReplayFast.packedGroup 6 0x42c0064105820a0032253c5d1001912562ec800c88f716a4006410382060032083c10700190436086800c88e712cc00644718c160032237c5fb001911ae2fb800c889f17d4006444d8b9e0032225c5cd0019111e2e5800c88731724006442989720032212c6070019108e25d800c884312d400642018402003220fc52d00190d9e327801709120d9a016c4cb00590c46154831085cb1fdc172441d8d8e34ca028c58b00a1106e90281f480c301840f0428380ae0a0a1a1c7f5068510461dd8cf885c71b74339401f803e0b8a0cac7d303290ca619585aa8047008c19440d78ba6035a017c4f5005d10161a4850483b314940ec44018a4a13221fdc64d16050ebe294894e868319341d7423d8c9a08f206ac34101a9096612c812a831b192c0c6415f83ee057a049c6450125048e091827687f343d40f043efa3c60382063c0c703110f4e8ce812a878f489c09543c39dae07821ddcdd702550e8e461828083af075c55584bc84f707dc611409d9bd20d9418d827b04ea308c04e8697077509ee18d83651bd2077c068827b214e05640a8906718461f5c51f86d7074629ba13aca0d0199035606a81d7155609d21dec5b9001909d60ef9067062e1f540598489213e09d42c143b38b7a00321d1c46f00190e5e52688350709033636b8c130faa03321c2ca5f03c20cac550401980320f0a1bbc0191d210dbe00c844e86d700641d94365803212da1acc019072d02be00c80ae808b006402241d5803207521aac01918dd0d4600c8eb0828b00640a241138032044a19cc0190ead057e00c815e864b00641b740278032009a0c2c01903090c7e00c8e488613006492b42f780320dda174c019160d0b9e00c8ce68593006488042c3803246e2158c01922d10ab600c900c85470064807429780323b6a146c01919210a0600c8a4284f300644d6427780322a7a12ec01915d9090600c8a7483eb006457941e180322be20dbc0191581062600c8ab0821f006452e40ff80322b92074c0190dc5038600c8ada80eb0064373407380322bfa024c31f0d3500462c5847f06b1001e0088309000e441a015c18b01d1004600680070312004408680490316043c11c865500561c3459281010e0212e410483fb082100ae00c8007031200ac0084049800e0624008810d00920064329800722020dac1a581828093006400381890022041c2d28075163a4402008c00703120124039892109760042039c0490a6612ec8b785ba8093001c0c4818b00920e1406f8231040245bc0fa40498032001c0c48049201a412425a8b790b960e8a024c019000e06240c5804909721c0c1c38209201901260038189009216f42dc820104720f1c71b80de8093001c0c4818b009206dc8b783a2809308c47a38385050a097c38587d3048216f2008ccc90a12194c11891e104be0e0c7df8285002100ae086834b2201006602480ff003201cc0158f9b01c21d9c00681e101ff320c070c0490ff2006412e80e11522111c2cd80ff0fce0d44526425d80e611ac024425783ee04aa10bc5d5001907de003800c834f043c00641a38a4e00320bec655059105ce1618b3c82e312c402d413d852e2a2a095c02b15f5040632a84ac81bb1924095404d855a079a006c1a3159e003454a883903460034566804d098e29aa045c2e706290136566804d14a6003454a81a3159e20d406e404d83462b3c0068a95064a2b34045804d133e20d44178ad115a62f345648dfd1502095c56583730c7604042c6804d179a2b240d18acf001a1b2454a410187a60e2c153895d12b622e446a8b2307362fb45e582dd02f20d94050813d0202239c445851d03cd022e00681a302fa003454a81a3159e022c553809ba0ae14dc2ce821680d3069c4d38290809b003454a81a3159e026c0268069103d01360068a9503462b3c026808a81bb30ec568404d83462b3c03480dd02e217fc55b825d158e1004540840514d60abc0068a95064a09dc13183d10bd6267c361858b0fbe25744b0895b180a315c4988b23188e2f2c19c8ec1018a030c0b981f714721b5c56483550c2a11fc18681cd05e613ac02641f7801a2a540d18a8112ba22e44dd8a53187605f20b9cec10f7e1f0c387850d02e607740f3885d035e11ec2b584a70f9600740fb866084bb068c0068a95080a29ac2008a81050209dc375889915922b2c31d847f239a28e436e87bf0e7e05f62608ad082e3003454a81a301362b3a06ec00d152a068c567836d013720bc5694069801a2a540d18acf00d22b4c1b68783011720e45664069801a2a540d1882f159d00360d18acf001a2b34045806901360db43c88ac90f1a2b2c31d800d159a068c56786b104f2206c408875904ba294c20a816f06f210cc53583531472328c419892d09ae05f204dc25d14a6068c567817115a6026c190847281370ac40b88ad3001a2b3403481a3159e20cc56882f7089a0ef4034817115a6003415881a3159e2b344198ad105ee1134565899b158e0a8c12e8a5318c629ac1538ac90d621d6420a809b125a24c460288e712c2331428c87df0a7616145538c851316108a04dc711054e068c56786b10136305c65182e9127a037414642e988ea068c567896110da1f7c28c85850abe15ec55b428d8e221ac45a28949127a0ba46628dbf087223e4459828d09290ef67b5837285ef013c92342b182e2) (ReplayFast.packedGroup 6 0xb740b7833d06f2248c14e8029079a03446c6815a85bb265c28a85e11b39093e12a803107e2093a12ac46f08d600a2127c29906f108a6237852e810f1b3c2974031810e093c12a899b03c20fdc114803082ef111c22684db02ed08a611483a502de0d241cc8209085d08a61d28447089a016c09fc29d007500c6127808704aa266c0f083f703ee04ac09f824104ba1c3c08782a705ba00c4223844d2092016c14e81770d4e1b3c36e80ff0502072c1148d4e82ef36543e28209224100c6120810f054e07dc095824f010e09544cd81e1027e09741fb870f00620f440bb42d58dba0b520bbc1f702561fcc0b78399081200a423781770c561454824440982de0a6474b85151e4a306c30b81d50b2e1a9c07f85b5036d0e66289846b0c5505de086846f07021f5c25640318e1e021c1278255133607841fb82dd0482043c0fb812b027e097401881890ffa05da16ec3590dba0a7c6ca820907cd05de153899b03c21c6c38e81f702561fcc13c870f02ee0b74051816f0732220c10a84090a3607540db842d889e18a2204c2a705ba21d43e88fcb11fe23342f582ff060218a40bc81430ff6161400f8ec908a632fa10ac641042905de0fb812b0fe60d7413c88bd116e24f44ba8b2310320bfc18085eb017e042443a863b01fe1b3c297810d02ce0fb40ad41098a321f2c28f851d096212ac37d8f4502ee042212ac24f010e1c3c6bd8184849f021c12781851bfa1022127c1f70256021c0f4895503c107a6415827683634564014413f87ee13a412e82790e1e1d641bb86cf0a5e1efc3de8139053a1454127805b022a0e6208cc3d107cd021e0fb812b036207840c2822303d202bc09e83730062090412e870f04aa04fc367852f010e190432186f10c8a1c3c367852f08de059c38d871d0312046446b87fb120610b404f801f021e261c33c895120ca016c2268103026d10b60c4854b08a21ea2043c3e10fa2236408c86ef010e3f2a08cc3e10ffa0d8a043c87712f61f4446c887511fe11bc38d871d031209e43778221043e1ff43fd8d27085a107c21e85650a8e114c08c808708f910f62c28f74827f095409e824102560f8412e81b103c21c6c38e8185044607a405783730062062407f83770c7626247e5887510da1f443fe87fb125a25e447f88d91a4e0d8c09f86f30442087c216855d059613c43478c9903960a04071810f087a114c24e801f0a8d10f62a5843d003d10b60c48279036e17b41a181990232161c2a34387a0ca1454896430982060ef212ac031031207a428d81b7089e1464184851b036e113c28c825502da11342cb862886130ecc256844705cf09fc14442d5885a0a02144c5970af509fe2228ebc84ab3e4c7bb422383d210241fb899b03c10856321801e83d3032c0d8c70f01b7112c40340cb83ee0ab2018c70f006214dc058c01903c100c6387803107ee09140f04031870e1674018805700b2068c35240318b3a1c3c1c380310162032c0d8867e8197096c0e1821481631ea412e80ff0c7609040d88405207219fc33c810f05020d640c786a7016206dc23f8b8b03463892058c2a7031e05bc25b9031203a027c12a82df07a222dc5918b42806316741c384690e1e12ec018812b01620a7414c901d00b60db40b6862881632fec16a83090052140421888230c3e277a018c46901b6032c07f800708ce090412e881106ee00c481c82810d7634ac49a8931119a25f4058866b03d2088c2a882e7021e0d641538b4304530f44803422382de10c431483d1195507a614e87bb203a2f240b6862e816311a4233867b0fa6192c0f4829d203a02c402d41e98f7e158c142827f086209848a74031902211a433b867100620a7c1ce82e30ac60a1442040318cee063c40880ff08d2119c120825d05021aec0e58d2b126a22a401887bf0ac60a14803403185120a740fd805b063600c41ac40cb88d2119c32286cf1c7a14bc0f485df203a154417182290082032a0f4c52f02ce01b4314862f044614ac3d9829f20fa07a435144bb870e0904387846901b60784832810f209204f4000897904ba07dc0d18439025615540e18e3d01fe11c617e85eb1ae50e1e3878537030908b61d984ad09aa12fa0edc18b005208b40ed838686cf0d9c4b4847107950e0e10084b082c30d4c0b0437f8dba1f142b187bf050a09fc1c1837f020e1f5464782e2897319242338678896f149470f4387834e0e1a216c6a70d9e12da107c3e906fe16c4872842d1aee083a25bcd2b01fd12662588b1f00190ba63288b38819b043c18d82e9052e0334140440984ba07d438880e087ef097438981f4860b0f9c1ac427b86b20fdc14a8c5a84c71e0468141d786a610d409880f083a32cb424c416b83ee1022001c3651bd2000c549809d889e022a001c1f706ca2c045268297013a2a6413d8de903ae0ab455184b70b161adc3cf844b01362a4425c890f1942341c75185eb0286204c001826302d60594315850d03a2417454b41d18c2a24ac7fc416b889600a4289862b02d626bc403400380d20c1447580031712074434644b9855a2a8c4988c9900c62a6a25bc5190a362a440fb859d130a0ab225ac68b04de0744001830483af11d40eb847f1525010e2e9808a805b010c016405188fe01420cac64f032910062fe84008967015433a400d8b760032258c5b3001912b62db800c8217)) (q (ReplayFast.packedGroup 6 0x1fcc025826306ca00c42ae80e9021e03fc1bb863b05e204f40a98001072625e40b7859705fa17ac31485bf100625cc4b5893d11a61bdc37c814509de087c165415380960d940a981e085e30d641b28263053e004c0b783e70b2e08241f584170885098e131836502a7004c12240f183a61084808800d0962054c078429b84624784104847b12990a0e214820884f735c40e7863d03cd073e6b886890d0e073c19b423d8b2e020a11ac5970ba62aac181838c844310a42598cff0659075e6da864d02021c1421484230842082401490490055074e326878706ad053636b8d948133026438240bd8e0a060c04cc42100b5020e2e983e4809703a419081f714c202f41ac836506360a7c66e80e9064207dc5308365060a05bc1038ffc802703a41ac836500960534009832103ee3ff4530401386ca0d64025814d06360a7c0b783e719ba039471b8013079a01161cc820880270c6c1b28359008a0fbc02580e9021e0a9c0e9829f029a0f9c66e80e500aa031c0098597036e161471b816f03c2001c7a983a9013204f400088ed1216075c315850d0f6a020c678803d01fe12843268d7483af17ac30d822b0f861b5c07f4013853e337471b80e507ce05bc79286290c5e016c0ac85130f6a075c5968213205a113c009405582de16740c8857500b6056402a41d386360d64022804b06ca0a7c228802702de33742ce80e5032238dc185805a832b033c01b857c82d3164c36b819518aa27ea078c029046a08f2025c1f707a60114192827b01d2043c15383ef0e1e0d641b282c9009603940b780f1134216740ea80271e7a2ecc1a8411582de074c3a6404b8fe61fd412e813d1122012c0b484950229074e072875109ba0bc208ac10701be04dc10080a908460032078c9a105e20a0c26e805a80d735fc3a7404581d2011419081f714c202f40fb8a610e7e3ff2022c70f01d20d641b2810f054e07dc1e9806b0e7e1d3c3a0872d000e05a41b590391c6e049c02285eb102618a46c081d5077a12ac13f836f10f50116387806b0e7e07840fb83d306360d941ac80f1021e03a4153874f0e821cb4003829f02d20d741b5903907120a6c4018999041204f40008979118a045436e827903e6206417e875906ee1da43b5864506da0dec06381d30122235c43b8e4d0c861a7481c899903822cb4183813902aa05640228383018606da0e9c76b043a088437a81d31b250dee36e81d90041074e2e0817b1112227474f81d3060d0db6322806b06ca0d64078874f053e05a481c8e370dba14640ea80210c52075c063894506d90a6e035873f03c2043c078836506b203a43a7816906360a9c0fb83d30e821cb4003829f06ba0dac4cc8209027a00044bc90391c6e04543a1897112d6240c4698091043a087c14d88190dea21dc28c81d5004218a4063844f06db146c0db429b821e00044bc890b06ca0d6481c8e3704f217ac40985750c52031c2c2859703aa02040db8ea303320d0a035c1f700d60b2214ac103095901ae078835906ca0c6c5f98749077e178c68d82950052145c03540f183ee0db2072c29b04be346a05ec82d107501562ce8055016e039483d80f1002602f219fc33f04010db61b2836d13360b221b6c35906ca0c6c14f86dd06610d761e883e10856412409e40e981d224021abc4290e0903a612083cb01d20fc453983650e7e0912196c2dd04020ca6214846b09610c0e2cb82c681d30904074827b865a20ea074c31b01d20d945ee835881d30904524836501d229cc194816f04f60f4c1e58207932e0efc1d589af040e1454762914b0bca0dea13dc36502de09ec1b688db0a260d5c31540e986061e7c074835d06c90c0e120830310760fc6120832d83ee0cb2181c36506b20fc41818515132d0fc61ac8365053e09045248a77065205bc2d788db104e0f4a1e5c82714ed0e0e14f912d0b2e14542be862903ae265c646435d848220b427e8a78865b20b41e941bb86be06ea181c29f1b0e1d144d7899706050c66167832d0745098e0fb82c88447100c57b418d80ce139c0c682270d4902c605882228197112c1c140b18e1e00c406588070161093e0d384ac830b201c1564149805228347554135966609da065c44b0062032a073c6450d9e0f2a045c40d01cd00c60188189087200c40c4824f1ae500c61278031011604d40b7862b0a2613d477b41358896022c018870f030a04d40a486cf0a5e13d40b38319086104d60f08185000e022c018870f026a28b413183190f8a158c312848486330a7416e413584ba03fc31d81b7063204d436e828106ba1d643d88163125a0de41f4813d0002111c2268419021d0d7678f82dd888e0b7218cc5150a26189427a8431053a0b76226805a826b03fc0db847f0b0e146c12e863b0b7e1f143de829f05321d6414086bb02c62c144968933054a2ee445a8cbf0ade114405f868109da04d427a8318826b11341fb408b849e00c409a808b079d098e36e83ce826b093c16e85131b3a1c3c12782dd00de0d740188263025606dc09a814901fe0ddc1fb83f1040e06121fbcd95053a111c02d43f18a361b741408163125a111c8249065027a37e408741498a261c3c3be81490f7a1b3c0c2435d84ba0d4431d808701fd0b76127803105ba043c143835d20c90b7612782dd027a412428a835d82de111c31542dd859e00c427a824f06ba) (q (ReplayFast.packedGroup 6 0x2abc8958a5b15d6094431a891f11fe0c9422f82d8813309340a28135105a2abc8958a5b0132066e3f98635064a1f7c22f81478422257204ccaeb010b013c0014053828a004c09a87f9064a1f7c4ae8961180a2ee462b8053136a2ad457b8ac511ba2b7c5308111197e152408f80a1005a0214133865f0e460b82029c053028a04d44168013064a1f7c4b08c5712ba22e45dc8c05155e2b64539912b157e296c153845f197e152408f80a1005a26a43fc809905c22a240cf838f05b5014e0a28013026a0c943ef895d180a080c0a2813500260c943ef895d180a014c4168af715b22bac539912b0fe60a220a2c44b183a000a09ac0030bba289c2f381a3048a266c82b825f1322265c24c83c8800707dc00141278a861be2091c7730dd503a60e086ea81b718d438c819b0cc1018e65d812280070d54031800302560d54093818904ee0514151813d01b609741bb844b016230ec08780e9025b113c20f831481d30aa407f863b07aa1fcc0db831f0a36235c49d8fcb234e1bdc2f580f909560ef206dc2a3000604f422580e900060d5412e844b20ba03841a88c3b021e049c0c48145036e04b428d81350501000e1aa806306aa036c0018af1024e2ad4551835515be18d40a38dfd06e62a3c61d83c7137229841c581a712ba0b9a0d3c8b919aa239a0a3c00315be051c5748af1024e2ad41aa82a306e630ec54786ab0c6a26d41e389b914c2438c4ae8c051172239c1ba81859976342c723822502f5051e0018adf024e2ad4551814506aa053c1dd81a7148e16343ef895d11720a8c54789bb18762982001c3550006036e39f80da8247342c0bd4003889603a41aa8c3b028e351409382a306e620bc5488a971532293453d80031526048c35582a90fbe146c7bd417988d61e720a3c14506aa112c0748dfd18760dcc093812d1bd220bc5198a9115362a5c5268a7b1526048c154851b028d04b60ef86d70896201c09687ab0f723574351864f066905161aa806306aa112c82e818504ba049c0c4812b02f203fc1518265015e112c28d814484cb0b5c0db4179830a03841a8812b04ba0bdc093818904ee0d5434182a302f20aac0db4179815e04f43f982410a36239c43a87d1118a22dc46c8c3b021e004c1c58c1911de391c4dd91a706c605e474f821f04ca222a0c2c2d703090b9e0938ab502ea2b7a16bc44b01d3107c22780e882eb16340ba42ab9876112c20f844f049e0b9c6a98448851318d447d4185830a0d54031c44b00c506161aa82890e7e112c0c2412d8896202c40389af025a0e64315846f16350a8e6fe8354851b043423784ac8513049c3fc8289002606ac14689b515462ad456f8111158a29e45788a610d86434415387df12ba301445c8d0b19760e6c170428d802620bc1518a910a0e2a5c5498a65149a146c3618635054e2c42144cc3b06a90a1623a827d883e113c2bd427b899a133c65f426f8c6a2c82108cc051772239c16b8b868197007c1708e628133193422580cb04de11bc235897f013200a41da8107046e08443868423031509be3c4878704de09ce23780288197112c326826f12fe032a137c7890f0e00a408683bd08421bf482341af8fea09ca04cc8910131032e22580cb0842108c822805b035e041c06f40cb96f2032a131cdd10956093e227844b083e12c20d7c201049d049e0fb812713660d52093c1f70a6e0d544d785dd024e415a02fc1af00be1a1413d404d8556013212dc0650b010946544859115d5047608e82da842715ec2be848905d23a92106c421001a012e025810d0695081e19580028353030c1724127834604c409381a90ab107c64348af68353003471c84ac834f2a8c1978a46832311cc033418786ee185407f415382de16740c8414581c21ab43f987630dda02c431d8b051e7a06dc22884b7004d03a6403880b04be12c42568b6524a1031e21484b0815b02c412e80e10312009c13e80b8807f111c16e9065053a1ccc01f843480d31084385404b820e0bc45bf81a6802707dc0a2804b036e098c074810f054e004c1ac8365063605bc5ee83e70712081c00381e100d216fc16e844d0872096c12880c70b0e146c0568cbf0aca240c3188971100602c438588f7238a0a344ce80e0815b11444ce802680d3012c1b2826306360d645ee816f03ee0f9c10381e1021e0114824813d000224b448588ed1d8a004c1e98145036e1e7c07481f302a6115c76e839d01fe1a9c1f7847f182a18cc30a826f05f211941bb82f108da01a42c285870c520624237855b23f202b2034c0690bde15c20a9c04b06ca098c18d835917ba05bc0fb83e7040e07840878045209204f400089791d8a001c1e8801307a61d641428819005217ac0a886291ae618ac1de858503aa1ebc25591c502a618c4146867901c1054e3ac804b06ca098c18d835917ba05bc0fb83e7040e07840878045209204f4000892d000e05140db80e9054e21dc49d815301fe1dcc1b580310ded054e23f820d05f21a3a022c447008a43820a2c1f706b20d94131829f0096004c18d81450352054c04687c10a260bc4227841f091e0a22046c59707ce2f7414f834b0eee061c30083ed011a160489690e1038607c43d7821285e3108c32987048597194468a414586360d941ac801304c605140a9c6d7053e05bc5ee83e71dba0cc450681870c020e0a0a2c3d306d6) (ReplayFast.packedGroup 6 0xc0168189036e04ac08780e103c200cc01380ad0026090415380b3050207a400186d7021e0a9c3b981e102de0a7c1a983e720722854198835d0f86082407e850d027a00f400088c511da0bfc25081c108ea003a059c003004e062428d80e103c21b1c69780b30c7218dc08480a7803e1c943c580a682130674393839f1a8102ce001800701c21b1c0c4851b03c210746588801033502b63b981b70a3628fc140819d0d8e0214059809f015a138a059ca3f00821dcc28d816f067a248c07680d1005201142a28905168a3954056c70f016501162df83988067001c0168189036e146c08780e101620d440198013015a0a04363812f033500ce0018007005a0d440588189036e146c095810f01c207840138033050202b412082a7105609dc0b7829f06a60f9c81c804506ba4124084813c815b000c03982ac8067000c003835104ba02c40c4851b01c2078405686c7006616fc3c2813d048200640b78399005d00ce59588b7139d00b60fb80030066163401c81af024a00b42cb814702361f7c4ae8135000205cc0ef8a8282e700e40d7802d024a051c08d87df12ba04d4000895b1646258462b88b9177230140b981bf0222291c0ce8e3b170e39644008f3e837f165c227841f04fa07b41098475017e3e8c5318ff91a9214348964173828e01040b98eeb1f3a0ec439441358006001c45c8bb9180a2b7440683750269051e3b986d706820b2c11a4135800629143748c811c762e1c72c8c731e7e133c125801e805b00b409a802d007206bc092882702be09645628111148e1f7c868819d12ba1fec3ff82f4805b000c0038039035e04945618add2362051c53b82a7101a1b0c0ba90d112ba25846028bb911723cec4738c570a9218dc05180a1005a007c0cf8f3f0496199a0a3c00315ba26c4376879f147e0f0c52286e90fbe25746028bb9117234bc5c38e550146331c13d824b05d902ce0e982f1091a02cc6568201167904962c68039035e051c0928597019e06fa092c0030b2e2bf45778125019f1b5c0678037806e07b6227841f0af90496003800315ba26c42cb83c3024a2a340efc44f083e084a0d7c1af040d051e0a381350006001c0a384e90072077c36b81ed055a209c14f835307ce2bc446e811114f20cc41e882090c6a0a9c0848a8e83db209c0a741df89d2046c3ef895d180a117c6dd41bf904e01920a3c003007203ac8d88003028e0e140d7c01300e60c620a3c003000e2b7440686c3028e05d20bec0071e3105ce3b9864d147e05cc0c18aab037e07940be4185875204520a2cadd026b209c56f4105904e2aca04dc82714c1021600182ac80e70a7c19d813b04e901960018afd15be291c578819d123500e6530800b80063ff2003c0070007000c4cd81450016026c09a400b810a041400580e10312043c0398c6706a2095c00581f500e60a0412e8f0d123e24dc05887f3007207b45bb84ab0436019428d824f036d019603982811e1a247c360878516560a941208065027904be16987dc824b18d43ef895d180a22e41ba81851bf1036e0ce8635180a22e406d86631a6a0b7c22e8391086e259a03fc8e710ea231445b8e0d00fe0b7a039c073020b049400140738006266c09a800b05ae06dc04280b101c207d403980ff04ba1d6c7d6818880e7002c1928105021e000c039833b025e04f415484fd025606bc16b81b7010a02c41a88135033501ce0058105021e0904153800309fa04ac16b81b7064a0214058825d06a21fcc0cd859d00e5066e0708189004e3b3a09dc16707e610ca092c2450e8e26bc4d08c6a822b0824218410990da0ff45a281c10cca063c0b04105824a000a06ac1071299002e0fb800a818f119c08240998c860c4203bc647053610a4259406580060fa47cc4053883e174c02940638b7e12b2029c0c7095a0434014404f80ca12c2005c04f001604d42c68ab4809f000c027800b0b0a04d4029806280e717740018115100d018e005882d00ed014e225824f089e09f431384d104fd002e001899b010a002c001805300c62bdc56f8af10c6a01cc5748223028a298406090e312ba026449c87c904c50306090837c80e7018c56f8af70d7a04d4029800b028a298403987df12ba3014101407381aa0df2031c24d105a014c0058135000626a45578aeb0fe6030403991e715c6051452d813b21c6077c4ae89610f9e147460288b912720dd4498844b089e32ec685822503e2007c0318ea9021104ee18c812182de433402140c1828a296c06081df0a32044e22783148183035418c405380a62b7c57b8af10e221af409a8ab5000605140098a610fbe257460288b9056209bc060813b0896202a029c82d026a26a45578ad914e62bac3f981450026296c15380530a3a0c943ef845f12ba30145dc88b906ea32ec685822504da007c03181210835014e0cd8ad88017000c027800b026a014c55a8af7158a2b7c574822315e21c447d6409995ee000c4ae895b180a2cac7868a8f148e0cec0974053801604d40a2882d23ce3514039800315b244ac55f8ae315d61fcc0ef831b02262c12005c13500060514029809911ba013c57b8adf0d7a298409a800315e218d4388800b0fbe0c6c09789b906e6044479e400b8c6a25744ad8c0516563c34547800b148d077e5578a5b03362baa04cc085049a014c04c8145026a20b4001831b025e)))) (q (q (ReplayFast.packedGroup 6 0x301445c8df916ea3a744bb8d3505be10ec38b839101120132029c00315de2bf457389b11586014c49691a100b9014e00382a90c66301445c89531bf22dd44bb8d350a461c5c1c8804d834a05fc0f340198006006456e8827106a2b7c27e8a968033000c026800f03ee0b241568773003228fc22b8733008f0d4c02a83e68033000c02681f705920ab4007811b0032209c5308a4700a62a3c0238ac5209601f2023c00303ee0b243b9864d104e2a3c0c1901d033a162c04a895d180a22e402387cd1e7e0b7c3fe809f1c76114420340478006162c4138a8f05920ab402383f480a7000c0fb8827055a00044ae80950b162b1400ec439089e35ca00cc003009a07dc0078a5f0dd2000c522864d05920ab457e87730082006400e8a8d03064074029401d8006163c20085250ee61934154816f02a6326c11e8a7700da0a6400e88c5117234d416f8389013e10c428784390ab500762c780ce8033000c3b9864d1586162c04a895d1172020c5468183203a00743e68f3f05be0e2404f8019163a041c3c9401d8b1600741fa408380062b0c2c5809512ba22e415482df013e10e42ce816f02a635cc791855b01de11bc03fc49108d901360fb8003001e0b24156804d104e2984361807f0dae068c04187df0b0a162c56282c702de26640ca815308da18040b44083829e29e41538af112ba256c6028b231ed2063c0b081c1018101fe5788a470776019444381a312522304887858b151e2b1403ec1530802412404b404d800603ac577804d0d86000c16482ad00e62bf452f800f00fa05bc1a9899901ca015203ec00314ee0a9c14f86d71dba1f140a68759141a1dfc0ec85f9151a3f5403e87df0b0a162c0418ac280fb001c001895d12b6239c4ba8b23103238342f580bf0ace2b0c1e2857c809b000c57e8a5f055a0b240078a450dd20f0c026866107ea247c494858516462304020858b1586412c2008eeb02de054c0418a7705323a5c6128a8d013e01f4706404d8006001c52289b10a721c5c38c8041009a1f7c2c2858b1586412c0b7815308023bac0418a7705323a5c1538a8d00fe036c46280cf9c1a02fc0f6404d800626c420a879f12ba256c45c804d019e02b453b40cf854e047461240c9800629dc060c11905fd014e00c80530e622c741f5823701a902b621c8042814f1b5c38784e90ee63b72015c02b0051025e0b791590479013600388b9180a14e417681a50c6a31cc026832301b621d2045c46f052901c6289816d0309011e387801909d1010e19e816f0b3a248c1cc82330051009e14c80288047042c0ad400f83ee000c00782c8803b1c3c00cc77303ad003e001801d021e062400c800f0636004c2c381b7002a0a5c1408043055a01c4045401582de3bac49180430081003e0fb8019003a03840078027010a001c0c48587036e03fc2c28633021e011c011828107ce40e41e88389034e23140538d79026206ec00a835f012e113c12d83b2814f41d471480bf06020902023c2a9054e04f41ec82408047001c319819d1d3a3e2448f853d10e9006600e80e1001e03fc3198189021e009c356801903ee008c00980470a32146c08981b6808f001c48e4023800603fc356863303c209e43cf812b008e147c28e80a7015a065c0f380c1033e008c2e081a481830e842e18906815b38bc5c340a78006001c3cf827903c204ac023851b036e113c28e851f0a321ab4319853f03aa388c12080a70cbe0ab45a2912d02de25cc289862910060b741c48393053a045409e40a7800e028c39387250332007c4428375039a231415c82ff02820322023c0070d5a18cc0538c6d00f621d479e817d11da24b42e0891f0e4e02842328b87032e011a00cc6ad0c660624056801904ad02b63e782d105a62f1200cc00303121f3c1538241055204f40f080191a5e0a04415827707d20f9a00cc003054e09040c481e1013e00647da8e29036d008e28f8225004605ec2a68bc108c101ee1d085c301463ce2023c04702f623f40ee807b08aa11e424f401d803a142c025c003020900760fb8003003a0512019c107163a012a00ec0030072003c30480ad003a00cc31982ad104e04442c680cf12ba438c0608012819f16346028bb9014e11846548b870a3a1c9c3fd8197003e153200ec0030c1220342c682ad003a1f7c18d8013063205bc4918042803b000c57386330b1a26c44ae8961180a029c62b8d9b0a3e14740ce8197089e077442e801d225a143425440ad8c1206ac05680330c66209c56288dd022211fc68980a711da242c496895d094a45fc5d08c150fbe41c40a181f9096902b60018afd236220345738ac30c66029c485892d1942204c30a40a7800e0842019c82715d100b6142805c801f07dc0168189021e003c2cb8027025a004c12082a7014e033c070812d04820a9c140819d016600cc3e5853d1c5e38aa019c0e1050206741538033015a0d42059c003067102b61538281033a00cc36380410b2e05bc05685bf085902b600186370c7207841538109033a02b471d891f124e24a45918bc71182152c79f89cf013e0e2409e80ef22b202fc06982b9005207041fd40ad800e1c9400f815c814f165c05380cf0501029e0018597021e03840f080a70a321f2c658844f0726084c09e40a78d8e04240ce8d2f006618e431b80a68067001c77f8e2a801f00b40c481b70b0e) (q (ReplayFast.packedGroup 6 0x68c00e8071008604f406d810f025603fc0db800108fe24b44bc804705021aec64c825d0e5a0ca46b982c108de385a023c439008e013c120847104b9010e0048071003a10e403f80c1019e026c016817d0d6e162c3ef896112b624c45918c9901fa013c02e8041081e010c072407f801201c400e882715d229845628a8f0d6e162c00088f280e310e40d18a0b0581014e14f815720920dfc3a7816d07320612027c6dd02ae10e40d18647004a022c1714047853e10e419d816f00570e6427a8432804b1cb40134019806609a43838705017a0bc411b8429075200aa004c1f70032002409580e1009e02140298025027a01c40234025801201cc012824080a71b1c140404f8032002407086ad01fd006600c8084809b060c0b84019801204ac00c8134807b0fa40b78153067a0a82012c009021e00f400740198012043c07080db001e068c21c801904ba049c0128047050206744438041125223045c6813d051a02b412082a705be027c2ce816f02a603bc03f855a808f002400784390346043c14f86d700e6090401e813d051a28342978d830f860224289825304123e9c014403d854e0a7c06d800107c2231417f8301038202fc0b0859d02a6346c0e19074804b002409381b7003202c408780e101fe00941408b75123e2e240c3402580320024093800f004a013c09e4025801206dc08780e101b6000449681868033003c21c81a30012043c07080db00320134194813d004a03fc01e80470502273c45e8b451c76114487440478ee6193400786d700e60dc4023403d8ee6193419480e101b61c3c05387070e0a0a0410d8f07139e22dc469809122160f8407c8241095a11bc0a440258012036c087813d07260aa4070800f004a25bc140803d0e66066c02340258012038431980db021e04f4000892d036e120c45282a91052105413c870f007a0a040ce89cf004a22dc46981090a42148c02980fb03fa07145cc40fb81b6043c09e8393043206f407d812e80a7273c45b88d3033a1c943938001114a014c102817b11620244179828f1e3500f600480e10c66036c0878001125a06dc24188ed118a0aa413c800f053e11fc30a8759102a1f04286819b0482383418680bf08aa1674630803d0945066e14f84f506f101c63b9829f0dae115c3e180711639013621c804c824f007400740198b1e149421c844f003218a425683ff0af9001e003819a811b001c0934003800602320d2c0072421067e0018384832f000c1cb4011800e00420cac00703dd062e0038be282ff001c15a417d80064682030c00300c105ce001880c82d3000c8d8415d800e254a0adc0031b35053e0038564829b001c582414780060fe20a2c00709890506001918a826b000c164412f800e0b0a092c00323e50476001915c8233000c7ea4115800e0aca089c0071c99042e00388768213001c43a4107800e239a082c00710ad040600189b081fb000c57740eb800e2062072c00314ed036e00181e081af000c52f40d580062aca069c00315e9033e0018ae68183000c57e409b80062b0a04bc0030799025600383628113000c3aa408380062b7203ec0070df101e600386f680cb001c401405d80062912016c00315190066292802d00660824212801880a71c9c2b0400983ee000c0048144809b068c019802d05060032016c02d006641244a683810462062c02d8423042e0032016c4a70e62083200cc429076500260fb80030592000c1568019001e068c02680190012209c574802d158a014c0078a6100022a3c027d03902a64122004c003005a2bf4156805d001e00640048525009b10e4227804f00a90026001801915ce18cc35589b1001e2b0c026858b21c625844ad89311646311c27f8483182a204c40a81c1034610e42b8856b017e1f3c290830d14ee002419484f480bb000c156801915ce003c02e893112c2438c2c5801d15850176001801915ce1aac007805d08ea013402ac58f04f90136001801923422b9a016c0030032003c016804d00aa0ab44138ae9148e0194452892d12ba438c2c58ac500823bac53c841109360d12032c003104e291c57482ad059230145ba870f00022a3c0d18439051a01d4013c34b0f7a1efc289802680ab026c016404d800600b400c90371a8a026c1568827106a20cc5788a4700ca1d4c0ce891f12522e2459188a91182443c547858b158a0f64574802514f219bc15381cb1686328c0a082db03f6091c3b28078805b000c00c800f14be2b9c52286e915fa18cc16482ad105e20b40168055009a01f4496895d21c60f3c53b9115092e401203ec0030b1e14945468a4515ce26c460288b916ea3a7438784cd06460a9c53b85790696040406b8075091501360018ae715860134029c95d00a501360018ac315ce20b402a882f148a26c460288b916ea3a7426683230f9e162c871896112b624c4623804d102647ca02ac0030dda291402a88c512ba103c8718a770b160f3c5614055800626c460288b916ea3a7471a8d35099a0e44176402d80062bf441782ad0dd2006452f9037001e00b4546805500fa24b41ec915c80fb000c0168055151a2bbc5228ae71362301445c8b750e2e0c8c15383d914ed01560018afd231629145738ac3009a24c44b080538b16438a026c63302c500b60018aef15fa2b9c52289b1206e014c2c7804d125a00b2026c2a90c66) (ReplayFast.packedGroup 6 0x17bc409868d039207e4148403980060c6c009816f124600bc1f48063085e03441d480290696013201bc16f124616740a9823301ee00a405b8513082e1d3c7d5402782de00bc0108031036e04ac08780db0006004c18d800f01c2167401e813d000224b40208075030e08cc07b8027016e2c72018c03900060c64103802f853e000c00983e7207205bc27a85af0a261b74007859d082e18bc71b87c08043000c009802f021e008414b809d050100860108002805f000c00c802180260c6c00a4019840e065a001c1f70005004621f82931039002e35b8010801301cc0b7833d1246002403783f301a204ec217867d053a04c4017809680131b3c3228a0d00521a74430851303ca121c3de83950e9e02a433e40038012000c00580db0256006402381e88033002c095810f01b6002400186cf027a0aa41c98049027200842df8439089a06243a78037036e161c731851b0142028c04280db027a0e4c1548279003200c412e806512e225ac48181130216234c0408098806f0b7406d8001118a00dc310882b0f8a0a7413b4037883e15e40f683db048100860018049010a002432286cf006e0594010846f00da01bc00c80611b3a1454025834e8093002c09e800900061b3c024844d0e9e14bc04240498016000c50680db021e0004462812b00121b3c322804900523f3412080e914350126289846b1b3a0212005c0090006002c0428047808e1b3c322816f00a60124223831d05b90126086846f1b3a0ef42fc804880a71b3c50680530e9e1ef43df851509b5014e22683a9073206c2023c6cf0c8a113c20f8c55008e0d9c029810d051a08b422687730e5a02f2029c6cf0c8a07440ed40478d9e011c3228c55083e113c6af8029021a0a341d9844d05ba47143a78bf8808f107c21c858f059a154a005c08500160024001801915e2011c56280c114c22a3c000895d118a0e4c4dc89b50d06008c55a88dd19a2291c03983e714f20f446f182eb038205840c78b8d116e234c59580950c82190c10f8368808f0024001801d8d9e191401b400b8016000c00e80848043284c0d184390b3a00842aa8e3d058202dc08b4037883e165c01b401d904e002400e809b003200b402380d5028e05a415480fd02021b3c322805300ba33444ae895b177222e40ae8df91646311c7238e350c863a8c03885bf05c2116c030854901ca02847068a1b03fa03140e381bc80c305bc1cc833d124609cc0304071997232fc22d821480c30cf40b78399005618ac27a828b0f661f5c02484b080a700b41548009003203f404d81010cb207cc039903901ca04641c482eb00a6231448580c91c1a3a8c0e080c502c2063c69a88b711a62cac320864305c9014e15488b911aa05740ca8d35012a07fc1218312808f011c004404b8c8a0b8c3678d5f0052040c1de84bf0092360422040478872068c367816f1ae600841d782c1073211bc71e848d0302184a011c43903461b3c6b9802104510076413802d0012008c07286cf003a03543228c55083e010c668805d1abe08f2021c95b1646383405f859703d9008e367864518aa113c03980e709ea0d9c0b380d91896008a01bc0370da50066367808f0e5a1d2c1eb8e3c800702140218047031203fc095810f0006002400c825d06ee014c31d8281004a06dc28d804108fe161c0b186bb1266053445a82a70ade090405f8062808f000c0218009008e021455a8ae900322bc4029863b148e1ae40128ac511ba16243ef896112b624c46238cdf174208ac18781431a0d011e0428047104e033a023c0090006006402180610096209c0238bb5003d018e1f4816f067a42b449180ed085e07ac098835e8033191c39680330442082400c826906960804146844700ee0b72030c0250005014e0ab86dd00a64124226874f02ed0096227816f225a165c31485150a260b7482482091e41000e021800315d229845478ab502560304000895d003f1adc2c687de8007010c00f80db04f2043c07f8189027a0aa4000890b125a25e40428003036e146c2c3847f1d4601ec012825d00620ddc31d8c01011a0424135821d11fe0d0c0408198804b06240db851b01b6043c000890b0012161c07f847f0ade02fc11585eb1d4624b446283930552205c40981890b0e146c13c806104822d0c18682810c7a114c36e83e7067e053c012815100c501860b7847f0b0e0cf403082810cfa1aec04f868d1cc6070402284f5062d018636e829f02760092001c0db021e04f4000892d118a0aa407f800900060974030841f089e05bc2cb8e230c52090416e8b4314360b5414e828103820d4c2574003883e113c087813d01b6000446282a900c2002439680ff0b2e388c001824080c3107c22783e1062a0902001cb4305021b7476e83530005007e02180710356209c08080d7019e035404d8169005a05f435b87df12ba25844ad8bb9117223546fc8c57188e3bcc723863d0c7e08ac40b807f071e0b8400f806080ff391c15481011a6a032c121809480e3021400480710086209c06780d5028203f431d86b70b1a1f7c4b089310d12070403f80411dd6047203fc44f0dba0a7c0b7859706a618a425782dc80e300240218827019e035401686b70b1a1f7c4ad8b2300e2010402e840f1dd60392038c6dd009f1cb43238f51047d010e0218084808f033c04d814108ee03f2021c4390012))) (q (ReplayFast.packedGroup 6 0xf9c5ee90650a2a360c5b88a0d02b23672011c361104e017419380e4802f008c042401180220212009c34b163a1f02008c0010022030401680cf00160c6c35b802301ca0c9c157805d01c6020c3198405002e003c04d816902fa0414409814c802300440058023002500a60008299053a095416e8c490051008e005831b003b0004143816f12460954315844705ba419409f401180020074008800b063610141f38bdd03560ee483284470a2a36742f5846f0826452c58e882715d22a3c53c8ac511ba0694578401d80160c6c000829f02de2f74015844720c900460058011005e004e4138360801f00042cb816f07ce2f7400781590826419428a83a71e490046005831b089e003e000838717b9002e0fb800f005a002c09a808501820074009803901fa004407282af008a017436680410d9e00c404d858b0202008c16e81690fbe25744ad88d502ba06545918c47005238347518389018a06a2008c00b026a003c01680850182007400880138002004c04d858b0202020c36187df12ba256c5dc8b23006e03941578e0d0186101406a816902e6041c65f854904ce047c05240378002026c2c580830d861f7c4ae8bb9080a026c06a803702e616fc65f401d801e021409a802d001600bc072801d002e030404186c300861f7a00bc0010b1a101406a40118d9e00c416e8036801f002c00b8645001e02140a586cf0ef60042007c00f0016005c01e801f80021b3c022804100620b7400f874f077200a200fc6cf0c8a19e48e286cf0c8a19e4018808708de059c00f895100b501160008093036602ac1a6874e807b002c011801680731b3c018808f197a048a00bc1f7026a021400b801b104e2b7c55a81110d8643ec0ba402980020d2401d816f05320a741cc842f0052055423780ed1b3a02d4423403780020aec19982871b3a11bc235827080371014000401783ee04d4000816b0036005c58e8b310001005e00080270016005c0d5801b02361f7c4ae8bb90ee607dc32687050e0e0bc421081b90ef24194177809f104e04442f8401b8016209c0af401780021dcc0d1801b006e1cc458e873320ca02ec10b83290ab2171c0b685f3002e08ec105906a806f000432680370e0e0bc40dc8779237a02ec1178066803700043b9801b08ad00de0d1864d00b2129c0784031800219144c3401f85ba11bc184400b83ee002c042401580021cb432382f10e0a1de43ec8201238a0bea005c135000200f4060802d019e002c071805d002a035401880e5081e23344b2801e80630004005803d005a005406a80cf050e00dc09684190356026c0b48038802b000406780e300ba03040d1803101ca0b1407e8daf002900f609a8001104e2a3c4da8ae90016038c52386b9007a29e40048ab5008a2b142c480510fbd011652381cb0082007c4ad8b23143e006605f800102de0d242cb80f480130064004403d8002209c0058ae900622ad40968287006e2b1446e91c7083200e600f844712b63d2c6ce4009800210e4004803d0e9e005400b82fb035a192c3bc84691792153c832829d04c2089c01c8513005211bc7f040399e3e05e431340158002068c21c803d00721d3c00a85590266011200ac00108d2119c33b8014808b000421c81a30cfe15641f180670a2a11cc79a403d800210e40d1816d077202ec09b8559057e031a01cc0010e9e16b425c87d50c9604cc20585590ce2153a004c0010872068c3238daf0652078c2498008806f0004199805702da113426f839909e900c6000828706660aec0d18ddd08721d3c20c846905f613940c88558805f04841e74019800214942c784e70d4a016420c83b7036a1d3c14e80dd04c21de472191bd031a0f8c2e9855118ba183c31440158ef2019c8de400b810a000400a802f019e0304041809b0c660064072882d01a610140b4800a803300040178083019e1aac3198015013603040168333003203540b481470fbe25744b0895b1272041c4988975188e05fc15b8135050e00c400080cf013618cc241810103fa001447c814702d200dc01f8e93024900de0a080fd0686087c0a2403189020d6c4098ebe805f209c56f8ae90d5618cc00a8ac50032237455a85890fbe25740888fb2803300042028134802b006400a802f019e00b406a801f002603941578083019e18cc06a80c1020225744ad8c05020e2c8c50d81cd044a225c0ad8ca904920682017c019104e2ba455a801f0026209c547801514f20abc56f8ae90d5618cc4da8019156a04d44ae895b180a041c591802f1bc60734112889719522e1c39381a0805f25844988c5715be2ba43198ab512ba045460286ab136a1e7c1ef83dd0222073c6dc84f300bd009e000844f02de0d242cb803f0c51005604280010666005409a40218e1e109c27440198a4a163c21c8553026a3174613805480270b3c000c001001f07dc09a400988463332001c28d065200a2000c003000200240cf800f04ee03343bd882b0255003e00180190013000c009800100e60c6c004816f001e248c2ce8153008203dc11980b7141a00a402d8513053a3c7c3178e3719b900060fb8085004200c40db80ff0256043c06d800300260c6c3cf802f02de0e8c491802701e6010401b8189007a2fac000813d07d2018c035842f01a200e41c4802901620114032403d8a36161c35d847f11da242c4968ebf1d46) (q (ReplayFast.packedGroup 4 0x54001400f80061cb432381a3006e011c2338423008a4042002c085004a002c07f8003007a0a0409586bb008204f409682410396009c12e8d2b126a233400c8fe48007002c059800b004600cc07f80e10c6604ac00d8189001e000c12e80b106ee0044120802d05021abc695892d1262301449c811512fa31dc6dc807900fa064c22c821b000a010c47c83d1098603aa016c017207100460018017005a00c4107400f8016006c0c480ff01c218cc095801d048202bc00782810d5e072c00881b70a36041c4968b988023002c07f80e10d5e0624013825d016234ac4968c050171003e005801d0036062407f80e10256003c0db8fb50045003e008800e803b00c400e4033801609e2011c00b01b5000e0018023005a00cc01a8002800300fc000404783c60002022c1290001010e2318000807b038c000403b8076000201cd065000100de6d7800080630ccc000402f87720002016c2bd0001008e1d68000802f0e940004011868e0002006c3490001002e0fb800a80070b7400082bd00660044001400b80160212001c201001a000c21083c080230004019823901be195473c873100d1002e0fb81350002002c00883a5008200a401d40118002002c1d2834917b9002e0fb8135010a004400b802300150046008800b063600ae000829f0dae) (ReplayFast.packedGroup 3 0x7dc09a81f7010a000c000801f03ee0214011800b000a06dc00e80e100060004006802b0502010436380290076005c0178039015e14542238d9d08de00840098351000d0016227800d02de165c89686290a2a0b7401c829d19b9000e0fb801b010900060fb80850002000c01e8017008200a401d4001810a002c00281b7000604ac07f803d0502000412e83770c7600240c4851b003a090405786bb0315002600480028003002c001803d050204f400281b7025603fc00780110eb20d2c00e846f009e090405786bb08fe1ebc1f084d91b3a0c6c0004011801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461640 : (runProg 6 (evenMask 217) (s2461640,get4 s2461640 0) p2461640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h36 h45 h58 h59 h64 h76 h100 h112 h122 h123 h125
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2461640 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3178,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z978,Z3986,Z978,Z978⟩,Z1575,(R u112 Z2415 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3417,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1153 71),(R Z4081 u45 45),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1760,(R Z2593 u122 122)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3708,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R Z1345 u59 59),(R u71 Z1999 71),Z2736⟩,⟨⟨(R u65 Z821 65),Z3896,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1477 u125 125),(R Z2221 u123 123),Z2840⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1022,Z4009,Z1022,Z1022⟩,Z1618,(R u112 Z2472 112)⟩,⟨⟨Z431,Z3505,Z431,Z431⟩,⟨Z1210,Z4100,Z1210,Z1210⟩,(R u36 Z1821 36),(R Z2644 u123 123)⟩,⟨⟨(R u6 Z653 6),Z3776,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1379,(R u57 Z2078 57),Z2765⟩,⟨⟨Z866,(R Z3922 u45 45),Z866,Z866⟩,Z1500,(R u112 (R u76 Z2268 76) 112),(R u64 Z2861 64)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3319,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1057,Z4044,Z1057,Z1057⟩,(R u65 Z1673 65),(R u57 Z2505 57)⟩,⟨⟨Z487,Z3570,Z487,Z487⟩,⟨(R u121 Z1252 121),Z4129,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1902 u69 69),Z2660⟩,⟨⟨(R u7 Z703 7),Z3817,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u76 Z1409 76),Z2126,Z2791⟩,⟨⟨Z898,Z3947,Z898,Z898⟩,Z1525,Z2346,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3353,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1105,Z4062,Z1105,Z1105⟩,Z1710,(R Z2563 u58 58)⟩,⟨⟨(R u76 Z559 76),Z3613,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨(R Z1294 u58 58),Z4153,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1950 70),Z2691⟩,⟨⟨Z768,Z3862,Z768,Z768⟩,Z1449,Z2174,Z2813⟩,⟨⟨Z935,Z3967,Z935,Z935⟩,Z1547,(R u112 Z2369 112),Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,Z3993,Z989,Z989⟩,Z1581,Z2420⟩,⟨⟨(R u1 Z377 1),Z3441,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1163,Z4086,Z1163,Z1163⟩,Z1786,(R Z2616 u59 59)⟩,⟨⟨Z618,Z3716,Z618,Z618⟩,Z1354,(R u71 Z2004 71),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z832 65),Z3902,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1481,Z2226,Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u64 Z3266 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1032,Z4013,Z1032,Z1032⟩,Z1627,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R u76 Z448 76),Z3515,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u57 Z1223 57),Z4116,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u36 Z1825 36),Z2648⟩,⟨⟨(R u70 Z668 70),Z3783,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1386,(R u121 Z2098 121),Z2776⟩,⟨⟨Z875,Z3931,Z875,Z875⟩,Z1510,Z2311,Z2886⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3324,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1076 6),Z4048,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1682 65),(R u121 Z2522 121)⟩,⟨⟨(R Z496 u12 12),Z3577,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R u121 Z1260 121),(R Z4134 u45 45),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1920 6),(R u36 Z2664 36)⟩,⟨⟨(R u71 Z717 71),Z3829,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u76 Z1413 76),(R Z2141 u58 58),Z2796⟩,⟨⟨Z905,Z3951,Z905,Z905⟩,Z1530,(R u112 Z2356 112),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3376,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1120 7),Z4067,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1736,Z2568⟩,⟨⟨(R u76 Z568 76),Z3627,(R u76 Z568 76),(R u76 Z568 76)⟩,⟨(R Z1317 u122 122),Z4157,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1967 7),(R Z2698 u100 100)⟩,⟨⟨(R u76 Z777 76),Z3868,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1453,Z2185,Z2820⟩,⟨⟨Z945,Z3971,Z945,Z945⟩,Z1561,Z2380,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3211,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z998,(R Z3997 u45 45),Z998,Z998⟩,Z1585,Z2425⟩,⟨⟨(R u65 Z396 65),Z3470,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1191,Z4091,Z1191,Z1191⟩,(R Z1796 u100 100),Z2621⟩,⟨⟨(R Z627 u69 69),Z3722,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1370 u123 123),(R u112 Z2039 112),Z2754⟩,⟨⟨Z847,Z3910,Z847,Z847⟩,Z1487,Z2252,Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u64 Z3273 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1039,Z4034,Z1039,Z1039⟩,(R Z1637 u128 128),Z2488⟩,⟨⟨Z454,Z3546,Z454,Z454⟩,⟨(R u57 Z1231 57),Z4120,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1881,Z2652⟩,⟨⟨(R u70 Z676 70),Z3789,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1400 u12 12),(R u121 Z2106 121),Z2782⟩,⟨⟨Z884,Z3935,Z884,Z884⟩,Z1514,Z2320,Z2892⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3331,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1091 70),Z4053,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,(R u121 Z2529 121)⟩,⟨⟨(R u76 Z506 76),Z3582,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1271,(R Z4138 u45 45),Z1271,Z1271⟩,(R u70 Z1935 70),Z2675⟩,⟨⟨(R u71 Z726 71),Z3837,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u76 Z1417 76),Z2161,Z2802⟩,⟨⟨Z919,Z3957,Z919,Z919⟩,Z1534,Z2360,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3384,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1130 7),Z4072,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1744,Z2577⟩,⟨⟨(R u76 Z576 76),Z3658,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1321 u122 122),Z4161,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1976 7),Z2707⟩,⟨⟨Z792,Z3876,Z792,Z792⟩,Z1457,(R Z2195 u59 59),Z2830⟩,⟨⟨Z950,Z3975,Z950,Z950⟩,Z1565,(R (R Z2404 u45 45) u48 48),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3237 u59 59),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1003,Z4004,Z1003,Z1003⟩,Z1608,(R u112 Z2465 112)⟩,⟨⟨(R u65 Z405 65),Z3493,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1198,Z4096,Z1198,Z1198⟩,(R u36 Z1803 36),Z2630⟩,⟨⟨(R u6 Z638 6),Z3756,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1374 u123 123),Z2064,Z2760⟩,⟨⟨Z856,Z3917,Z856,Z856⟩,Z1492,(R u76 Z2259 76),Z2856⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u64 Z3282 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1048,(R Z4039 u45 45),Z1048,Z1048⟩,(R u1 Z1647 1),(R u57 Z2497 57)⟩,⟨⟨(R u76 Z463 76),Z3564,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨Z1237,Z4125,Z1237,Z1237⟩,Z1892,Z2656⟩,⟨⟨Z686,Z3803,Z686,Z686⟩,Z1405,Z2117,Z2786⟩,⟨⟨Z894,Z3941,Z894,Z894⟩,Z1519,(R Z2326 u125 125),Z2901⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3339,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1099 70),Z4058,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1701,Z2541⟩,⟨⟨Z519,Z3596,Z519,Z519⟩,⟨Z1283,Z4149,Z1283,Z1283⟩,(R u70 Z1944 70),Z2682⟩,⟨⟨(R u71 Z732 71),Z3854,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u76 Z1421 76),(R Z2168 u122 122),Z2806⟩,⟨⟨Z928,(R Z3961 u45 45),Z928,Z928⟩,Z1540,Z2365,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3390,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1146 71),Z4076,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u36 Z1749 36),(R Z2588 u122 122)⟩,⟨⟨Z580,Z3670,Z580,Z580⟩,⟨Z1330,Z4165,Z1330,Z1330⟩,(R u71 Z1991 71),Z2722⟩,⟨⟨(R u1 Z806 1),Z3882,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1465,Z2214,Z2836⟩,⟨⟨Z959,Z3982,Z959,Z959⟩,Z1570,(R u112 Z2411 112),Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3183 u58 58),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z986,Z3988,Z986,Z986⟩,Z1576,(R u112 Z2416 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3422,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1155 71),Z4083,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1763,Z2594⟩,⟨⟨Z610,Z3710,Z610,Z610⟩,(R Z1346 u59 59),(R u71 Z2000 71),Z2742⟩,⟨⟨(R u65 Z824 65),Z3897,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1478 u125 125),(R Z2222 u123 123),Z2841⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3262 u123 123) u128 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1025 u5 5),Z4010,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1619,(R u112 Z2474 112)⟩,⟨⟨Z440,Z3508,Z440,Z440⟩,⟨Z1212,Z4101,Z1212,Z1212⟩,(R u36 Z1822 36),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z661 70),Z3778,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1380,(R u57 Z2080 57),Z2766⟩,⟨⟨Z868,Z3926,Z868,Z868⟩,Z1505,Z2304,(R u64 Z2870 64)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3320,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u6 Z1063 6),Z4045,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1676 65),(R u57 Z2506 57)⟩,⟨⟨Z490,Z3572,Z490,Z490⟩,⟨(R u121 Z1255 121),Z4130,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u6 Z1912 6),(R u36 Z2661 36)⟩,⟨⟨(R u7 Z704 7),Z3823,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1410,Z2128,Z2792⟩,⟨⟨Z900,Z3948,Z900,Z900⟩,Z1526,Z2348,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3372,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1110,Z4063,Z1110,Z1110⟩,Z1724,(R Z2565 u58 58)⟩,⟨⟨(R u76 Z564 76),Z3615,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨Z1296,Z4154,Z1296,Z1296⟩,(R u70 Z1951 70),(R Z2694 u100 100)⟩,⟨⟨(R u76 Z771 76),Z3863,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1450,Z2177,Z2817⟩,⟨⟨Z937,Z3968,Z937,Z937⟩,Z1549,(R u112 Z2371 112),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z990,Z3994,Z990,Z990⟩,Z1582,Z2421⟩,⟨⟨(R u1 Z379 1),Z3445,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1181,Z4087,Z1181,Z1181⟩,Z1789,(R Z2618 u59 59)⟩,⟨⟨Z619,Z3718,Z619,Z619⟩,Z1356,Z2005,(R Z2751 u125 125)⟩,⟨⟨(R u65 Z834 65),Z3906,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1482,(R u36 Z2231 36),Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u64 Z3268 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1034,Z4014,Z1034,Z1034⟩,Z1634,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R u76 Z450 76),Z3521,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u57 Z1225 57),Z4117,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1852,Z2649⟩,⟨⟨(R u70 Z670 70),Z3784,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1388,(R u121 Z2100 121),Z2777⟩,⟨⟨Z878,Z3932,Z878,Z878⟩,Z1511,Z2313,Z2888⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3325,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1077 6),Z4049,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1684 65),(R u121 Z2523 121)⟩,⟨⟨(R u76 Z501 76),Z3578,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u121 Z1261 121),(R Z4135 u45 45),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1923 6),(R u36 Z2666 36)⟩,⟨⟨(R u71 Z720 71),Z3830,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1414,(R Z2142 u58 58),Z2797⟩,⟨⟨Z907,Z3952,Z907,Z907⟩,Z1531,(R u112 Z2357 112),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3378,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1122 7),(R Z4068 u45 45),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1741 u100 100),Z2570⟩,⟨⟨(R u76 Z569 76),Z3652,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨(R Z1318 u122 122),Z4158,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1968 7),(R Z2699 u100 100)⟩,⟨⟨(R u112 (R u76 Z778 76) 112),Z3873,(R u112 (R u76 Z778 76) 112),(R u112 (R u76 Z778 76) 112)⟩,Z1454,(R Z2191 u59 59),Z2821⟩,⟨⟨Z947,Z3972,Z947,Z947⟩,Z1562,Z2382,(R (R Z3104 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u64 Z3219 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z999,(R Z3998 u45 45),Z999,Z999⟩,Z1586,Z2427⟩,⟨⟨(R u65 Z399 65),Z3471,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1193,Z4092,Z1193,Z1193⟩,(R Z1797 u100 100),Z2623⟩,⟨⟨(R Z628 u69 69),Z3724,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1371 u123 123),(R u112 Z2045 112),Z2755⟩,⟨⟨Z849,Z3912,Z849,Z849⟩,Z1488,(R u76 Z2253 76),Z2853⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u64 Z3275 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,Z4035,Z1041,Z1041⟩,(R Z1638 u128 128),(R u57 Z2490 57)⟩,⟨⟨Z457,Z3551,Z457,Z457⟩,⟨(R u57 Z1232 57),Z4121,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1883,(R u36 Z2653 36)⟩,⟨⟨(R u70 Z677 70),Z3791,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1402,(R u121 Z2107 121),Z2783⟩,⟨⟨Z886,Z3936,Z886,Z886⟩,Z1516,(R Z2323 u125 125),Z2895⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3333,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1093 70),(R Z4054 u45 45),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u36 Z1695 36),(R u121 Z2531 121)⟩,⟨⟨(R u76 Z507 76),Z3589,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨Z1272,(R Z4139 u45 45),Z1272,Z1272⟩,(R u70 Z1938 70),Z2677⟩,⟨⟨(R u71 Z727 71),Z3839,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u76 Z1418 76),(R Z2164 u122 122),Z2803⟩,⟨⟨Z921,Z3958,Z921,Z921⟩,Z1535,Z2361,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3385,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1139 71),Z4073,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1745 u100 100),Z2579⟩,⟨⟨(R u76 Z577 76),Z3661,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1322,Z4162,Z1322,Z1322⟩,(R u7 Z1977 7),Z2710⟩,⟨⟨(R u1 Z795 1),Z3877,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1459,Z2197,Z2833⟩,⟨⟨Z951,Z3976,Z951,Z951⟩,Z1566,(R (R Z2406 u45 45) u48 48),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3257,Z35,Z35⟩,⟨Z1004,Z4006,Z1004,Z1004⟩,Z1614,(R u112 Z2466 112)⟩,⟨⟨(R u65 Z408 65),Z3495,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1200,Z4097,Z1200,Z1200⟩,(R u36 Z1808 36),(R Z2641 u123 123)⟩,⟨⟨(R u6 Z642 6),Z3757,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1375,(R u57 Z2067 57),Z2761⟩,⟨⟨Z858,Z3918,Z858,Z858⟩,Z1493,(R u112 Z2261 112),Z2857⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u64 (R Z3289 u48 48) 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1051 u69 69),Z4041,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1649 1),(R u57 Z2499 57)⟩,⟨⟨Z466,Z3566,Z466,Z466⟩,⟨(R u121 Z1246 121),Z4126,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1895,(R u36 Z2657 36)⟩,⟨⟨(R u7 Z691 7),Z3805,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1406,Z2119,Z2787⟩,⟨⟨Z895,Z3942,Z895,Z895⟩,Z1520,(R Z2327 u125 125),Z2904⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3341,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1100 70),Z4059,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u36 Z1704 36),Z2547⟩,⟨⟨Z526,Z3598,Z526,Z526⟩,⟨(R Z1291 u58 58),Z4150,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1946 70),Z2684⟩,⟨⟨Z735,Z3858,Z735,Z735⟩,Z1423,(R Z2169 u122 122),Z2807⟩,⟨⟨Z929,(R Z3962 u45 45),Z929,Z929⟩,Z1541,(R u112 Z2366 112),Z3052⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3412,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1148 71),Z4077,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u36 Z1751 36),(R Z2589 u122 122)⟩,⟨⟨Z583,Z3689,Z583,Z583⟩,⟨Z1336,Z4166,Z1336,Z1336⟩,(R u71 Z1993 71),Z2726⟩,⟨⟨(R u1 Z809 1),Z3883,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1466,(R Z2217 u123 123),Z2837⟩,⟨⟨Z973,Z3983,Z973,Z973⟩,Z1571,(R u112 Z2412 112),(R u64 Z3172 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3204,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z987,Z3989,Z987,Z987⟩,Z1578,(R u112 Z2418 112)⟩,⟨⟨(R u1 Z370 1),Z3424,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1156 71),Z4084,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1783,Z2607⟩,⟨⟨Z613,Z3712,Z613,Z613⟩,(R Z1347 u59 59),(R u71 Z2002 71),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z826 65),Z3898,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1479 u125 125),Z2223,Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3263 u123 123) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1027 u5 5),Z4011,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1621,(R u112 Z2476 112)⟩,⟨⟨(R Z442 u12 12),Z3509,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨Z1216,Z4113,Z1216,Z1216⟩,(R u36 Z1823 36),(R Z2646 u123 123)⟩,⟨⟨(R u70 Z664 70),Z3780,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1382,(R u121 Z2093 121),Z2770⟩,⟨⟨Z872,Z3928,Z872,Z872⟩,Z1508,Z2306,(R u64 Z2874 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3321,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1071 6),Z4046,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1679 65),(R u121 Z2516 121)⟩,⟨⟨Z493,Z3574,Z493,Z493⟩,⟨(R u121 Z1257 121),Z4131,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u6 Z1915 6),Z2662⟩,⟨⟨(R u7 Z706 7),Z3824,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u76 Z1411 76),(R Z2138 u58 58),Z2793⟩,⟨⟨Z902,Z3949,Z902,Z902⟩,Z1528,(R (R Z2351 u45 45) u48 48),(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3373,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1116 7),Z4064,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1725,(R Z2566 u58 58)⟩,⟨⟨(R u76 Z565 76),Z3619,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨Z1297,Z4155,Z1297,Z1297⟩,Z1952,(R Z2696 u100 100)⟩,⟨⟨(R u112 (R u76 Z772 76) 112),Z3864,(R u112 (R u76 Z772 76) 112),(R u112 (R u76 Z772 76) 112)⟩,Z1451,Z2179,Z2818⟩,⟨⟨Z939,Z3969,Z939,Z939⟩,Z1550,Z2372,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3209 u122 122) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z992,Z3995,Z992,Z992⟩,Z1583,Z2422⟩,⟨⟨(R u1 Z383 1),Z3446,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1184,Z4088,Z1184,Z1184⟩,(R Z1794 u100 100),(R Z2619 u59 59)⟩,⟨⟨Z622,Z3719,Z622,Z622⟩,Z1359,Z2011,(R Z2752 u125 125)⟩,⟨⟨Z840,Z3907,Z840,Z840⟩,Z1485,(R u36 Z2237 36),Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u64 Z3269 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1035,Z4032,Z1035,Z1035⟩,(R Z1635 u128 128),(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u76 Z451 76),Z3524,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u57 Z1226 57),Z4118,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R (R Z1874 u5 5) u45 45),(R u36 Z2650 36)⟩,⟨⟨(R u70 Z673 70),Z3786,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,(R u121 Z2102 121),Z2780⟩,⟨⟨Z880,Z3933,Z880,Z880⟩,Z1512,Z2315,Z2889⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3327,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1086 70),Z4050,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1685 65),(R u121 Z2525 121)⟩,⟨⟨(R u76 Z503 76),Z3579,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨Z1263,(R Z4136 u45 45),Z1263,Z1263⟩,(R u6 Z1924 6),(R u36 Z2667 36)⟩,⟨⟨(R u71 Z721 71),Z3833,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u76 Z1415 76),(R Z2143 u58 58),Z2800⟩,⟨⟨Z913,Z3953,Z913,Z913⟩,Z1532,(R u112 Z2358 112),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3380,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1124 7),Z4070,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1742 u100 100),Z2571⟩,⟨⟨(R u76 Z574 76),Z3653,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1319 u122 122),Z4159,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1971 7),Z2700⟩,⟨⟨(R u112 Z781 112),Z3874,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1455,(R Z2193 u59 59),Z2823⟩,⟨⟨Z948,Z3973,Z948,Z948⟩,Z1563,Z2399,(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z3220 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1000,Z4001,Z1000,Z1000⟩,Z1587,(R u112 Z2462 112)⟩,⟨⟨(R u65 Z402 65),Z3479,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1194,(R Z4093 u45 45),Z1194,Z1194⟩,(R u36 Z1800 36),Z2626⟩,⟨⟨Z633,Z3746,Z633,Z633⟩,(R Z1372 u123 123),(R u112 Z2051 112),Z2758⟩,⟨⟨Z850,Z3913,Z850,Z850⟩,Z1490,(R u112 Z2255 112),Z2854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u64 Z3277 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1043,Z4037,Z1043,Z1043⟩,(R Z1639 u128 128),(R u57 Z2493 57)⟩,⟨⟨(R u76 Z459 76),Z3560,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u57 Z1234 57),Z4122,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1886,Z2654⟩,⟨⟨(R u70 Z679 70),Z3792,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1403,(R u121 Z2109 121),Z2784⟩,⟨⟨Z889,Z3937,Z889,Z889⟩,Z1517,Z2324,Z2897⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3335,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1095 70),Z4056,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u36 Z1696 36),(R u121 Z2532 121)⟩,⟨⟨(R u76 Z510 76),Z3591,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨Z1275,Z4147,Z1275,Z1275⟩,(R u70 Z1940 70),Z2678⟩,⟨⟨(R u71 Z729 71),Z3840,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1419,(R Z2166 u122 122),Z2804⟩,⟨⟨Z925,Z3959,Z925,Z925⟩,Z1538,Z2362,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3386,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1142 71),Z4074,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1746,Z2580⟩,⟨⟨(R u76 Z578 76),Z3663,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1325,Z4163,Z1325,Z1325⟩,(R u7 Z1978 7),Z2713⟩,⟨⟨(R u1 Z798 1),Z3880,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1460,Z2201,Z2834⟩,⟨⟨Z953,Z3977,Z953,Z953⟩,Z1567,(R u112 Z2409 112),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1013,Z4007,Z1013,Z1013⟩,Z1615,(R u112 Z2468 112)⟩,⟨⟨(R u65 Z411 65),Z3498,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1204,Z4098,Z1204,Z1204⟩,(R u36 Z1813 36),(R Z2642 u123 123)⟩,⟨⟨(R u6 Z650 6),Z3763,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1376,(R u57 Z2072 57),Z2762⟩,⟨⟨Z860,Z3920,Z860,Z860⟩,Z1494,(R u112 (R u76 Z2262 76) 112),Z2858⟩⟩,⟨⟨⟨Z141,Z3317,Z141,Z141⟩,⟨(R Z1053 u69 69),Z4042,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1661,(R u57 Z2502 57)⟩,⟨⟨Z472,Z3568,Z472,Z472⟩,⟨(R u121 Z1249 121),Z4127,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1900 u69 69),Z2658⟩,⟨⟨(R u7 Z697 7),Z3806,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u76 Z1407 76),Z2121,Z2788⟩,⟨⟨Z896,Z3945,Z896,Z896⟩,Z1522,(R Z2328 u125 125),(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3351,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1102 70),Z4060,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u36 Z1705 36),Z2548⟩,⟨⟨(R u76 Z556 76),Z3602,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R Z1292 u58 58),Z4151,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1947 70),Z2686⟩,⟨⟨Z739,Z3859,Z739,Z739⟩,Z1428,Z2170,Z2808⟩,⟨⟨Z931,Z3965,Z931,Z931⟩,Z1545,(R u112 Z2367 112),(R u64 Z3070 64)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3413,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1150 71),Z4079,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u36 Z1752 36),(R Z2591 u122 122)⟩,⟨⟨Z586,Z3696,Z586,Z586⟩,⟨Z1339,Z4167,Z1339,Z1339⟩,(R u71 Z1994 71),Z2729⟩,⟨⟨(R u1 Z811 1),Z3884,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1468,(R Z2219 u123 123),Z2838⟩,⟨⟨Z975,Z3984,Z975,Z975⟩,Z1572,(R u112 Z2413 112),(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z988,Z3990,Z988,Z988⟩,Z1579,Z2419⟩,⟨⟨(R u1 Z373 1),Z3427,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1158,Z4085,Z1158,Z1158⟩,Z1784,(R Z2615 u59 59)⟩,⟨⟨Z616,Z3713,Z616,Z616⟩,(R Z1348 u59 59),(R u71 Z2003 71),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z830 65),Z3901,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1480 u125 125),(R u36 Z2225 36),Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u64 Z3265 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1031,Z4012,Z1031,Z1031⟩,Z1624,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R Z443 u12 12),Z3512,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u57 Z1220 57),(R Z4114 u45 45),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u36 Z1824 36),Z2647⟩,⟨⟨(R u70 Z667 70),Z3782,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1384,(R u121 Z2096 121),Z2771⟩,⟨⟨Z873,Z3930,Z873,Z873⟩,Z1509,Z2309,Z2882⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3323,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1074 6),Z4047,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1681 65),(R u121 Z2519 121)⟩,⟨⟨(R Z495 u12 12),Z3575,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨(R u121 Z1258 121),(R Z4133 u45 45),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u6 Z1918 6),(R u36 Z2663 36)⟩,⟨⟨(R u71 Z714 71),Z3828,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1412,(R Z2140 u58 58),Z2794⟩,⟨⟨Z903,Z3950,Z903,Z903⟩,Z1529,(R (R Z2353 u45 45) u48 48),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3375,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1118 7),Z4066,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1727,(R Z2567 u58 58)⟩,⟨⟨(R u76 Z566 76),Z3620,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨Z1307,Z4156,Z1307,Z1307⟩,Z1958,(R Z2697 u100 100)⟩,⟨⟨(R u112 Z775 112),Z3866,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1452,Z2183,Z2819⟩,⟨⟨Z942,Z3970,Z942,Z942⟩,Z1559,Z2374,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3210 u122 122) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z996,Z3996,Z996,Z996⟩,Z1584,Z2424⟩,⟨⟨(R u1 Z386 1),Z3469,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1187,Z4089,Z1187,Z1187⟩,(R Z1795 u100 100),(R Z2620 u59 59)⟩,⟨⟨Z625,Z3721,Z625,Z625⟩,Z1365,(R Z2035 u48 48),Z2753⟩,⟨⟨Z845,Z3908,Z845,Z845⟩,Z1486,(R u112 Z2250 112),Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u64 Z3271 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1037,Z4033,Z1037,Z1037⟩,(R Z1636 u128 128),(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z453,Z3545,Z453,Z453⟩,⟨(R u57 Z1229 57),Z4119,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1880,Z2651⟩,⟨⟨(R u70 Z674 70),Z3787,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1393,(R u121 Z2104 121),Z2781⟩,⟨⟨Z882,Z3934,Z882,Z882⟩,Z1513,Z2317,Z2891⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3328,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1089 70),Z4052,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1687,(R u121 Z2528 121)⟩,⟨⟨(R u76 Z504 76),Z3581,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨Z1269,(R Z4137 u45 45),Z1269,Z1269⟩,(R u6 Z1925 6),Z2674⟩,⟨⟨(R u71 Z723 71),Z3835,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1416,Z2158,Z2801⟩,⟨⟨Z916,Z3954,Z916,Z916⟩,Z1533,(R u112 Z2359 112),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3382,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1129 7),Z4071,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1743 u100 100),Z2573⟩,⟨⟨(R u76 Z575 76),Z3656,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1320 u122 122),Z4160,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1973 7),Z2704⟩,⟨⟨(R u112 (R u76 Z784 76) 112),Z3875,(R u112 (R u76 Z784 76) 112),(R u112 (R u76 Z784 76) 112)⟩,Z1456,(R Z2194 u59 59),Z2824⟩,⟨⟨Z949,Z3974,Z949,Z949⟩,Z1564,Z2401,(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u64 Z3221 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1002,Z4002,Z1002,Z1002⟩,Z1589,(R u112 Z2463 112)⟩,⟨⟨(R u65 Z403 65),Z3488,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1196,Z4095,Z1196,Z1196⟩,(R u36 Z1801 36),Z2627⟩,⟨⟨(R u6 Z635 6),Z3754,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1373 u123 123),(R Z2060 u100 100),Z2759⟩,⟨⟨Z854,Z3914,Z854,Z854⟩,Z1491,(R u112 (R u76 Z2256 76) 112),Z2855⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u64 Z3279 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1045,Z4038,Z1045,Z1045⟩,Z1640,(R u57 Z2496 57)⟩,⟨⟨(R u76 Z460 76),Z3563,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R u57 Z1235 57),(R Z4123 u45 45),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1889,(R u36 Z2655 36)⟩,⟨⟨Z682,Z3801,Z682,Z682⟩,(R u76 Z1404 76),Z2112,Z2785⟩,⟨⟨Z892,Z3938,Z892,Z892⟩,Z1518,(R Z2325 u125 125),Z2898⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3337,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1097 70),Z4057,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1699,Z2537⟩,⟨⟨Z516,Z3593,Z516,Z516⟩,⟨Z1277,Z4148,Z1277,Z1277⟩,(R u70 Z1941 70),Z2680⟩,⟨⟨(R u71 Z730 71),Z3841,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u76 Z1420 76),(R Z2167 u122 122),Z2805⟩,⟨⟨Z926,Z3960,Z926,Z926⟩,Z1539,Z2363,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3388,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1144 71),Z4075,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u36 Z1748 36),Z2583⟩,⟨⟨(R u76 Z579 76),Z3668,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1328,Z4164,Z1328,Z1328⟩,(R u71 Z1988 71),Z2721⟩,⟨⟨(R u1 Z804 1),Z3881,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1462,Z2203,Z2835⟩,⟨⟨Z954,Z3978,Z954,Z954⟩,Z1569,(R u112 Z2410 112),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1019,Z4008,Z1019,Z1019⟩,Z1616,(R u112 Z2470 112)⟩,⟨⟨Z421,Z3501,Z421,Z421⟩,⟨Z1207,Z4099,Z1207,Z1207⟩,(R u36 Z1820 36),Z2643⟩,⟨⟨(R u6 Z651 6),Z3775,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1377,(R u57 Z2074 57),Z2764⟩,⟨⟨Z863,(R Z3921 u45 45),Z863,Z863⟩,Z1499,(R u76 Z2265 76),Z2859⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3318,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1056 u69 69),Z4043,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1670 65),(R u57 Z2503 57)⟩,⟨⟨Z474,Z3569,Z474,Z474⟩,⟨(R u121 Z1251 121),Z4128,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1901 u69 69),(R u36 Z2659 36)⟩,⟨⟨(R u7 Z701 7),Z3816,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1408,Z2124,Z2790⟩,⟨⟨Z897,Z3946,Z897,Z897⟩,Z1523,Z2329,(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3352,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1103 70),Z4061,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u36 Z1707 36),(R Z2562 u58 58)⟩,⟨⟨(R u76 Z558 76),Z3611,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨(R Z1293 u58 58),Z4152,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1949 70),Z2688⟩,⟨⟨(R (R Z761 u12 12) u48 48),Z3861,(R (R Z761 u12 12) u48 48),(R (R Z761 u12 12) u48 48)⟩,Z1433,Z2172,Z2811⟩,⟨⟨Z933,Z3966,Z933,Z933⟩,Z1546,(R u112 Z2368 112),(R (R Z3076 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3415,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1152 71),Z4080,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u36 Z1754 36),(R Z2592 u122 122)⟩,⟨⟨Z592,Z3707,Z592,Z592⟩,(R Z1344 u59 59),(R u71 Z1997 71),Z2730⟩,⟨⟨Z814,Z3888,Z814,Z814⟩,(R Z1476 u125 125),(R Z2220 u123 123),Z2839⟩,⟨⟨Z976,Z3985,Z976,Z976⟩,Z1573,(R u112 Z2414 112),(R u64 Z3174 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461640 ok2461640)
