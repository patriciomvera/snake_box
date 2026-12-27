import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2474027 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3350935) (lf 548869) (lf 548869)) (lf 3837174995301750308872) (lf 869298094524989600) (lf 6913024035)) (node (node (lf 663569) (lf 1089620) (lf 663569) (lf 663569)) (lf 1080961229026328720) (lf 8560226109437932765320) (lf 16175145161)) (node (node (lf 101715094462613) (lf 14630469649) (lf 101715094462613) (lf 101715094462613)) (lf 35737953542185) (lf 6107603027) (lf 132507192058063)) (node (node (lf 14966579355) (lf 12482936890) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 122610379350171) (lf 7986667575))) (node (node (node (lf 1122437) (lf 3277083) (lf 1122437) (lf 1122437)) (lf 1053944579064430763) (lf 13490495683) (lf 15906660549)) (node (node (lf 14161240211) (lf 10200743943) (lf 14161240211) (lf 14161240211)) (lf 12550824083) (lf 1053955576194228418) (lf 1071986469458690218)) (node (node (lf 50031738724379) (lf 105563317338136) (lf 50031738724379) (lf 50031738724379)) (lf 106115288703129) (lf 4280059003001081724948) (lf 132507192107217)) (node (node (lf 12953329821) (lf 138551351017536) (lf 12953329821) (lf 12953329821)) (lf 9298010295745849426076) (lf 68725718605909) (lf 8389615723))) (node (node (node (lf 237585) (lf 3195211) (lf 237585) (lf 237585)) (lf 15906218149) (lf 127007486189767) (lf 4353900032388126785574)) (node (node (lf 810733704834072708) (lf 14362001415) (lf 810733704834072708) (lf 810733704834072708)) (lf 103915996881045) (lf 15906480325) (lf 132507057873101)) (node (node (lf 1946378261) (lf 14362001448) (lf 1946378261) (lf 1946378261)) (lf 105016045559963) (lf 999917878962176150) (lf 958563)) (node (node (lf 29139809902627) (lf 119861129461846) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405487) (lf 52232909938719) (lf 139104127525053))) (node (node (node (lf 647185) (lf 3187075) (lf 647185) (lf 647185)) (lf 12819226795) (lf 114912455614661) (lf 62129454243913)) (node (node (lf 100615985488019) (lf 327697) (lf 100615985488019) (lf 100615985488019)) (lf 855785096552530086) (lf 16040714439) (lf 62129856929895)) (node (node (lf 8117414157133615939732) (lf 131953475846196) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504349) (lf 14564384969) (lf 15168323762)) (node (node (lf 88859811120685952352403462) (lf 136355146301546) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4722659249834531618848) (lf 14967087265) (lf 8658067577)))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 1597573) (lf 1597573)) (lf 10994736874783114616866) (lf 13624713411) (lf 1892579)) (node (node (lf 1712273) (lf 14630821978) (lf 1712273) (lf 1712273)) (lf 3959857203) (lf 12175256455500821782594) (lf 1925227)) (node (node (lf 101715094462601) (lf 15704342545) (lf 101715094462601) (lf 101715094462601)) (lf 66524279119913) (lf 5839151171) (lf 1080995317913796814)) (node (node (lf 8191210140627843104918) (lf 128655343566906) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021021) (lf 122610245066955) (lf 4722911483303528431672))) (node (node (node (lf 73735) (lf 3178789) (lf 73735) (lf 73735)) (lf 3288703013) (lf 1630279) (lf 15906414757)) (node (node (lf 46730922074131) (lf 12080021511) (lf 46730922074131) (lf 46730922074131)) (lf 4279914871868140961828) (lf 5436448837) (lf 1941613)) (node (node (lf 120407194837147) (lf 119856968712216) (lf 120407194837147) (lf 120407194837147)) (lf 864792845495992472) (lf 4353854988144777773126) (lf 132507191877809)) (node (node (lf 2617548835) (lf 126457259802696) (lf 2617548835) (lf 2617548835)) (lf 4362592315) (lf 68725718556701) (lf 1007707))) (node (node (node (lf 1286289) (lf 3277149) (lf 1286289) (lf 1286289)) (lf 3288719399) (lf 127008023044291) (lf 131407277777095)) (node (node (lf 30238650343447) (lf 15435874311) (lf 30238650343447) (lf 30238650343447)) (lf 846776247694688404) (lf 6376005711) (lf 15906726061)) (node (node (lf 6241361941) (lf 16107044904) (lf 6241361941) (lf 6241361941)) (lf 105015911276699) (lf 1777753) (lf 974931)) (node (node (lf 11611185315) (lf 136353804124246) (lf 11611185315) (lf 11611185315)) (lf 105015911309487) (lf 6376054815) (lf 139104060407996))) (node (node (node (lf 1433745) (lf 10200743941) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 119311039013063) (lf 57731273269289)) (node (node (lf 7895918115861830975622) (lf 12214255633) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 855784546461073558) (lf 12396576851988690042896) (lf 7584210991)) (node (node (lf 6375612447) (lf 105565330604086) (lf 6375612447) (lf 6375612447)) (lf 35738221977645) (lf 119311441666201) (lf 8389566549)) (node (node (lf 127005875364007) (lf 138555109113976) (lf 127005875364007) (lf 127005875364007)) (lf 106115691389105) (lf 14832836769) (lf 8658034753)))) (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (lf 129204227498147) (lf 14161600707) (lf 15772475619)) (node (node (lf 10134659219) (lf 15704563818) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 120410282221763) (lf 4058770143806306730026)) (node (node (lf 119309428072601) (lf 16643981329) (lf 119309428072601) (lf 119309428072601)) (lf 66524816023577) (lf 14698569923) (lf 1076488969238724782)) (node (node (lf 10625473221738958618640) (lf 109964048269376) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139101174472877) (lf 999920078253867210) (lf 136904835801273))) (node (node (node (lf 1122439) (lf 3195179) (lf 1122439) (lf 1122439)) (lf 11879686315) (lf 56630687899719) (lf 129757540286628)) (node (node (lf 46732801155093) (lf 12482723847) (lf 46732801155093) (lf 46732801155093)) (lf 4279914871868140847124) (lf 14027432139) (lf 68726792478797)) (node (node (lf 102815008776339) (lf 136349643374616) (lf 102815008776339) (lf 102815008776339)) (lf 1116998273120764056) (lf 119311441748167) (lf 1085498367919587536)) (node (node (lf 12013838499) (lf 138551887888456) (lf 12013838499) (lf 12013838499)) (lf 4362592287) (lf 14832853149) (lf 8255135803))) (node (node (node (lf 1417349) (lf 3342687) (lf 1417349) (lf 1417349)) (lf 4228243495) (lf 8486466154191170060422) (lf 131407143297191)) (node (node (lf 47832447049751) (lf 16107044871) (lf 47832447049751) (lf 47832447049751)) (lf 4353710855362368126998) (lf 14027448523) (lf 16175177933)) (node (node (lf 12684861595) (lf 102266661453876) (lf 12684861595) (lf 12684861595)) (lf 855787295844221082) (lf 66526426882121) (lf 1007667)) (node (node (lf 1368103) (lf 131956025983066) (lf 1368103) (lf 1368103)) (lf 864796144299262110) (lf 14967070879) (lf 8657952831))) (node (node (node (lf 1695879) (lf 12080685108) (lf 1695879) (lf 1695879)) (lf 62125695672361) (lf 119311039013061) (lf 66527500509225)) (node (node (lf 1253401) (lf 12885426193) (lf 1253401) (lf 1253401)) (lf 31339772813337) (lf 14027448521) (lf 7449960527)) (node (node (lf 6375596055) (lf 119858981978166) (lf 6375596055) (lf 6375596055)) (lf 68723839311901) (lf 16711884953) (lf 8121147495)) (node (lf 1035927981531652230) (lf 106115557171361) (lf 999920078052524192) (lf 70926889525313)))) (node (node (node (node (lf 73733) (lf 3293455) (lf 73733) (lf 73733)) (lf 129205167055019) (lf 1613893) (lf 15772442787)) (node (node (lf 10403111059) (lf 16644087928) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 129206509461699) (lf 130307900137643)) (node (node (lf 7969822186296669536392) (lf 10200875032) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614297269) (lf 51133264076821) (lf 4169459615997977296944)) (node (node (lf 10805829785) (lf 126456722931776) (lf 10805829785) (lf 10805829785)) (lf 7084401006900703232156) (lf 990912328639266970) (lf 136904768684216))) (node (node (node (lf 40134926082057) (lf 3277119) (lf 40134926082057) (lf 40134926082057)) (lf 11879686309) (lf 113812943986883) (lf 61029808365607)) (node (node (lf 99516339626131) (lf 13422362631) (lf 99516339626131) (lf 99516339626131)) (lf 103915996995733) (lf 14027432133) (lf 13429734148749316948012)) (node (node (lf 837756402579759250) (lf 12482723880) (lf 837756402579759250) (lf 837756402579759250)) (lf 4501275802401721630746) (lf 122609976631447) (lf 1085498367650955440)) (node (node (lf 15235080355) (lf 15704342612) (lf 15235080355) (lf 15235080355)) (lf 4228309039) (lf 16980353181) (lf 4722929499901061333084))) (node (node (node (lf 1679533) (lf 3285391) (lf 1679533) (lf 1679533)) (lf 11879702695) (lf 57729259987013) (lf 1071984270166769830)) (node (node (lf 118207768879251) (lf 16912449543) (lf 118207768879251) (lf 118207768879251)) (lf 105015777091735) (lf 13893198023) (lf 16980484301)) (node (node (lf 14832378013) (lf 117659824472116) (lf 14832378013) (lf 14832378013)) (lf 1548349) (lf 48933972287513) (lf 4501537042519412064306)) (node (node (lf 56628003282983) (lf 131956831289446) (lf 56628003282983) (lf 56628003282983)) (lf 35738356260921) (lf 122610245099679) (lf 576527830432333886))) (node (node (node (lf 927837191354318982) (lf 12885426181) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849709) (lf 128107668971721) (lf 136905372803303)) (node (node (lf 3246879172297385738248) (lf 688145) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 66524816023607) (lf 16174948553) (lf 110620845065368920025317422)) (node (node (lf 12819112095) (lf 136351656640566) (lf 12819112095) (lf 12819112095)) (lf 106115557187765) (lf 52233044189259) (lf 974935)) (node (lf 31338833174537) (lf 869299194305118384) (lf 120960776274080) (lf 3195139))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178761) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1400875) (lf 6644342851) (lf 7181459523)) (node (node (lf 1187977) (lf 14362001413) (lf 1187977) (lf 1187977)) (lf 1080969475564880016) (lf 8560262142083443769480) (lf 16712016073)) (node (node (lf 119307280507029) (lf 14630920282) (lf 119307280507029) (lf 119307280507029)) (lf 35737953542169) (lf 5704933443) (lf 132507192058031)) (node (node (lf 12819095703) (lf 117660227125306) (lf 12819095703) (lf 12819095703)) (lf 103916399665309) (lf 121510733439179) (lf 2039929))) (node (node (node (lf 1220741) (lf 3178785) (lf 1220741) (lf 1220741)) (lf 1053944579064422562) (lf 13758931139) (lf 15906709701)) (node (node (lf 7748434236364146507923) (lf 10201653272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6863008549520194945170) (lf 1053962173398212802) (lf 1071986469458493610)) (node (node (lf 50031738707987) (lf 109961363914776) (lf 50031738707987) (lf 50031738707987)) (lf 136902151184565) (lf 1761367) (lf 132507192107185)) (node (node (lf 12953329817) (lf 13422461000) (lf 12953329817) (lf 12953329817)) (lf 9298023808193998979228) (lf 68725718605901) (lf 8389615707))) (node (node (node (lf 368657) (lf 3342667) (lf 368657) (lf 368657)) (lf 15906349229) (lf 127008023060679) (lf 4353927054535982366758)) (node (node (lf 810733705035423876) (lf 14362402902) (lf 810733705035423876) (lf 810733705035423876)) (lf 846777897163571364) (lf 15906611405) (lf 132507057873069)) (node (node (lf 4093878299) (lf 14630469672) (lf 4093878299) (lf 4093878299)) (lf 103916399648939) (lf 972895731106496662) (lf 958547)) (node (node (lf 29140078370853) (lf 126458199326806) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405471) (lf 6376087631) (lf 16980476124))) (node (node (node (lf 647215) (lf 3219847) (lf 647215) (lf 647215)) (lf 16040452267) (lf 119310502125765) (lf 62129454243881)) (node (node (lf 118209782145171) (lf 1187880) (lf 118209782145171) (lf 118209782145171)) (lf 855785096552530070) (lf 16040845519) (lf 7584211051)) (node (node (lf 1302559) (lf 136351522422836) (lf 1302559) (lf 1302559)) (lf 68723570860085) (lf 16711885015) (lf 8389599349)) (node (node (lf 100617059360931) (lf 138554169589866) (lf 100617059360931) (lf 100617059360931)) (lf 106115691421881) (lf 14967054497) (lf 8658067569)))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 14161584323) (lf 1925347)) (node (node (lf 1543675923) (lf 15435874309) (lf 1543675923) (lf 1543675923)) (lf 3557187619) (lf 113813212455107) (lf 59930565173291)) (node (node (lf 119307817394325) (lf 15704662122) (lf 119307817394325) (lf 119307817394325)) (lf 66524279119897) (lf 14698602707) (lf 1080995317913796782)) (node (node (lf 1318945) (lf 131953878499386) (lf 1318945) (lf 1318945)) (lf 106115557138605) (lf 122610245066907) (lf 4464643554372395663416))) (node (node (node (lf 188423) (lf 3227941) (lf 188423) (lf 188423)) (lf 7315267629) (lf 47833655337027) (lf 129757943185604)) (node (node (lf 46732801122323) (lf 12080701492) (lf 46732801122323) (lf 46732801122323)) (lf 4279914871868140961812) (lf 6241787981) (lf 68727060930667)) (node (node (lf 102814874558611) (lf 126454038577176) (lf 102814874558611) (lf 102814874558611)) (lf 1116998273120780468) (lf 4353854988144777773078) (lf 132507057856721)) (node (node (lf 3422871587) (lf 128656283091016) (lf 3422871587) (lf 3422871587)) (lf 35738356211743) (lf 12839352759550854397980) (lf 1007675))) (node (node (node (lf 1417361) (lf 3211615) (lf 1417361) (lf 1417361)) (lf 4228259887) (lf 127008023109831) (lf 131407277777063)) (node (node (lf 47830836387863) (lf 15436144742) (lf 47830836387863) (lf 47830836387863)) (lf 846777897163456660) (lf 7449747535) (lf 139104127639757)) (node (node (lf 6241624093) (lf 16643981352) (lf 6241624093) (lf 6241624093)) (lf 105015911211163) (lf 48934106603593) (lf 974899)) (node (node (lf 12148056227) (lf 138552827412566) (lf 12148056227) (lf 12148056227)) (lf 105015911309471) (lf 12913148743045081579550) (lf 139104060407996))) (node (node (node (lf 1695889) (lf 10201636888) (lf 1695889) (lf 1695889)) (lf 8781505959783715651750) (lf 114912455614601) (lf 66528037642313)) (node (node (lf 7896026202252887867526) (lf 12215001142) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1515577) (lf 12396716465226540220432) (lf 7449960551)) (node (node (lf 4228112411) (lf 109963377180726) (lf 4228112411) (lf 4228112411)) (lf 35738221977629) (lf 136903762043033) (lf 8389566517)) (node (lf 819750800901554310) (lf 106115691389089) (lf 14832771233) (lf 8657969217)))) (node (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (lf 129205167038635) (lf 15235342531) (lf 15504007363)) (node (node (lf 10403094675) (lf 16107044869) (lf 10403094675) (lf 10403094675)) (lf 12550840499) (lf 129206375243971) (lf 4501501009324950503466)) (node (node (lf 6789122479188201341064) (lf 16644186232) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279021593) (lf 14698569875) (lf 1974385)) (node (node (lf 10625612834976808796176) (lf 12885590080) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 139101174472861) (lf 8191345281055680184474) (lf 16712007896))) (node (node (node (lf 1237127) (lf 3309867) (lf 1237127) (lf 1237127)) (lf 11611234469) (lf 56630687883331) (lf 129757942939812)) (node (node (lf 46732801187861) (lf 12483354682) (lf 46732801187861) (lf 46732801187861)) (lf 103916265447603) (lf 13758980293) (lf 68726792478765)) (node (node (lf 120407194820755) (lf 138548666662936) (lf 120407194820755) (lf 120407194820755)) (lf 1531963) (lf 119311441748119) (lf 1085498367919587504)) (node (node (lf 15235063971) (lf 14362001492) (lf 15235063971) (lf 15235063971)) (lf 4228341815) (lf 139103053766861) (lf 2072701))) (node (node (node (lf 1679493) (lf 3309923) (lf 1679493) (lf 1679493)) (lf 7449468967) (lf 8486466157489704943750) (lf 1071984270166999238)) (node (node (lf 84023517438318590189256710) (lf 16107233392) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4353683833214512447510) (lf 14027448519) (lf 16175177901)) (node (node (lf 14832345243) (lf 105565196386356) (lf 14832345243) (lf 14832345243)) (lf 855787295844155546) (lf 48934106505241) (lf 811091)) (node (node (lf 30239321546787) (lf 136354072559706) (lf 30239321546787) (lf 30239321546787)) (lf 864796144030826654) (lf 14967038159) (lf 8657821759))) (node (node (node (lf 1433759) (lf 12214255621) (lf 1433759) (lf 1433759)) (lf 62126769446957) (lf 128107132035269) (lf 16175145191)) (node (node (lf 18143619768341) (lf 12886089792) (lf 18143619768341) (lf 18143619768341)) (lf 66524279136309) (lf 16174948559) (lf 7449960495)) (node (node (lf 6375858207) (lf 126456051843126) (lf 6375858207) (lf 6375858207)) (lf 68723570810925) (lf 136903761928345) (lf 8121147479)) (node (lf 26940786663461) (lf 106115557105825) (lf 122060556402848) (lf 70926621089857)))) (node (node (node (node (lf 172037) (lf 3326223) (lf 172037) (lf 172037)) (lf 129205167022243) (lf 46734143692867) (lf 15906709731)) (node (node (lf 12013723795) (lf 16912449541) (lf 12013723795) (lf 12013723795)) (lf 12282388643) (lf 129207314800843) (lf 131407411962059)) (node (node (lf 7969822190145161576584) (lf 98966247473176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288719513) (lf 4280059004650550607940) (lf 4722875450107926020144)) (node (node (lf 12953329823) (lf 128655746220096) (lf 12953329823) (lf 12953329823)) (lf 9298023808194401697964) (lf 999919527894007962) (lf 136904768684216))) (node (node (node (lf 79791760605864921497911300) (lf 3350935) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12685025453) (lf 118210990497987) (lf 56631493189671)) (node (node (lf 99516339658901) (lf 13422878792) (lf 99516339658901) (lf 99516339658901)) (lf 99517816152213) (lf 14832771277) (lf 13429788193594314162220)) (node (node (lf 981871590655615122) (lf 12885426216) (lf 981871590655615122) (lf 981871590655615122)) (lf 4501284809600976371738) (lf 118211661586583) (lf 1085497268139327664)) (node (node (lf 12013887651) (lf 16107044948) (lf 12013887651) (lf 12013887651)) (lf 4228309023) (lf 1135028616763637916) (lf 4722929499901061333052))) (node (node (node (lf 918828892453732484) (lf 3309935) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819243183) (lf 3837319128084159971396) (lf 1071983720075411622)) (node (node (lf 100615985504407) (lf 16912539772) (lf 100615985504407) (lf 100615985504407)) (lf 101717107859607) (lf 14966972619) (lf 16980484269)) (node (node (lf 12684861589) (lf 119858847760436) (lf 12684861589) (lf 12684861589)) (lf 35738222026805) (lf 66526426865689) (lf 1859795)) (node (node (lf 56628540153895) (lf 136354877866086) (lf 56628540153895) (lf 56628540153895)) (lf 4722659250934311747632) (lf 1004422578034032798) (lf 576527829895462974))) (node (node (node (lf 139273) (lf 12885991488) (lf 139273) (lf 139273)) (lf 132504104607919) (lf 128107132035209) (lf 132506789404873)) (node (node (lf 3246879176145877778440) (lf 1187924) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 31339772715033) (lf 8855378520966094717072) (lf 132507192090855)) (node (node (lf 14966595743) (lf 138550679928886) (lf 14966595743) (lf 14966595743)) (lf 106115557187757) (lf 52233044189211) (lf 974903)) (node (lf 3837138962656239321096) (lf 869299194305118368) (lf 1859683) (lf 3219847))))) (node (node (node (node (node (lf 1204357) (lf 3178765) (lf 1204357) (lf 1204357)) (lf 58827831877675) (lf 6644359235) (lf 7181459491)) (node (node (lf 1319057) (lf 14362386518) (lf 1319057) (lf 1319057)) (lf 1466419) (lf 8560262142083443753096) (lf 136905372803273)) (node (node (lf 101715631349911) (lf 15435874321) (lf 101715631349911) (lf 101715631349911)) (lf 66524816023605) (lf 5704933395) (lf 131407411994831)) (node (node (lf 14966579351) (lf 119859250413626) (lf 14966579351) (lf 14966579351)) (lf 139100906021045) (lf 121510733439131) (lf 4722911483303528562776))) (node (node (node (lf 1351813) (lf 3211553) (lf 1351813) (lf 1351813)) (lf 1417261) (lf 13758963909) (lf 15906709669)) (node (node (lf 1220629) (lf 327687) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 1679437) (lf 1062978719843958954)) (node (node (lf 10404368998033204142098) (lf 10201235480) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614280857) (lf 52232775721031) (lf 132507192074449)) (node (node (lf 7084274890716363292816) (lf 117661166649416) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1564735) (lf 68725718605853) (lf 8389615675))) (node (node (node (lf 630801) (lf 3342673) (lf 630801) (lf 630801)) (lf 8707709976289488486564) (lf 118211393151171) (lf 4353927053985891008550)) (node (node (lf 1237015) (lf 14630469639) (lf 1237015) (lf 1237015)) (lf 846777897163571348) (lf 8707854109071898132676) (lf 16980484331)) (node (node (lf 6241361947) (lf 15435874344) (lf 6241361947) (lf 6241361947)) (lf 103916399648923) (lf 999917878962077846) (lf 958515)) (node (node (lf 10773096719422698307588) (lf 128657222615126) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 106115691372719) (lf 6376087583) (lf 16980476092))) (node (node (node (lf 9961593105864873607174) (lf 1106053) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 128106595147973) (lf 66527500755017)) (node (node (lf 118209782210711) (lf 12080021521) (lf 118209782210711) (lf 118209782210711)) (lf 828762948696850582) (lf 8781650092566125297862) (lf 7584211047)) (node (node (lf 2214846487) (lf 138550545711156) (lf 2214846487) (lf 2214846487)) (lf 68723570860077) (lf 14564384921) (lf 8121131093)) (node (node (lf 127005338427555) (lf 136355548954736) (lf 127005338427555) (lf 127005338427555)) (lf 106115691421873) (lf 14966988961) (lf 8658067521)))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 1335431) (lf 1335431)) (lf 129204361732267) (lf 15235326147) (lf 1859779)) (node (node (lf 1812111379) (lf 15436128358) (lf 1812111379) (lf 1812111379)) (lf 3557187603) (lf 120410416455883) (lf 4501501009324950700106)) (node (node (lf 119307280490633) (lf 16107044881) (lf 119307280490633) (lf 119307280490633)) (lf 35737953443865) (lf 14430134467) (lf 1080995317913600174)) (node (node (lf 35736342749209) (lf 136351925076026) (lf 35736342749209) (lf 35736342749209)) (lf 106115557138589) (lf 122610245001371) (lf 4722911483302723125304))) (node (node (node (lf 319495) (lf 3162407) (lf 319495) (lf 319495)) (lf 4094009381) (lf 47834058006599) (lf 129757943185572)) (node (node (lf 29139004497941) (lf 12214255623) (lf 29139004497941) (lf 29139004497941)) (lf 4279896855820162596884) (lf 7315497029) (lf 62129722712141)) (node (node (lf 120407060603027) (lf 128653061865496) (lf 120407060603027) (lf 120407060603027)) (lf 1116994424628740248) (lf 4353827965996922093590) (lf 132507057660081)) (node (node (lf 11208532131) (lf 131954818023496) (lf 11208532131) (lf 11208532131)) (lf 4362592311) (lf 14832853197) (lf 8255266907))) (node (node (node (lf 1679505) (lf 3277151) (lf 1679505) (lf 1679505)) (lf 7449485359) (lf 7896134315035445444742) (lf 128108608413863)) (node (node (lf 47832447000599) (lf 15704342535) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 6375989319) (lf 139104127639725)) (node (node (lf 10805813403) (lf 16912449576) (lf 10805813403) (lf 10805813403)) (lf 102816351084699) (lf 66526426882133) (lf 1007715)) (node (node (lf 12148121765) (lf 126458467762266) (lf 12148121765) (lf 12148121765)) (lf 864796144299327662) (lf 14967070935) (lf 139104060407996))) (node (node (node (lf 1302663) (lf 327685) (lf 1302663) (lf 1302663)) (lf 1450033) (lf 128107668906183) (lf 66528037642281)) (node (node (lf 7896026205551489900678) (lf 12482723857) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35737953558581) (lf 114912858317001) (lf 61030076833871)) (node (node (lf 6375596059) (lf 12214501430) (lf 6375596059) (lf 6375596059)) (lf 68723839311925) (lf 16711885001) (lf 7852433461)) (node (lf 1035923583015338118) (lf 106115691323553) (lf 14564335777) (lf 70926889590897)))) (node (node (node (node (lf 1597603) (lf 3244303) (lf 1597603) (lf 1597603)) (lf 102816082649251) (lf 14161633475) (lf 15504007331)) (node (node (lf 12013707411) (lf 16107217008) (lf 12013707411) (lf 12013707411)) (lf 12148170915) (lf 129207314784459) (lf 131407546245323)) (node (node (lf 7969714099905612644488) (lf 16912449553) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719541) (lf 981902380672499858) (lf 4722875450107926216784)) (node (node (lf 88521357631641) (lf 117660629778496) (lf 88521357631641) (lf 88521357631641)) (lf 139100905971885) (lf 999920078253867162) (lf 16712007864))) (node (node (node (lf 1368199) (lf 3277117) (lf 1368199) (lf 1368199)) (lf 12684992683) (lf 56630687948871) (lf 1892455)) (node (node (lf 86321931657363) (lf 12885426183) (lf 86321931657363) (lf 86321931657363)) (lf 101716973740197) (lf 14832738507) (lf 68727060930637)) (node (node (lf 120409073901723) (lf 12080021544) (lf 120409073901723) (lf 120409073901723)) (lf 4501284810151336230954) (lf 122610110881943) (lf 8892402629997261095088)) (node (node (lf 11476983971) (lf 14630469716) (lf 11476983971) (lf 11476983971)) (lf 4228341807) (lf 139103053766813) (lf 70926889492573))) (node (node (node (lf 1417373) (lf 3309933) (lf 1417373) (lf 1417373)) (lf 7449600047) (lf 1646665) (lf 1071984270166999206)) (node (node (lf 87421443301523) (lf 16643981319) (lf 87421443301523) (lf 87421443301523)) (lf 4353710854812276670486) (lf 14966989007) (lf 139104396091597)) (node (node (lf 10805813397) (lf 109963242962996) (lf 10805813397) (lf 10805813397)) (lf 846779546229620890) (lf 66526426882073) (lf 811059)) (node (node (lf 56627600613411) (lf 138553095848026) (lf 56627600613411) (lf 56627600613411)) (lf 860289795624386718) (lf 14967038111) (lf 576527830432464990))) (node (node (node (lf 1695903) (lf 12214902838) (lf 1695903) (lf 1695903)) (lf 62126769446953) (lf 128107668906181) (lf 16712016103)) (node (node (lf 48930482233367) (lf 13422362641) (lf 48930482233367) (lf 48930482233367)) (lf 35737953558569) (lf 14027432137) (lf 7449927759)) (node (node (lf 10805829787) (lf 128655075131446) (lf 10805829787) (lf 10805829787)) (lf 68723570810909) (lf 1117012018962432152) (lf 8121147447)) (node (lf 31338833174565) (lf 106115288670369) (lf 122060556337312) (lf 3162371)))) (node (node (node (node (lf 303109) (lf 3227927) (lf 303109) (lf 303109)) (lf 837765199746654370) (lf 46734412161093) (lf 15638225093)) (node (node (lf 14161207443) (lf 16912523388) (lf 14161207443) (lf 14161207443)) (lf 12282388627) (lf 129207314768067) (lf 131407411765419)) (node (node (lf 7969822190145161560200) (lf 100065759117336) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184567) (lf 4280059004650550607892) (lf 4722875450107657584688)) (node (node (lf 106113677893785) (lf 131954281152576) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808194401697948) (lf 1810525) (lf 136904768684216))) (node (node (node (lf 684626317392527492) (lf 3227975) (lf 684626317392527492) (lf 684626317392527492)) (lf 15906250925) (lf 127007083520195) (lf 4353927054535982596166)) (node (node (lf 702645114753925252) (lf 688135) (lf 702645114753925252) (lf 702645114753925252)) (lf 103916265447589) (lf 15906513101) (lf 16175177963)) (node (node (lf 981886983818403986) (lf 13422362664) (lf 981886983818403986) (lf 981886983818403986)) (lf 105016045559987) (lf 122609976533143) (lf 974965)) (node (node (lf 8338730055520019054755) (lf 16643981396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 96111964126363120197550110) (lf 1826911) (lf 4722929499901061201980))) (node (node (node (lf 253969) (lf 3342703) (lf 253969) (lf 253969)) (lf 16040468655) (lf 3837319124235667931144) (lf 1908841)) (node (node (lf 118208171548823) (lf 10200743953) (lf 118208171548823) (lf 118208171548823)) (lf 105015642841239) (lf 16040714443) (lf 9298240007368015970476)) (node (node (lf 14832345237) (lf 126455917625396) (lf 14832345237) (lf 14832345237)) (lf 68723839311931) (lf 66526426767385) (lf 1859763)) (node (node (lf 56628540137507) (lf 138553901154406) (lf 56628540137507) (lf 56628540137507)) (lf 4722659250934311747616) (lf 14967087321) (lf 576525630872207422))) (node (node (node (lf 270353) (lf 13422862408) (lf 270353) (lf 270353)) (lf 132504104607917) (lf 8560262142083443769540) (lf 136904835915977)) (node (node (lf 3246879176145877762056) (lf 14362001425) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 66524279136297) (lf 1728595) (lf 132507192090831)) (node (node (lf 10671579287) (lf 105565599039546) (lf 10671579287) (lf 10671579287)) (lf 106115557187741) (lf 122610379350227) (lf 7986798679)) (node (lf 3837174991453258285064) (lf 869299194305052832) (lf 7181492323) (lf 3227907))))) (node (node (node (node (node (lf 1335429) (lf 3195149) (lf 1335429) (lf 1335429)) (lf 58827831894059) (lf 13356277955) (lf 13060772241828601151522)) (node (node (lf 1450129) (lf 14630469637) (lf 1450129) (lf 1450129)) (lf 3691421747) (lf 58829979639883) (lf 1117024664621465800)) (node (node (lf 119307817394327) (lf 15436226662) (lf 119307817394327) (lf 119307817394327)) (lf 31339638497305) (lf 6107619411) (lf 131407411994799)) (node (node (lf 14966841503) (lf 126456320278586) (lf 14966841503) (lf 14966841503)) (lf 139100906021037) (lf 121510733373595) (lf 4722911483303528562744))) (node (node (node (lf 1613957) (lf 3277089) (lf 1613957) (lf 1613957)) (lf 4094009387) (lf 918844288368394372) (lf 15637979301)) (node (node (lf 29138736029715) (lf 1105960) (lf 29138736029715) (lf 29138736029715)) (lf 2213861519564692815892) (lf 6241755211) (lf 1071985919098699946)) (node (node (lf 102815008792731) (lf 117657945423896) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184537) (lf 47834326425623) (lf 132507192074417)) (node (node (lf 1335331) (lf 119860189937736) (lf 1335331) (lf 1335331)) (lf 35738356244535) (lf 68725718556749) (lf 1007723))) (node (node (node (lf 9887797121271134814212) (lf 3277145) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1433647) (lf 127007486173379) (lf 128108608643271)) (node (node (lf 47830433718291) (lf 14630838362) (lf 47830433718291) (lf 47830433718291)) (lf 828761849185206420) (lf 1695823) (lf 15906726093)) (node (node (lf 2214830101) (lf 15704342568) (lf 2214830101) (lf 2214830101)) (lf 103916399583387) (lf 999917328870719638) (lf 1007735)) (node (node (lf 99517413499043) (lf 131955757547606) (lf 99517413499043) (lf 99517413499043)) (lf 106115691372703) (lf 6376054863) (lf 16980345020))) (node (node (node (lf 1302673) (lf 1187973) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 110514274869385) (lf 66527500754985)) (node (node (lf 6715326495144419672198) (lf 12080783412) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855785096552431766) (lf 1712209) (lf 7584211023)) (node (node (lf 4228128799) (lf 102266795671606) (lf 4228128799) (lf 4228128799)) (lf 68723570860061) (lf 136903762043081) (lf 8121131061)) (node (node (lf 127005875298467) (lf 138554572243056) (lf 127005875298467) (lf 127005875298467)) (lf 106115691421857) (lf 14832836817) (lf 8658034801)))) (node (node (node (node (lf 1597575) (lf 3326221) (lf 1597575) (lf 1597575)) (lf 102815948431523) (lf 13624729795) (lf 1859747)) (node (node (lf 3422724115) (lf 15704342533) (lf 3422724115) (lf 3422724115)) (lf 3959873587) (lf 129206509478091) (lf 4501501009324950700074)) (node (node (lf 119309428007061) (lf 16107315312) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023593) (lf 14430134419) (lf 1080995317645164718)) (node (node (lf 35736342732825) (lf 138550948364346) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472885) (lf 120410684874907) (lf 4722911482203211497528))) (node (node (node (lf 581639) (lf 3309863) (lf 581639) (lf 581639)) (lf 7315365933) (lf 56630151028807) (lf 127558517031076)) (node (node (lf 46731190542357) (lf 12214919222) (lf 46731190542357) (lf 46731190542357)) (lf 4279914870218672078868) (lf 7315628109) (lf 62129722712109)) (node (node (lf 120409073885339) (lf 131951596797976) (lf 120409073885339) (lf 120409073885339)) (lf 1116998273120780440) (lf 4353854987594686316566) (lf 132506789224625)) (node (node (lf 11476967587) (lf 136352864600136) (lf 11476967587) (lf 11476967587)) (lf 4362592303) (lf 16980353243) (lf 8255266875))) (node (node (node (lf 1286277) (lf 3318163) (lf 1286277) (lf 1286277)) (lf 3154468903) (lf 8486430125394151096454) (lf 131407143526599)) (node (node (lf 47832446984211) (lf 15704580202) (lf 47832446984211) (lf 47832446984211)) (lf 4353710855362368127014) (lf 7449862223) (lf 16980517101)) (node (node (lf 10537361557) (lf 100067638165556) (lf 10537361557) (lf 10537361557)) (lf 855787295844221098) (lf 48934106603545) (lf 1007699)) (node (node (lf 810742502000967812) (lf 128657491050586) (lf 810742502000967812) (lf 810742502000967812)) (lf 864796144299327646) (lf 14967070927) (lf 8657952863))) (node (node (node (lf 1433735) (lf 1089576) (lf 1433735) (lf 1433735)) (lf 35737416622121) (lf 128106595147913) (lf 62129453998121)) (node (node (lf 7896026205551422750854) (lf 12483436602) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 31339772813353) (lf 14027448525) (lf 61030076833839)) (node (node (lf 4228112407) (lf 117659958689846) (lf 4228112407) (lf 4228112407)) (lf 68723839311917) (lf 14564270233) (lf 991351)) (node (lf 1035927981061849222) (lf 106115557171377) (lf 122060556402896) (lf 70926889590849)))) (node (node (node (node (lf 873787397950718084) (lf 3260687) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204361715875) (lf 8338874188302428700867) (lf 15772442819)) (node (node (lf 14161191059) (lf 16643981317) (lf 14161191059) (lf 14161191059)) (lf 12148170899) (lf 120410416439491) (lf 131407546245291)) (node (node (lf 7969822190145161576596) (lf 16912621692) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107974297) (lf 48933972369429) (lf 4722875450107926216752)) (node (node (lf 10805829789) (lf 119859653066816) (lf 10805829789) (lf 10805829789)) (lf 139100905971869) (lf 999920078253801626) (lf 16711876792))) (node (node (node (lf 1630343) (lf 3211583) (lf 1630343) (lf 1630343)) (lf 15906218155) (lf 98531217785703672605851654) (lf 61029942616103)) (node (node (lf 99516071190675) (lf 12886007872) (lf 99516071190675) (lf 99516071190675)) (lf 103915996995749) (lf 15906480331) (lf 68727060930605)) (node (node (lf 120409073868947) (lf 12214255656) (lf 120409073868947) (lf 120409073868947)) (lf 4501284810151336230938) (lf 122609976631495) (lf 1085498367919390896)) (node (node (lf 12013854883) (lf 15435874388) (lf 12013854883) (lf 12013854883)) (lf 4228341791) (lf 16980353229) (lf 70926889492541))) (node (node (node (lf 1679517) (lf 3342701) (lf 1679517) (lf 1679517)) (lf 11879702699) (lf 44535120453701) (lf 1044962122311188646)) (node (node (lf 100615582834835) (lf 16644104312) (lf 100615582834835) (lf 100615582834835)) (lf 101717107957927) (lf 16040730831) (lf 139104396091565)) (node (node (lf 12684894365) (lf 12080283700) (lf 12684894365) (lf 12684894365)) (lf 855786745484361882) (lf 66526426865737) (lf 679987)) (node (node (lf 30239724216359) (lf 128658296356966) (lf 30239724216359) (lf 30239724216359)) (lf 1581121) (lf 122610245099727) (lf 576527830432464958))) (node (node (node (lf 1695919) (lf 12483338298) (lf 1695919) (lf 1695919)) (lf 106114751783085) (lf 128106595131529) (lf 15638257865)) (node (node (lf 48930482233365) (lf 13422960712) (lf 48930482233365) (lf 48930482233365)) (lf 35737953558553) (lf 16174948557) (lf 7449927727)) (node (node (lf 10805829783) (lf 131953610063926) (lf 10805829783) (lf 10805829783)) (lf 95507501207548606221221916) (lf 1794139) (lf 974951)) (node (lf 57727649128487) (lf 7121298999747529801888) (lf 122060287901856) (lf 3187075)))) (node (node (node (node (lf 565253) (lf 3195163) (lf 565253) (lf 565253)) (lf 1053937981860438178) (lf 112713432342723) (lf 15638225061)) (node (node (lf 12013756563) (lf 1187975) (lf 12013756563) (lf 12013756563)) (lf 12550824099) (lf 981897982156300482) (lf 1071986469458690250)) (node (node (lf 1269787) (lf 102264782405656) (lf 1269787) (lf 1269787)) (lf 136901614297241) (lf 4280040988602572242964) (lf 4722875449008145956912)) (node (node (lf 10805813401) (lf 136352327729216) (lf 10805813401) (lf 10805813401)) (lf 9298023808194401632412) (lf 51133398294605) (lf 1024123))) (node (node (node (lf 900799099506311300) (lf 3162443) (lf 900799099506311300) (lf 900799099506311300)) (lf 12684992677) (lf 118211393167559) (lf 4353927054535982596134)) (node (node (lf 810731505810817156) (lf 1106004) (lf 810731505810817156) (lf 810731505810817156)) (lf 103916265447573) (lf 14832738501) (lf 139104396091627)) (node (node (lf 1286173) (lf 688168) (lf 1286173) (lf 1286173)) (lf 105016045559979) (lf 999917878962176198) (lf 1007733)) (node (node (lf 1351717) (lf 16912449620) (lf 1351717) (lf 1351717)) (lf 106115691405495) (lf 6376087639) (lf 4612235521360850026556))) (node (node (node (lf 385041) (lf 3252619) (lf 385041) (lf 385041)) (lf 11745452199) (lf 3837319128084159971336) (lf 66528037642343)) (node (node (lf 118209782161559) (lf 10201735192) (lf 118209782161559) (lf 118209782161559)) (lf 105015642742935) (lf 14966972615) (lf 1957999)) (node (node (lf 14832607389) (lf 128654940913716) (lf 14832607389) (lf 14832607389)) (lf 33539064504365) (lf 12691760790363645214744) (lf 1728691)) (node (node (lf 88859811084653856798556166) (lf 131957099724906) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4722659250934043246624) (lf 14967087313) (lf 549504033107984446))) (node (node (node (lf 401425) (lf 688133) (lf 401425) (lf 401425)) (lf 864788446912544912) (lf 7969930299079227113608) (lf 16712081641)) (node (node (lf 88520954929301) (lf 14362484822) (lf 88520954929301) (lf 88520954929301)) (lf 66524279136281) (lf 5839167571) (lf 132507192090799)) (node (node (lf 12819095707) (lf 109963645616186) (lf 12819095707) (lf 12819095707)) (lf 139101174472891) (lf 122610379350219) (lf 7986798647)) (node (lf 3837174995301750325256) (lf 869299194036617376) (lf 6913024067) (lf 3293443))))))
set_option maxRecDepth 524288 in
private def p2474027 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2eac19288eb11be03342a7852a976b197433a867f120e243c5d9c1db176309d40ff4ba7818a23ec47f84ff0b7a2e9c47d859d0b7a2ec4473876d11fe2ecc46f854f16b92ece4738085010601244338bb301ae0c7c060811c9767031447f80850106019c44f88eb01de1e041438091023a0bac19388f3075a0b425d8c0850106019c44f8bb11766244c55a80ed064a04725d9c0c5175e23fa5d8c0c511fe019c44f809101de2ad44898baf8a9a13fc3b9852a974b2e9408a4bad814a02c416288e697571dcc3c08913063223aa5d1c54f17452ea6033889f013a03a25d3c9130ee615342954ba5814a20125d1c76d16b92e8635f8736973f09d438b4b9d8dbe1cd25cdc4ff0a352e6637187d4972f144c09c4b95863a23aa402c4ff0a390e760238489073a20125c9c4ff0eb12e460f3865a971f079c32b4b8d8b5e1f1a5c5c5db0be92e26280851c970f12842cd4b8588622e0e375863c97031f8c3eb4b7f851e0b425bec56d11ed2dee18c829105852de61d283b307fa0dfc4774b778dd618fa5bac31508012dce1d382d096e319e43ca4807900e01925b7c28705a12db63d386eb16d70eb451f4b69815a0aaa544c0b115112d9e3b8878a96cb20140234b638e6a243a5b0c3590f792d7e1b187bc96bb13fc5adc0b10a391fde18887888feb1fdc3fa4b59886214a25abc36d0fde1ef25aac0b105552a0e35587b890b7142c541483f80ca1be440c884f10b50e76430883e87370e7402a839a958313dc5604b538136039a539c39314e52d4625e84b90c552d3e28585ba969b1c0c0f2865496932d242db86d90f852d265408b48969706842dc85f296931f0c3e285b914e52c562258b14968f12fc2134b458a1a11245a286530a8e1c0c38080e500f12d1600a84490ca6195c38181ea96871c0c39c4b41810a022447f85630bed2cde59986d90db62cda59fc65d004a009c43e8669167b223459dc6090c5d2ce659986d70daa2cde50d805b166b0e4c3e34b338f861f141c88a1a96630c1c01c80fc965f15042348546965b05dc0c183fc943716d450d4b2b8ade17da594c38f05892c9e2208652964b178408a4b23861e1e1a556c15909862ab2590c73b163f09743984a8b90fe15343b28a8a963b1d7c1714b1b8cca1e1258cc7ab0fb12c5e2e9843f0a892c56380865296271d9c3c34b118cba1e1a587c1e705c92c363ba8786961708fc02d4b09875a1f5a583c66d0f0d2c161928794960715ac3cc4b01875a0b3a57fc77b15f12bf6192879895f70c943cb4af9875a1f6241cc065077a205c42c883895ef062c07e4af587521f62579c6d715e30e543e24aef886218f2576c60b0ec11f262d787c895330c2c54c4aeb8ede1e22265c4c909952ba61498379058521463ba878890372144400c0651002206a573c363066d2b961448a70949b1dac5264ae38eba1a82570c3a50fb12b7e09b859a955f142c5574add85d61e5a56dc407089d2b363bb8acc95b30c643cc4ad7870a1f2a56ac13706ad2b4e368805a95a3199c3c34acf871e1f1a566c6f50fa92b2e3b7878695931b943ea4ac78fca1f62562c36d07b92b0e13a83de95831b4439d4abf8daa2ab2548c3bf15212af613a82009577110c3294ab984ca01e255bc5c30de21f7a55ac3190f2d132e26587d495670c8c3cb4ab18b7a1f52557c5cd0a812ab636b805a95571b943eb4aa98d0a1e4a553c4430a892a96375864495470a3c1674aa18eea1fbc54d4a9f830e0f4a54ec7d9099e1f5a54dc7630f11207e431881e95331d9c3c44a978dce1f5254ac38f062a0fea549c38506a12a4614c82e2951f1dcc3c44a8d8b7e1f62545c01f00362a2627f851e950f0a4418c82e2950b0d743de4a838bae126c2cd4a818db6016a53fc4490a8d29f6148831505c529ee27c85f694f317642a34a77893a166a53ac01d00360a9a539c39100b529c600e801b055929be3f4878c94db1f9c3c6442f885e18f2535c4f30be90ac618e8794854f0a9c3a282b094d30c743cb4a678cea1e4a532c6c50f89298e191879494c3158c3c9483d90be20f252fc7650f15297618a8a5894b7140428f4a59871e100252bc29106320b9252ac56314a719e43c94a51888619f42b386570eb6150a527c7670f15293614483630551292e3f08786949315c43cb4a35896a28d2523c62f0c5a1304369805a948b18bc31684c1084d28f62708a3c9487086c3534a418eca1e1251fc76f0fad28f6134807894771dac1b687e50f7528e610a8356946f076c31f4a35896e1f0a519c75f068a1652518c6150ec11fe63fc8002945f06fc3184a2d81361d82515c351030e1652514c1370b29289e06682d0944b076c1674a23819a14aa510c6110ec1287e0e78630943b144c2888016943716cc02d4a198712283a50bc6a10d4e090c25b805a902709940de480790261fee02387fb100d2856370863e8feb1fd40014a138c2e12743524a118006011c3fa88611009283e36686cb00b52836149837906a1282e32f878494131dec503c3b30fad28161b687ba9407110c29f4a018efa18f24ffc439092e105a3fcc0650ff2218c40949fd902601924fdc28f0eb11e3e20684090d3d1e363c7873d0f1927e606f854293ef197c3b8878693eb1d943c449f3860a25a24f7c9ef12d227c6187893693df0bf417c893a93db27ac4b48305129d27ae17982f912a5) (q (ReplayFast.packedGroup 6 0x165c20a84a0902321844084c5d85121d6262dc409094131662a68a4098af0a241544c55818a14b2629c77d0a5131460ed864280971dcc2d7804a989f1dac4738c4b8cfe298a5a0c287144d28763cf87b88097245c5a0804b120e1df43b98ba5011202142ce88fb0bee15b447b84311896243c33086e50c8618f43a685fb143931363f88a84943b0744372877d09fe022404285f70a9215b447b84310fc628743c888e303b623ac29687d7018a0e941734c4b920e1df42188089010e19fc39d87390d7a1b7c48585fd0c7a19a4471404b974a0224042804b11ee15b42fb404b96822e9402587730b5e245c47d84ff0cea18442ce854b143b1da404480850bee15c446f879510ce227c28e851b0162106450e88e6809719d4025879297d70a643b04b5d8ed21ee2025c6090cea30ac5ae804d009630ac36e806900d61c343298b410a46227c035856d089a101c3154b5d8f2a245c2a48b410b3a15c447d88df0ed22d745f588e70fca0c8c4794a1d8c5e0ad40e58a1d0ec11a36370868c98930bc41684c3f8f5628225a0cc3f12262e945a04c418f3e2f9a61fc8ff0ede30ac48b87630fc230fc6208785174a022404285f70ac223dc623c67111c531163f08c438ec62baa620c7730a162e942a4854101be237c2ad88fa987f245c3f087630ede2e940448085187e1e242a485f6987f23ac5d28089010a0bfc46f85650bed2e1e0098099170d30f63d387d69877027c09c4c398dc218f261bc609186530d6009844901ce151a619c2910ec130c62ab88fa985f0bf44714c2d83a2190a615c5af0ee530a604c83508ee72e9404480850ee617da613c2a30ec12de60438085074a2de45cacb9507fd309648386eb12152de6043808516f1308e13a83e0978f1b7c5e34c218aba1e1260fc6df0fad30761498aec983719d432a4c198c3e1d8260bc089010a17da602c089010e301260ac2930ec12f5e335855714812eee14b876094bb1b3c04480870cfe1cea3b9cba5009201342a4877311fe2d042b289130b76237c6058a5d0ede2eec48787e70f112eee3b78a5d0112021c3678bd70e752eb61d487d694b31dbc3c547738ee6244c02680490b7615c446f88fb0a92240c5d6873f0e7a1db44738a5911e6141c2df8a2311d60c643ca867f0cea243c48387eb15912eb63b98913009a01242dd857111be23ec48185070a9216742df8b5d11ce2edc52c88df0a4601a4033859d06320a443ca8bbb014a2eb416383850c3e1d841e88ba9150d296604380850646296228ac011002a1452609c28905551dce48185bf0ee53046340873a902b20540324c0d886214b23e0c66b0f091dce60589030a921ea46068a8f18161dcc2a487e70fd21f8448788f3122e1f045ebc65d0f151f060448087010a1cec5eb87c10dbe0ff41d287de981f19cc3154c0d981615244818087010a16741758c0d11f6297446f856f11ee303c3f488f308020e3c473830911c5303e28387730a3614a422c8a4094bb0c4417f830b11e623ac52e88e6981b012402685ba98171d9447d4c0996b2241a603c6eb0fa93016367873698070ecc3ec4c01802604dc5c34a838f422a0a324c62b0c92105a5ffc7a10f792ff63d187bc97f71e8c3dc4b5f8f4a2d7a550c2f915412a163d28a8497f31e941b187be97ef1d8c5fac555151d2fce01c81fc97d71e7c044808717d52fc6387869e97df0a4c1a84bed95c20ffa5f5c73b0d521ee25f4c3bf11dd2f9e1b68be58ed61ef25f1c6e117c317f431e4bdf86b60aa25eec28705512f6e14c834e97b315ac57d4bd78112021c39c4b998f4e2e625e2c6750e1d2f062b38798976b02c41564ba5974a23ec2de859d0bba17344818bc112261e5c3c98bb5178a239a5eac2870eb12f163b685010d0619fc47b890f178a23ac18f8bd4978b1db43d48501178a23cc1938bd591be2f4e05885590a392f163f58afe976b0bac55a8afb156623ac46f88f311c61a0c47b803917692f0e13a83da978323ec5e08ba50b9a240c2808bc511ce17745e188f317a623ac179876f0eca2f542ab88f717ae1e1c3f3890f0d020224043808300d601a4241873b0e72110c35f871097af0224041865d0906110c483866711c52f563b78089010e1e2c3c4865d0fce243c367873a97a71d942ce8bd311be156c5ad4bd3810a020c5e8c0df179f0c6c08d4bc98eca2f225e1c76f174a173448188fb0a0217742ce87e9060a2f0a5e3c6e50dc6241c48586110d3d2f165d285cd120623ec2ee8bc10b3a14045e288eb178e1fa43f388f3121e2f361c78bcb8d9e1f125e4c55b0f152f1e5e4876f17871d945e38bc29793021c04282eb05f229644794bc78eca022404280830f0e1e2432e855711ee120c242853d083204540528520978b1dbc042808314ba23cc3f48bc50fee237c06f811a8fef1d942ad87f6978b1d94175831717871e242ad88de94bb021c0428a5c97832e9402680490b9a16ea5acc77d16b12efe02588670362073a5d5c77d174f13fc5ac4ba58bba23ec47f8bab12262e9c2ce8ba511be23fc2a687730eca01ac03385db0b5e245c3f08789177b0c4c4714ba58a9a1d94042808317492eae5d58796976f288c4754bab974e23fc47d85bd0b3a02140418bab11ce2edc46f8115014a1e4c47d876d11fe2eee34188f71773152c4024bb797562e8c4734a238f02288a5d5c4ff156a) (ReplayFast.packedGroup 6 0x24da6b2c3090f11358e3d587a9130934d63d58ca3994634d26b0c4d509be120a6afc3a706ba0f6a6aec21b1951356e6ad8937062624726adc2ff05fa24626acc76f0f09355e0c0813a9aab098c13381bc9aa7079432d4d5192f2300c4c64d4f843633c43504d4d99e21a7a6a5c07709b6352635388cf0439351e33d86529a8b1e943d089889a8700dc01985429a83300c48e4d3f89be114a5bbc5fd0eee2dda69ec07509be039c2a14d3b87520ecc4b44ca38fb2300c6514d39980625dc5cc89749a6f060409c4d3592fa2bfc4b34c7f804a31fa601c77b180534ce0128023058d34c630c8d2f852a1d82696c18501d134ae0c280ee9a53184c3294d27810600fa692cd25126e0bdc48c4d25861a0bd448e4d23925203344b84d218c2e186400b4c3581c60b8a5a2c281047a08c43504b1b804a008c1654aa5806e00d432d45278a4e0b4a536c631118f06bc46348db874e0bd41ed48d7893a105a469c6830f31233e34f82370d4d232e3bf88c2918f08cc0e748c3851e0e9c17a8a24917f1dc458d48bb8c262d1245bc65f14d922ce2868c34915f152c5d548ab8eee2a92453c7631495005e44a801691472214457489f910222aa44ec87b114d219e43a88a290cb227444f48639132218a430c89110c1217e43e885e90b321c442c485390d6214a427c88d109d21064378840907721dc41d4831911220c203cc86700f120b6433882c80630084018403f804200fa01ec0210079006603d8029003101e64328078801f003c03c400d801a01e2005c00b00f1005e4698016915f230c00b48ab917e005a453c8b7002d228e4578016913f236c00b486391ae005a430c8cf002d217e45d801690b322ac00b48539146005a427c8cb002d21064538016907722cc00b4831918e005a416c89f002d01be037801680db01b400b4037806e005a01ac035002d00c6018801680e301c400b40338066005a023c83b008d019642780648007213c001480b90b2202a3ffc8590ffd1ff642f87fc9057217c415481d90be207240cc8631081205e4318830901f2184416460790a6181a032c81900c9202e40b8064808f203c02348099012011a3ffc80b008d000e3ff80028ffb1ff40014a438c32290a67bc77f0c8532be3be8cae8c93184c3244b45801e2d12556c0851559324e01b8c92992b1d2c64a4b878a262e1a5e4c30b179130d60078c349803144c6004ce78ed6339a64ec77b193932663058cf6992f1dbc64c4c918f02325a5abc76b16ad2db63f48b6c954b17f45524a4b8ede292a643c03719210f3e14d83ce96bf0c6c6434b4d8ed62d7a549c293152513ae30a8b4c81a700ac069419380fa064a0c8c07d0321071600e81c483bf00b40ef41e1805a078221bc02f086d13a604084e8807702042754019803200ea51dc79f14752f063418bc09a3f0c8c5744adb806e2b6a5a3c027168d2d4e0198b5288a700dc229444d806e1132228c03708a1113e01b844e807f00c401f44fb811213ea05fc023017d02f601180bc8183008c0604281810e0a0213fc08704fd0a0e0438282834b02140d2403d806200f251ec0371479039e01980e681d300cc07440ed806603b2075c03301d507c601a81f083d700d40f540ef806603ba213c027084d030e01180c283df00d40f741ed806a07b20e7c025039d333e0118cce98b712cc62d4d1d8c161b1c3164d1b80b20e8a68cc9f7136d345e24d85909a2b0e943eb4d138bea17bc0d185749a2326cc687c4310b7e141c6294d0d8e66135c39d4d0b874a341a684c49b0c221c1434f4d078f3e1f5a682c1d10852195a681c6970c5934062df87d499ff1aa43dd4cfd8b7e26d267dc14d07f533e6210841699ef1b1c34f84b30c5533d60c0835099e7141c4d94aad8f8a2ab43e34cf18d821b0c02d481190220192677c48f0d3d33b611b821e99d710c45f04ce9896618c2129c25504a60b3a673c0ad06ea0aaa0a4c14905552036023884f101933962df85070a51338e3af835099c31e8466fc6ab0f7517b62f6873a99bb1ccc25e873899930a1c3c080cd1991336e2b1879699b310a429f4cd783420ff266ac79f0f752b8e571834e99a708641a74cd183460ffa667c093029e0302666c1b7036a0d3a665c75d0c16183c10f834e99930bc41694cc7819a2492662c6e5136d330e3bf81dd0c0218fa660caaf0a82143c09d4cbf84360d3a65ec4210c5530a61508c28997710ec29f4cb98a161d8265bc19b026a062258dc551163532d62a88784995f32bc31e4cb38932105a658c507136932be3a9852c995b13e439c4cab884a18aa654c357069e054450b4ad38da62b4a653c28f07660cda652ca090fae328e1d4896899431dec3bc896e993f1de44e143cf83ce0ba21e6c3cf00e60f3264ec3bb193717243ec4b8f8c2a2e3a64cc7e70f0d325e06685530a5932563a887d69927113426984e10e6932461e58a3c991f16dc2dc805a991b015c02c83989917061c1e84c89858e0b0c0ad80bc990f0f1c06d82e2990b1dfc641c5fd0eb132064c4835d133529165228c7f804e18ba63ec5fd0c7d31ee14783a7059d31e60df81fc98ef0a3c63ac77f144931ce01c845c98e31dfc31e4c6f8cfe2982636c50116b52ae601a8ab898d71dfc3ac4aa98ace2aa2634c67f0c65319e05880fc98cb0a24143896698c7060c2a34c61802600546134c5f8b2a))) (q (q (ReplayFast.packedGroup 6 0x225c7578c3f12f22f44498859f8ab20d7c6f0859e9d63020403f871c9d5f1eac1da8e8a95031b645404ead924a3aae0d1831b07f5240e0428089120616bc2fa4ea99d46273c4488b369d4b39247524ea7860e0bbc4988bd112f105960b281929d4b244c44c8e9d17322782751ce9d1d33182c3628db3804a009c3184c17982e02140448ba50bf135464f289ad061236ca5e8c1a30aca2f4260fcd51183e3a326a8cd510b7a3a6472489e91be227242b08b4b1d3f244c44c8b48970717f45c14df18b7e37c44e948899696001444485af0a163a7c2ca819b02713a8644288ff166e270274cc5bd13ca279c48788951cfe271c2b08b4b169139fe4dd854d1ac9354674c8e8d0f560ccc73f8e491262068c6a84e9f8b5e17342f94d51922622643ec87d5173235441d286df0dca278418d83fb13b618441ff8393142e095c5a24e9d94ca3a6e1c98b489cff3a6c3d587d50dbe1b8c3728e7e9d370c1c5834e998f5627944f387d9112a243c1d283b312ee3a6449781a30ade0c6c1fd839114e6323c27a85f89d331eac18487871aca1f5433385550dbe27644e38e438c12390a426c50b1b6a25a22cfc80b13fa21342e585010ff610742cf851a9b5f3a6474a8b07133e0ea46d74e999d2a27946d989ac9d233a5474b8e911d270ea47494e978f562bd44ce4c1f983e3a561848301133d307e60f8e950f561f5c36f86e30dca2c1c73fc9e11cfe276a74ac3a91c92267a749c35b17853a46583899e983f2794184878713ca26741d487ab0cba199c4ec8d650c123a444e38c1f15753a462a689ba9d1f02c428f4a038ac2280a6d7c99f06b636ba746c9e91c92279a745c6e90fad391e14d8e4686cb0d94744c6b70f753a1e73589529d0b19d43164e838ad236d2740c1db154539fe30886c50cee397c3504e7d9ad21e1a22dc43108b539be2158e6e9cf718243434e79969a15ee144857b066d39de1b18e75851239c2419c57311a505ae406883306c60a240b54e738c5a18c434184269ce30c1c5aa4209952e360a0b5ca4d02d60822737c5090a51007600d801d055d082619c81c1041139b633a87989cd70ea458c443781c20b8a202c405086d39a62b38a029b270ea41ad8d929ccf13642504e519ca21642732c6bd0c55398e3188e61918e1a9272fc8c70c5939762fd863e9cb7144c72cc29d0ec1395e33986090d9e18b272ac0c505a1394e14d86190ec139460c085989c9f2b444cc4e4d853a0a6c24e889c9c9707a432d4e4986122c1a723c1e305c1052614481489c8b156c6b24e438cee2aea58ec0df163a36d21b0c6c50f9505261b081489c831b143184b6985120d845b44e3f926238f62858db49c770edc1da89fc9b170a3c6c54e3994d2253a71bc667114d38d62858df89c67239c005800f001a2162718c5a1169905ae0b5808c828b0a241b18b4d0f7612bc1af8e2f028a0cda673c28906c62d343dd84af06be339c717c5ab0ffe2122716c00d108138ae00688629c5302941574e278cfe0ac2712c60b0c61388e13e873a9c431bac4ed4e1f8b3a2d3270ec0df0231208662b835f024b0704508408d85120d7c15587ff011a20840924e1b82da0cda70cca9d10222d342d385a906be2d9270bc50b0ad636d2282c50501561472138c6b704e21c5a70ac5c71599384e6bf891c9b2f35ac6cb4e1192c21b944ae4e0f92be1b8c4b04e0d815e03f2705c6090c59382633d8aba9c0f10643174e058c1618b2701c6091b0e11245224e01836a0872599c5b5141e2cca6ffc5731b2937f61ad82aa9bf715ac6be4df981be37d26fbc50b1be6079c2a385d71bb937d62b484430a8537ce0f3844b1bb9080603d807f040137c644c8913166d207608f833681a70b44129881d01a535e62b38d789bdf1b944cc4ded9b8219fc372899c9bd7266c371899c9bd30c9c18e891c966b07445bb45b58b6a2cd26f3c8851ad621aa1afc35f0386315a6f2c5731af1378e43a8b368a07140c30187589bc30a241b08ddf81660aaa6eec00f001600d240fc03903fd205e40f881704120ce404681249baf182435e8dd69bb7182c36486309bb318246ebc6730c5937565cc89e49b4b1f546d2867f0cea374e4f386e513b9374657a89929b9f283c3e24dcd89b6316a6e5c6fb0ca537263718c3e9b8f1b9461f4dc585120c1c5da4dc38cea2cea6b5c56b1ad535063cb8d7f1b860c9c6a04dc3980625a26e0c675133136fe06f81169b7b2bd449d4dbb9ace1e1a6dcc9051192201a6dbc3090f0d36d606f854083ab07640ea87f89b6719c43c34db18c5e18ac12081ce9b5f252c6c989e49b5b0c6c6d5c0df05c5078610081ff035207826d4c1db16ed369e6b289e89b4b1f6460183a912f60ac44d04da3883206fc59d4da183d6367e00a81ad1489367627f85289b3719fc3164d99876628926cbcd7f12dd365634187929b2709d418083da9b2319d434189a89b1f0c9c3ce4d8d85de28926c5c3b305a13626270844c9b0f182433a86529b0b18243154d83876e0ed44034d818eba0b8a6bfc797063a0c7c4904d7d863e1e5a6bdc0c505c5048e0918a109af319f43c94d779206003c005800d106135d66b289bc9ae71de44d94d71863e1e526b7c7c30f8e0e4c507481d903a20526b6c29b03d935ae19387969ad335a41878305126935a649d830912a5359e6b382fd0612253a6b3c93505e6) (ReplayFast.packedGroup 6 0x182c28587611c9a1642406c5f303362034534896f12ea2abc285860b16a61d8240bc3b30752205a406c99714d225c20a4c3630f562d343dd83650d6a05244064817932629a44b6480d9c5e170c6c1435f82d62344449890d101a15c449789bb060e0d7a406c90d112623442de89bb06be0c04183899d125e15ee0d18e1f0be50d7e1b187ab169a1eec2d385a906be203442a86b90f560a2428182ab015620820a2c3630f562d342bd814482d71eac40b85711a821f641448363041205ac18388a110d236fc492416b85120d8c1048a7102d536964c9896d1d6e26da104c8dd1ce223e20b5c7ab06c61eec35a8365169a05241048b4d0b4205aa104c7ab117a21fc1044d4186c60a246d248178f561f6440b8de31b260c1c3d58d409bc70ecc6c98de31c3323c453488e89bc71eac1b187bb0d6a2d341b28d93076621cc56e8149041121ce4398a6910f12b7645a8a69115905ae1b18b4d0f561eec1b286ab02921ad41da816a902f1eac3ec83b3075225dc534899c8b57049440b8add1c92225c46a89110b56378c70c8307126215944e489bd0b92171c5a5c7ab169a0d942d485a71695378e7248de3183d38667248de31222235444b83630f560a240a28e71109224c42e48565139137c62e38dbc9bc7244446a889706c60a244de8dbd0b8e378a6f4ce71126116ae56e8e49122616f42d582eb060e0bbc74a893112f237a42df89c91d4e2c746da80df007e0f1c1e2850f0a1a1514431843f001937a656e8e4905de25e418389310b7a274c71e89c90b92171c48888d5112e0d8c3d58b4d0f760d9435a89bd0b522d2e3fd8c208b5716ac5a58c1f86c61eac73c4b4b95ba392448888d5112e0d8c3d58289028a386c424c7ab1d5e38622d5cadd1c9216ac18389311222235444b87ab169a0d9442483b312f2244446a88970b7a26f460f85c71c7a27222d5c5ab15b921264e985c3169516ae724835f076625e448888d5112e16f41b187ab05122d343dd81490d6a1ffc6c188490b86171c2d589d3139239c471f4de18a92359256ec9e513762d34184828906c60aac28c8d64902f04943d58e9115ba152440b8de09bc739c44e48565126137866b289e495bb049456e87ab102f1f6440b83091222235444b89bd1b7f1eac3ea86e71b7b1eac5a68365183f16a42d38d829697168c2d28d82902f1eac3ec8817160e38c44de4817983e2d2c40b4c1f960e235240bc7ab0faa1b9c5cc83b5076e29340e0835f05120d8c1558e3b160e26f46f0881696972c1c4884add93ca39fc4e389bb06120d8c3d58289055639c4052892f0346281c6018976940f0c6c6df49038612238e33888a6824b0ccc60f8125129a238c4378949169616f448185630ada25042df8943166e37a2481c5bd0666281c49d890315ba250c2e185c50b7e24fc4a0835b0752229447087ab05120aac05880ab123237ec49b80d30fad281e43788e30f563a745348947126e1b8c5034d7f834617ca5a5c9490f5637c46de459f86062d52201c4ff127d049660f81250b3e100c2de8333169635fc2b1856d1bd2378c6c989949bd316bc3e187c7191a090c1cc815102ae165c2fa84d109f535fe5a585bd0666240c56e8de91d2e14047498a670f5626643728ea11afe3292750c2890f5639c41ac8a651906266a74bce93132537a674989969bc716fc6c9899696970a244ce835b169615c46d2c92f1ce226ea5a5c99d0b7a0ccc48189d10b7e271c1ad828914ce27644dd8e71125e37ec4658976920716bc2f987c30f8e055c12183988b3f167c4f38b4b120530863d58eb49697226c48a88d90f5615242b885630ada24cc4df80c79396031c4d849038f5629a4533897b13ba0ecc555459f9696167c2b18eb318420b344818dc91389240e2de85bf12063692610ceb30b3e158c3d58289184226cc4b78ea1138a140415886751906270a610c59f0ada16f42df89031d52308437182b10cba19d46f18b37111a33ac43e4de3934e33ac4e6481b9036172a2cfcadd1d6636545348c171d5e36942e185c50b7e378c3718c3f115a25ac43988e90f2e25b42cf8de89bc725d44e28c3f14c21b9433a89d69b4b3aa43718c3f1843378c4b84b4b921e22545a58563138e16fc59b89d0969716f45a58895121e2d225b4c5fd0dd631c2092cc1f18420492201c9e71b262682092c7ab1d2e364c43c88f1116a36942a485710ac615b44908993132a2644063c03909fe02c418382890eb2147c07c82ad16d20d7c20e8403018e049275cc5b90f8d37b62f985f909aa13ea6d2c7ab0fb21f541d48ded0f25308660f8c211d721eac6d24eb99d661eac69c8e8d1d6f19d41584eb39d461b1402587c29d1b1f545cc86e513ad36562b68d949843279c44a890f0f563a744ef8c0713b219d41588d38983f1eac1448c1f129a2524610893b07520d6c3eb86df0dc61b944a389450c221b1435082030669308660f8e8d1296252449e866b1a4e36ec759894117a2308448c4eb39296252449e866b19693a3660f894d1d1a16f475989410ac22d2c43788e316913ace43788e3129a16fc59b89429d4b17542e98ddc9d1b25246f8c86f11c63a746a84daf8832029428f4d519732251a60fcc1f1b5e307c6a88e8d1a4e3a9472489af1be23acc4de4eb593fa38ec7454eb39226226474e8b3713c2274c2e285c30dc62724753891111aa)) (q (ReplayFast.packedGroup 6 0x1a0c33a887d109e152c718c4311c3f16fc6294e1b90ce0a444384e1983b62102709c3a71b9537c632a865b0cfa1132638c43118e128062188a009bd301440278293064a0e7c58d4de38d5218c26f0c007000a0e3c1bf82a29b971e045134dbf8ec60c4c5474dbd8dc228026d3c6c90d8e016a502c76b140936963be852c9aeb1df46ba443588623242219c433086a1fe26cbc395072e016a585c7c50f8618b40af8b0a9aeb10c4320c6690c8135be27f854f1d1d352627c848299ff101c2294cb589f217e2610c36d0551307e1a8823506ad30160ba85f097972fbc1aa826119d92de61b8818f07c12d2e3aa82a882f705ec0d24b1d8c22372a572c31905c12b763b6836305552a6e1908ae8942b05f407349038c261854430450985a20944169442b8a1210ac29641498bfa28520a2c6250c4e1312063c75d1a9100fe063808d029200fc19987b307360ecc1d28de11132244c4bc8145126215bc2b281a30636349c4de83ff047609ec1d0815f02b6044c06d80d7169a16844e9887309e6173c6894873801a003c019414586c60a2473889bc807f023419980c70f6605241cd8c1707660e940a2887312f200fc4984873828a0ccc06387b302920e6c1d983a510e6349c481896b1536248a566c1a302392a6e18d81a307fe047411d815b074129c632e88a690e70ccc3d98a71073505160638363051239c40a289bc90db170c56641458666031c3d98149073605146b288698aba268a0a2cc1701e200f41b1808d0f562d343dd859d0d5205120a4c0c706c60a240a488691ce20ea41d983a51bc221b2434c14907520ecc1d2887310d221b6436899e90d3031c1d483b3074a2a6c481886913212a6e06383a915ba34ec4908e310612265c4538a9b0cce15344cc8e3513292b760638a71811a305c27c83630f562d343dd859d0d5217e40d1803d028921ce0a48e77018d21562138632829305242a48d7482930ea44c983b3074a052442a486d92f23aac498486992d63aac49148559d5a25b23cdc4df15b508262ae85531391051660b84f90d02120c2fc873b0e620514270819b04f609f400681ce8293023460b80f1007a0c1c0638363149a06fc0a48307137a268c2ae8a9a82931eac27c8681090633fc0a2cdd90e761cc4316827b09c2182c38840c787520ecc0468289029208244bd89a1137e031c1ac8a690ae239c449940c784120ecc4bd83a9134226fc18e889b122a23641d287ab028a0fec0c5879b0a92158c2b680c68f3702c418e879b0d0a26c440bc559166108261d4828917960d64104884d0ae2205c7388920902f15c41ac8b79102e39c4435481794e619fc3ca83ef158108265e583a907661eac40b884d0ac623ec440896d132626cc59c82b11ade0822426c67f0f2508264da8679137216fc60389b6829302340a485490412369c1d48de1133e0e4c74f48498b861f5240bc5b70b5e1dcc4408a73132516ae03580690e223012104c5491796369a0a4c3a9011a0a240a482091132244c4f4899f17960d6453985b709ee17e40d18de884130ea41d983a50666082419b85ab122e25ec4d08933007f068c18d83ff04760e840af815b0bf2047427c803e901b13dc2fc45ab982e0c2419b83a907660ccc367835f0b6e057c2d58399047e376472745ab94e60084011887510d6068c18d811c86bf1b3c3e1420987520ecc1d28bcb1c8a05120b5c27d07f905264de830907520e9404689bf11f622044c986cf1d361f34647827d07fa17ac588873a828b25ec4d08eab1265049613e8736811b1eac092801d11c221b44528949029205ac49f808d1296158c3ec8a9d028a2502046c54915322a6c48c8d69011a359a0b5c7ab02d6252c3eb86df0dc61b944a389450c220d8c3d587bb0d521a8433a8e5e82d724fc58c85bd114a21b447083630f560a245a68365183e169c2d489430ff605ac6b3830b123238f4426894082d70aac28c878882932524452886d11c20ecc1d48937127605245348563127e25046f88dbe82930ea449d83b3126e25244a5816b041216f41d98937074a2524452886d11c20524175830b12322c744a085c71b7a24fa0a4c1490b7a0ecc49b88a510da23845a68dbd0b42171c4a189411c7a246419bc55b15310526452886d11c20522104c5490f120c2c48c808d8ade02320b5c949127e2294470886d1b7d0236693893d17a219ac65a8940803b049414485ab02d60d7c406801d0ae2158c0468869060e29c2046c28906c608240468307114224944938873028b17245a5408d85120d8c104881706c60a2473888a1124e1724424401d86c60a24046830105de007470c808d06020bbc56e8307028a16f43d58b4d06ca307c2d385a90ff60cdc426c5c90b8e308219bce1310aa265c4268994828b1eac3eb86e51b4902366cb8145169a16a43d58ae50b4e0d8c2d082891bc6023419b4de38f56386a0a2cae5028a365e6a08a671209350633188938dca3ac2406c35f02d60d8c144880d0ae2158c1048893060e2494450886910e636f2449c28906c60824538881710e6224a673c0b101f1224e1b182891ce222846de48738b8e39c4493481785120d8c10487ab124a26cc2df8ce6901b05ac1af880d102d21566cb8e12901b0ea41d98e1915ba21cc2de83630f562d343dd8dbd0b3a168435585c710aa35fc4064855875234ec4cd8997132a) (ReplayFast.packedGroup 6 0x1e3258dc009000e001415188630eea2c6c7554b898012001c002859d0b5e2e244184ea1804600840d1856f0229386e3af8ea09bc315a42a04b1b859a31fc0048007000a0a8c43182eb1c360bcc44e88711bc22c6a63fc009000e001463f8864952f171c54b4c7f98fe001c00480051d6a3a3c4334eb5800e00240028e1b113a0bac151886316e6005c3f687631d2e008c010877505fe1e14435854915993ab60048007000a0a8c431855b113d3a3e003800500120a4474788589d57002400380050546218c3ae8027004a18bc32e8ea791021d943c34ea18aca150263fc009000e001415188630ec631fa6f1c027004a378a63fc009000e00145b980170546218c3ae8c7f192d386e0048007000a0a8c431830505f2386a74fc3b904a628fa74dc2190d413a4e0048007000a13fc44f4db390822896512884e81eb062c06280230042152407a811510d52dce6d9887b16e60bac7498009000e001415188630eba1dbc3f48c7f0f0d2eb63d58bac9d27002400380050546218c3ae8027004a1d8c7494db38012001c00282a310c63a7c74d87e110ca1b3c3ae8db29d3f002400380050546218c01380230042152444085570ab6153442f886b114613e423f81a3022a14f42fb4e9b96e60bac74d4e9d8df6382274dc009000e001415188630eba31fc3c64b738012001c002889f0012001c00282a310c61d74013802516e61f84749c8650d9e18c25b9c009000e001415188630ede2dcc74988589d2f1d7463fc65d18fd3a4e0048007000a0a8c4318767004e008474987890f0e15242ab865d10be13e42424e938012001c0028e8f8546218c184886e9a6b061c0c0835296e7002400380050546218c011802105222c6c43a835916e634d443d82f90fd2220474785490ab621ac08e8e9183160f72747c009000e001415188630eca1fa473cc2f910a134d60048007000a227c0048007000a0a8c431829310ee1eac58d838f10ca1f841ac87631a6a16743de4d358012001c00282a310c60a4c43b87ab16360e3c43287e106b21d8c3de8b730012001c00282a310c60a4c43b87ab16360e3c43287e11a6a28fc36f875f0eba014402780530b4220c42ca8591027201d4039819b02fe128410e83ff0bea1cb43504d35852621dc3d58009000e00141518863052221d458d85bd1a6a0e3c43287e1180534d60048007000a0a8c43188750eea21dc43d87e91a693876513885296e70a4443a8293076621da151cb7310e20a4c148887710ea0ecc73c8e1d16e621c41488875052621dc1518009000e00143ca87970cf215ac420884f10a60bec63b4e7996e621c41518009000e001473c889d1cff158c5594e798012001c002801710de2dcc438829110ea387458d829310ee1fac1d3835905ea2f0a70ec2a30ac6387273bc6530cae1c0c0f54e1d9c3a397e533888c9c3b2dcc438832310f60024003800510820a4443a829310ee0e9c175828518e937f63bf82ce9a7b09d43f88d5e96e70a8c5308d3d0012001c00288410cfe005c1518675109e2dcc432875d004a014c73986c511221b842fe865d110202c4435856b1afa397a69ec009000e0014420867f002e387443d82a30a4634f433a884f16e621943ae802500a639cc36288910dc217f432e88810eda0a147278867053237f443b4e1d8012001c002867f002e19d44278b7310ca1d7401280531ce61b1444886e10bfa210432e8e1d1cbf21d4727c1db0efe18fa70ec2a31bcf158c5344d3d8012001c0028301060e379c44e4b738012001c0028b731a7a1a0c42f4d3d88aa38745b9865d0eba00240038053000a009473986750cfe1aa442780171a7a21ec3f88e4e9a7b0a8c3af800914d235ac69e85410a7e2d4c03a844e9a7b1d7c00480051a7a17542278b530a85393e0048007000a210443d8e3f84ea38d637287169c3b158c1514de98046008470e4d2b8ac61e62611c36d05552dce53082a3800e00140048b7310b222046118853110a0a8c432876909fe0a143ae8027004a18bc341867510fa213c42084311ce20d8c41d8299192221d2611c007000a0024011802100a615c4524831f0f2619fc00b8c230316045469580ef0bee01d46ff84fa98472924003800500122dcc42c82a310ca0c9c43d836d108238d43f88c2296e70a8c011802116e621ac2b88de9064a2b3246dc27511b52dce1428885052221d406687811c6a0a4c43b8e3f06462dcc43d4e3f800a001c004829110ea22143ca87970ada220443e84ff0cea10d44274e35800a001c00482a300a2013c1758e3510e20a4c1488b1b10ea0e7c559857110a60bec4374e3585d6008c0108e4f10d615c408e81a310f60c0443742a3910a0a140048007000a38fc3e3888106b238d43cb857110a60a8c433829110b23934727c30710dd39360588e3d8eda0aaa709c4310bfa36f2151c7c7050a0b346f0887b05ee0a8c43882931c2621da151c2cd110200240038005054a392415185bd146616fc4184e35910a002400380051c6a38f2724c4ff1c9938d671a8e3f0f8e001400382b31c920a8c1a2875f00121f0c02985990b9e1b142504e4d8a9e288a71ac005000e38fc3e382b31c920a8c0048e35146620c2724c2b300a2013c14c831d073138d671a88849c8b16fc5114e3f910a002400380050b5e38f64188e35910213fc3ae80270012001c00280250c5e)))) (q (q (ReplayFast.packedGroup 6 0x14721b4c02110e220d443d88750546008c0048007000a0094164835910820f6c0ed8275111a294c44a41c386d2070c1544db386d20aa45d0c22907b51dd610c83568a531eb43ac407990560712010c83510f60014003800900f221941b6877510d614a4451856510ea0a1c176802300421dec1d687e505a203147484079800a0024003852911461dd4435883510f621d41d6877b0aca0a1c17680790fd21fac44c889514a636ca03cc0050012001c29488a300f2173441887a90b7a20d443d8aff10e901e641a887b10ea0eb43bd828705da395403c4b3f8fd2155c3c44ac384be1a8203ccecd0eea21ac0028009000e14a445185650046008408a81190a8a062c0cc8429158601e422584d3087e213c41a887500a200240038005108209fc59f81db19ee1b94375889517422182561c0050012001c41a887b10ea0eb43ba886b0a52228c2b282ed054a0cac03b8009000e00144208ed3002e1fac5614ed39552294c2274ecd906a21ec43a83ad0ef61dd443580050012001c29488a30aca1b7c7698aaf1d993b4e41a887b10ea0eb43bd8ed1850e0bb472a4ecd8012001c00288310f521f5c3f487eb1d9a2262767c26907a53b3642688949d233a4408a4ea18fca397e2d08c408a5314a441a887b10ea0eb40048007000a1dd4435857110821e0414382ed059e076c72f4ddf86da1f941ed4529910221d43c0877510d620d443d82ed0012001c00288630a9a3a842b78529149d0dae3b6836b1bbd14a643e8027004a19743328b3c83ef07dc437442d8b8e10b42944ea1854a20d43ba886b0a460cac7504ecb8dc630f2750c0230042001408c811d02ee03ba747c7d9153a206a566c7e910f51dd60028007001220d443d8acd10c61fa40028007001220d443d8875159a218c3ba87f711012dce1b6876b16a92b3643a8287106a21ec17688510eda02c41558acd110a3a3c428854f01621db441a887b17122dca747c005000e0024432883510f60db43b58875050e0bb45aa888096e70024003800506b20db43e38864959b158c0788835054a22261948796906b21d40048007000a009441a88891132347c42c8287159a21941bf87c70b3a21445c68e8f1062214c3d485011746228c2b18b72959b001c0028009113e222444c8ea10a923b2c442854f15993b2e0048005000e3b2c42f868314c13b2e2a48559159b2b344354ea1800e00140048025106a222444c8d1f10b21ecc43a8ea110a60bc40588d9510fa3b2c2de8ecd0cea210401c80f9018a03344518563009e002402985410a8a2d3c22784d30bdd3b366ca877b004e00240038005004a2cec522884f0bf6182c44888410dd62cfc51b4ecb804e00240038005004a21047658b3b14c2213c66488849d97002400380050f3e1dec33f8675002e213c764c7e3159133260ed8cc89d6b15b43c94eb389b2151a750c88911323a3e2b88acc9d131a143ce4e1d8ed61eea444c8350546008c012888910e20de41644e1983d6196a444c83510ea002400380051082222470c88648de31bc440844cb899613a270cc2f3114e2a6601380250cba199c59e488985e60024003800510820dfc3bd87670012001c00287c50d9e005c3f38b0682e31dec1dd82d102e21f621b9c3731d1103263bd83bb01920b4241ac87510ee20d44448a9910d60024003800510c621940d18007000a002475a885905e60ecc147877b0046008416880c51d4204542a48841167e293a54cc009000e001444f8005000e0024432886305fe3ad41d9828f0ef600941678a990d9e376470c884e95330024003800510c6216400b87e70ab61dec54c4889800a001c004883510ca222443a4a4987660a3c6e54889800e00140048eb510b221dc3d583b3051e1dec52488891c3a2dce003800500123ad442c88510eda1dec3ac8007000a00245b98eb310c12dce2fe8e5e959b0c9c566488990a20024003800509fe140445188310ac6173444448518012001c002889e906b21dc43a883510e221445b9889890a321d441a88711d1e1f843b1877b10a21e2275ec5a70f71214615180230012001c0028025058e0c8475e8880906b0a3c0048007000a1dac1b18a49106a218c3f0885105562d340048007000a146444f48518fc21dac428483594920ecc147877b0012001c00288351c3b158c2b88e1d110920d63b582a507661dec0048007000a1e5c4208835002e1f8c00e48358012001c002832710a619fc524828f14c220d2566c02300422b32763c57115993b1616383e30591292617982f111321ffc4354835944e22123ffc32714910dde3ff883506ed3b0e32e8027004a197c59e4ec181622b725b9c2a3004600945b94ebf8ec61e1a75ec55b10a53aee3bf82fd160d386e3bf81db1c360b3a75ac2a300460094756c38f05913aae2ab88809d1f0a8c17582f318fd386e15182eb05de31fe699887096e70c8c1634b1b86f20d3a151c009000e0014151886316e6005c3f38b1a964b09741404b1b800a00240038b1b10ce2c94747888105320a4463f8009000e0014151886300a2013c0108ead0a9a21ac4518bd107321f1a592c881000a00240038b1b10ce0a8c431802300423aac4358e8f0a92153445180df164a386a74bc1a302253a3e0048007000a0a8c4318b1b10ce3a5c747878c9d57002400380050546218c58d88670522216474b830b1d5a) (q (ReplayFast.packedGroup 6 0x146a6406d800a01b2019c005006501c60028070806b001401a4d43800a350a01bc005006d2a960028aa4955b00145564ad3800a2b4a647c005191d32a60028ca899e300146784c89800a322255fc005157d2cde0028b36969300145a44a73800a29ca59cc0051671286e0028a1a948f00145234a1f800a287a02dc00500b5285e0028a16941f00145074a19800a2862766c15f02a60d4a761c6611c2534063d48d009d5712cc24f4ea782a204e274cc233043937a60028de89d2702f41644e5d800a0e3c4168e5d15021f1272ec005105a01546478ace9c830e3c0ac87c69c3705541fe4de98dbe1b94552884e9bc717241d887dc9b8706942fa4dbd89f219ec2404b898a5a13342954b678ada29a2561c6851d692a662b88d7c951b03941714a258c221c1c74d489982fa03a244ac17d027522462df8b98911b1c842fa48818cfa3ad243dc87b03d921f612c83fe90f7099c56148718a0e21c243ac17707fd21c62df852a90d713cc39848518762201a41ac7a91519207e2188da485471dbc520416989fe14b20b3c591004f138c34f402582ce05a43ec402386c61eea010c31b01be2a42004c0df0aca2aba003c54d151d00160138009000e001401280230042218c15188650fda225441a8009000e0014010886300460a8c43287ef113a21044388a9910d61d8c5b3884e8547002400380050042218c0118027004a1f9c44a86cf108218cc6ec8a9910e21a04427887d0ee23aac3f4889d10ea293c42c4051863603a2010c02300420024003800500a2005c151831d0fd621ea151c009000e00140288017144a213c1518e99112217f43ca87970cba1a0c43e856311010a8e0048007000a014400b80230fc62192028c0210046009c0048007000a00947138c6910f61b3c3f288648047009c012888d1132014401188950d9e31a2011c88d1132008c3ca8025004e008c31986a900a23a644488009000a001c4468899144a213c3708021063a2104442887a8047223444c8a2500a23a644488009000a001c42786e100462164010865d0d06210443e82a3063e0c74429887b04ea1c5c35488510f861db4058855917110a8e003888d1132289440f8b3d000a008415182e503061e5c2b1857101d12cf613281ec944b009c0128dc2903f289443d80511d3222440138025103e18cc3548009000a001c42786e11082221613a86630e2d207e0048005000e213c512888d11321a0c40f8840910322142188dbc903f21ec00380050012008c42c830110fa197401082a3103e0b84174831f018a214c01c88810ab2339a40fc007000a00240118859060209d401081d1167a0c7c40f4b3d80420a8c17180c50f2e152459e888508623a4c6d24b3d800e0014004802310b20c040108dfb103f207c4294a258042223444c82a3000e001418e82e105c61e5c3ca867503da01cc12c83ff020e014e2b180e880a3001c0028009111a2264011885900420a8c028802700a60094432876b1bc6005c5128b3d0cba19d4420884f0eee1b9400e8b9f1076227418e83bf05c207440f6807704ce097c72e86310dba2bb435383570b1e127a6f1c005000e0024432888d1132008c42c8021004e00947138c6910f634ce3548a3a97fb099c0f6402380420a8c011802506320b1a512c051004e014c01286330c5e182c36e488d944a22340128027167619dc43e8009000e00144208a9917f931fe18d81a307ed2ff64388eab0f192b360e882e8944b00240038005108221c454c87711d4d21ae0048007000a21ac44288778a9a227a435c549004222042ad886b063637a243ac0210546008c0128315058d21c615182eb061231fa437c19b0be120c61288830835306ac0d482a8906309241ed404f8c163902010c86f00120014003883110c6013c2a48d33153200843c648358ce62cea010c009000e00144188863004221c45fe8895144a20d443d8875004a1fbc4328e1b0d9e21dc6ec828f1599284620d8a1097fb002400380051062218c41a887b0fe6013c2a48d331d861e3259ec009000e00146f1483180120014003804f106221d40048005000e008443882a300460094163832510a6013c3c880270ada220443e84ff086a2cf2418c563114503d627f8434809f013c3bd8874809f0084438883510f621d40048007000a03d4147883b1c3621943f28005000e0024010887110ea03d4147883b1c3621943a287510546008c01282c906b2013c00b8de30f75013e01088710546008c01282c906b221d40028007001203d4147883b1c3621943a287510f7a008443882a300460094163883510f621d40028007001203d4147883b1c3621943a8859d110216844188bfd11320c94529884f009e16f457f404f80120014003885310ea0a3c41d8757106a013c2f985ef034a13e409a887d0b2a10d428588a297fb34cc5fe4e1b8546008c01283850591378e3558de30c16218207ac0f5144b21d441a83ad10f503d669980f500120014003883510f628943f58016959b386c4274a25959a22646998009000a001c420887514a62892566cd3301ea20d45664d33804221c415182eb1a652ff60048007000a2ff4748c765113d2ff63c38a9910dd0da63b481f78b422ff207ac875059e03d41b4889881eb21d416882cf004221c441a887b0546008c01282c906b20f741ed80f503ee1e3272ac5010b42) (ReplayFast.packedGroup 6 0x8a5dbc7630f712ea614c8aec96ff0bf43c34b7d836e07aa293c52714452bd610d86a0951f00440604917874e2dfa40fc0cd103d244e00881ad1911243e0668907850e0b4a47fc29115c923ee2858bea91ef103c22748f38a1e1d82477c6bf0f85012602488fa91bf1d8c3c2482d8ed60aca20ec66f0d562e7a159c36d050e0aaa0b7c431195d021e38786a0810b004409c40498566245c02480850fc2305c2b88912810b021402482b3122e1da460b85710ade244c47b876f010d02263ec816f0a55021e6238784810b152460b40838ed20dc4035c5a90f7901a63b485a7083a146a033c79f0fb1012e1718d6d05cd012615989170092012c3f089128097012447f88df0566245c0448085009617d42de87e30fca243c47984ff0a9e389c5db404d8cea1e52024c8ff0566245c0448087010a1de43cf8049121e019c2fa85bd0faa1b7c39c867f0099019e025804d982e23fc29185751226012448782b3122e1e7c3bc88df0a9e1da404380850fee2a3c3c288f305d619741ff8cad074a1b7c51f40498566245c47f88df0a9e1da40248b7d1225012638982b3122e1e7c47f8779182e237c3b48089010e0214025856d0bea16f402488f3009a0c8c5f6404d8ef213fc2a78bb700d601a40338e33010e021418e808d17d20ffa024c7790f3e16f456489070a4601ac03385db009601a40248e33147619d4026404987ae16f43bc852300922bd4477404980d6019c2ed808300d2012414987610a2614445d4858b017a20b42268c0b058e1e4418c8657184b0f4c0da835698170a4c0348067035e06b41ab8a5707a52f1e2888760977f0bdc14388e6977b02c41534a298a2628a25d2c1cb05912df65de8a8e957b19bc485c039061a2af2026c083009a1aa4355890b0c56109c288849d0b222f1c5584a27883218aa47fc8ff144e3c7c4894a2791be289c2ad82b3188a245a0fbc7e103ed2d8e3d2835d0f7529763af850f1d25289e5de88de89931324267871491cf0eb45134789893a1642159c2b312261dbc78e8089010a30ac2fa85bd0d9e1b14487890b0fce2e62159cc1711f6158c47f84ff0ae2237c2b68f1d0112021461585f50b7a019c03585db171a23dc47f808300d201ac52e86c50e1a1e2477789071b0e11343ca8511080e1d8431782b3177d1e2633a8eef120d1dce41181908c430b1c0488c888b57104c22744538826114a115c22b07b5020e5be891318162df44898609120e1dc4305890b0b5617ec04480830c42197430e87850a9230c4340847f121e10a461c462196fa244c30489070ee2182c48585ab0bf6022404380830ee61e142a48c31090a120c31084290c7a1b7c3708b628ee71824483860b0ee6245c5be89130112021c034806b0cbe243c3678f248ee7183c306882d0f122e943b9875b009a01ac30584a10b36024c60088ef12161e842ce8b7d12261d8c2d5875d0112021c54187bd0f722d3448783590d52239c164861f0e7523ae09b83548f1302240428c250be230943ad806900ce01ac02685490c16183425085911aee3cac47d88df0c1a183c4168b7d1226182448387710ec616ac7968789010a020c175811301ae30bc4754f2d96fa244c3b180a51ca93cae5be8913177a2df44898609120e1dc42a487630b561e22794c10f018530963cf8b7d12261dbc2de85ab0faa18243058c24986323dc5be8c3112253c9e2a88b5896fb305c7938b7c96bb1aac5ae4f278c12241c60b88fb0a92012c04480850ac617d447f85bd17553c9638887349e470eb43ee4ef1826e16625cac2751de116ae5ca89170b56244c02587c301120214304861b120e1e4c47d85630ada15c42fa88ff11ee237c2de84ff1ddd3c862df8d769e3f158c60b45ab972a245c3f3890f0c12182c2d54f1d98561f0a78dc771189f19943c54c098b7a288a5cac5fb0112021c042806900ce01ac3cf87e10fc61f94489890f11e6313c0258c170bea15242b1856d0b7a23ec47f88f709fe1de46048e330eb20a1c5ca828705122fa44754c0989fe0c8c3ca8679181128b604e8a2c9e33047408d809101dd3c5e35487349e2b120c67f84849e271b1c211869f09c2105a788c3bf1e1e053c5064f0f862a0b12786c293052225a41ae89669e170e143abc293069d149e3c087570a4d3c264b38da913113c1e1728b3d05c53c163bb8c3c9e07004c05e4f0184361a9277cc2c70586056c77c4eff85260b0c77ec3810706016a77dc2950c1e0b1c161862d0c5e056c2608ef98486016a409c6190d2a09044098ca89def0a7c15088668497092c7454ef58f721ef435a836716c93bce192803c9de31fc438b4eef8aa62d62776c60f0c613bae289851110cd3ba6261815f00b53b9e0a6813a9dcb3b942dc8c8f157e0e1c3e24ee58f8e1f0c1c48abe9dc7283c1cb87c69dc323ac006800b001e219a76fc60d0c1e219a76ec7e10fd2268235cc6550ca610f40f38036808f011c42b86b89db702746964ed991be0034007800b10a50b3e14382ed059d3b5e04b80be96971d045a54ed592aa2d644ac4ed398ee1e0416782d103b603344954c77938631dc4c14d9788ea2d1a002c0051b2d3a960028ea490e700144394a81800a2a026d3c0051b4d373e0028dce961700145854b33800a2cca6f9c0051be537760028ddc9bef00146fb4d4f800a353a6aec0051ab901be002806e9a9b))) (q (q (ReplayFast.packedGroup 6 0xc541e2887305c94046383870510e5403e39c8731047a09fa806cad30e69402e24e8f90a0131aac5ca500782ae0692802c00f00160034451500383d237cc2a348038cda251200cc8030031400601e84829ff73fec7ffc15d01793fee05e805702aa3fea7fec39f00ae055c0af8ffb89f617c27fcc6150c2600ca7fbc65503d22c9a7fac23905013fce269844c992709fc6494ff183960b1a7f7cd2702353fb60e68ef90c613fae2b28db49f0317447c04fe989fe1de43ac4fe784b20a0252fc67114bd1bc637986f09fcb0c6c5484db381760b12407c56f052230bc06f8dab16be2c5c55c42a9871a0e2c02d41f38b2a1644097849500b5077e1b6883107b61dac1548db303e6077c40781c48c731f943cf83ad0ef618e43eb4fe38eb61a9c4678e009fc31444289884e82f717e40bd85ee9fbf1ebc3d68984844308d41104fdd8fda19b438a4fdb8f8e1f0c36a80049b1319546c486569fb327dc4e1447f807a11fa7ebc21700193f5632d86550cee11327e9c37d06f6016a7e8c677164d3f3e3e58fcd87120e1c02d4fcb86da337a7e4c3bf05c13f1e4a0830f13293f1621885bf134d2e862df8f26907f1dbc51f8a9d107d08ae117822a845b08b45d04fc3841e0d3a7e0c2eb0f0d3bfe17582c71acd3ba677486170c322102774c69f0d4a098c37e8e2c809301247744ef380923bca77cc0491df13bee0248efe9dcb01247724ea980923bea751c0491d45001602480049d4b01247524a8180922a026fbc0491d51369e0248da69b9f01246e74b0b80922c2a6f9c0491be535760248df69a9f01246a74d4d80923572678c0491a990036024800c80170124005400f8092003a569c04915a5321e0248c86991f01246474ca9809232a25a4c04919e122ee02488ba957f012455f4b3780922cda59cc049169129ce0248a7295a3012459c4a1b8092286a523c049148d28f60248a3c80b7012402d4a178092285a507c049141d28660248a188ee31dc45684fbf8cf61c0422086589f7b20d44ea4fbb80923774005800f001a00dc32c4fb98fe61d9c18289f69f6f054409d4fb58c1a183c4314fb384820b22715c049001e38aa3e0c5570f813ec61d6899c9f5f1cf439f8aaa9f5b1dac0464b0d85f22c327d5c5f30bee12ec27d4b0d8fe21d8c5864efd80923bf27d4c36912853e9e0248a0f0d413e9629f85470ad2039a716c049001e38b279ac04905ca195c79a865494171dc45054fa38fda1fbc4ce4fa18122039a67ac18719e93e7e1d683b31342347c4c74f9d8eba195c6948f9b84ce07aa791c7eb1e453e667cb85130a221e7c4324f978f3e1ea44ea4f958f3e279a7c9c7a913a53e46352869f04c608727c6c049001a002c007883a9dc701247718f8d072a323a7c7c26104393e360248ee30b72373a771c0491dc61f0a7c5c99b0fd2278276ecedd13d13e264be87e913193e1e02487e11d462592599c049166519060ed86409f0b1364207849e9f07005424c821e9f03012424a805b0b6204a42ca4f7f802603a279fc17d1e7d3df60aa81a49ef719cc32a4f798cee19527bbc12f06a93dd610986a09ee71bac4af4f5189f217c2414c1871ea1203e407882884e70dbc13983da9ee3068c2fb4f6f800e25627b6c27d08013dae2df87de9ed30124399873104fa13dc6478a730f993d9e0c180a29ecb1aa450e403d809200f27b1c59d14390b561d9828f05a9035606a806c9ec313ec2f74f5f874a1f6a7aec77b0fa93d6e3bb87d49eb308c413f4f578ac614fa7aac1e90ca9204e024849d092a04bc09b805b102601ba7a9c79f15c13d462e78e329e9f168450e4f4d8f3e1f527a5c0cd1b493d265ac895c9e8f16845cd4f459506257a7a1c951051e253a7a0c4b509413cfe04c813890e7012400588729e7b056c1d14f3b86ae06d40f64f3985e2372a79bc049001a003c00588649e6b060c51e4f3384ce3772789c0e50a8137760248ddc807f0a9401f4c078eee301a245c6170915239e17b88e6967f1dbc59f4e038cea380a5a0c2f116812e0e3bb8b82986b0a7461a470b8092053c02d47098e1201dc3854b5d8f422d72219c02f086538d63f18e3495bb0a2456e408d854a0232603c7a7180d075601681d49a731eac69c448b89163c4a473c77911cd2cfe3b28b3e9d830a247604d6f8eda35ba701ce431c0536e64458db8994b1eac65248db8fe2236a580c77b16012d063c08b4096e70c0c5b9442d8ef210b21b9c76b06e5070e18081c286cb1e941b24dbf8aaa36fa738c76d1ce1352e2718d4a9e0b1bac78248358ef220d2798c7691ca93cbe3bc8870800f1d94003486d8f5221b2796c7e5188114163b685049aa718546a94c038f56300a653c7ab194d3c0630c8f009c03097c70048f789b223da74cc1af1d31285604c8a14920718444814f2b80920034005800f109d3c96024800d0016003c44e4b27964e3c7a44cc09911313c7e024800b001e00345524ab980922ae26eec00d1bb920ce18f8832977b0db41818bbc9e3b0dfc3e34d6d87662a8a6b2c011039632225eec2ed17b932be1d681db059d32b62058426988f0a7c3b04c4583b617f46ba4c39835a195a618c7671ac930be14880df062e0b92615c0df0636012a5dac76d1769305e1488c890c4200447834c0b837e18ba011c7a500452fb605882f10555236e1ae88da97d306fc52640238ed6) (ReplayFast.packedGroup 6 0x437686e89e90fce279a89ec98f011a259289dc47508ca424289cc4b30812109a885c5412216424289bc87315b6151a89ad095062a12cc88790a70b2d44c64c789e9129a25943b7801c98ef25bc63b8940a1b70aa41644e59a23e187482d83cd07a201dc8698c5b21b61f2c2cc81511cb204e2897c24500b5449e8758992a1b7449c2de911f07a209941e68627074a436c33f86750b9a41dc898912f131e26fc4d089e712ca1db43f5808ca25f41d4897513393063eb44ac513194ae0c64887912902062ad2897d0e120ee1f62896c6ab1389436e89385bd21c20e9476e90db0b9a449a895c7650ec626fa6e8c5bd0f0a43ac6e889809d7f436475f906ea2530a4431082e4a24f447c1e8807718b6416c8698590a24b424c4c1896712fe261c891c435123d44864dc89b3134626dc76189baa23f01d462d90aaa23b26fc00389caa23713ec2fa51198eee277288bc99b1e0a266288ac7610b2a164404f9110a227076c6ba511198b61024038510f85220b1a7b9cf7312b944364bd896513962d04499510b81c6111401b510988ca4412883c02312c14416203844ca20702640745101931a008c4b150ff93c61bac4ee50fd92c21fc44a950fb8736091287cc00b002d43de43290f58fc2218a879c30f1c5943c60ed8148a1df1fbc62c50ed8f0e41ba4f9c9f312f20bb44cf49f393d627ca875cc590aae2692874c2911651439e288851300e141c6439871120e20b92872c5cf001d438e75387caa1c31eac3d38988a1bf1dbc3bb89daa1bb1f843f189e4a14f024c85350c1a0ea430286dc7d921b31dbc3bc89c89a8b35144c787af13c5435e14790d589fe3212869c5110a2601ba868c3eb0bf1433e4df8c59139543364d585571371432e83790c98ede39f2863c25b04d20aa425c8736a18b31644dc50c380ae01641cf50c193ce1fac4d050bf838e0912664c9d9129225dc4978cc9138d42f685e87630ed6258a85ec9e90ece259285dc5cd089942e63ec905d8ede1dec4bc505ba0ba005482d860f0c4e42b40068135030e165c62d84950436109c35086770d021c3a856c29f04ca42a610a81bca0eb1f8c83a505b8c3a4174856847308ea189c8548c5b2162416c00650b78f3e1eac4c750b184d2098435050a9a15242c40c3800d157209840de875f0b3205342fc50b5803a258a859c7630ed226f2858c5970252003455c8261037a1d7c2c850af8eee1dec4b950ad802a109c307862700ae12cc854d0a92157061c0bf8596a15300440068ab9027209842cc875f0379429e0a78138a0c7418c4b050a585361d82573c28915cd418e4ae895912be3b0c4aa505d802a418c24684d109b6417421350a385860b2418b8f7ca0131b8480450a193b6252c4cf89e113d209d4370909f8d561c5a84ec1190236055406050898ede42244e4509b937613fc4e35099937217f44db509793d2279c4df894d12f627743b28ebaa123142c29f5063a0c6173c848509585520c541615093930613fc4c0509180ea0054008908fa116165a2c9c0150022142c2c9813900ae109c846c47508ca14fa845c13900ae0534213847508e617c2844c76f0efa276a842c4311705420e3cf87a713c541c61f487369dbb40f476e506f93c23c144ed4e219c422782831d0710cfe173c83150678ec63562831d071002a1a0421384b300ae19cc313860f053e01dc00883a520ce41bc2cb906306960d0436f81bd210607c41df908513d2272c4df8edd1ad2001a842d0772109421e4ed8a41136d42163cf903d0fad420e03b807505860b2405e8a9b062e0f4a840c9b113ce272c4f18ec313b9314e4e389d920f6314a83fc9d916ee277a83ec9b1139627747778932a0f7276421889aca0f307c40de50778eee327a83ac7e5133941c62e7905f20e141ce23985eea0e341bc313860f053e0054213906309663c042cb87090696192c0de506f8c1e0a7c65c506d8b9e1642835c615188d41a683487810efe270a834c96f0efa25ca833d067091a3f3a833c59706821f2a832c43117c5418e313860f053e005421384b30972165c272834b08a2418632681bca0bf11cc82ec4750bdd416e2e881790be111c62388de98972109a481cde90dca1b8c481884ea0b30bac17982e51dc1415e3f187d4a0ab04bc0ad8354a0a71f843ec505180b612546784f779dfa3dda827c18302fa0d5a826c17d013203ba16ac77b05a9412e4ee85a11399412602b805907413ae6693811c8f1314443c4463d8ede1b842fe865f0c792ce675c8b38989f1dbc1858c4ea08f1d6c30485430a82137c2d546ef83b21bbc31f5045897212fc2fc5043878a0ffa820c73704ae3d6281fc35905521ef481ec7e10fca267a81dcb9b0a3614044e04db380b60aa46d9413d8a16143c0a98b4f027a130c25a8f00965713e4595503995b614fa81bc761052a0a5c01b50358eba0b1a70cc6091c3140ce14b82952051048e304865a82430484091503184ca07aa817c6a914093f463048fd0a05b00d4174502b81be0c6c1734add816225f456e89a0a053112401b4ff99ff2408c01950278ab6155c49150259e66195a752cea50a8d408e224865aa04317e42e984faa03f0efc1a8501d9a4e2f4280dc4fb0bf105960b280f8a03300e407c439387262ce280bc25b0e6d3836271818704d200320c7c18f1c194056071850f0a8d404e1e38ab90522)) (q (ReplayFast.packedGroup 6 0xb0c18b80bca30326f44e489af0a9645ea762cec5055202f48bfc321058545f63f089bf22da272a8bdc9bd173627227bec98112fe3df42a589829483152c52051799e0a26da8bbd0df0f0d45d60ae815f0591456603a9158a2e72a0c4c4516f9306033448f4bcf8c4e187422d84bf0cba2d1c6cb8e7308ee119423986770d0216bc5e750fb8ece1d944ab4f7d948226025e7d0df21c212fc86e8bcf079a425c85990fb2122459475f82a9058602547be516587d617da87dd0dd212e42cc1e690df21c2424475f8ec522ca3df614a9146979f12fc87d815d00b63df484a80c1018602440d18bcea12b0a4484a4f7d8bee05e47be83d104ca098412d824507360ae405b914d837a01ba87dd0dd0e12437c25f85b100b643ec1e283c7229a1d7c2c1916ea29b0f148a651718ab61534493516f9d8a13947c68f371f5a38ca87dc5f702f206941e8910f04c2096c87d516d8eca2e6a8b5c9bf139631644f451699dfe1e1a8b3cb610489443e18b910ea29b45348a78760a2cb0a5c762516389c6003a8b0c18302fe01b414e80a2a2bf0d8c1ae8952a2bb35a4692899ea2b727744f487711299405e1349016a2b301dc1ea5151931e25ec4d089dd119625328a7c29b053a01c28a6d12f18b6002c5e2512f80ea05fc62d859a978b2f142cd505b9372345e00389c4978b054c0bf813888b7116c68b861d178a0d841c38389067e016c25986a4978b116c30e90b11a2e416c1d2912f030e44d45e286770d06108486f9150978b44bc0c38d1708b61874858905b074a44e48a784e31e6e1e7c5e29148a25f116c30e90b10c4e345c82d865d0f1228a48a6912f113e01c40198037092a44e473984750cee1a04715854521be43748abcc591145455617c8770a2a73bf4164515190ca1e7c896514f8d3e1a8c3ad834b0b3145362c885970eb60d2c3525149801638ac3b7912c978b19fc5e24d1788b61874858905b1a2e061c6a5800f001639643418681002e45243e18f36a293061c0058e2b0ede3e342de83a50f4a1fb43ec4d1788b61874858905b0cba1e2472c847508ca1a0c340912f1a2e00cc43185450ede1f0c88f4d178a26345c005512f82fe01b42898594a23f227c4328863002e228c3b4854d0fda1e1272cd1391cb2109a868c7ed1481396602c8f9088b71f0c82d862708b6434488f861d0cba396433f86750d0644e4778912f228e144400785cf2229451e857886710c2005c42090f1109d44be14c83bf0ec214447f0889d10ca218400b90091081396682d862708b6434488f83a50cba420c72c83bf20ba44b482e912f14524454288886310ca227c45187e118b144be841850b222a44b62de90710fb1445651491110b21396688f8e5907a5434603b826104b6434c62d8ef10b3201bc1a0812f084644ba72cc65d0c3a396488f83c911f6434488a86770d02108489691358016136c778512d90c6213c00b91491ad222da88ac61d053216f45e39114a1a3187414c83c90cba189c72c85bd223e434488a847508e6109477e90a30bf1445630e88fb22723bc44318071217643be3399144a1a30a645e34ef18a263bc285dc89f1146217c8a3884e9cb328a488885910a22142c44e886510c6227c45190d921dd077e0d481de88b71f0c22d4b8593c226bc4ed89c9105317f45c2445b9cb2187482d865d1052116c33f86750d0642bc6a290d1222a42e42e690bb1d7d44562de90af1a8a0e9455985490b9a42043ec87e32136314a86bd09b09fe44b286ac9e312f627746d4894ca1a3447c1ea90d3222942ee86387e3131e278c4bd89bf1396277485d8964a18f277c4e3897713b241ec5b450bb8512435285cd0b9137e1db44b250b98ed61da44ab4ebfa1723afc4ac50b998ca02344c4909312ce32144c34ebf92a2253c4af895721ae2572622d05d1d7d116e414911f07aa096c134905b074a106489a8c45217a116c86e905d0cba3afe6dd90b488b716f46a2865d0d0219cc2e6873709ce42e48a589bd135e27242a5845a988b416c72c8829226a447c1ea807718b6434c13282690c4e42ec622868708ea11cc21282a921a244da622c5bd223e20a41ea807718b6416c8698e590c4e0e9432e8681218e44dc17585cd1d7e31148a5c7e1137e272c4ee89b1228f13fc7934c4593c226bc4ed894b12f231144e44ebfa0de3afc88e51378596429c2cc50bb8c3a19dc32d8407217544d688f83d521a6187488a445b935e276c22d89c8a1eb36ec8374f099e1224e2838c5cf001e002c87a8f36905339641e2911f0c4e416c838867f0cea1a0c0f69139226a173483b91370b9e20a4007800b1f1a3cdc00b91438fc63eb289bc31d14ae305c88781031af944d633a81ed063a1a0c30e8597226a29a42b8910305ca1d7c88a51358a1644dc2b1910aa0e339641e2911f0c3a416c1d2865d226a173486c9143217a41c486e914720de1e148a4c5cf10ef003c00588772009451e2e791458e1a3c7a85ac98d216a252a838ce59226a416c2e685bd078a1a0433981ed20e213f428885131fc2228c4318f2710bd41c689c83c5223e41c414e85990272015c8728426a0e30f142e7800f1bd241c28a1c5cf202544d672c911f0c4e416c8a1875f0a22142c289913521b2218c44f8865006a00cc42c87e105ca0cdc18d8852a287187482d9114a28343ac4d18551136544fe2a8854d1345) (ReplayFast.packedGroup 6 0x3fc313861d0ebe144c45b83390936173c84748b78a26142c44f884f10c6005c42088a31dd6153417e88b686733f5c8a64133a1ba42cc07f861d0cba417c2e885cf02661d848aa8c448267144c2c491fd161903fe30e80ff23fe03fc30e833d1a1244e472c92050d4a0a6c1e78133030a165a013c49b004d05ee6f7899c81ff03fc86e86270cba11d42398677084a42cc86f817b212a44c485a84250c4e42548c4865d231e417a0bdd0df216643742fc85ef0ba217348c98291214503fe30e865d01fe05ec69886771a1243741ac90b32272109c90286a50972174443782030b2e152408f8d59131a27a44bc87a5051e0ce2698c61d1a6247fe89c84271cb21a7c35291fd00ae00448ff80750e1d34c60bd80ff21ba197421290b3055231120bdd0c302f634c28aac295052e431c8aa4d31a18634c4213515580de2c32698c0ff21ba11cc23a839b0c3a417c2fc8157073e08d435285890ec234c414b915481ff187419e80ff243619dc90f82a905220c5425982e10c961a7a90dd21b0d0d487e8248426a437437c07f90dd08ea119421290b30552462485a9131243648762e69090a4371094154865d231941b624d906ca29b1a84799914d0e1d01463af91d900a24852437c5d110dd05ee33b842681ff430c213839b0c4e187419e847508e6417c2fc85d10b9e055c1cf817b046a443c18b86a101fe3ccc17352199386288c4955217944624b290ac75f05d237749048034a42748444e489bd0a9e24c2908d17113661554492520f86da25f2586ce2b001a3cdc7928ee1161a005a906c8df1e6d455643288631082213c44e88670ec6455267dc15119f50cae195811298ef260c4b78995074e31da905c96b16b225ca850c78721422792904c75f03c60ba24fdc5fd13f5481e3af8d5521a5386e0ad8e1aa16742cc89589e8a40b44e472c91fd00193c7e1478978954b3c7c6a98aa4a407024401952018ba230128ffc1391fae138c2cb51fd8d3e098c35251fba3f61b944bb8c03131547ee4c38c0312e527ae4f58786a3f3272c4df8965151224ca8fbc0730e1d47d64c58b4d12c147ce2fa8175034947c68e387d4a3df173c00651ed858e0b2486183f10bf147ae4be83ad12cd47a60cd8cb4a3cf0c2445351e58a8602446a151e38c323f5c350413382fa04cc17481b500d947862de8ca2a3bf174482f51dd8b22474c2cc51dba14e0b227a1cc651e85476617182e10066078c4394c058b2e301409c51d78642046a8eac3b312d9027e04f8760a3a7060485351d1924e1544491445b8e06116a8e7c98d180625e28e6c5d70bb2150c61a88731c8e350a4f5c9eb13e6253a8d2c98f076625ea8b1c98f07522682897c98d133e0ea48374bc593120ea44cd445b84f61cda19ec45b097e2f148d28511081210348b1912f0c4e0cf28e5c9d9135a271c4bb909b086a24ba8e4c7d7238f471c37286e313ad471e4ec86eb13bd471619182c4a387173c27251a588b612fc8d2861d0c4e39ca8d2d1a50c4e2f142889163225e1034204845b097e0cf62d8805b0ec20d2419e859b21ca4706130825b04892d764de89e113ca2d744f451bf8d5626728b1c40d0812144435290b10f1e0d2c2cd818722c546f64ee91bb9556279a8dcc9e70fe626828dbc2130d4946d6272800ea3671e14431512f830e44ba8d5c76105420a7c6a151a98c3a1d828a9c29322a5469622d8bc5097e19745a3861d0c4e119423986770d02437c2d885af00b643748d8870923561d7c28985850b0615f427291b3235243c48a391a5215a0f0c00651b380b63bf48c18355041e451a8d8d0b1042646be35086a5235b126c38751ab8b5e437486f8c15217246a46dd90f0a353437486f83bf234a469e6a589e8a34b42e473e51a398b2227a8d0c18310e5467e1968400a1e3437c4f0894b13b627948788978a33b25d43558976a337286c8ccc3871719352e4f0894b13b62794804899e979f1b845ca4bc588b612fc30e8627179e42c45e28e7323312f1600a8bc51a96061c0075199979e1874858845b097e46642c18b470d3e1a9433b86810e1e439c1089194a333116c6cb8bcf0c3a42c432e8b4708ca19dc34090df230e16bc86e919b07aa060c2a290c72331466e86e90911866466685c9193a31242d4898918d98b244ca8c3c57f0d3e138c3874bc58a222f12886c2fd0ee1431e3b08d31052e01b25e2c013093a2f125e7c62708b612fc2ce83a5083219745e78187231a10848c9867f0cea349c2e685cf0b6217842d785dd001e016c130825b048a46648c3839b078a0f8c8638f190fc644328cccab505520f328c9d18d08422f3c22d91930d0e061c2e785df202e003a8cbc7e90fce26728c9d18d0842101c22d8bcf0c4e187425f865d0ce6464c8cb85af1481465e0c3857d186e0f341ea82a904c2096c12291958b62016a8c9c1870bae2ae400782690cb5464685e8784a31b2f3c22d86270c3a12fc5a38e730cee1a042d790df0cba43748c690b9231242d4898918f98b21734899518d8afa1d841488295052e451a8c5c295052e350a5e7c45b179e004c28884091789461e83b90b9227a41dc8c491872266152c4bf808d12a946264c0808d12ad461e83b8b9b226545e68bc89b8a30b2d347a2cf4512c13df655c865a948342e489890dd21b242d47be9133011a255c5208954a263437489851838592))))) (q (q (q (ReplayFast.packedGroup 6 0x48e4778870b0d0d48f67808071230548ee8e390830fa9460e34f91fd0e1d1c2e85986270526109477e9153069e2fbc097870b230602f41078a9b10c62104427801710ce3e8c75d5239852612cc77e8627069e2fbc8a981370e16084c1079110a46f44b40745235851e3afa919c1e905c103be9018f06813703bc04d868324632d1c3e1522f931e27744f38dc712f548b67d6896112ba371c4a752298862076c8ffc6e50c8547764b391218dca2c2283ec935146e253a804c939130e262c4be900913113afe17d8dca9d2f266c4ba89d71196251a5f8d1fd02ce2fc2077c09b0d0619d433f86270c3a0cf47398b4723fe03ba602c3631ce103be25c805900ae1a0c89c8b470c4e187423b8ebf23ba1d8433f86750e121a0c69384fd0a16144c60284510182470c437813900a203bc2cb85bd20fa0c9c74b507da0fa44843f189ad138e152c62951dd8d0644e423b867f0c4e187419182c723ba144c05e8afb02160ffc140825704b206f486952018ae22aca75fc05708ee19fc86090c324521d84602d0b908ee19fc33a87091a8a1a0c285851308a2470c75f922d180a4804915522d8f2221bc8ec4ebfa0ee3afa915d1d9242a0c7c76d522988ee4874164851323b9489e461897aa44b25244ce88c312ed33266648960a447232c4b6521d85920b0c19280bc88ef1d7c2cc8e511875026e04d85af013611dc33b8b4688ef026c23b921d21b911de04d8477243b1a045a35205918625e223bc09b097e167423b89db13ca1b944f4898d21be189c85990b5150a267c84a883aa3f71d7c8c54477813611dc5a3516d8f3e1ef223bcd97097e167431384190cba11dc232921d22d947b63cf87bd22be2544796897ca2db42cc86f90cf231a475c8e882a9212a45b46ac9211016e0c841618295034601b478c516d8552436c1658295052e0c84451889f242645b28f0c98118b2260a8ebc787061e42828e8c99318b226528c6d18d2311473614e806ea373457c9078950a2ff2a144cf516981b621ca7d1cfa32371453e3de87b919021aac4c58a851339429e49c898713163aec4b350a19282316449f508b975a267a77fc76712a2254c7b98bac99a3142c2e6859081371f0c04d4b698dca2eb2586d0df13d5164e3d58e6b02f61f52091c08d013f2eb44a9409b8246026c3398681161a027c313865d0b2642cc89c842700ae142c86f85cd0b2e429c79f8c3b155e151c2a4842919a227844ed8b6912f1334677f878a8b27197404f809b0ce6048c3408def084e12e42c98cd121be42cc6dd8def93c2252c4ed8dd19b5225e22c9c09b0d0219cc21384b90b26334676e914b0b7a344a2c9c65d013e026c340867321be048c859842709722c3419e85931a2616f42e790a104f61e1c1758cd11ab5164e21391391a8a189c32e90c31ba237bc2cb85132115048e04d86730d022c3419e81230b9a164a846c2911f8336ac60b4593884e015c89c850b0b26165c79f8c3b0a8e0ba4227807703d90406170810105d108268e882090aaa2692091c09b0d02109c25c9139216619cc86f8b0d013e3514313861d067a19740919049211a344c2de85cf1f82452c4c689e113b626f44e48963051244de2fe8b929f8342cc86f8fc1214b26344a5906f007e258a7e0d0a104f63f041fc50a1801a002c85d508da166437c32e8edd1cfa44ba82fc7d920be2f12091c123214e165c2e790a11dba4232850c291062a425c13d87371e66355490182e6a12f377443982e6a11b42cc86f8d451ba244ba82fc6eb2299048e148910f0aea47b204dcb0d013e048c04d4faf8a82137c2274def9f8244da6aec5cd0b2e17bc2b291f28137026c86e898d13c227946e489788137417486e809b0b7a34e669c8def1311026e32e862721ba417404d842700ae44e48598597214e30ec8b440ed8ec6279c4ee91a51f5d026e04d850b0b9a423204dc65d21ba19dc85990f1084a41746a286271aba3afc154905f01de03b404d917ea0bf19dc86e8d452166425c82e8ebf08ee11d482f81a323ad417e32e921320cd357682f905d1a8a43748f04123961a027c19e812321421a1c285861d067a357407190a5006535768fd8d5d228a453c17450a18a164374313865d08ea119433b8425211a473485990df05d6428484a9204a143437c85990dd2141477e28992148247027c19e861d0c4e2c348ef8122a443262c0468960a43f2624046895ea437026401952058f0e42d2091c4270972015c89c8687240a3cfc2cb85cf221245140f48123240e1662902d1fb228a173c8a785ef0bea0b8c0888574a3f70f3c0f4806f053a0ba28efc09f08ea11cc33b90d921ba35142f791938b7a47c28c7d0b321b243748c951558f1a2e1253cc50b14f145364c383a913312c3604f8b0ca25b06140be8596961b01d462d91df161a109a851c35919bd423e8fd87d49cb317442cb4def9732262a698d0410d41027e04f86810c3a44e42138e590d3e1a9425c86fd10de3f5a04fc61d013e19dc6849139084e4814586c4b910dd22de41d898c90df17442cb81750be9027e30e809f23fd20ee61f8978867328542a341678936059a099c20d01ff09dc122409f826642cc239847501fe437430e865d10de0ce404f876110760a5c622483ba1664374622905d052a42dc41d806f10ce0ecc896409f8c3a165404f908a867304cc239847510de) (q (ReplayFast.packedGroup 6 0x394477488631b6e21627e7d0d124960d84083861d02ce3224138809b02060cf432e8fcea497187464490d104e2041c04d8103067a197486f9249096616340878fcd15da42f41cec2a105320e72924c599068e1a927e7d1830b1a3f3c087c29f021d49160c280a29913026c868810703e6084c30e86a10c4e040c64490bd145209c419e9245069e091414f82990e4e218c427884110ce3aec00b5245a1a2026c0838a3315d948fe4a286eb128d48e61a791b3842a47ba868c1070136187462390d0a34f16442ca84b3025e016a88fc975075a266a884ce7d234d4346083809b02060cf432e91151b9a3bc4728886310b201bc3b390730ede1e1c3e19070a0e700cc01a82eb05e60b9c4334fcfa17a3f3a644c107013632240f94fcf9f9e418615087609f9f4374431885910821dbc6db427184e2041c04d8fcf20b30a7c5764fcf8f86041c138809b0c222fac33981030cba437485e905d15da0a841ce4fb189be138c32d4f9f853e185485481e5001932261c387ca8e17083c0de42718cee026c083861d0ce644e47788761053e09c21cecdbb10c5041e08386750a26142c3af875b01360cf432e868322720e74780869f006a217c0198fe11146210436f82e908621df46288eea873b1f0c3ad81070c4e39cc25c805900ae142c33a868308a244e433f809b02060cf420c865d0e160e7240fc28719091f063f189d88e171c24841850b20ee142c3af84fd0eb639648e1800d215248ac10a81d1199a0d5c1d1858b0bea17bc0d185490e1625544ae89591236207c4a7470b8e1626e44e28d6f12591c2e85c9249050e1d6484c85fd138635bc495439d8a26142c42f8fe11146005c709886084e301bc038806d2289041e28981030e1611d408386730f8642f41388863113e217c43280170ede1fb43e04271820e1f0c339809b0e1611d489c8e59084e129423885490c4e144c3af8103067a19742bb8f012212437484184c70b9e32241a782031f3e225c488894b137a27a45ae89e513c216a437186ab04e21a3c1ce86929f3f437428590d9232128e67d88976820f026c38584752272142c72c85490a261d7c081865d211228e485e810710c6216401a803300de01c47cf41078136040c313870b08ea11c489c850b14723964213805900ae1d7c3ad833d1e021a1c9258d131dba19742a4850b217a42242ba875f074633342fa810705d2494a6aec999075a25ca684c9a913222db44b5470b8a26142c32e870b0ce619dc3e18d0910c6227c42f88651146005c3b7854b21a13426081870b0f8642f433b84270972015c89c86730a26142c3af809b0832197478090d921ba39646ae91090b9e17c40d192130f0a26f44e48963151224c21cec60307393226644875f0eb6165c272834720c132263af875b0c96138c0de83470b2d1c2e31385130a161d7c081809b0cba42243859139191242f472c8d0910c6227c42c803510be00cc03780711146152c7cfd0590f15342604d91391cb2109c25c805900ae142c3af875b02060cf43438d090746492c6894d098ebe0d442c585ee99131c2c04d8a399dca1a1a385c09b084a3f3c340850b2112144c32e911f0ebe026c19e90730b9e17442c58a3900190446107805a821f086c1ab410b852646a2081c09b067a040c25f8b471dfa19dc341868117de04dc2d7870a82070cf404d92390526197456b8ef11f3e11d423884270c3a189c02b8e931972040c33a8673216615d472c810f21ba042c420801710ca227443082750dc6427a085c293021617d42e792448217042c0888ff0821f3bc46848f0110c61dbc7d1923e82073e7c313809b067a48e4778829302061e442b88c8882070cf404d923919a23bc47cf8475084e015c3138e930c3a11c42a48ad70cba42cc844868724a23b748d9829319a215d40878ad71cb2492c081410f8592043c161524b8b9e492a081ccd10aea39642a482930b2e0d1c0de925500ee07c4887831702060b8a92acedd211242cc91592538f0a41ba928cad7216639647788e931e0201c476e923ea48b0a4c30a9244964727a44a68b231341492e00690a91aaa096439b522b801a078c85451578b160d5a896d157113d396609a8e58a17726dc2a689c29f3f026c19e92391de20a4c30e8627217619fc33a86831ce6015c02c84b9243a0d6468f8ef115ae0a4c668923d218244b45f58599068e48ac7cf924ea4571974925512d99a2114438491c31a3e430477882932456493c8968f9fa48e0eb47cf8769132544b65438319225a4762927d1c7210641dc3eb524792da1da44bd522b99a2114438491c306b2347c77882930bde17442c5922b06ae491c0e890a9249b434c10f524ba48e07440de9146a48f19748e3908320ee43049239249187a3ec466f8f9ea49325cc0a48976a48f26ac4eb89c512ea49062188cf6a177189c04d833d24723bc456b8293216642ec33b842700ae12e47498d5ca40f142c61951098a16189c30e9109240d35763138dd921ba187404d8ef10cba35742f7886f21b2173c884923f240e1d82854d0a90019481e5529207228948fe8fe9240a177026c149833d247248fc7788681084e12e430e8cd10bde16f42e785d121764916006821506ae162c3b050bba176218a921c9a90aa2270a837c979133e0eb483752419c5a3c945918e2a9d270a4c1bc8a9b1d2548fe04d8ad7067a) (ReplayFast.packedGroup 6 0x374407f9199026a0d1403651999c5600348d19004a2fb042c34351558bd60ff26e8c7bd0f723d148da836d237d042e33f89eb020e12fc3409139084e14442cd815300b6042c8cc8107097e1a0489c89eb084e14442cd81530c3a016c8db90df0b3a0cf420c865d1ba23b7413e8fd322ce23ec63f921322fa2e126e8c107097e1a0489c89eb084e14442cd81530c3a016c8db90b30b3a0cf432e915511f6459c86a90df1ba22664796895c9ba336ec4a58dd113c1499e49f81db12d946d64af8f2d1335459e13e8fd307fa0fe40d1832ca2ab42cc30e86812272041c25f89eb084e14442cd815300b646dc86f8627067a19748b5915522ce1b7c92d91b513b631644db525b939235a43c389c8a36b46d467589af18b2268a8dad0c513c1459e84190b3020e12fc4f585110b36054c02d8135080e16748da925b001e082c8b3525b89e6470a8dac72f04f246d28aac4bf00b61a0486f865d04fa3f4c1fe83f903460bac9099154a1cb454c149823321c9495e4a28d5d1da53ba68db82130b0e126c1a28c1f1dd20d4a925c037006615128bdc59b068a307c1509110a1c709f47e9824493d727ac33a89eb21c6041c25f867f067a18743138e73002a15fc2d785dd0b62173c2f092752182016c8c1870922f5438e2e690e2a47326ec4b0876d244146a67e983529dab3b544ae519b8efa33aa871c1070b5e27ac33a861d21c6041c2bf85bd0b9e460c938517b84ee29a41fe81ef046a09aa871c67f13d540fe4bf893d135225ac461899093d7041c2d789ea9d4f098c91c4dd584be375270ccc371c3128ce4d48557136d27ae32e81070b3a173486c903f21ba12fc2d8805b0bc228cc93a90b31d4e0cf42108b5d13d629048eb91d104ee0aa41fe49eb820e167481f90dd1d4e17345198b5d21b212fc2d8805b24ea42cc2c0833d0cba307c105835324ce0e0414c89eaa07f28cc93a81070bbe12fc2d8805b04f21cdc38182631d4e420c2e690d90bc242cc2de859d067a1974313824521c6495c92d916b207e0e6a871c107097e16c402d8a3324ea09e42ef87370c4e1b7c75390830b9a43642e880150b7a492c3ea4ea794661034083857f23fa49d2644c78722f528ce083833d0136040c8cd84bf0afa197421391a90d0219dc150829f21ba32221a2c29f041e0d5a083c10700261444204840d068a28cc2c84d3799f61e442f943458f9616647288761068a3a9a519d26b21c6041c204840d04e228cc19e927500ee102428880130842108c27d9279218234dc2cc52798b9a16f433a8d4524d9499619182c29a6f34dc932814d0f2217e293bc4e30e1949d62e785d1001d49c6841926ca4d7041c20485110b3204bc72890e30b9e003c938926aa4e726ec4e389771c9224ba938d267218149be1498379064649a2935c1070a22102472885cf001e10341388599025e438c93385110b9a1034935526da0ee47c2935d0830b7a2fac6509248a4d30d3c12b83f8a4cf189c21180ff9fa603fc02d526599f634da931c8af139549868ed89a50ab2249a8edc54b0a9e248a871c67f1467041c20485111466164282fcea723b528ce08384090a22004c519905f0b3239448715257884219cc8a5d14b24a1417e82f90dd1466041c204851100260cf42cc8e511a6e3a9c0a692571db9497e4de84ff1391497617e896ca4b7437c2e785d1001e09ec859925707fe0aa4175878721be429292cd0df21661e1282fc107081228cc2068271067a417a92bc5cf07fa09ec007505f881214442de865d0842417c3438cd121b2463c61b8d38a0bf004c20485110b3234dc0a68e511d4e19cc2e7800f24aa437c6a285bd20be1f5292ac27b07f9494e8cb89e50fd6267a928c9db135e26f445789c8946728cc083840d081214442cc90d10f9528ce08384090a2216640978e5114660054313842300b6492e76e90711fa603fa6eac259048928ce0838409081a09c42888599025e39445198dd4a1cb3bf41a74dd5881a144419e865d08462fac02d8dd505263bf4872834e9bab41742de924b1baa2782925d05d216636ea924c7d91f862e6451c5245937631644e340ff841603fa91cc25f0cb5469e4bc83ad133d439610590e4a1ef15444ca50d1868a1d82519c107081214442cc8e51146541ce26a84e30e6d3f0e4cd8aff12e928ce09785110c4e108c02d85cf001e082c13c90d1048909c62888e5102ce47f40074107820e026c839827121ee16442ca9115234e28cc62d8347146208fc03b861d1f8544d685791f0a1ef026c083827120e637342cc90d1868a46a283cc975138a39244964fc397d641e2138d07304e2041c04d833d21a244548d3829f1f8543466e68e5121a20a7c91c50d19b9a3bc44308ef10cba187433a884f10822fac6d48866a0e741cc13881070c3a19d4341913917e141ce33f8271867a026c08390d104e241cc30e87c324923b742598fd2a0e732fc3e69073145243da839ccbf20e63bc4728806f20e141ce65f858d06a20d4c150821900da41c265fc29f197d3f3e924858d021e059c77483570426086402d815b1912491489a4c89a1be42f44318c8910b13ba61508343010f01bc043439da17a437c1ce9182991341cc3c342718c4e187464490d104e2041c04d8103067a197492583611f9e3ba414f821b199a06f2774d0bd21be3ba41cec58d073a0d42774d0bd1de2))) (q (q (ReplayFast.packedGroup 6 0x36ca644c60b1ba22e1486f8a6d1426174485e800d001638cc8388db710810cae07f860b1ba22e143408107191238ac19582930c62072c8264b6d83063aca195c60b170a37447158631026a182c0df88c714261a9477b8495039e016c14f810f20aa413c1e583c302f20cac5b64ef7847e07241aa82a110c538ae0058e2a991303fc3058681020e19746448631039a072c77b87e11afe28a43c488649def0a4c3058dd1170a437c77b904d1c324052826caed0a22144c03650158c1637445c2920c9def142c774cd7f03e53ace0ae80a2991303fc34090df19123b743f08f87129a26c474dc309137e297e2ab8a5e991342f407f868121be19746448c709c330034007800b200a154442f4dd585323bda644c60b0d02041c644854914da142c5c28a13089e14fa6e8c6ff1d35334e8588cd29aff16b48ca4c898cba464260cc5651ee12e1624d86fd0d3d03fe07f868121be197460c8b850b7a452c6444ce787824952644d0df216645043c24c7fa17a452c9288c718f0a42843c390eb0612255a60cc5cd01fd1e363c2878d0ec625341898932948340545204b23892e003a520c3450a8d1e2e2cd84b51dfa0d265f7835504c2087a07fc6810cba0d24514878b1dba290468984f709e6317c097805b183203fa53cc7e121a91e2e1a48a2921661a0432e8a791646344c27b84f318be04bc02d878b183307347494b2394f20d2451486810cba142c2ca812f164631c41498c191d2531c666888f70a16151c29f80c50a9249644de894b135e258c4988c27860e00e46734b6d937a252c4b1897912622d76177828717692c8e2b28d7e94f30d2451490b30d02437c083865d148227ac1498a7915bf3ed43b086310a22072c4314a798f0a475c89349eba166437c32e8a7913d6272253cc65d216639f2520c3490a16165409a868119a223dc51485470a7e0d142b288fb01cd1dc64ee894d13d2268430ec30f0ee10d2e11f83a286931a04083865d0b5a16c402d861d1dba0d2407f81cd1d260d2c09b8a0c81ff3b7407f83bf22961f3c53c87e113ba278c4d8897b1482272a53cc9db135e27844e48979148317f4638434ba1c618c41a5875b0c1a166c25084dd09e6049230ec5ad0b62016c85986810cba18741a4878b0526073477d8a9b1d2615d409b8c01183e13cc8b2478ba1be03fc1d283bf21e903fe13e8fd322ce0ff414c8c7f0336307c1a79103041e08cc07f82e8869316b42d8805b0a160d2414981cd21b63a4c09b8c0101223acc2cd43498a1616b42d8805b0d021e2c29f8aaf11ee166c09b834511f61d841a491668f1716b42d8805b04fa3f4c3c585e90aca0efc8cf461da166437c32e8b230cba041c34085ad0b62016c30e8a412166437c77e8293039a3bec164863105d61834307920301fe29e41d290ec94f30a4c86f8bef05d204dc83788a3113e15344fa4a41a166437c92d89eba1be27ac73e89db086226ba30ec6810b5a16c402d850b0c3a3bf414981cd0ec20b24306860f2406151c47b8adf006d187632e90b32106187421489eba1be39f419e461d8a1616b42d8805b020e14fc2a385e70aca18740c1901707a6038c1a288fa8c3b18743ae82990c62285446388b3847e0d4a30ec3310b3a307c09b8587142a0b841a2841700662d8466643458c1a183c019433d93b62e0c4f04107813619d408341398a22003c09a859a820f041c2d7809b0ce6437433b86270c3a27ac08384bf0b3a0cf420c865d216644e42138013002a1444203859b02a6016c1a28f3f027201d4039817514f243648b588b3142608d41188c2707ee0bac520832124263222520d0d9231a42d2459c70d1c3229021a2c05b0a22166c00990b321ba2fac8db813520ba0d145ae8d971d2636ea1a2c53f0aca22ca141c9b718b2270a111c99f06da258a04dc1070b5e026a07fcdd503d9026e08384bf13d6189c07f809b0a2210242038421068a19fc7ab8015002618742ce833d0cba166c0a98f3f0272016c03a807302ea460c0f6822305063eac3c883fb04760ffa141d0e121820a0c122839b14ae43548a7924f0ed234ec4c04345820e16bc1a2478f9312261c4be8b6d12cd0cae693832a8f1716c42f4816b00b51c9e4a089c3138a25bc0ed8c7c868b03fc04d84210d0e437c07f809b081214444f5859b0026041c0a9813902ea12fc02d90b30842101c00a86270c3a167419e865d0f161e3c5098727046a0ff476e834522d6309e6cb917f13191e2e86f859b02a604e40ba8073097e016c859859d0832088c1a28dd104fa0ffc12282eb05524604613831b24261e2a6e8d0df21663b748978d97a3ae47421a2c1531e7e151a085c75f0b0a307a081c76f13b61dfc4bc40ff8216189c30e89eb020e12fc19e81030d0639cc89c80130a22101c5f5859b02a604d402d91b708ca16bc0a9801301821c24693865d1eae41341a28fd301fe003c27284e70bce17ac08a83fd239609b484087e3238e1c72232cefd052648721a2d0b90b3a420486090831ba1040e08385af21be042c4f58107097e0cf432e90dd0206016c097815f1d9a0d443af829f0542166c888849d093608646cb8d4300da4662081c10b0c3a27ac083833d22fa119423984211dd21c2408184e50b06161c8bd4103867a041c30e810b22fa108477490830206015486e90b321be189c4f584bf0b3a1974600913b22d6) (ReplayFast.packedGroup 6 0xbf44b3409b8c46026a19ec65d00a21a0461390df067a15fa63fcceb1391309e85e90df184e352c4f44c27a17a437c85290bd21be2dfc6138955126a229c3c283130aa2246c0048958984f42f45bf90df114e1e14184830b127a24642a8800912812dfe86f8dba867b0cf44f4894d13623a6c4b2433d8fc2276c4f0894b135e258c4de86eb067a33ac21489c90a161734004853f0a8e24c42a480c5184d207e058830701f11cae49e8557127d15fe53c8dee80a3437c32e80270d52189439590dd00a21b1c6d386c9025e207c85e857f13d639f44ed89e513d2252c4cf8b0d84ea38d24f5cfd31f9d207e09782931dfa45d41aa861b0d3216f440f457f804e01446d386c90d8e1cac85e812f21ba1aa486f857f13d2258c7b189eb1fa6186c2de881f0d32126c8d48d35078238aa4f5ca3b133d15fe09790dd21be19745868fd31afe186c2de881f0d32126c8d483551a6a0e941e0829f0afd207e2cc875f06aa0d4410d83a51f321f6230dc1f30b2e1d7c34c835489cb08dc7ca879f13ba25ec4d086e51e4508de3ec87d514721b946ae40518e56009c31280510c361a1c11b8057096e130c25e8ef11d26420c86e90df232627aa11bc6dd1dfa454c77d8055046e0c5c272461b80a21cac01386250c46186c32e901f16fe207c8784b7f96fe1b7402b84b709863bc47494b7f86f20a4c02c8055046e27fc1958ec4903f420c86e90df103e1b7402b84b7098612f44f585bd249127ae4f58596903f0a4c86e90df00b23fb417590b30f0d139619580bc88db471c51f4051804e188c80f8c7f0cba186c395881f05320efc4ff86dd098612dc25e88fb0e12420c86e90df23263bc41df85970b2204d4288805109ca11b42f749ff86f608dc1a7481f8e12420c86e90df16fe471c4ff86dd096e130c40f91930b21207e85e84fd1b76276c4f08963103e25e24ffd0bd00b20dec11e823706560d3c8d4875f053e04d44ff81ef1dee09ac715501f8e561a1a63fc72b18fd3ed61d291c8961b42f486e8b0c98ff42f486e90df0cba44224f5c5ef0ade47ca395c0270c4a186c35e86810da61b44569872b025e27ac7e98fb518fe0a4c506834919ea0f048f74fcf8532407a63fc5bd21be19742e68c7e9f6b04bc6bf85950a16344a4f5c12f0cba27ac7da82931dfa0d2467a91b306a93ed62de8fb511f6437c63f4fb5a17a3b7486f8fb51cfa469a4f5c72b13d60a4c8a9917502aa17d27dad0bd1dba432a75dc1570be927ae76e812f1afe165428589ea9c4b10d476c4db7936210c44e54b6d870e286a588c3a51879009e01388eb8b5e1f0a2c6c3cb07920032195c2a111d503fe56b81cd1435009e083865d01fe0cac3058db716da009a1cec51115bd009e5888027230612542c6849d10c60a84712839d1dfa0d42712d0b1030e38aa6dbc60b053e3c0410d878b092a126c35081c900b61c3c09790b1021d2c4658885110a26218a588cadf1622218a5b6c32b0c1603fc86e90df020e19745b682930c62072c8268aec96db0cac30580ff0cba2db4013839d074a42c40c3800d0aff3cdc3cf9148873b009c8c1849d0b1a16242bf849521ba043c7e7839c96db42f4195860b01fe437486f865d0f0e38942888513247a126c2c78b6d1b6d389685e80ff21ba437c32e87870656182c0838adf162238946db81c91dd136de42c830910812db610d810f0d4242c43874b11854204dc6448a290b3646c485884950936016c5b6800a95bf127420b869f09c2460a3c5cf01043606f424d86a104ce1c3a195d08301fe437486f832b15be464c14991c71f6a187c307860d0eb644ac58882eb15d23bec02c878b00e201b403790f311392b7e07f908321ba437c8c9832b020e18c40e581cd0526420c07f90dd1d7627944f489e10d5636dc2898ade9b6f27a43c588631b6e42cc2ce87b89d77471c84190dd21be345475d504d8a22142c289912c8f170a4c09b878b14513aee0e5829321ba413428885131fc2210400b8033006a42cc1748ebb1dd54136895868703960a4c64489ff039a43746bf85950b2204bc09a805b09222104427806f002e087c75d834f10ce0af484b50158876105a7dacfb51a2a322270cc5111b6f16542c8812f0922016a459c9e317c6279a195d0bd01fe420c86e90df16fe0cac3ae88b323263222459c8b31f69322609b8a29183e35fa459c60f0c1a1d741a28017109e00d442082e91d763b7a195c0ff065616f486e90df24750cae07f8b7f020e0cac09a8631118e22cc14f835696ff471c84190dd21be3452195ce190cba041c07f86871912073c14f88c7069e0d5c0a8834b00b6073c0d688c70d0e1c245bf800d04d60fcc1954d4b929a36dc4b2432b9afe0caa5bfc10716fd322646390bd238e420c38490dd21be016411c823f03923bdc4f48d4b191246a41a781370ebe0a6443189ff03de09ac0074ef79a2a0d3c14c8dba93ff27fc0384e19820e18c20a4c1d1029132261df90f096ff13b42468d7f09890cae2fa84790be503fe07f860b1ba22e14083832b16fe38ac09a8187021e32241498bef183e3862644c1870c6222ce46388b3039d2dfe19580ff0c161a04083865d19120a4c31881cd03962dfc67a8e1987063bf482884950e4a13142be876096ff182c6e88b8521be3cdc007800b20e21d8c4208b7f1c321e125bfc60b11f62dfc7704eb38642)) (q (ReplayFast.packedGroup 6 0xd4285fc091038e3c1a5cbc591172e165a23fc5e3034611fa853cfd307820ff2852c011017942463d58c5ca1170d6c18283daa0e3260c14489589d0f3a1c4a8506f810201ec47e843108bd38a67e98e28a0ab0a4417050518dbe2eb2826c95f06c6262281ac0710941409e813800ca017005430b900aa04f1bfc8f1501f834610027f6c617093a233a75dc987150a266230dc12f1afe3aec30d4f99892a3c027b3c15d00b532261508c891ece002a7c7cf77092a1a927c3c617093a2e146e881389eef0a4c7bb805a9ec71d6c2c191b690b704dc1508c8910b60d5c2ec82190015353630c829f1a993bfe7808cbf092a3f4a77bc2a1191121461d788509d8b0f2c1e48e2a9d37084485f4e9385263bf47144e8180fa01fc1ef4e2d801638b273ec2a907f538a61a8834f025e36ea6f7c315052210fc21d9013186a476246bc61711ad36ee109805a9b2f16b42624d4b8b5e23ba035c37500d52146041885098e303142a24adf8b5e3f6a53cc1a3165522de1bf87cc90d305d4431c14d034920ee27c85610bdd1f26071843b006d1e16813886912491cae80982e2862313dc02d428392fe155c4c0416f861e0c4448c402790761f22004c009004e2cdc0b79252804f002486f8283004e1cac3c289db13ca1b94751908b13191e1604d80090e561b143058631004e197475187848f93073450d83608f0b1b143e48785107708fc362860b0396001424a8f908f0b43ec864472b80122cdc3958027131a0a0c8e390df21151cae3c2800910761cac1488315071e0b0c31281cd14361f2a395c0270506437c41d8785238e1cac3b2878793022eb44c9472b8cba1e1c175872b1b2d20ee01380090cba2cdc86f8eff1cf91e1614191c7004e22dc14191c7004e002459b87848f1f262c61f89768f0b437c652878e804f00240138a8107122e3231ec0750ba2317a265c94712ea230c4cd4283801205be36788ea81db16a42d38b6480a3182c24e8adf0f12166c0a98da6801303b4141860b001205bc86e89e921be01444c68fad12c60a444ed89e50dca42dc3eb8bad074a267c18a8b13067a0b82141c16f001227a40768051216e437486f90b3131a3eb44b1894b0d0e27944f086ab13b61b9432e8b95133e0c5439589c908aa27944f086ab13b61b9448888d523e23abc70a85c9100226f442287151d7a132a076c00913b605bc4f286e500a2263486e883a801344ac431800901da0a4402890b702de437404d90df0cba1e143c382eb0e56484486782830c162c4c077863d039a072c8588f8f1f2246b4350463d8c160e74077833d03960b9c292c0d700650a0e141846d23e249141db83b50f0a15dc53c86ab09922dfc292863c96ff23f4460881a94f343144e240ef852218c4163860d0c1e03ba431c051131e1d8c076800902de437486f865d0f0e0bac39591e081db05bc86e805101da002402890b702de437486f865d14f2218c8534b138c4a1b1c77c48638cba1e1c6ad82eb0f0a218c5bf82fd16261b944a248638136152432e8577187e28fc3ea8ca5115a23a44b683b5076e3164431896f098e31c431286c71b4e0aa405d82ca98e3142c305839d0c62460c8c581cd092a36ca5bfc9770dca25ca589c949221a276253cc57721aa429c3c291c723e211b461f83b5076e22b44748977233a25b426488638a9a206a19ec87b14f2078c8d7400980a205bc00441f58a1642442a088f70b22166c2d88f3e801342f486e90df0cba48845bf81f5011a257449a918f0012188c4fb41f5a442261c49c8951061227da0b7c33d0d7a182c028809b02de18c40e681cb1f2212740fa8b1310c515fe17d82d283eb026c0b7833d0d7a182c31881cd00a2072c7c8849500b642cc24e90df0cba07d4903857f2142072c30581cd0d7a3e4424a849d00b615fc148917705d60c3c1898c710a2631fe3058c3298e322746d988528aff0a4476e87e1062a0aa443280b9058907d67c8849d21be19740fa84a90afe28bc4208b138a262eea517c3b305fa3a022bfcfe11776213a254ceeb1776219a0fac98f0afe229a0b7c051216e0cf435e860b0d02349c04d90df0cba42f425489db13d2252c4d78963131a0d8c1448c7f1dba352c58989c91b7628bc1838931034631c4175843102de190c06281f51c52044a589c963162626326ddc54b13792c4e1448b13129500ee40088450075352e86f898d12c6252c4ed897903b60ecc1778aa298ff258c4c6894b0c16437c01f87d718e31b7c53686a0945f28bc5264b13801224c473889bc89530cf434090df0cba12a476e8f870fc225344d88309149e155c4df44a9a17a437c2548c7094f306d443d44a9a17a12a44a689650612456a254c4a921be002453c893512320c2c5894a79914e188e1848313123512a685e8b7e867b437c19e862314f23b7201dc45d08be12a401d4a798d02197463f89dd13d2278c4d886eb14f20c546a54c7f8d0219743f089db13c226bc3758def062a1cac63f4c278b921f7a311c33d00a21a0486f865d0c4627744f189b121aa1bac6138d4b8e5633ac4e54c27862a458c7824623867a014434090df0cba188c61389db13c226bc4c686eb18fe276c4f086eb0e560c548454c278d0219743b188a70f0a0bac8a0872b8522142c619860d0c1e187c07790348c4737bc83388a70c460bf4395462392d6155c4b6457f9272) (ReplayFast.packedGroup 6 0x2f7287cc7590bfa132a863c1cb1489428e89c9009a3fa3a643524be997d229127fec1db03fd381e0df8e069b1f15c46c74ffb86321e52784c2891d7f1e943ac4eb986ba3a5e144859e9b4b0a247384d7b85f60b426b2c953132a2e8c49048e7851e239a05ec23f00b5024e049814f017935161448b729a5f22bc4d84c9f9746247a5cbc4c309761cea5a5d1851315014602885af171a16cc3e186c5150221be0a8815718be165c26885f48e4f038c78345b593461db44aa44a9971a16cc002433d971a16bc2da8a73146a12f44378b9683eb16bc5c687c3000a12dc25e886f228103be3f88bc280a303bc028895d240a03bc4ee87c1130e002434191ef193e3eb2028d20501de27743e089870f4a2764004865d00a2275c8e386ab128a2e544cc81f5187e25ca0fad201136e39fc19187690522359478381f50122428c1624051a40a03bc4c38009067a25cc14783b301361a0c0288945138612a475c8ebf12550cf6902927900110ab6834872682470bbc183891c81df03bc004868323dd03be83b80090d06349c07792050cba42e4091898f13ce26fc4d889cb12ca44f4144843109fe43045f189e3055a25ec5778c9112650ab64b2894d01362a6418e8933067a39c43648da706b234ba091c0ef217241dc00486831a4e481432e82ad16962bbc860923922661b940918fad1272259c4bf8c5583b649025a5d077169631548a1912312fd31564a88c058fc648b2577c57103460c9c7d580751e310ab690280ef001242e404d82ad15dd2d2e602896095df1a0c85c90770cba430491c913302463154804893912fe25f4372860b06020db45778b950d5218c40df8b4a98ab43041ced0771f59048e0918950855b002454c839d180a1f8c3418a99180a29a42a4831d20ee026c32e9189226613fc62a8fad127225fc48f843101620c1c7388be3055a0d644c481bf067a376c6d38d2f83420fec20083c505013156144897f0dca10c462a4c05931626ec4a48c05125d0e76004831d20ee1a0c04d865d12c238444aa89590fc610c45f1921f067a1aa43648da71afe06842fa84e70e290cf63058631073a0cf446386a50d42126c38783c51c8e47341704c55850a32541d28bbb9af636925c0c3b31701048e372812296ff1b944f34b5380ea47da572c27704d528de8d787268f1f183c69744a98136369c5dd41f585220c6478380e9052201cc1e381ed15c9052600690f881df03bc28581f50012481432e8149215e471c73f8f57218210a43c78be31d2e26220a4c00901de1a0c90283190522385c9068d65039a3c1c0718e1705220c642858e7f0ac6442c7fe8ffb058903be0fa80090d06481484081f500121a0c04d92050cba15dc07791e120ee3c248e381490e4e10c476189b91d2e25d427f9201192224b20a4c9df0bfa28da077c29120ee35148e384a90fc603bc4d587d7074a2cd457240ef9a8a41dc25491c7063203bc3f1814913061f543eb8eaf09920edc5bf4149886205245f18988829310c43f18bad0292031476189b90a9605a44dc414985220c6478381491aca48044cd40ef85221aa435580ef137227140e590d70862152c504cc551e0d12a68e389c713be33ac4d641498292295a0fac0090d06026c902865d24f242bc02884a913ce272c4d8894d245225ea028c60b0a1607d402890c70ec215ac81b8b530a8d12a690280090d06026c5dd8da71d7249e48e587e300121a0c93c90af01362eec6d38eb923961b943648d7f0f121e7c30584a912fe28244b544a98d063ae425491239306424c89144a98dca1a0c75c8bad141225a4254927b8646444614a8d649d730c942b880bb033e3ae25ddc60b0c620e740e681cb1f22126c88890d3177601ba888c70f222149e6305809b06320a446198b130a261444318833d039649c60198a56a41b0c64906526b8ada2aca92dcb9f134128de4a48a3712ed49663d58758a46b0ecc91a4c058512301292ac57115f549462a58553124949160d1857102363c640c183faa44f06b401a440388062502908c29120264762906ce17182d481633f8008a3eb1f945d651f38026039a8ead1d5130147be2b181f4a3c324f44d58da912d5475e37589c4a3a316745d151bf8dd626aa8dac6eb137146ce4c7894d244e2682891d12312cd46be577903ea35b264c4b688c3127d468e36287c2a33f08e411f83fc8b671b642d9519989ee0aa28cac2ef12c515fe066857ea327033c1685191a112463e5c989c8a31b1b6c0e48630a31713742505185a44a2762265c4cb13ad46064e186e1138d45fe4c98007132945f60a8805aa2f726048bbc007130545ce6d386950b6204a42cb4b878cba356204cc099170e166c25a8594a2d708cc50951118c164442346c5fd0d19459e8c2917323e9449e6d39126a2b71dbc8e8514f942e08d41cf514b82f2060c08d51498ede4782867c76f219d450602b84c3172d040e4ed810324092e163058b84a27712d42cd512f9302499c551896ca25b0bf44b748df8ede197446f51278c1642c4888c6a11d3218c2884c963044638723d7c7af0eb141be4df854d13952416482906f11e9440e0d085f4a1eb084c87942718c2e127413850f38d421d741ab48d78a22235a878c0d9006516ce2d987c2a1db086c0de50eb82aa055c1624cbb9976462a385c29f0e15438e14f8354a1970ea43ef50c584c2)))) (q (q (q (ReplayFast.packedGroup 6 0x7d22ffc9311ce2252a0e1c01913b6070c2d785ff0bfa1eba2ffc1c30b5e00644c68289139226f427f876d211217fc3d7d1a313c117fe3d7898c8b5315bc0cc85f2855f109402d41c38032276c0fa86010bfe27a44c6899f06b60a244de876d11aa244444b81c32152169c2d481c4838700644c689bd05121db40e1894a838b1db45b288090fea20ac05582ab055e0c040e241f5803226f43b69089131a27a43d281f490a31f944284ef586ca3bd269bc1531a6d34c635e8d308e4f004439347a18fe21e82755c7eb1b25297e3b78a5e989f1d9c6274b3987063aaa579caf3191e3f6a1c9c393167121463cf8850854f1db41535143a15e48b277ac7a51de944c63c09192991304dc64451258ef22b22891c76d1009186e02a861a9a6f068469b50f9a17247e2698c60b1a6143a617a8bb0976b0c1c5da4a978ef22a5a393c29d0e4d11fe2f2847e9f970c54908478d8ede1e323d0c7a11f9543961e0926886930a4c1a450a18ede4282854c7e51509428e85e913090271a64409503f8fca2d8a7f8c7e514392efe3c08bbe97970a4c5e5401d854a00724fac76f13e92f5e3b78bd68b3f1db42cf4f9d8ba245ca7c1c3c124dd01ae3b5806a9ef301648724f398a22477a791c29b24553c4614f90a88ddf17f43774c4f8aba313a407c317101d09ce3f882728c831dfc3204ee78ed23d3a76dc0151f393b4e3bd8f229bc71de46f14b078ede2c1a5e4c76f179132ee3af8cba94831d6c5204eb98dae0492573c7a515cd0cde3b78336972318545c84eb58c123de262cc76f18b1362e3bd8d8a9d570a447884df383d237ca618c76f1861353e30c8d4e8fef1dbc3fb4a4f8ede293a754c60f231927ce15289f29d2f0c5487442098f060822703c2951fe1381603b8f8282eb05d477345398a723b6a6a5c4091d5501261218048966701f403f83e094371b14702486f88322e6a0fac289231d00660288019143621bc59985af03ea2e343e18c8d141e05440ab87930b2e17d42b6849b09f5349630586c50c5633fe851862c98bf1d6c2888a4495bf48644b947c98ace15043e4853e95a3198c6d4486f80320cf62d781f5171a1f0c121833d191a21bc1cc4a1b8032352c00c8ad115be16bc5c687c3191a2afc0ab81510bea13cc62f4471971a1b3c67f87c30c1a286c11f823b18d211c439d4c9f9306327c4a84cff8b661b3c5854cc7998e26ca00cc05114c2006266fd119227931de3318642980b30143348661129130164d6866312790e764c4898712ce0eb4782401980a20e74531801897db12dc3154b89930226dc4d9892512da499c06682d4923b072c75448b1897e18aa00cc39d00a20ac485c839d00a241a46c78019131e272c4b2897b12660bc40668d8a803301446c78f43116200640288d8f20d224744c3895112ce247c17880cd12722e160ed8906923b24744a789611c221f8c61f491d80a2363c7a18c0512ee31dc497401980a2363c7a180c9003222c64d9898312de2564493836317d903266c7860b0d7a39845c2862b0ada13e467f9000803301448348d8f1e8624744768987130222c4849895112ce247c2a780b105e2033407c80c90a12241c2968b891022076c2188018923b01446c78f43123a25744b9892b18ef0ecc79c491da0d201446c78b4109fe3d0c48e894f12360ecc2a780cd05a214b417584310f3a15b44aa491d80a2363c834836318ee2474738893698ef01446c783b31e7224b42fe8c770ada248c2188641123131de3ce82eb1da624625a0c95712da47545a0892498af32144f14a379386271c4a0866305590e76028839d137e272c27f8a371396277475a8ffb160a2a264d8914312f528de1ce89a1131e25941ad8289137e014451b8d71129a39c44994a37873a272c4ee88c38efa46ca1cec051073a3fec1ce88c3218241dc3cf8a37130e25f48ee898a946f0e7446190c1235e0e7446190c120ee28dc4b989d911b6251251bcbad0dca4892461c0511d6a3fec8a08b05224a132e7fd90771186132c3b491ad136d230e4cc91231325132e7fd90770f3e349463b8a8909fe132c4b9828f24ad132e46190f911ce132c81f8755126e1bac3348a3691872474461891895131f9475c89b6873b014485c8c570f3e43041ce8d711d2e472c48f898112fa2544181836d19be182c153c0b10a9e2a2470382a699bf262c66f8988a39741dc62b90c123963eb44a951cba0ee315c8608fad23de25721cecc57218241dc3cf90b91e860e744c3909312fa25444b383ad23950e7683b839d02f632921ced077073a3eb44ae439da0ee0e748f7cb6912c1472e3ac8639059d46be4b4817b187d3ae68da8bac90c717d4431859698af42e40288eb5239635c43ca879305d615247308e9718ae261c4db899912ba3ae44954e979366260c4ca89591d72249a62bd07718ae26444cd893b105319a44144c57a0ee315c4bf8989127233ae21886691705315e85c915f19d6315a730c60b0d7a18ac31691391cc133ae27f915f0f3e46bc74b895512be24d47b9866919d546be48d8289235d315e4d18957124a24fc218866900722e0c22e8c57137210640df860b0c5d472e02891caa3c315c43c951cd85e239328e5c7950f2615c419451af990624b28c2c2390e75450e21a8932a283182c35e862b0c5a44e40e681cb1f21448e4ca8921132203d44b4510b837e) (ReplayFast.packedGroup 6 0x9fa393c50b05261d8470b83190e4e305c0d9860d2395490637585fd0cd2393a916c9dd129a26c433490d4a44b03944394fc39f8635743ec520d8a1614fc2a0920d087e4892902c50b0a7e150447b920496e70a1c5b94fc3980e3f0a581c325160548ae85784e4a45330144ec89450cde26a2912ca151e83166c7a08594a43300e407d51a3a15e468a90bc2ed05ea24d25b7c2ed16dd468e8d18d5d2346301c88f52119b52277a906c50b0a7e15042079205942a166a8fcc50b0a7e23dc2c851f7a15e1ecc27251ef84860e8a8efc23f19a5385e14c8e1701be0c7c6d585d70b1a3c1a8eecab905c9472e019803505c92fc63058bf1236616628d7c49b21ce1662641c287190536361438d8ca0af46bc82b51b3825e369a82bc60b0d8e125482b90e7230546be3638f989dff182c1df8299063a2d0472d8a9105c200cc6668eff06fa369a5e7c663179d468e8e387dca31f0f2c0708a86a30f396c5a0803524e145ce3688caaa283183c3068edf002e21844208ad1109d44de02b80550db943b63058293039643b2849c055039a291a848c2931dfa3bec16281cd01260d2283cc3251fb5415e30586c7092a47f48c18bf1230e122c2cd813724793f6e1498efd1df60b140e680bb00b51e2e30582930396086c3c586c91f1b1b1c7bb40ff8c161b1407f81078c62041c3164f3b983e087a784c3290f293afe14c82e09ccb19fc4614b93850e0bb45c98bba9a6324fc180896d24ce0a1c5804d2f971a16ce2d98fcc96db1f0c5b687c4978f127409c4bc585323cec1744bbb8f3e2f525a0c617178d2c864ca8f2d13952b1e24e821b00d921f6200825b07f5132e1918a690522404c17085e310fa425a1cec5711e3103260e1801920ee16f43d58b3712ca03244b08e1120ad03260e18b372172255c4ac895d20ee389c0648f43226e257a0e1c01920ee16f40e1898712a225f4254898f216e1f948b980190952263c3f285cf0cfe132c7fd91410739132e3428b408387006483b85bd164212a43d581c3133227741d48ac68387006483b85bd177600642e7867f160a3fec5a091410996070a5a0c56d09f21e747798f1491a715b44694b21a0ee254c00c83a90f5616f459089650b5e1f7c7b988ef1c212c864a987e51d0d15fe0ed857e9187182c7324593858607347594471a42e25d2142c93b15a225a20e1c8c31395035e13d86bd0dfe1cca028c0510b7a0a942e885cf20ee0a143a680d7130e3e342fe898903ea263c0e18d31019319fc06441c3931207d44c782a512fa070c3f2917283eb16bc8d141c3838611c45e240d78e8241dc2e785d10b7a164c59b81f513ba2c844e189b70b7a0a9406b892b1c92389c4b94b218f8202320facb370e821d3415285fd16822c8469781f51a661f8c7ed91929a6741dc0464d2f854a035c713867f1cc241e2590d077054a15b475f808d0d0629a46c78b21234a2dfc3ef4b218fc649ca2c9d0770b9e16f41528b210b5e2e343e18359048632341cc8157038634bc4ec89990fd6164a697c74d0bfa34cc6ca84fb0bf215c469786c513be266c3f591249a671b1484c4b218e9a41dc2de8b21133227748a68ac6964316f483b874d054a17f45908bbb178b19fc73089e3178a2b1c4cd4b218b7a41dc2e785d116422eee8608592964317f43a085fb054a2c8435486bd13c640fc4cd4b218d0a13e4590873b0c5a003411c81ce972718e458044718d7a2c82142c285136e270c27f90770eda42444c3428580a241dc2e785d10b7a11c44c18f8d17262cdc4c0876d1f1a424c4c182a5216e34cc4bf84310a963fa41428f43063a0f145dd4d33a16e263c1528ebf1a633b244c54b9393020a944be8d310b5e1f0c3e382430732055c6998b9313161fac37287d50d8a4382698cd311a6722bc4bf4d3192fa263c3f290b722e625f44c78d33164111c602885cf0b7a11c459b85af0f861f1c121835920ee0a94646839902ae070c7848d9509f617e42b88d2f0f5634c2697c2891a5d34c63b68d309e13264c4dd87ab07521b943ef4b938ada32d2238c28900a241dc2de82a5217211c45a08b93139613fc92c4ebf81ae1a1475f4b93854a17442e785bd08e22d0485c828920ee1e94784918f1726464e3f189c6a31f0a942388b412172035c3d28363051241dc5c989271c4e47344b74f098f4a0a942de8471168242e483b8f09226634c683b8d309e131e941528471168242e414490771726389c601896e9d7f15b427c803d1e29035e0d183270ae215cc6938f19023a046c06b8873018209ec1e28e1a9a630a245c94b41936626fc69887e3168226ea698d0b920ee46244d98b419c4e19fc6c78b4088e30a9485c9077232611c44ca918f139511c683b847121823afc4d087ab075222bc3ef89b10dbe43fc27c8d309d7f13fc784447189fe0a2483b8ebf08e12c8634284f9164146b612e873aa327264c4df918f8fca39aa8c6cb7f0fa945ce564898a9d13167c4954573864e15cc744482b8016003c41550898016003c006885e9fb722bc4d64d2f932a167c493482b801a227a3d7c6e1137117fe1ad859e88e339ac4d041f59a5e272a0e1c67f08e21e4a028c57700a200644ed81c303ea17f46fb85ff21ba0064028908913b6070c0fa85ff137a1db415290b48bff17f44f0898d0aee37dc4f48363051226f415285ff14f239820fac1c3166e)) (q (ReplayFast.packedGroup 6 0x173c2e8810b0b7a07cc2d98f8321060e7484045b38ba2173c93a800b001a40148448f2b002e3b0c4304581864e068c2b88d271e310e7683b8d27073a33242bec7e31d190e7619381a3073907ce06190571fa607cc1498d1f06463e0c0e68ff5058a016c0aa840083e7030c82b8fd30c16021c2e785d10216349c0f9857d0b1212743b08c4705423754429885f109e228c07a889e8afb415c7e9860b0b9e3bc45f89183017e162c6d381a102c107ce1939244821729a41df831d0bc60ffc75f8259212d030e08585af1afe021c2d885810afa17742de80c303e50d3630582131b4e1a92061c2991afa2ad43cb8aed183e030c16c80a30b6507ce860907709c9042e1a690c1010e17442de9077021648ec82b81f305261e2c7498aed21a60f4a2d9c2990ec2183462391868217021c1a6810b210616f4860926c89a3128460f92788217182c085434d8b661f1a0f9c1f315da41645f882a1093a18e20f9c5110a26162c2c4863914863b3c087410b810e17442e7829917d6396c5a0858b1929026e120862b096e016a043c08701362db469381f30b3a16b408583bf15de0d34191911121210d3684190b9069a4202085c1f31afe16c42d6859d0136349c5b6808721063bdc08584651ec642e48408aef069b2eec84d87e321361ee454190d7137107ce04d92291a4e021c5b68a2903e60f0c1df83c115de0d3427e8ae524f62eea1a6ca29188e1644591914683e728a404d9229010e1c245b681f309a2311c1a6860d1dbe21844278da9108113465148d2715de03ac65b84fd0ebe2b94268809317760c8c7034bbba10642e45dd8bc5138626dc4a2895d135224ac8ed812319d302c40669018978b471c9149063178a26cc84c8a0113452f161438c85138a26ac07a892c977725bc4b9897712d63b0c4ba4ae58a2213f47f08eeb113e217c45188530862152c7a5434d9452311c3b085950b2244540f78293026a04bc1a68bbb00b640d45728b229777016425b8a1e83e728a414c831d1ec607cc75f8a910a2201b40da904e961b1f8c6834a89850e4732043c09b113a2a2424d90571dfe349c577808709fa1d7c71483c30782401477090891c4a3caa544c7891452182c91e91b30b2d227682b860b0b6235fc6d38213236246dc2c391a888cb07342324859961a472231cd0b920ee216444f886510ce217c00b884f1146227433086e5086213fc5dd863919ed114636f8d068137026c1d28b6d1512114204dc09b1afe16745448b6d1dee042c6238f63230e18343b08293217243049168b0d08a3420c8608450961b28e4541911e81372db45449083218241dc7da809a88a341dc8e4409ba4fa1444228875f14522a243848ce916da07cc8c384d1025e163c04d834f041e085402d800d09de470a04dc5110eb60d6404d83a3069647bc02c8e728137072c62f809b1dda1aa4860922d23b22c344db89d9178a275a8ecc993133a266c5e2c76919c12c36860922d24522c341d6924e961b25dc586893689a3165c60f8357227208540d7800d1dda123436e41f38a2211443af8a2909a204bc2c781f3178a470c277805b084e083c0e4834f04863bb25e2c75f23b2485418f889883e7144487381f289a31d7c5148597183e0d5c9268215036a00345e28ebf09a203a408285f4a4fb2a246238595025e16445148ce9230e125c24884fb0bea06942b885eea30f218442f8017109e3b0c451502d8cc22e0a7b1cc4705322fac306834520592a263058a890b6235fc6d38f63236e084c8d88c470936161c24e90f31dee01bc3874a898c1628a43c48087151204bc2c78da724792a26043875f20ae1e242138a290c1633a45b68597093613ec64a91871d9e0f4c85890d3218a369c0ab85f10ae22a228e5c02507b9461e305810f1d26307c1ab8699143d32563af90c124fa0e942c683c9230e005c44f8865113a472c4818e33063e0db464a8e2d1ce2214a93ec10f03e700cc90a40878f1228a4305906d0b2a07cc6238aed069a1b2404342418c5e09043154e59a38e2c22674cb6d158e430483b927d19d249fc8418fb5026a3bdc07581890bd239642ca863d227212443af84b700da0d5c0d78eeca4ff2db4563927d00ea01cc3878135178e2a240368513246f0a845764a898c16430414f821b20b21e2c350835509fa42e4354835919aa272c54489dca1eb2f1c09a8ef7021e01b25e3c07300ea2f1a674cb6d24fa430483b90f52106471c68a8b6d158e04d477b914101d606240cb92370ebe14441ab8c1f00da35fc02d81af1cb212dc67452378ec20a4c4444bed826a39642ca863d22721d6c5f650f580ea01cc387813520ae48dc0cb81791b4e43d402d527d8ae201d40cc8faaa46f01d4039870f026a182c82b84fb0be216c46bf8da7042646c48794ac7826a01cc14c83cb178a0d5c60f8ef706a2036c6bf8e19246e01b456381b50c7a23fc93cc05707452db62d78b8d16da3c741c48fcd097a28d42fa85ef1cb215c40d25271a38e1f7a937c2670d4d46d68da89b69e530a8409b800b014643140ad8f28900f223c4668909100d216e2b3850b0a7e150421f843b20b2142c925920310b60f0464451dd81be0c7c8ee8daaa4d30a4c90e812f218949662108db0988f183c62350c5a18a0d52657c9dd12ca26844a68caf12f5495e2a0853f01b210ec1a28c471a85385e39d873104ba) (ReplayFast.packedGroup 6 0xf8c7e985ad21a216621f1c10b00320f8c33c889d158e13ac2e8800c95ab26841d6897a913b137c27186528b1712442cc43e387c6042c00c889d0ebe1444285858b158e2b54039818706ae043c0da870d1be12b56006821506ae216c134867d089a354a563c89d003219d442f489d803241ac00c8675113923ee79d8356913b006460a83e3021617442f6885b006a1034043803710c7101c6d8484f8e0e08643538087093a00da01ac5d124ea002c01a458384ba096432a440d84be098c32a43e38216006403b8fb1158e01dc03a875f21ce162c0f38c2482170064304801902160f8c206867500320d143c981ad0ada317a206c89d07c7006433a80190216439c03b834517d607aa09cd1db1735042e00c85830cf223ec09c8015053e13ac00681351e82142c3ca87930ada15c4085844d0cae2e3c0da835506ae0f8c0bc83290bea16b477e41398032160c33c88fb10be218c01a840d109e2b9409c840f15a92b9633c82790afa2d0a56ac0190b0619e442f86530cae1c0c563c76105322df247dc6790df62c7446b8ee9081a142c56348d784261b0c35045838032160c46b801511f6142c33a87c9158f1e4c2b6844c91f7227446bc0190cea160c00c885f0f92218c01b884f080e09046bf482b935a1b8c4d54583803219d400c882b11ae2b1c00c88fb10b605e42858015002202647ce856d1e0218b43158583035a17c42308656958f23ec42d81790a16005452186530caa160c22681ad167615b4518c4610be123ee87a878a91af2274415c0190cea006442f8ee911ae216c364882a91af006442f8bc720c201b2431c13710c628a2451c0571a35227614f8a310031218e89d8c0090bf1444289803490b717b455c8a3d0ca921668628c8890a709a43864035806a00dc32b484f8b22165409a85ed081e00da415cef721ea2894007800d006e1c9a3e4c6570ca6099c386478b9a9a1c1c0064727a04a2a9231ec43d1db518e64dd86e3137117b632b8f330ca5177621e842111ad0266304844d01322912209c4dd09b2194a1a2c65509c2195a195c4251f990266913865680a346fc4d4401980a217342b18019013235ac534920510b6483204cc0510b9a006428585630a823d5c637832b05261d842098345087e1c9c3b08aed013245021a2c5cd00320a4c2858f570ac647e447b85ad0b6235fc2cd8efd026e48740e38036865701442e6801916da42e428585cd1eae158c623832b24ae10ec3e4920d246e00da195c50b0b9a2db48608f570ac615048fc88f70b3a16c46bf834d0b36420c09b834511f642bc42c832a8b0317f4347432ba10643044d08e5912f507ce862832b053e01ba0e1c663172903d64b487eb12ed01466ca8050818744dc8f7408785422b52028c783010e03d402881c31896030a07ac08701ea312c07a808703e60f0c1df83c10cfe16042f684f30b9e18e42ee8d0d0da62b4c6bf81a1111917b62f6882a8c7313cc2e7873904fa0fb46bf85f48bdb3b6480290891c663b8471680cd0a9e02c4178901883e7021c07a81f304f619fc56090a703422b4c2f6879283e7021c0f980f50cfe398438884f30b9e17745608d0d1fa6335c56945dd84fa35fc2fa83f50f2907ce04380f51c4e19fc6c78e610bba13dc7e986390e6607cc13e88c7039e0a7c1a7463989ee3f4c3698ad30e5a35fc0d0812f1c3605820f9c67f18d207cc31645dd8e721cc413e86d115a635fc7e981a1025e05842fa85f907f618f405f8fa11dae173c79445b385d222641ab457d8bce1e4a268c27f046208ec1a7440d9afe3862085c4f70bce18f207ac0870cfe042c20685cf0ba2134407a857d0b663b3c12d826115821ccc3698f768b6716cc097809315a63de402d84f7163e2b022d9c29317de0d5c77e8257158113462688086899700546d844658fca2bfa206c10b010e19fc20684cb00ee13cc1e98ef709a216cc2d685b11afe119478445b38bea21a40d2859502ae338a265c087081a132c08584d10b6603d42ee85ad0b6235fc60084648bbb28a42ee92690396073470c806e8bbb3bf41c184f71b8503d6802908910563cac77080f51db116ce268857d8cfe3c22268c67f23c1132e73286bd22723e1c5a3842709ee17bc2b88862881b19fc03a80730f2610345f687110b62179c5698730881b39945e390f522722d1c855410b810e19fc7728a991ff61e4c3ca8e610a92042c2de85cf0ba217741ea83c909963d8c2068c291e51132e29c8f38881b0a645f58f630c1a04dc2688ef087ab0324415410b810e2a6433f8ee5158e042c03b84f3201e137443185ad0b6235fc569873b047231a452381f3881a109a085c0871dca2b1c33f8ffb1cc22a6408583c90b1a003c00588611e5642247168669210a4012085cef71ec603a479c40c9a00a42245d58f2a810f1e0c04380510032070c2e785d10186132c3c180510386030c19180190ba2173c2de8b370b0244445c480c921c2420483b810b138e27148c98b98821741dc27f91db0afa314a064c60b0192042c0f9825b216210040d08da683e7182c1fd83f90342097412b8da70d41042e1ea870f168a0fe2064c60b05520e2c24a86c71f21030e0648950810f021c2e785d10186042c0f985e10b5a16bc2d88d7f073a002c79b900510563cac770889d0b0211943cf84ff0ed22f121cec277214d07ce0618f1d010e))) (q (q (ReplayFast.packedGroup 6 0x142c6bb803710e615142de8031002e240c1768f2514d23b843bd91bf0fc60e4c43242ed801e002c0068d430a1635dc3d48031002e240c01b88730a8a16f43f582ed10ce3d7c90a42ed801a002c0078031002e240c01b88730a8a16f47694031806231bc8024031801a003c00580372282148c00c8d770b7e0034007800b10ee00dc01883d50ada3522159c76b05da0aca43bc877001a003c005889f14a240142a58d95211135263428d4894a321dc2a4879314a21a0c84448619b522182528c54910ee29443cb87930ab23b641938f250fd619fc0a44a5190ee2944637814894a33f2c00785490016003443b8d430a1635dc92585bd12061ea45288f25063a3d747704a51801e1524005800d10ee350c2858d7724961ea43af85bd14a242242ac8ed923ba2bfc7704a51801e1524005800d10ee350c2858d7724961ea448185bd10e637745288f5b1e553f2e2a4879710ef1524007800d001638ac3b78fcb002e48dc43b924b0a1616f46bb87e7120646fa91bc00d0016003c2a48d4310ef38ac00688769f9738ac006800f00163f2c44f85570d0242227e5ce2b001a003c0058fcb2112155c44f4fcb8a920034007800b006e00c46a448419886210491b8f249083003c006800b1082003c006800b18620bf47198fcb10cd48de621830f1c593e9e02a82131f4d3dd63648f74954f1584553522d82be16ea90ec4b9097e17d2907c0dd01b2213c019520d8a7a06142f65205913a17b40c28542a3f318246c38f9b9f36195a6b0cf1500ea35848f5c5ef0bee476e0ac81a4a3b3138424151cd85223aca8e1c04902be185c31884bf0812016c11a86a4a37f1ea43ea51b38b7e44927ddc1b505260f4c6668357070604ea5ddcbc517e2104c5dd4bf18c2a2fc467180711f7546c63ad851110be079c6c44e778c26101c73b51978b7e36728c6c7e50fad461e1aa834f02fe3b3a658ccb120d626ca69dcd3b23d545ae4be87e5131d348e69189c0a28f25c41d68996a28b19e43049145002a072c3c9856d148932c68358cb0a28b18248a386791ff645142088795080e2cec15a8760a2bf26842d08992a2af272c3f28994a28f182433c8a551ff61e4c8a2856d1fe611345a181eb06892d0e2c18b42a28b182473b51419dea1c0472c513b8ac6150288ac77b0fad065606d81950176044a87acf9723193cf660f8f3d06a1435e27885ee994b32948f587d6a1a31e9c3d489ce8d9b1f1c3668c8ea13b037c84e50ab839a016a84dc1ad1b1142663af850d244e0b0a1c3c7c50f860e1c647509786b20da2848c463084d421620984a0a10338049374cab887a108424044ed80b62a04655441f883e003c21c84eca0d7140427f89c089db13b4240506398b2271a830c6090cee18aa82bc4d709c617da81fc7c50f8616dc0024ff981b23fe2237c6090cea0d14730446788de1d742338db081df0db407750358b422e8a805c429192139464c2802312b506de0db875f0eba0d1432a87070d2a39440064fe1a2d6402a69cc6090ec134be69790dd1a7227943f58b37133d34e669790dd166e465a697cd2f1a722cdc4f34d399a5e16f482e8b371fc134be2de905d1a5e420c9244d2f8b7a41746978d38a04b26542a68992a01f001c4b74fe19732278a7eac1cd0c59052600781489f6b001c4e34fb392da2f5c4b54fb18512167a7d2c2fd12912186007800b001a21827d0c93b06262482274c4e90e293af635a8ebc9f0f0c3c4a44f83937215344e24f7b85d6310a550c54d15413dde1878b069ec7271c62c8f4b8cce25227a0c9bb133a1fdc4974f3b8c1240da79cc56524ad3ca617e8f1d8cce296278cc40f08993c2636987349deb182433986529bc303746f040ed86ca03b477a4e799cf225ea77fc1b503d53bde1ac8bfe9de3072c42f4eeb8466087a64ac29101b632520b4c02f005605a44604ee998b2230276fc66b0cda24f2746c0131d193a4e3048f7a9d1b10ec7d249f185f227c2730c6091fa9396633a86090bd9389617980069c372f5c4d448bf936626dc45f89a29c3310a46ce4e13800e26fa6f8cc89135219ac4ec4ddb936626ec4d18e13136d37560248fb293db27cc4f689629b87072c776469393ce25841b1898a8d231a443494d53881e34fa68dc03d0901338e309861500dd33762a48c42996f07346ed45ab8b562b6c3154c95862e0b8a644c65f0cca26b262fc6651595314e30781c90c5930a6540805b0f9608fc3164c25860a2baa348c74d0d2130066b48aea97e3184c30a806c97db279c92d894c91cf2684473897a978f10f423e4bc5881e34a25ddc44d0ca52eae1ad83da886f10dc0364b7d860224623d0c76b0f411b86370888496db1b243164b4593322674142899a96832f948af920e8ea7444c218875319212c8e22685ec963f29146d881cf00b2109a58ec413081e17b2577c769207d2b9638386a6958f262c5518976806b0064304810b0ba200d2043c07300da0a8447d40358032042c0438679006a0f8a427c4eb001900d644e884f001a00d2427c70304f62d0c66e85e5214d021e08585d1010d1e2e118821e810f021c08580190cea173c42d85ed0f16173c4278034810f006433a80868bc71f8c5cc40878216006444e914510b61034043875f22ad021e00c906b0032042c44e885b228a103404385830bda0f8c01b840f158e0ff42f18792958f) (ReplayFast.packedGroup 6 0x42ac1614c0b9346295c85c892523f626ec662829121d2295c33a90b9052a0a5c03682910c1624fc76d9285080e302a874c96d1376268c85c8741136e3014933893f0072444c87489b31cfe264a943c66f207f06fc4854cc5a3f626ec4d18a57127e19bc4928641250a06fc662903f084d4a1685c92850cea2af45318992a50b19bc4db86e524fe26cc73f890b1325331652b89bf0fc642e449f860b058618c431783230d5219d44c98cc5173d47ee52b90b90c82399433f8d9b084e1e5420582b515d9463e9268c14a07f102c5764d9b8c161af46cd4fc182aa34761fd840104b60a0252bc64111e7182c3628a650f86057c02d823f238639ca430c3d51375190632088f30d971b2c3e18a35097e2182479d03f0c831b1c3058641084a1a0c315464191e6182c36386411a3a19fc4dd86310846268c4db893f0cd226fc85c873d0e7e1b943f1927f136639fc2b1899323f61f5c85c83a5075a491c18c8fc08c8342e40e589a30c161b1c49f88f3136e1d048c786df10f61a7c249806d052e1d84926809d1366295c218864112d949fe3a08a00a31f42e40e588f3136e182c363893f134619a43a0927f092601b414b918f0ec149fe0e589b70c1624fc3348741201230548c7d24d140226ca479c61124fe42e436386750c5618b421284b30846072c0368c99201247f44798705001636248c78a50a507158c940c835136549fe30886cb0cea18ac31684b30d4a231c81fc6cb207d07ce0f990c503760a86150806ca4fb137c0c2800a89970d1432b8d89220a132a93dc0150022489c325862c8dff1bf437f800a8d7300445c786b909c21c3293cd24d1a7105de0bc817705d149be41a89c6829301d40a4526d85260d52934c75b24b71a8426e86a4a4af1d6c286850b249f1a8435384b7093d4936287850d00d91dd61e48774a49701d403b83d091e70a84479417f86aa0d3c0bf83d2a48b0eb441a49ff86a227fc0a9805a94531e24514806c912b015c451889506a143d687a89dc80a70c6448e923d05223c1c0298ad8a47b0a4418c8f0700e6060c0f688fe9423182459d862d09823be2054c7690a021564798851b00d202bc0548a1094ef144453b50e38436438a1dac6f7076a28fa91dc3e7200d48364f4899f21522632902c613089246ce902853ea09f150c906853e841308244e489310aa626ba6eac1770be12e062a4921323661e1491d875b0ebe1434287806d170219dc0e591111c862e3c316832f007a1b7c3548dd50906139c3908f9321ba1c5433689190ab624fa496c6e312593e4e497855b13752e0691e8aa70a16143c286806d0ebe1d6c7c98677039644447218657171e18b4197803d0dbe06d4073905d12f23754241904f13d21c844c68b8113c937561c78acf0f8a3ffc6ea8c8ea47b17548ed523b8f0a484c8d985490a8614fc0c291daa46f404434f8a25091e002a8edc6090cee46fe44e85eca367484c22187858f0a24c44de8559135d33c630884b71f0a33c28a0d141137a44fc66889b2a283450489f855719a226928a0c9af0a9633444e450ef93ce274479889baa1130f0c1a750058e0a1c1c0054fcb8786002a631d0290cb6318c55c4f5f8caa0d143864f5d8a2614440364f5b9ac61f52631c18718c501be37189e480db01b40374071819a3cba037c07100de002a79bc2091ab133c634a865289631bec02b86c10e6a12c46784f2b9fa60f0c1fe4f258aae2962790c57114a53b66381870100153a462fa85f309f215d271dc5bf13a9309e71d8c2713f9398e53983fa9cbb11046a34cf18c2233c2719cf4d13d138b611882809c570c5c6d54ddd8ec62b2a6bbc671159535264cc8d438cce24ea682c00b0ba647aa537d1db0bdd29460d681ea873f02ec1cf4a2f9dce264a50cc6a91dcd227e015802d120e22b212ac7d504aa1f6243bc0b11e6103d64b989770dca21cc4b387ab215e03d46524873870e2a042dc83890f8d11763378bb11a0a1172433c60b0d8a21963e1862b108312fc58547dd8b7e22ba2bec7250af91ebe3d789ba829301dc1e940378eee00dc0a487d88fb70c641624727936a25b46638f2e85db14342a041498f521b944e840378fba1d1c3ed403185260e143e287c714ca2a0436d815322ea072c1a440179b12104432b400b8e4e005c71580310fce05241768f2b001a003c00580370c221bec552472785da3cac304800d001e002c01b90ef0e4d18fe2d386b1143900c600b8e2b10ee00c471680171c5621dc007800d001618fc7928e5d186238ca31fce2d002e38ac187884085db005c7158e2d05da3c94187866710ee29ba176ce2d002e38ac3338877001e003400582ed0c7e219472e8e330612296231fc2ed1c5a005c715866710ee0a363f08d5885171dbc51741d58eaa0a2c14687fd03aa205437b863e90c31b143058e628d9b1b341c34841801a003c00580171c5621dc7488aea85db005c715800f001a002c3b1876710ca397471940c98fce282a018c8411e6d005e006800f001600c400b88730fd63c9448182ed200a21dc716886110ce29a444f80190ada3c840644861801a002c0078031002e240c795866310e61f8c43287eb1e4a3a8c43046cd94321b32481c00d001e002c01b8e5890e70034007800b006e39641769005001a003c0058031002e3cac00c8d7707ab1ea48d942ed8ac6003c005800d1a86)) (q (ReplayFast.packedGroup 6 0x39a64e185bf1399390633f86cf1c821e543e187c502be08ec1f7805b0976385a420c8410f853906367867f0e761e4c2f387c28acf159c33e84431cd2138c8274e399f56015c0ac8f609b331f8c4a64b298d0245ca567cd9902de24ec1858d5b05d61f843f3894d12922ca413e8c8f159d2ca6148838f05862ca45ba83f91c82066c8098abf09e615f439b8c8f1ffe3b6485f4d998616366449d87ef0fe6253457989489b330c2c17581a30fc21f9c4a6894918162b3e367857c93ff2b3c3e28401047a323a201c4c3009227fa185c9351b3235a41758d670616100a5d8c29907ee2ec4118834e97630a647f382e0880724640d189350ece1dbc2018bb107fe0fec11d8fe70ede1d9c5d8808d1d7e24e25d8c3bf011a24e2201c9190346100c6058bb1127d302e6058c8e976324640d184030b3a24d44a68bb107f60efc5a689389763253448c81a311e62ec400584f308061dbc0248e39074a0f94731c4510e6d38e61ac894d1232068c71c83fe9763246420181a3078e2ec41fd83ff129a0d6471cc23b1afe3ea2201c1a311e624d471c840300160f1c06d83fb07fe08ec731856f1a4e044c0ad8fe50741398e0d18cb51fdd100e4a681a30ece13cc3a285f90bea24f42a485650b9e2504201893f128616843b7851b232e11641514e39834623cc3b3876f1762002c27985f90bea15242e784e312861ea471c8e630daa2e1c7b44e398b7a2b826cccd690fc20e4c4a64c0b87223db25d8c1a3078e398c2db86d50f8523ce13d90428edb09740054745834615bc2fc4743929224e44a386e31ac11d067cd86528e7b112481b45b58cee1f222bec38f0f99153e2be87650eda153c4b183972165153e2be876d0e82153c85c8c0b0e8a1cf42da87eb12a621cc5308563126a254433a879714d225741758d99129d16d62a7857d0eda1d0485c8c0b0e261cf4439856314ce25447088d61187e38e44a9454f8e8242e436588730afa1db44ac88f30afa1db43a0874312b216d448d854f1446253c60587131c1e2ec433a86831da92ec62be876d0e8242e4439895118161cf41588d6112a523ce2de85bf067a256a365c6cb11e516d63a0857d0eda25646ff85b51606257400c87dd12b52c0e2b88a668e8336542be8769072e1d044d88b0313963bb486387431ff62c1492391f9201624ca3a0c57d0ed20e5c58189cb1dda26c43a089dd1ff6491c889894c96073bb41cb857d0ed226c473f89a1207e2534605857d0ed227743308b03176140fe2be83970ed225342be8769072e39fc4d08eed160624cc4d88c0b0cde18248638d2b063247e4224903f14893bb61cb857d0ed226c492a91e51cfe15f43b48397129a19d44ee865d13422ec62be876912660c3401c8c0b12162ec40df81d103b63bb492351e58afa0e5c3b489b124aa24cc2ac894d0cea27743a187410e7a272c8898431248e0c64148911114113cee2248f3aa18f005430790c6a30318ac779c42300b528de8c08a369ac31fac5d64c69939e1fac7654c0b8afa1da43b68c0b12c20e5c4f34c0b8afa1da43b28c6913d242e48a2867f18162aa446984f90ada2c141918ef31ac1302e2be8769136242e43b289e9228a277433f87411816491c4a6911314c2272a634caf30afa1d943b689631b2a15f43b6876512c619fc36787c30f8a47945398391097e31a4315860f039d479636787c51dca1b3c3e1815f0cfe32341cc8b0b047e18345a38c689f5f08e413f40919ffe004c0488faf23c9303e3048c0ea4cf09fc39a5223852a0a5c0364397872e44a28fdcda9127d43ee05d90faa257323c3e150fb862e0b122bec57d225643ec8fd8397872a0e5c6478a810f8547ee2be912b22531f143e386db191d37a605c806c8f5f1b6c7ea464188c237a22bec9bd0f5e19044dd857d228a42e22bec9bd0f5e19044dd857d0c1219e4367862d0562298c7b48a6111021c0c52884ca8afb26f43d786411376182433c86cf0c5a18ac790888114c245145b883290996079c58f81cf080e08fc11c8ef50f9a15f439d4de58c1236c43ca83291bca47e458f8447220943a628a8c46a13f024c1624eed863244a26edc3250ae239b2320cddb13261fac4de864113721b8c3d7873d175a2e644c08035136a16fc4d98edb8cea29826edc7af137a19d4531839321711ebe4de87af136e24fc76d89bb0cc619044dc8ddb14d23bb23d7c9bd1db626ec49f89b70c8226e43d78eed95a225b23d7c9bd1db626ec4c987eb127e09d44db86630c8226e43d78eed1bb715b42b18dda9ddb3b6c55a89571376264c49f8eab10e626023d7c9b7127e3b6c4dd86630c821ebc4dc909f137d3b6e4268563003226d42a489b3136e15b44d187431c61302e85c867f1ff5295e1ea89b28c8336544d1864114ae42e460582a90c1624fc76d8675228a3bb48749247063228440df89bb13262af46b88924a1d3295c85c864118160aa44df8edb228a26ec49f89931dfa236c4c04eed8cea0a4415b82951676291420391f89db724fc52b90b90c82302c15489931dfa26044db8edb0522488a76dc9b7127e182c76d87611b2a295c85c864118160aa44c98efd130232b492681cb1dda3be44658319248d3b6e49f89b70032295c85c864118160aa44c98efd1302182c4659247063230cc28a8f07247a027492a80e898173b6c6ca8c0a9db7295c92a90b8998b) (ReplayFast.packedGroup 6 0x143c926850d0ebe430400c9227036a3eec84c90c30fae3be493491c685db2c0c4ec8dff003227448608a87106a271c62b896101be30bc6ab85bd1b6a0bb42a2875b249a10a447b844f09c206d45c186a713bd355e58189d9003200da543cc5712c22cdc4dd8b03003227442808dff135a27641d28a39150e031406f89c70862318e2df852e98af267458180191f6e274261ac65d23352fc62d089ba961f19d46b886750c1237fc5828de51b3e132a51ec015089247e242dc31f01be216c3af8b0f2499216e18f856b1b6a27e4225885b030e28f43ae91dc90b730d442d4a3d8ad627e42258db5030e477451e829b053a318a5e2c38d07ed2cde59b877713b21dbc53389e4966f1de44e3876f0ac6279242dd0290a7a0f3a33ec18710b512de33e84430c122e3c92684b690bf3b6432c4567875a254a25bc567157512a62b68a52867b1d7414a8ffe813316bc00c8b03166e026400c86750c1212a43ca8e5b0651026659b8019178a12dc01a867501322a0423b8c290f9618b43b08ef11919026600c8675178a00d404c889d0679026600c84b710be005400c867519a2220404c485f8cea2f1442f859902a22e325e2c6130c2a01b225bc7c31c82006425b867518ae2f145f8908499c711246944c5789ba1c348c5807319c62c72602d0d1006a43823f8c35906a51ec613281f0834b1d7c3ad81a481eb030c6b580f4834b06f4312926881eb1ec407a81a50fe23904602889592921b2c90847f181ea142c6378fc312c11ec607a813d18de25da09ec0c31a4e315a07ac1a50c6a030c389813d1a4e315c49b80f512d209d44a78301018615ac4bd80ef12f625a43f88713180a18d469d8e3523ee1aa48ce85bd112904f609e82cd034a153c28584fd0d9621cc3d88f430a7232144cd45398fd605d63bf9120827b0694061856b0efe4934389854f0a16143c27e90c11f2e401c14386e5011a14e44be8c850fae266c1d2810f197e05d40a8813d1aae17ca803c77f0c6a254c7088b088a733e5c3bf8b08834b069429c8e4114c2401c33a89d8a00f29846e09007018629846938c570fd639042a788730cea42bc537500794c219d44ae45398186349c62b81a50a16143c286924d0ebe1d6c29c895b12ba259479090fd0f46255c2d0854f0f7a41248f645398a723b6c4a245398186349c62b850f0a1a49343af875b2042401c29c896912f625cc18080ef074a34ec33a903f148a0d2c0d7815106ad14e60619021200e142c80d854f21821dec04680c31a4e315c285850f0a1a49343af875b0a72264c4cb89a112fa425c81f4539a1821dec17780c31a4e315c2a7850f0a1a49343af875b04ea40dc89e853920930d6481fc675148a489c0d79187183540de1d6827505de377a810c50b1e42406e4db899913ba412c79650078a163f0e4e8899d1f6f26ec75089e698af15ac287831f213914e61d687eb07b506966b580c394c219fc06183930ac6030c29c879714c229a433a81a48a7301d40cd85d51f550696857850b05d6153c287850d0ebe1d6c07381a50a8a23dc22784d322ca17dc2f783f1034205d42ce8b470b760d442618631201206fc62b916722790696857850b1f2e143c926875f09fa1d6c2de85d30016069429c90bf0dbe35540df87d518af3d0c62b8e730fc626ea62bc93312ca26fc5da894c8a733d0c7cb854f206e14e45be8e7318ae25ea739c7e3125e2584760898a96fb1f044ee4539a15e14e4552c95d14df02344c34539980e487a29bd04907e248b480d41a5842a0f041ab8fb7069d030e530867f034a174c2ea85630a6e40840614537834a174c2ea85390a6e143c286924d0eb62a9470683cf207d030e860800b0a7216f4285850f0a1a49343af875b16fa29bc06183290b1a4852537c50b0a1e493485f8e0d021e3edc65f40c3a1822df410a8a6f037a030c8568ccc94df43047cb922705ca22268578fc28187228c0618e72834b158c4448563249a401c53081a522e616342259112834b19e49268563079e14ec0728b91034a415c26b8a6ea2e719e42b1924b034a05e47d548958a16143c286924d0ebe1d6c10d8f010d4249a447b849f0e1e09a444a854496fb45cc181c30312422df448d4303a3ca0c1c181893aa3cb254c1868934a2e7153c8f250078ac61e4c28691730a8a039488990070cfe06967d58e390349401e2b1879705d6153c285875f248e17bc2f984f310d2401c3e383512182479666f8add23ca4a142d0925712514a162a789b70eee462292bc5a112b635144c252478ac6142c3af9247034a17dc25d90210b75491e2ce85b902b2054c0af85f706a213cc8f2c54f218247b466f5173889e134c03a91eaa227151416c879695bb264c4908add12a542fe9268fd724ad42ce0938356a07f0ca466d4b5d925226d44ad897116ba250a810d03f0db62a0436c9020a08743443ea50219c82323c3e38157204217ca81fc75b0a1a1f0c3e285b7191e08fc73950378a9e26e44db8c8512d9402e77186ca9fff0a4414b90290e811e7633c8563228a0ca43ce4fef8a921472696c2e305c234b400881ec9fcb17a46054fdf8b6e29ca7d4c00b01b60f1c0254f9b93862ddc4e24f6d8dfe1cda7b0c07500e61c42776c99707522612051c0a300d93b563d68ebe81c3054c76683510376087a019c0e100651ec67ef89890f62273a75fc54f0eb1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e5c14b86259556153c4ee8999136e412c7f845dd8526182c10d81cb197e42b40bf451383e60a4c3638efd1b4e1af41918d1f21d606920f9c6c5001a3e5c35e86a90a9e1e3c14886252182177432e91510f7212ac28985a103e5177686085dd1a561e6446991510ae21a4a312c6c705520c8c3648da70d7a298c3128fc105951e3e362800d0d7a1aa42ee8b130f291e2685789dd234a46ea38ac9d1128624a44cb8abd134d1a4e914854f1f2e2e243dc85a10a26412a2eec54f1f2e0c8c18c90c122a21ee425581f30b4227444a186630a2507ce85781f28a2727444a18e3f132d12ae82589b686cb1b9473441a5880206941fd4297a4de27420ddce5b1ca601b20dbd13d0ef2272a006c1b70d8a1af486e810b0d921b1c3548297001a279c4f2898b220e252418782fd062626744bb91cd125d00362a781bb036e003486f86c50d7a437408590b706ca27a446a898d137a276c4e491251d5e1a4a1b2c297037606dc00690df0d8a1af486e810b1b4e1b243638365136e270c2a68803210d0d9686e90b70aee197c867865f22921aa42a787b90dca197c8fa83650046144c25587148a271b9432f813f0a262a2c7588c591c5d144e2a789b3132a256450591711d662504148912c852f153c0dd81b7001a1b1435e90dd0a26177414b8fd9139117762a790dd1a3226f214bc6bd0d8a042c0db800d03760a5c01685130a9e437c86e90b7000e27a44c689db0dca17743ea86939222225c2e485c7102203b22eec1d91295144e86e89bb1f6a279214bc54f036e003436286bd21ba042c85b86c90d8e1aa414b89e713ca27644c587bb16c61a4c289899c83771b246bf8da70a1633442e681bb0b2a1274096c12d00d9144e4dd854f15d6001c45385491f26271c6448eb30b9a32ea14bc54f052e003436281b713b61af486e8469960e251214bc54f0d8a1af40db90dd052e27dc4de42978a9e06dc36286bd21ba042c14b86bd0d8a042c85b81b7001a437c86e86e50fae06dc00690df0d521af4362810b216e153c2898da708d2437430589f70bb9186e48e8de905891776488889711aa153c09f8ebd06ca008c6c18963240e38544e44513a1ba27dc4f44469a1ba11a44fb8d6d12f111a686e829793ee26320f9c981137647544db87ab155506ee0db800d0d9235fc0858da70d8a1af4354850b0b9a41b42ca814d0376142c2e68595002a437c86e878f217a07cc50a85650be2139c85190b524720a5c49c89870dca3f7214bc08d129e24d4886895c83e715042a38561089d06ee305829b1971003636286bd036e4374085860b03e6153c0dd849b0d2a0a5c00681e508d2142c3c786550cba394c622446f92363eb448f4469801a0794234429783761a5424d81f3002a1b246bf8da70d8e1af430581970ba23e042858e61035a0a5c5228b3b0ca60d1623084630be10a5e33b911a8377153c0f980110d8a1af40db90dd0d9235fc085860b19a2436414b83450d4e3a6470081bb08d201d42e7859720be19547e8865d216a45046ac4469802a39821a2c1f30e0a3e740064297842e2b920f9c6c50d7a06dc86e86c91afe042c305854f03e601b42888789093a49d42ee85bd0b9a4204383914121b20a5c61b8655170e42d214bc10b0c16127457286c50d7a43748e7840d0a9e2e1a0f9c6c91b4e06dc36286bd0216182c0968d7f0a2616542e690d90a26153c86e8e5b0ec20a5c85190b5231244cc6b38006836f1b246bf8da70c1606dc0098513025a165483685cd0ba2006433a8881164506de3648d7f0c1606dc0368789093a49d400c8675081a2b920dbc1f30d9235fc0858da70c1604a400c8675036e1d842c7846f0e0a3f8c1a241f38d9235fc6d3860b08d2142c00c86750c36165c24d86951776306c6c381f30ada06b40068b3b032e28c230dc5d10b9e1624237c9031fae2b92234c6c91afe16642ca906d1f021a542e6800b003207ce00a81e508dd042e01a810b0ba2173c6d3812f0d9235fc005861b093a0a7c36381f31fa61dd42e690d9150e1b1435e90dd0b7a11a44b289e913e6447230dc47921a6166223cc10f1c1a290a234c49d0d320a7c7a9835685430a7c576410b9b4e04bc150810f21c6057c2cb849b0b1a1a5436286bd02161b1c7e9815721ba153c54386a90c16186c2f984fb08d2152423c856f0ca645743b8879f18864422150cda7025e29dc14f86c914520a84036804902ba144c42c4a879b4e04bc36486c71dfa2bec8718699150e166c53b851300d92a1e6d3812f0d8e3bf48718293218a33d4543800a95f7182c7c68f8e950f0a4c8738aec854328a4873849b0b36054c09b805b091601b214fc29f054122562108bc68a1f068c2b785f0873f002c3828b26864b158458b42ed89860fec1fc8159047a016a0dcc75d05ca06e4783421181763a5a0d2c25b1fe903662b880d9160627643c98d7d15f6197444a897681b31e4c06c8327160600644e889bb13ce16842a78dff135a35ac4e3854b100a02946938ec681b32cdc32e8b031f2a43041768237160637fc2a789bb003227444f38f950b4219744ce90c1150e0bb41088835138e315c4b08b370b7a06942a080d91a423054854898a834b1d6c3af850d249a0694227854501ba002c85f81cb1aa9069692683250a1e0692108cb37239106963af81a5042206bc10d82c7073e0b0a287c07700ea) (q (ReplayFast.packedGroup 6 0x26145c98ade8eab247c3aa84568f37220422b475592a235bc6d18bbc8e3b29844c144579b2a1c744be8b930eaa1c744be8019130a26043cd85a1131e0e5c22b479b803226144c08a5b0f360d641b48397131d1e6e3aa8a5b0f36262c38e897d12fe2dec0df8939157a495448f4a5b91d61d5438e897d12a2115c5f3898e8f371d5400c89851302390433f898f0b4229846b88ffb193d1d564b3871d12fa1d542b888eb130e213429c898a8eab261c4b3871d12fa25fc48f82f70eaa158c426898b0cc224e401c8bb28eab259c48f897f130215644c3877f00322614280898322de303238ec98712fe1c744c184311302152c00c8a8b13091c764c3897f130200644c285010a9e23ac73f85631ad6254407a8a691272247c18380b112ce3d0c01c8559176a03e464281bf018a262482385430a82014c3cd86308c771fac5554107a012041a169c77f0eaa18ec16944578032261c4c28939172625444c0854f1c82262c54c86cb123e262422b8d9512fd115e33182750dca1ddc52d871d08ae2f8a52dc5590162296a60ac1a306360ffa5f6c55b13e923ae85b90e10d8a23ac6b14bc78a9a260a267c4cf049a2042428c5d501ba2a9a31fc0830c7e2d9442886f1147d2eee1d88c9a975f1ba41d787d697270f5c8b58f890fd639044c54b8b839a109475941d58e9607525c4c76b18412e1e3b58c2296ff1dfc5c94b7d8ef2309a09ed0c10279024692680908ee342f43b842378a4608da076c76901d92c962a79188962f493475240ef860203ba584c0151ced2c0e143913095f7155c15143b58f560ed256fc779112118fe3b4863e95171de48cb4a878a1646c2518c7691d7928be2868e8c810f04c404341f3852a07ca516c29121f528a628692048eeb1de4680429d85321dd20fac2911c5504ae0fa8098817f0a6c05f406d825601b2098c13100d9038e071806c816b02d403640b7816e01b209bc13700d9025604a806c814302840364097812e01b205fc29d00d9027604e806c8027004c05f40c18026030209dc013027503ae00980ea8023004409d40e78022039a074c01101d1242e4f3890b1299281e4f3894d1342242e48589b093e7250c2d0893e924710fc2b485449207153c5754859831617c23c4c9f71e962b2a140c0530d8a1af44f389e913ba197c1408fa31342153c3c48aca827b3e5c09e4833839649323c4c30f12990a0636286bd00a627a43c490dd001a1b246d386c7137e153c4f389dd0ede3e5c4198a0b0ab624cc0d08565050217cc2de90f485030e94024815302ba0ff450391a5050208648d4483396fe28fa3c8c54f14b11e2636289cb001a27544ee80530d7a279c86e83d48b8317040688bae8e4f26cc49289a30aa61c9a176c9d10fc6275209ec97b16fe2c244d0405385da014c00686c91b4e1b1c36286bd027a43045348a9903420c742a48d1d06b23f4c3c487e312c224bc4dd80b121dd1e262a78965129a26fc4998e75131d04f62a782ed0d8a014c3648da70d8e1af4354813d13ce27744a68b7f19be198c3c48bec827b003402986a9027a256c7738956827b0bb409e8791001a1aa451d88d3063a3b9c4cb479185da04f441980530d8e1af435489bb136e4a1449f86e50cc62e544c9831d13d62a445e08898827b0bb402986c91b4e1b1c35e86a9245204f44dd89b7250a24fc3728b9513261e2618e81a11fa63472237c0d9125d04f635486bd0d8a369c00682ed24523e5c02986c70c163b9c4e88943139a04f43728523224a39445ca85bd17d643a44cb85dd077e34dc4f5413d938204f45f58e5085db365417690af0d8a003402986bd0d5211bc5be878912ca25ec6c6894c8f131f8c06c8961125e26ec4e885378f1226b2237cf9708de14dc4e68ee7136d1e2605886258ab23cc229bcf9708de14dc37289bb1dce274229bd0af1f2e1f5a237d0af23790bb629b89031b2a0e943128053001a369c36286bd14c206843c891d508de2164024878905d9216635e86c5001a014c48186250a6e29841d28d951b4e06843c891d508de1b24363885905020ffc3c4c2eb13e511be8578f9708de1e2242cc07700e613ec5c547918d921b1c35e860b1fa632fc1fe8db105022c9412b91390d4d14de4818d95074a1894029800d0d92369c36386c50d7a14dc7e981a107fa0a0412b8d1d1d9a1e4442c4537874a475429b81a11a3a0ff41758791050201dc71c85bd124627ce73991a4924742bc7cb908e8a6f48b40ab892307fe1e4429b85f909aa17ca491c28100ee01cc27d85f90bea158c2ed49039b2a349c1d286251b4e067419383fb02b63b1a237d14308de44cc4a89035130921660d08dec8387430442c81c3215e32bc7cb90c11206248c70886e509563cb2491cf9721821f5a481c17b0fad189635e86c52182014c00686a910b218940e1cad5038635722b3c567129d070e8a38a2f0dca0eb40e189368c4b1af43628053215e2164860800d1f2e1aa4312485993ce03644b0892f12ee26745b989ba8d27265c28089928bbb2c7c2058db08a5703940254513945a03aa11bd06915be482c2958b59019a248a0f9c1cb037902e620c903a80a7369c36381f305263bf483c823706322c4c16280b900a508de289860b03e61b1c77e800d0d8a1af435485dd231e1a4c8a382370f1f16fc4b783ad132908de85790c11f2e08da349d0af2182) (ReplayFast.packedGroup 6 0x1e3c8a3429794720a5a657c4f5084a12125bcccfd13652bf64dd89b91ae62e62312c60b14361b14804862b1a96109421080771d32189256ccf5d0ec12b1e14f87608c7b0a4431e9222943f46dc50f498b814a1e72496c4cb1ade10640664909989a115a438c6df1a5120be0cd8f2a9057285c87146258d421a9426e849e88e3195c0da874087570d3c8c3817f04ca195217bc34f07960f2400542bd8ef630f20f0c3ad2229033631781ad1b610196032846f166e03bc4f3809919b607844bb82bd1b3e271c0668870857b32bc2a4879283c3019423791c7195e1b7c7fd8e0f14c218e44e386091836079c6d884191add03be0328caf01de41d43e782b101b2298493940ef8c72019423780ef1c1e02c48e381e112ee0af401a8cdb0b422e8c4e38d790c4a20aa15ec46f1976115a0f0c06501de2cdc91c81e1063a18e4032846f01de383c058803519b60af42a48f30857b32bc3cc41e18c72019423780ef1c1e37ac6a2836d131600d41b48cda81df019459b80d9238e32bc36f8c0503c209cc3048c1b03a203bc6f58a3905ee00d414b8d2b1c86380c86382bd14a24934206826506a61f6450a85bd22750bde237897705ee28e459b8ac684e7298c83a41e1995e3fea077ccaf14c5019665781e10f321b8c23889e300ca07841398947064e0c7c6f5911f01dd09ce6578afd1c1d07862b880658dc6251c65791c70dc636345318deb125a11c44f187e31212233437386e90c6a30141868273059a2b642b68563105627143378039177609d4032882f03c109ce65786e31b1a298c6f589750dd21b9c23889e30fc624b42a78639223e0c3413a83ab16f209cc40386b50b4e3fc26c6c6390a9e1b8c496847113c61f8c6578e0f1b1a16844e7803508ae41347d88deb14c20ac4650921e9b1b471c53386e3125a383c31c8563174627120c6c3b1031a2b12238ccaf23c2026466d86390a0236346f587eb0dc632bc3ca87930a92367c4e285bf138a368418c84709b4327143bc854f10e6487a6cfccaf14c1363604c8cdb0dc632bc3ca82b10f260c9c2a486391b1a29844e24d8d8a0216fc2384d8581c6150a66dc9d10dc6273a657c675238d2eee3bc8bba97c725dc4ba90af17c625ca286c5630a1a3d5c2a185d523e52b6e33a8d84955f425c3ce4a2b8c560e346d344db945643142ca859909b6002a515c135145528f61c7894f834a0b0a48bc3af0de61f5a424c98910221bc442447db881a3d6439a479d85221f6a3a6c0590db2287a370cdf50ad203748ed853e89f72a043e643e387c613ec4b143e392a60ca41f1894f242e1b8448d894f12a603343c085670e9a20d44ad8035122e115a3a6c7eb16e225821f1c32907c6234c4aa43e392ba246c49a894f0ea625642b1884d1c220f8a370ccdb12b11b2e3d485e089f7254c3f4891b12a61fdc4ab43e3926a253c1f1895f09f610a4365895d03b622aa365c3e3180a159c4a9894f0ef61b821f1c56712a6253c3bd86cb07c61b863ce89610fd61f5a1f1c6110f521eac4ad83e308ad1b2e4a789530ace24d43bd895d0d96259472089610bc2198c3a6907c8d97253c3cf87e5222913ee2b38953129e1dec60284fb0bc239048c689648bc3254c4b087eb1b1913ee1948bc10cea18248fc8a3d18722912060cbd901810a161428969126e25cc4ba919d0dc10a168e48d5d075a0a1488f41c38f3e2812082ca290c2246aa060ca610cea158c69380f51ad62a640828aaf0a82150c82385bd0ba623dc56d844f002a13ec060819f0bc2070c3188a1f047e1f3486086cb195d070e3548a810385030608a85f902ba0302657ccaf08ad1b2e8db91a289f713ec25e8059143d04162b1879701ea041436585bd1f5617dc2698f568d9735ac33a8a990d9621cc860922a8d9742bc22b8d3b195e1eac3659270995f42bc86090b7195e3eb46c6c95d200e253a51bca3713892f3e3558bce9afb09a48d04d3d928234f44e34c7b98f627622ffc95920e217fa626c5a11899355e4d38d570e2648a26abc9cd20ca273a591c12312360bec4a74863899634dc03b807303ca2c8c4318e589a6f368426540a98b4202a2690d0c70e81347e49480b1136931ee0ed8c7a9a3320d44ad4ce5966e488208cd1d90e21025e04e80970231338e2ea8f1299bf13843884cd18762472a5c2c0cd170932ee1788ec09973066c39484f71e55327e3bc8ce499372e4407182df0c26196a32ccb9119c6038c32c81e9162d2fde3f08bf6991317642eb800a988b1ccc686871090d73b644358c44990b0c745484c578ba61754622ced9001609ec3994c278baa002a611c4490896483a610c56f196902262e48088981b0f141e3800a8e570a443954be7a02607d25dec2a907f60fe40d08bb384fa016a5c9cb9302fa00425c9d21b02fa04ea5a0cf3505c127e62b289f895170bcc14381708deb1bd42174a5b8ede3a7a4c4c5c507621f620ddc00d03763f843164967931e2d044a841bb8c2206ea1d5c3ab031a0f7a22bc45713011e6e0c180e88e3b06b40e7445788ae22043cd84570e3a0c8c026479b92fe115c38e9145131625f449c86751bb6247c2ac845d861a00e4304845d1b462af23aac54f0a3d1c7622b86750e3a1e6c3c985710eaa25f41588951123e02c44bf854b12ce03344a882f112fe406449c47558f2615c43aa898f1c82262c365812b1312))) (q (q (ReplayFast.packedGroup 6 0x29440218061008a017c020805d100e1e9c75688fd12223d643f487e111e224540cd83c7152a3db68cf81ce9eb33d642df8ad912013d663b787d49d5b039458b41fb837e07ec6ca891083f7243433b86090cda01fc03d865703a207ea312c4410c4a24346ca8911058e06fc3368eac9ea71fb43f98e0b12293ab603f807b040207ec17582fd061e074447488f1181a0b82312c62509522442312c43d0c120b1c594867711f2189448a86cf0c5619042318ead230a016a756c0551c2e06846478cb48c4b110c47e8609058e2ca421e862511ca07340e5805b1bd23ab4778c7e1000d3ab6175830f058a0e34478471b91f2189618487670c4a24347a98a5f11e90b1e38d8911058e239418487671d5a2454312890d1de219c447a88f91ea71f8419b800711ba23f4789c8511db2390a778c71b12220b1c47283091d5a3af645389149d5b0b1c472871b12223a367468e5712193a363b38309160e1fcc705c39311e11c6e705821d0e3624547208065121a01fc040888111ea19bc38c4499921a087424c471b858e239410e8e0b1d5a3a144788e8d00fe020407e890d00ca1c6a756c2ef060e23a454c88dc9d1b1f8c4868e8d05d62dc2746c7e3121a03f633c807b00fa363c25488dd11ea23e4058855901f93a161b683010fca2cca705c6a90c123a12163c2c71222382c8a2890d0fc62454789838f24c9382e1638911043a126446fd14512191266389806500fe020438d8eb10d52197470542c7858e245424c87e111be3dec50842c7858e029424c807b00fa0f847468b6d11e20e3c161832101fa2372746c3e10932240a1f0c2eb061e0b0c1c788f0858f0b1c46e83131d1a0f8474682c711ba0c4c24c8c429d1b2db447887e11d5a2452163c2c711e20c3c5b682c906b22cca5b6c7ef1de22452163c321058d126624c82fd061e0c4c47488f111ba13b67668ebd11fa203c47a44998f06126475e88f516da24543048b810cee02ec3d784ec96db3af447a8b6d1d9a23f43b18e8d10a2390c76c8b0712193a363c18b8096db2db43f0891496db1e0c77888f1071e2db4161449989323a3448a82c9071e23c4778c7f315e62432746c7830fde23c41638b6d86422e0224cc78300fe126432e866d0ce2243447a8609170228443168b2906420c5c367915311e223a448a8d5f11d912666ee83e1922a0b241ac838f166623c210ecf53122a126410e83e116da3a3453189110ec635644888ef10a92244430888f91702153447e8443157621448df90110a893a365b6821d09323a3453189109d1b2db424c8f53043a0f8448a86110cda19c448688f50d7a18f45948e8d1d3a3acc47e8dbf11b92db624c8f53043a0f8448a88f116da24443b1830f160e2434565867111ea3a3447e800711f12db6478849916da0bac18687990ae223725b6c21d11e212647a983e1122a2ccc740835906ba0e941d688ed11d21e746b8809317dd0f8648a83e111e241d43f7914512210f8653187e1122108767b68f591ea62454472876b0932184410e835907c218b45b682350d5200346d386551c0224041be87a320ea1eea10ec21d07c33db44868f591ea6245424c861100fe02041f0862d0dbe1aa47c043e19eb21264308862d001a33c4353421d9eda23947a989150932184403f807d16da195410e88f120ea0db418083e096db3d6424c86111a0508763088499081a3d640da81eb043a084c7e78b6d0e0a1a5c79986330262049c7794b6d8c22194c5b68da700da049c223800a96db18cc34f8407096604dc7c2421d836a2db410e4f8999f62e4a7b6cf591bad03fe35e80fe9eb3231c47284991eda3d64461890c9eb323944638f6d1ea6245424c861100fe02047ac891115b6033435486550dbe3e063f1871a9edb18a47a9891501fe24347ac89110c221a946ca91389eb31dac18486258fda2c1a07fc6110df61a82013ca1b004e1b1431590090c4a44e2013c0ff004d3d4e24c88669e271fac4784dcf86260bf418488dd11d22394108838f1b9d3c3e11a8c8e9df303948084ef19d7a23d2766c54d11f1126633b86751222197424c88e50612293c47a8ebd1221126633a89110cee23d432e84991d7a3b3224cc67512220c4c24c88dc9d9b1e4448844999d9a19d448882eb061e0bf447888e905222c4c5af8ef10c96079c0f4849900160b1c16281cd06f20aa410e848f0d453bc6308865b20220b9224cc6110c96079c0f480b70016126434f4ecd885219dc47a86751222197475e807b0102117a75ec55711f13a962e385c313813a7e4ea8c9f13953a763058fd49d2f0a447874e8d8c223a7273bc19b0bd63db2739c321203d396e10983549cb3185c24e8271236e35fa728c56524bd227608981170ade349a3fcc8d5112e1fe233ec89d0cf90bc61528b23126e0bc448c4e3f932e389c4b84e39837e366a71ac777166e42bc71389988b3f26ec2cf846e9c5f19745274e2b84f6068c80f83ff0092405a70ac05900aa16ea6fcd24d1bf12cf61488c2f167a36aa706c6651bb9380e18b80929beb28940054ded8ebe2e9492646dd8c56090436e4deb8cee00226d1c0df05d20f3c0f48da300153796919916905c5368e2b2924d19c500764a1895b003a26126d0d143245d367e05f87609b1b49144b6478f8f1e1f526bcc035194934ae7cb8035216d33f63bb8d6099771684854478f8fae) (ReplayFast.packedGroup 6 0x22f238dc2eb0056230406f83250e3606642ea811b0bee11ac2a2471b80562304005871b03ea35a4815825918291c6e6068ab9116a30bc38d45a98baa16a2403c8a1114a0c4c78e855b11791b8637088d08e331c64468478f8c1a30ca38cc76f0e311dfe33388a48efb285c10d914e8e3f229401588c10dc231bc46846e18eee00b401786e518ed05a630580531cca1cc42798d4b0d3d00ae0b488c50a0e1df4015802f18c505a637088d50efa148c45e854d02d11c6e18288a88e3300b4017865f23fd1b8631a80188d0b148c2a581688c5f19dc30484431576195c23e8b3b035a135c926904e8c4b25b42a6896e8ae7152453d878489db44744f44499a27e26942ab89b288c3197431543e18436084c09881270926016a1efc07300ea0bdc0bf43d993a239044e942ef9c76272a163cd790f1d0a9e3178407148908762a789f683f749340d8c4430dc103f63b786df15622232040c75b249a06b4316407f8aae2baa00bc75b002d01ee420906080c30314553405f80da016a02ec7e115d501163f389f68083010447040438986398a020c07b122203f447e8ecd01fa23f403d891100fe0c4c46e830f11e20bac3b7805d00be010c0308041008a02046dc81a30362201c41488f50ade07ec3f387e1121a2454100cc0b196907ee02e805f008601840208045010236e403d89110cce0a8c47c41b180f6244403f830f11e2017402f804300c2010402280811b72199c0d88ea320ce24520d8c07b122201fc18788f10fc2373c48a40fd80f6244403f831311ba0bf4474830911ca0a9c175805d00be010c0308041008a02046dc8667185e2cf40d683e1122a1d8c3f08d5900f6244403f831311ba0c3c47882fd11d20c2427688e480ff017402f804300c2010402280811b7201ec488866701fa01fc75e412385323f2207ec05d00be010c0308041008a02046dc807b1222199c48687e7112501fe03f8af311c901fe03d89110ece017402f804300c2010402280811b72199c56587e91c1501ee07e89151c82243409180fd122a365402e805f008601840208045010236e4720890d0cc601fc0d8807b11c906c602e805f008601840208045010236e43bb8d9511ea03f448a8ea31cfe201c41488fc80ff29a4474807f1566239203fc08100ba017c0218061008201146dc80fd122a3904486866300fd048e47887eb00ba017c0218061008201140408db901fa24547208d41121903f607e890d0fc6017402f804300c2010402280811a8236e203ec0b1102d01ee040807b00fa1524482856b11ba23e41838c6681fb03f4478805d00be010c0308041008a02046dc807d036223940fd812311ea19a44828d6b11ba23e40588b3080ff017402f804300c2010402280811b7201fc03d82ef1ff9048e02e805f008601840208045010236e4342857315520ac446e812311fa41a45c288e883f7239402e805f008601840208045010236e42a48a6911d20bbc3bf81db03f615cc55488dd121e23f20fdc05d00be010c0308041008a02046dc854914d223a40ed88e505de01fc03d88f50cd207fa0d8c0fd189623c207ec0810fca3a1447280fd11f20064480836905ea23a418688dd05d61f94040835907b22dec41a88fd167a06b461740fd9d0a23943f2808116663a041ac835d074a23b407e83ad11d103f61498b7b11fe06b40f6807704be0bda040c3df11ca020447880fd122206c47208e85122906c607e8911010223c41ef81fb0eba24343f5821d036219d46d886290402210448a4201810223c41ef8200843b03f424c891081fb020447883df11ca1d9c07e890d0cda1fcc86440fd87be239404088f1058e03f4746821c81fb0f7c472808111e20b1c07e821d922a0db43f78b3281fb0f7c0fd81b10ce61d746d886291081020607e890d07be020448881fb0eba19cc10e867111ea18940d88db1039e18a42108239017e1d04230873a8c4b0f7c4728e8d0e36245210ec0fd121a0f7c472808112221d9c163821d0d9e292c48a421d81fa243433983df11ca02044888767058e07ec3ae8dd90362073c56580590fc22c2c48a40fd87be239404089110ece0b1c7a98b06810307ec3ae804300c2011402f804100ba0874403871901fa2434032807f0102189238cc71901fb0b1c1ef80fd11c91c66486866f110223d21efc8df07be495448846258c4a1c621efc1fb052223a414988ed058e01fc03e871f11e22db41ef471f8e3e1f8448a8bcd1ea6243238fc865152a245403f8081071e1f143548bcd0e3e24321efc3a707bd237e46f891110ca0b1c2a78b8114b12a563b18865058e2b2a432c1fb0cba19c443248df91be07ec3ae804300c2011402f804100ba0874403807f01021c4c03286250e32197433788658c7a23d2312c6a90d56245433a8864858f07ec1538a9512210a9e18482fd11ca0a4447442019d0a23920fdc2c7037e07ec47a862512220a9c486866f152a0802153c625122219d43048e41228a24544728a9501fa3c8453088f111ba23e447e836d054d2a56175804c8c4b2a547a9862512192a560fd88f50ce2010c030804500be010402e821d100e189448686e31d6118960fd88f50ce20b1c0df82010ce60b1c304830905fa0c3c18988e511d223c446e81cd16be3acc76c8b5109531b4439841fb8c4a087416381fb0952182433b86571a8e1b7c76c8703035a)) (q (ReplayFast.packedGroup 6 0x1040148810900300a40208800901300a4020880a900f010440447fb80821fea3dec04116c91e6e6d084568eff19a450047579642256238fc37921111b862b78d1a8b530b943cd82e085773c7c4c642019e06480a086c20106420434120c1a30ad21b8465a410d8f06080415d854f021a16a456582a9034615a4190865d123a193c210860d048234722d4c78304020aec0d1854f021a0c8427a8acb084a15a432e891d08fa10ec32742bb857615a419085a90dc2437238dc66713b1162e911858a8e332e4c2a1464f816e43c408b4593a1e215020d9c1b30c1a02da2c5c0b70589114e12b8e2c871f197c7a542c19dc6434215ccbf113a108f64a0866d138d080615d810d0f06162c1908201057608f427a87190b260e3c3a284b5098615bc0d190450bee0164340873108fa415c93e85db022e0ae437d84531a7e00547c842b985720b041108f61087a193c32881bd016d1c66190838f057608f427a81a30ade17dc3a284c306f20fec1e1800b09c61b763408730847b15bc154820103460434190823d09f232d42c98e1505263aca11ec7830b1508062b781a30f0608f41008a7905522e3486e823d14f2043423b423d847a0c843c185bd0b9e1744005838f0dba34bc75190dd1806263c1bc83c104321d5a36ec3210b9e1744005838f021a186e3c187b30b17437423bc54f08ee250458389c688ef153c0038acb127e19b44dd438f8ade068c27c8e2b196908f608682bb12f61d8c1c78acb126e1974333823c871f1f844bd42bb871e0c8423b423d8cda25cc0178976840313d42d685f0821b043417e82bb0ade08044bd879f06421f840d1876f0b1616f411e8977196a186c57083fa8c3716743cf876316c108f6086866d0e26162c2de82fd06420aec2b7820112f61f840d1876f12da08f41548379071613d42fc84c3096a3d3436f86e50dc625cc4ba82a30c221a8c3128e010886196a11ec23d034a34741fd91c1030e3b8426a85cf1c2a17e22c5c2bb0ade068c19085f714f213d4154894e8577043417e82bb0fc21f9c4bd8af312ed0aee08682fd12da0aec19081a30ade162c65a86e118b225ba2c5c58b0346488c3ae8321084218c415b81a48b17162c154804909ea1d122c5c1a308f70c8411e4477834627fa15dc65d0cce18f44b9410d959e043491182930ebe0c840d1856f127e0aec1ac82a9071a0e3c15c894d022e3cfc1b489430b5a162a15dc2bb03460a4c19084770b2611ec3e2823d880208f468e45938ade068c65a8f7107f61b848ac81870bb511ee0d183210e8a385468e4477a4460a4c3c18b8d0c3611ec02b85ad092211da23dc4210b250aee19081a30ade0aec3c184f509f20e4c91184210b261b744a642bba44610843ae86310c560aec23d811c8dbb0a4c49c87a50ec61aa44f987b88b271d746f5862b001a1b72086c321127e04342a4854d1282068c38c871b0b9a164a38dc10d0a92068c38c83210e36164e2f884f50552164a38dc943021a1524567893f0402253484b876f159e04342a4893f040225340d18719196a25242a68941128616f42ea85d300161c6c19083f704ba095c6a8876f159e1c6c49b8a1915c6300c49c471b8f462b822d4c1a3064217cc2d487450ba613d400582a910f91c6619087190b5a35fc15481cd05851c660868549159e24fc100894d064215344a086e1129216742a789431c2a425c54189470c160b0c1628eb3039612fc25a924d202a02da370c4f91ee238ac342c5d3184d08060d18321040228f230dc56f1ce613e47b8827b24e90436567861b06420b0c16281cb039a02dc759860d1652252449f854f0546282c32e894516a232ac08688948c370aa41c7894d06f224e43d283590f0610942a787bb0f7a1aa42ce89f320c237ac0d184f50ade365c2f8847d0b9a354a108c1a3184100b63358c968057488c30d4029914a22f401588d500522324016865d0ce219b445c88d104221a1445a87e90dc2001c78988c08dc300ac46a8685116a1fa445e87f711411a16016865d0056235433888b90cda234410880291192182445e854f0d0a22842ad8b2915d61f8446c86cf14e613e43e6873b04fa323a342c029119200b432e802b11aa19c445c866d11a200bc45482110c121dbc44f84e70536496405f44fba4f6195a273cb5f08bf3b647fb402f8c1218f4017421180522324304802b11aa0bf41898309061e22b445088a9116a0a44017cb2921263aca016c8bd0a9e00ac46a802d11823ba42a68a590fce1f843f482eb05fa0c4c18488d111b222d445688a1115208441c781a3181613ea016c02b11aa00a4464802d05fa0c4c184830f115a228445488b501be2f9c61780770896079c58b402d8052232445e854f0056235464b8a5f14b22b2c46888b90ab61fa422188a1116a29e442891da805700a4464802b110222e2015c02b118222f43bc8684805700a476d88c880531c7c2a788d50e3200ac456845f0efe1dbc0168029005e22ac32188cd0dbe1af439b826d114a0bf40ff445f89ce13e445c8665005200bc40b845e805700ac46088070dc21c6c4528d271e3a0c3c5e888b48e371b8401588c1100e15a438d8f1d11491b8640388290056230406f832510ca002c0cc85d516561b844524865900e00ac460854910521c6c06f83250efe2b2c3f387e911a222d4606827b182920a645c88178aae) (ReplayFast.packedGroup 6 0x26c433a8eb712f625345318d8f137e2594591893324a233a2443c13d139636544d889bf0032152c33a8a631b1e25343ca82b112ca24cc1758ce912f504f66378edb003236544d889e713ba198488c80c11266158c4438ab3134204f418c8c17037e242a443cd95018224cc4d8894d007226fc2ac8965060e02c44748d95137e158c06089331362156400c801d0a02030c4b280b1110e411c2a18429129a36544d889e713ba19846e991190182190c45981db00a625ec3188de7037e23b2443c4190ea9219e12f8efe835b06b40f6482f93de11da204c60d081218aa14ac29517491fd636888b0820f003408347a1815602cc3fa4445888a32ca3c1ce110ee9053608a814d01451df64e987e9132d1dae4da854f003a274c1518acb18b2155c17e89a71382203c4b847538c321df239ec3b318e91c5639b84f309ee20bc005463b863a2a441df8f891f9d15ae60289011f2d14e63738814895f0ee474543d9881e2442176d111231d0b3e30786090e7907563bd82ce82eb031490c401d8f060bb44cb801d0ef60eb425789cd02ea0f64482863a82eb12bc4e681d5125200740ba89d1128614e44e087531586269a29cc17518de27420bac2ed132e27543f28f97095e27340ba801c895f0754494801d05da265c33a8a670a923b6c4e08881134e14e44ea889f228a12bc4e84539803a0bb44cb8675075a1dec3c183d910ce31a2257c45d1285075617681d50ad627320eacdff134e250c1768997003a0eb43bd866903b60b3c4ad8b0517b219fc29c89d0803b25c400e89d51c821e0c1ec82ed132e402c03281d5063200c4026845719fa27320eac95b003a275417689970f060f643f5894303aa364c22b41d5803a21cc4ea401d92e2250c17689970f661f9425789d11b2a07546fd856314ce2ad44e6876b01861ddc5e7801d1752273a0eac971095e365417681d50632013492a8c17037e1c52150c09d054107564b884af1b2a269c4e087791286274433782ed132e1f943cf87b3110e256c3b5801d06020a643d089cf0c162bb428a89b5152e177454c86751252347c5c389cd1ade2eec20d81d4895f0bb44cb87e50f3e19fc6b88ffb1252256c53089b513822eec6a2845713821de44da895b05da265c3f2879f110e28ec7968083095e243c48b88bd121a3a94405490f8e26221c4e780471b36089487481ce921b1de43f2879f117a1bc43ea456b94ce15ac58742ed8f063654176890f13990bb64d389d3121a1ffc1768e7f064644444da89290ab218d465889c1086210d44b8829114110bb64d389d3128619a431a854f121a0f5c4948915138210c43a989711c7e0c744e886e505da30b409142ed93a200746ab8ea305d924564e9854f121a24544a18de714c225c433f89d1003a2b446fb82ec922b274c06189a7136a24a42ac89430072256c1838d1f0cd218d46f3856312e22d740ed81bf01f203142a188f716ee273c30580531b360a84488c4452305243e4e98675009a299c53182b105d60c9c2a4895b125219d44a1888114c2269c68f8d23203124363bb877b139a3adc4b8490593a63014480c6cd1ac523fe1498b1a91fb182484d862c91f31b94330927e91eb0ecc478c2fb18e9192e70086a30c962ff2255ca730f99075e0eb84aa91db281c49948e9818a03e22d4c6df0efd0a6e14d85a891cb02fc0718f0691c32d4c1e8473d8c1a14940dc46478c8e1cf246fc61111bd1dae4ea876b12b5237e38286a69033206440a48dd934a19a44e148d98dbe1dd246ac0551e1208e452348d3a1564252468c6311cf618ca421c66712791a3658a8ed91eaa002a2c0c3d512b915e630c86a4898313043149094894f256c78589848003197c00082498f4e1b943bb84c90fa900063bb8b990cbe092446881731002210c40a87630f4e1b94346858119aa1ee40a58227094e15e43fd8001091123463d386e50eee1f5a124c6e50e2e09245bb406f80ca01ba462c60d0c1e02da447c299118a002a445c88b0dd6223a466cefd218923263068760918b0f2c47d406f80de2782460cf5d026e166245ec6b30d621ef245ccd67129646544bc48b580162ae413081f2915b072c54d48658ed62dfa255c7fd102108a6658854f10ca27044d28959124e16845e941ff936e270c2558ba31256363c0ff854b1b2107fe4db89c309562e8c495832713ba26dc4e68f31014a3b1c4698d2683fb076c01c82fb03fa07fc6618229015122a64e189c71d92272a3fac7f50f79229649289b3086a268a44fc7e5075a2efc68c489381b248a444f86e5112622861d685389127265449d8c55132114e644989c10f5214e2449c7eb11261b940ed8cf71f8a3b4a44fc9c3139a26646ae87eb10691b2e365895a912720d44a1488d93960acc4ac487d9aba20d44e648658b7e3f144d38c9112511fe66cc8948808301043fc40478082011a014c02900823a3a424c02900822122267c0410052133a41cc029008220e231fc029008218fa41fc04100522df2054c029008202a20eac04100520752076c04101d90716014804103890dde020837690370104014881a80770104014803a90530104014883e824300a402081208de300a402086f0886701042194821808200a44104817808200a46c140d38052010406940038052000a3fec0290ff91fd601487f4902b00a402089fc902300a402088149017)))) (q (q (ReplayFast.packedGroup 6 0x7c2b18e7f109a41d2029cd95020e007400f87e300a619fc4b080d90a6e24ba029c16900a63654083801d0b42182c3b487930c5615242b180b882d33654083801d0b42007c3f2867514ce15c42b1812b0e963592095c01f228a09ca032c4131e31007e09580650c12006400e909700ca18343078609003e05a418c81b924061e720b4c0650c1236540b492290c1603bc00f817b1cfe0ab2095c0650c12006400e81690c1603bc3ba4065803e0194191804d003200743d992011cfe05a483b8d2b06d23b9c1ac822f025607340d281a100b612940f589c71386220c372886d0fae0e94193836708ad07ae1ac801f00ca39fc191804d003232c400e8d95240249842df8f31131608da095c2cb058604ac911408b81160b420bdcd9502d20064914801d02f60364060889312e60f544b74065803e4954032865d0cea006400e817b05220c6455a91110ac648f47838f7f24062aba0bdc019003a36540b481eb127624844c88969133221e40bd81fc83d736540b4801f003200740f590af050a25244bb89d903b62d2c14b907e850b42bc00c801d0f66007c0b48d2b0ed20a14484829780a617fa0f5c50124c20a5c3498229138622844b74065803e365486387930f2a3fec2b182eb05e222c415382b500ca2b6400e40659942007c6ca90c70f6605a469582c70dbe019460d81eb04ca097c65484571a7620d44ca8d3d12dd0bc665081690f6634ac00c829709ca0d941634169803e1ecc6959145003200744268c4b0cfe158c7fd9077058e1b7c0b488890b7e475c734413982ba17e2066c00b09e6174c60c409f895a146a00fcd950272158c42680c1019a007c3a583291cd9007e6ca813901ea158c3d98d2b013e0074066884d01821e6c0ff91350b7a15040628f570852170c2e29229215e16842808769003e2f8c2d0876906d228747a2822f05e201ac1438509102a202c3fd88bd0d6a277a0ffc563109a182c0298ac707b2143209cc0cd013e00742808d950f6204e442685490ae207fc114c5bf046d07fe09c884d0ae2365406687b112b225bc4a089c3124e0a1c0ed88dd176a38e47cd41399b2a033404f87b103fe033404f8d950f6204e20ffc01d0b4236543d98d2b0eae1ffc4b789c319421ecc11488a8827304e406c8cc8827300742c083d50f6607fc43e40cd813e007409c86750cfe0c0c066878312b1033609c8675060619fc04f801d019a11bc365857114d2397c34946cb924e0f5449540cd803a1684280876901e202c40668fef14d10c0e09c867f013e00746ca87b301ea379c060830310c6397c56e829915da1b2a431cd95027219fc6f380f50cea027c00e85a112a62574708877710c62eb43058beb08ad04e6530813890c71da47a246cb933a266c3558ee682730ac46b881388d2726541ea89988273027c00e85a10a0236543b480cd12aa256448d85590b7e04e450e84190d522b6c7a440cd8d26007204fcd95003200d433a860908ae1b2c3a588631ae2227c26581e7019a2c7c20c84071b0e1b7c04f8bad124235bc4ca489f9db60062431cd95003219d453087b18c12218a3a5c6090cea298415888628d97006433a86cb14c23282365c7790e96006433a80351ae20ac48dc8a6112b2249c73889408d271a4c75089208d27168472f8ba3132907be0f781f10f62099c6a6463b863a0efc31d82e305c20df45c9810f053a07b22ffc60b231e086c87686a104ce07c200fc01f003614822cfc09321c5041e00c8609020d0d9e50683790526024c8e24107806a0034083913915b50c9e1b3881682573c0c02a8fc0813304f4349889f064e02642cf87eb08ae0ea4095801d0bfe402c530895f0cea3c144ae45ff8fd6115c1d486ca8b3f115c7208ee300ca167c55a83190ac6013483b8d608b3f3b8c720806508ae35846508edb215d02661938693113e115c09e8e41166e2584771809914c2158c3cb8ab505d625dc4a4867518f502667208099003a019459b83a90f5622ca193c89f08ae1a4c09e8d951c820c9c1ad82890b3d0c9e22b82a5064e39043f5854f11ce23a469280651ac21de46b985ff124d23a633a8d3291cf153c3f5845706b60a241528e4114c219d404692850eee3a22459cf6b138d227e439813c8d2704f4439869290c719d44314693827a36541c9812b064e24844c88e41003a227c7718693132615644598969168a19d45308e45132922ce55a8ffb0ac63704718899491633fec690489fa2520c9c49083591326115c4a982891ce224ea365c83512b10c9e2b88797064e2a6472080c11942036492a88730256299c8058457146e1b2c5a287eb1b26023449e88f91289221e0988350904f262412a8814836f06dc0c842ef8dd244520ddc49b001506de4048826827b221c304867505de04f44e587791b2a227c86088b1116600d40db8a870376278c0328c3c836f06dc49988b3006a115c09e89cb05de239a0dbc8b3006a0bbc44f90c10a9e221c09e8ddb036d22ce45882ef113e430409e8fbd139522c6177889f13ce36544d8813d139626fc2a588870cea268456a8d71129a1174499489f910e3c848a28d95136204f44e589bf0a96182433a84cb019a106487c488793ba0bbc09e89cb003200744438549109a279c86083d4910f04f400c8d9513ba36dc74f42ef937e227c6ca89b113ba04f444382ef24c5227e09e89cb1b2a) (q (ReplayFast.packedGroup 6 0xa646f2402d805a0c144e8402d805a0dfc2b989d508de16740fe801d13a61f841c880fc8ae71c8439186d5157e29cc2dc81a107fa17d4286c2690957061c271800a88df00744e987e103fa0dfc354801d13a61e544ad87670f710e461bf81a115a50dfe016879512b600744e9846f134e250c184837f13aa0e4433389cd136a3b640cd87e1095629e42b989f4895700744e9837f13aa00b43f081fd0dbe1dbc558439186fe275400e89d30f2a256c8f3894286ff1e544ad846f134e250c27c83910f9a1d141ac837f125226146d289b4872300744e9879512b611bc4d38943061213e40168c8f136a0e4413e873b0cba293c2ad854d125227040d18a7907fa09a4342446f8f2a256c00e89d3128626d41848a5e87c30a1c52d42bd89f21b72016c30513a2250c01689d5003a274c3f082bd0ce2199c4d389cd0c12382423789c0857b00744e9802d0f262752095c67f003a229c4e9402d860a2744016812b0d9e3da43408673134e0af453984f70e6e09ec34289c1139a16f400e89d319623c9a15ec6cf057a1eea095c12b14e616dc27b86d50bea0fcc39b412b82560af455f872d19ad0af627b8f6909561cbc8aa412b82561f348818abe80bf086410983e10016123c702805e805b00744e9879512b61a0c1d2879512b600744e9876f005a27547cb87e10a1a0af44e884f309f230343cd89a712e231945458a5b18861544014450d805a275400e89d30f2a256c3b3850d13a201144e689d1003a274c3f088a70cd6269c72185808a1b00744e9802d13aa1b2c5388738805b1b2c3ca895b003a274c01682bd13a21cdc39c812b157e19740d085f90a92293a15ec01d13a61f9c3ca850c805b0e940168c0d12e20af44e889b50f2a256c00e89d309f2269c36785571c5e3da23cdc3c11f950af600e89d30fce37dc37182bc805b00744e9879512b61d9c27984f113a200b44d346cb8d960e9400e89d30ede1e6c4e887e70f3a3b2c6fb479d8d961e6c3ca879d13a91e6e3ca895b003a274c27c872f0e5a250c4d38f690ce2479c4ea46cb8d961e6c4e887b307da0e947cb801d13a61fb43b787d90b7a33742fb479d803a274c4e887ed0a1b14344ad479b87ca0e9400e89d30ede1e6c2de879d077e358c3dd905313a91eee09586cf0f991e763cd825b030e1a142ed85bd074a456400e89d30ede3b944ea8f9720a51e6e4a183ed07d200744e9879512b617dc2fa85491fca27543f08c308f2b00744e986cb0fc21b2c33f801d13a61e544b888a7060a27440b48315003a274c32e89430ce2199c4d389cd0c122ca45a183270f2f0f1c5de47958d9619fc00e89d3114e0b34365867f003a274c4a186710cce269c4e6810d1702310a3c9c67f114d1e0e052889c860b1b2c00e89d30fda19fc3b183048ed700744e9866d12851b2e1c989d48d2729f459c8b93141919fe33f801d0fc2274a33fc01d13a61b2c494869306ce250c33f876a81db3abc40580ec8d970c4c4a14367803a274c1b389968cff250c00e867f13a51ad62ce84c48d27256c00e89d30d070c244a1446f803a274c4a18dbf125211bc1878309132e256c4da8c590cff197433686710cce27444d3802f139911be00e846f13a517fe00e89d31382250c187846e8b0300744e9846f138115c677289d48867033c2194537901e043228bc34f06ae0e245c9450d8ece0c165838942804b00744e9876f0666358c1eb8eed175a0d6c18283db049a0f74012846f005114264a184e58cce2732237c0071369105e3b2882d0a2e2dfa1ecc3d9128600744e98acb160e199c4e88f1313990f6600e89d306cf0c3c4a14365a49a151a194c00712ad0c0e1818352864f3b647e843239db23a4a181c40d043d0b7e16f8f3485e319dc3048443249a03940718421163a105a163c6fb0e690ae60c28dd4856b19948cd42ad8f660262142c96d04e7007c04c423785222882117cad3024908a62a7903d0f7507fe0b78fa083fb1ecc7cb407980f2201a0dcc561037107ae30480ff0df61f6a0ddc1a3062e0de41df83fa8373110c33d8b8f145249346c241a5812e02620bdc27d1e5505a618a84f709e630345de412b9d72323a083c1bb0d4503661d88f04812f007c4c98019136e036404b8d3081df0eb40ea4097803e264c49f8777136a1f9415281070cba19fc34182b9164a349c3728bcf172a03bc14c89b90d5215c4060831f15da182c87480970816105450f4107803e26d44c98d7101de26ec4268a61158615244d98d0f134503be00f893f0eee1f941528713179e365459289b905320f5457680c31365036600f8f2d132502e65d481fe80a715242b18d10803f014c00f87e30f6602e42b1884d0f2e1e4c533907501de277c3e0831d0cba17f44bb8e4f0ff102e600f87e51b2a1ecc05c90751322455c426867f0ae2248406c8609228a24b44a940d98a9613fc00c89991c62007205cc053003e1f943f18d950f6634ac3b48107003238d400e906b017221346258e270a9215c406c895913862714641896e81b341ac11440b9803241ac00f87e31b2a03648c992610171041e6ca867502561d2a05cc01f0fc6365400c87c120f6387c00e4053803e1f8c6ca8107003a05a40299255017249840bd8c4b135a1f04687919282f7365400f805324aa02e493087e30fca05a471a8107003a1ecc4c89157133216fc5d340b980a6) (ReplayFast.packedGroup 6 0x2e41428035196226dc6ca88a481eb06bc7754097812e030e3f28098812f02640658285075a007c018809722f1030646e8940817300c404b80cb050a0264530801f0cba26e48fd89b6806309cc76d888101960a144d98781006a025c4dc80b90062451409e89bb16f2178a05cc0cb0f61025e06580350c16025c33a8417017222045318a611a6d02e604c801f132636540658285006a007407a8097017219d43058297018228a40828a451066030a14bc0cb050a00d400e83ad01321f9400f928081eb0eb404c87e5003e4a0a05cc60b0df61af47328ac306cd025e06582850132007c01a856b136e025c60e829709fa2de405c8465132502e604c801f0ffe49ac45240978132007c01a80cb12ae025c6ca87ff0e4e03d405c44178c2208645128cf115c90f66433903106a50c7e27184d70be10c76109834f06a61d7414f91b71426103c38c42ed911a2652158c15f07450ab6463834b06a50a863f2877481970ab409e801f05da0c7c06583d912ad032e18f831d006a032c1588417063248f41bf8f7f05410f6609e83d7012d0c7e18e82ad027a0bb43f283d7006a032c1588417003e00743d182991442184418f91450df6235c33c89571eaa194c13f84b11f0a40bc34f431f87b20c646ca831e87b304f400f89bb0cea249449f87990a9215b422e89a2863b0c7433a8d70863f19d42ee431d863e0ab409e82ed006a032c1588417003e26cc00e82991e0e149430b87610816399409e801f136e1f9443042ed806a032c156813d003e0a644c9863b006a032c1588417055a04f400f8993063a2a4417685250532185c3b0841116be40446c342ed855a04f400f8993063a2a4409183bf006a032c15884170532226414e835703da28845b8809d08a621d47bf42b181960ab409e801f006a0a641588993063a0efc01084e50d26030c5f58a2107b10ac606582ad027a007c14c83d70ac6142415883191b2a030430582ec85630f5c4ab81a510b612dc0618a2081970ab409e801f127e032c25382b107ae158c2848d950839142600f8a53156a025c4ab441d803e268c4dc89bb0c721072158c2ad027a032c00f82b089cb0c745e044a7803e1f94158cde71325032e156813d003e00d400e8cb11366032c3f287e3132626ec1588a6916ce19e42a489a31c6226da065c035055a04f400f8d7313662de44dc80cb12ae13942f189ba819700d400e82ad027a007c5bc84a7136626e40658adf1375032e01a801d055a04f400f8ac31532268c49292511e5e00d400e813d0b4a007c43f80c501961424642915e8a131e8c4868a04894f007c4d98afd094e1394796895689cb2b0c4d189b9228a3fec4db91b51869129e00f8e27132511be03a8073111d105e28a8e5287b3416430b88e48793115c4c6439199a61a94350817f09ba0bda1bfc29105ca244c783436d8c322bd21b3d1390d3d023e80182e88117023c0454305862e0a440028a2d19890be630786090a4a0c5c783425184a220e2160ca2f21e109862a78d5884bf1bc461f41fd862a41520efd24d043649a2016c21b1e1500960f39278803b00744e9802d132e00943f989b50eca3ddc4a140618426323a01bd0330a7d009601b867f003a274c453837f006e19fc012897113a226d40168997003a274c0ef89cd037201820efc01d03fa274a01bc9d506ce00da0b7c4f90ac247aa01bc9d1005a00743be89d3136a1d941828aca804b274400e89d3136a1d94016899705f200944ad803715d600dc00e89d3136a1d9401689970a9a156c2ab89c112520f644d34037805a265c00e89d30fde17fa012c01d13a600b44cb87e9005a265c4e88025130a00dc2b84061967e269a01bc02d132e00744e982f9136a00dc3b7816f0a9a155c4e089a7075a105c4e6806116dd05be0168997003a274c17c89f5136900de0168997006e0db2095c2190c1632a201bc16f003a274c7cb802d132e1fa42de803715fe25c201bc01d13a600b44cb87e90b7a1dbc237812b0d0a00dc14c81df003a274c174894303d213920efc12b0cba077c00e89d30a7a196428441fd8cce250a095c16f025627520b7c02d132e00744e987e9006e07f42a7825f12e209844ad81f5060a05bc565426183fa00b44cb801d13a61fa4130425f83fa00b44cb801d13a61fa412f895b04c30094772898484bf00744e9802d132e1fa42de82c115fd07f60168997003a274c3f485bd0ede11bc4e8802d132e00744e987e90d0a00dc2de876f03fa25c414c825f05d2145c10c8b99139d097e1998997003a274c0f4825f139a3ee425341fd93a207f400e89d3005a265c17c8682806f077c2de802d132e0e940c3839100ee099413085730bb60f2401b89708d07153c64b4037803a274c4e887f31da600dc66d89cd0c22408c92745ff95e627522c0c4f90d021ce22b9c5bd005a265c00e89d30ede1fa4237801d13a600b44cb87e90b7a3b943b783a51f2e1f621e4c02d132e00744e987e90ede0f24237ce6b13090e46342837f805a265c1b6c01d13a61fa42ff4367805a0d9a182c943005a00744e9865d0ce2199c4d389cd09f21b3c72b91851c2d077e0168997003a274c3f486df0b7a1dbc1828f5a83ab0db40ea828703bd0c160168997003a274c3f486df0b7a1dbc18286cd005a265c00e89d30fd21b7c2de876f20850c167cb87d483fb1dac4e840fd8636))) (q (q (ReplayFast.packedGroup 6 0x3860af80e08ceb1eac41f46418c2248da31dc407212118961968ca48c1f342408242df865a328a007d24d001d0b7616e82de80031fb4000401b80361e822ffc31716790f7e84483de88fb1b8423e45e38ed231322eec7770de916963d489888b371fac5d7439f8c220e7a2cbc61524f50be691182f881fb303407e44458c2e11122bcc60f1169009e30580268aeb1dec6b6457385261c7a17bc29905ed15c618a872a8adb19dc44a456b8e0239722b1c67719550e7602c839c847b08f407945558c4a04f22a9c6c91d3907ce30781f28a7b3e4c0854517a04a0692288d06f020d0a0e14183c88a1b43340c64509a486025a276c4070c8113960bc923a86170c2c12d44db98b2264a269c5970039130e2cd801c896f151c2698b2f089d12c604b8c07031908a6306860f01c5003e878800e8033006411444ab80323882253c01913d9122e00c88b888f3006446842bb80320aea020c0190081119600c8e5088bb0064929445780324832229c0191d2110ae00c8e3284130064104441d80321e1220bc01917010f4e00c910086cf006476241038032040a1a5c01923210cfe00c8770866300648d342238032088a197c0191a250cb600c905c8633006486e43018032437a158c01921b10a7600c9212852f006485a428f80323b72142c0191f1509ce00c8e94807f006401f427180320cba137c0190661096e00c894a8383006444b41a58032267a0c6c01913c1059e00c832c827b00644bc410b80322792083c01913d1041600c89ae81e700644e440cb803215d2061c019137902e600c8962814f0064498409980321a1a04bc01913b50196032865280bf13d424040538032484c621404d8032433c4f44009a10600247cb4031853e221a00fc6a100be1a7a007c0b501450036400885c801342dc0048135001e0a7c09b821b0c3200343538ca906da204c24d879b0b1a0f4a006c009216e003c09b829f026a04bc006810b1e02163c30c8f9902ce016c00591df1aa9003e004800d002a014a004c00f216e0a7c004835521c6084c7ae8d7f09b500263cf8019009a3b7400f90b700120e0477e8383092a1d4c018404d803e42dc1bd8fd3092a290c0184009803e42dc14f804d053a025c7ae80090146056c79e91ef067e0f2c0834009803242dc00f8097053a27a4292803301c624cc00589cb235e155400440979486043c24d858c809b26844b28359003e42dc14f873f15aa25ec04b80990ea6057c88590b7021e18648568a9f009a165204cd0b7053e1d1c7ae8ed10145025e00c815b1e7a47bc19f86a10c221dc200fc019216e0a7c3a8873f003e125424d869b0d3a1a541ab835521621e6c6be850d06b23bf400583cb13da01342ca815f05620d2c04b80a3014a1e7c1558964812f42dc385879f003207444f6875113422c044bd404d803227b476e850b0f3e13b200fd0b7003e166c2cb8f5d043615e402490e2803f42dc14f801f08f200c66bf88c0803f084c60f835504d2090c352875b0956166a007d0b7093a144453b85991afe3fb42718617042646dc12183531a6a09a4007400da16e003404b8136801b161c85b821b001a15e2004c099216e002409b8587148500262d890b70012086c30c882a80133d7400f8019009a268400490dd216e1cfc4f4800b053a39e2004c019216e026414f80a71a9e2d2409b80310016086451290f30012096c39940a7a16e057c0a990c521c600c40054099a16e025c53b90b701323fb46bf40999afe49d472c8213048609a41a94097826a04bc288849d0c2e042c1a691fd00b6122c0054053a16e04dc0068270809b42dc02680531eba46bc2cc879b092a127414f8e2880a726fc7ae90b700a6025c00f879a812f006485b829f012e3d744f48a0d06ae38a44b28219096a0cdc2cd89331912149405389ca80a742dc30b849d14ee02640c2879b0172003a026c053009a02942ce874f0e7e14744df404d9eba42dc0268053216e185c24e8a7701321e6c93a80b9843247f426191a8814f38944bd40998b9e29da04bc019216e3b746bf80310f36307a029c0191eba42dc39f89e90b32125424e829f09b63f4c77e89a11dba30944b2404d853e028a018d0831f2e3d7400fc49b0b9e166a00cc097014e00c422b80991cfe480400f8d73124a24fc00c828523aa0a3c6638d7a8033029c02680a70132007c04b8ab3017200644db80530039029e05380b908aa1d2c04b40a78032030c13989b70ac609cc3bb80cb013200c438980a6819709cc42689ba818709cc4db801d04e626cc05c80971a1e1ffc92840b99b2a09cc4d140a78fc62c92026c3190099025e04c801f012e030c4c940978062115c04c801f132624fc04b8957034a3aac4dd80a71e422492053c099003e00c422b8993127e025c4ab8eab13762b0c4d183a906ba0c041ed826f07ba0a240d2887f0f4a063452a8d7313662a745c48b870aa620440e080a701e610ac3fe40978132007c49f803108ae264c1ae83a924aa249418680b90132007c49f8993012e4954492830d0ac600c422b83a9228a14244db90af225d025e04c801f127e264c04b82f5061a0a1454c8924812f026400f893f0062115c4c9835d0752025c8a280b8812f026400f8993136600c422b83a90032025a05ccbc31375025e41a801c806b078c3424031812e026400f89930ffe026400f80310196) (ReplayFast.packedGroup 6 0x9f443580f1024205b20eecba301e505b61e186091fa6016c1fd812702ce1e1414a83028287063409e825b0e5e025c0ee81db1fa6339c5bb88ab0cd204143c082bd0e22138c82b8a790a92158405380f30b7e149a057c07b0daa096c06185a1031a1ecc2808079027a1aa409f814302da016c057872f03bb13dc0c6809704b61cec398827b1ec2002c27184e1243a11f49208104815f13dc061819b0346029c01e80af03ba1a0421282bd0e76017c13d84e1001505b609f80c30a02016413e859902da068c05380af03ba081e27c8c1083bb030c2a7841d0a3905b68538f2b188a1c54005872520e617d20a1c13f0daa01ec03c86a90ce621ac0cd814302f6016a0a1c07b0daa1aa4090414186ea02cc71e41218ce621ac0cd80730c1237646078b2914a2108c90e8c571b11047e36a818d03821aa436f84ab0ce621ac399873102c609f427b86f100b604fc45e407b865a030c0c687b30f5a07040d2828f00f6047c041c0831179047e379869480f70cb43d98331051e341a00dc0b9050e030c2d086b10d6614043d6854f0d52140c3ac8605003605b203cc18d03ba041c35886b305760f2487080c30a9e04f40e0832d076601ec19681dd020e048403c82bb0792438409e818d023e050475f868b0d5219cc43581630382050a0b6c0c30a9e148420c8c0e82870ecc19d833502861edc12f88bc8283047c1e4813d07660cb40c681dd020e1ac4359812100f20aec8708097095617f478287df0f6e1ed4653833502da081c0a085231036133432281db04b505062de80c30a9e070407985c70cea1fec0a0851d0a960a7453c8104825304a4269411f818604f419681dd020e048403c82bb0d520e9c08f433991e2029a08fc4ff01e6173427e811f098616542d685b100b60e5c13e85470a7e2cb42b285e723e6462c092411f89fe03cc2e684fd057604f408f8057034216c42f985910aca0e5c19c411f87920ecc08f8f3f0172151c2a08f3b0aca025c12d88f5014d0e9e06184ff01e613f41e483b321c20d6440e85cd07920ecc26185950b5a0aa41cb83a70171103e397825a874f151c29f8565018a31240534397881e399a08fc3c9023e2b9a0eec39300f1048603c86d50726041a081c605003501ee28085030eb218143458121067501e60c686a9034a040c25383970daa042c08386af0d5a1e7c1e480b906b604f41d380c30a9e070403d80971196304c55180b303ba01e45ee479fa15e01ee895807b0c1244a402c823f08f21e7c21343978206129c05c813d079206941d3854f031a0e5c3e0c107034a04f41478f0503a91eee3458334872f0f240d2810301720d6c09e854f04b6232c04b910b1cad040e1e486a90f760e5c6ec810304b50e5e36a8397020d1eee35481cd0f761b5489581068f77096c0e581cd07921aa408186090ce6303c3a084ed1c2d040e08181a48f73040c12d47b19bb21c7a21ac435012d1eae1d283fd07f2068c0b347a5884a00123d1cb29212636ca3d0c317123a17fa3cfc40b18c11e763048673161218aa3ccc7410bda03942b844b58986165425a90848ecb0a7c005884f081a1d922ecc4bb1176176434647959d82029a3c9d2791a722e3c29d83ce8f1f1cac2ca478b865a0cc461e45858a160a645f58c470b0a4314447872b1482130c21f88f68f0b0c840498a0c8f0304f412d82eb05f6122c053837905263f6c16288c516511df66ec867318a606bc427805b024e0d4a3a7c80b0e9d1dee76180f28ee320d4079476b975a0f223b3c2c50586024c39c42c1a49a36d42a08de1058113ee304867703f6390c22184fa8ecb04dc1ab475d8a1634e23a9cc0f0e3d1d461988d068e9f1abc35687bc8e5f1974339872e8e97429414a4747986e1e3c47247459732042a2c2c1370b0a232239fc3bf069e048c87283f9199a1e2a39cd26d218a03d2397cda9012d1cb603980f507bd1cae2ec85d700151c9e18380a68e3f3c1404b47198b22474c00e470b980e025a37ac0b90ddb09cc12d46e1800e26da36ecedf129219c44d646d5831a1aac08546cd9396384c083407b8cee182403d46cb88862e3c6fc46b98cee18242218c3924f110be2fe86ed085d1a4e1b489568c2b31644ab42f593e204f417a825a86472ae419145db8c2a079c5a04265985e09940fa45bb833e16c42f841eb8ce607aa1b6c3bf0d2500be33b802e81c30154070401f86da007a16ec2d905b900063558000832b0c5c0ca42f98c1a0be21a6c055069915de2bb85da8b3315dc2dd40118aee004209dc577027514562bb8514893f15dc24f44a38aee128a00ec599003916462c8801c8b2b165400e4137826e0072096c12d0039125e24b801c8b0f161c00e412982520072097c12f003904d609a801c8b1f163c00e45898b1200722c2c58500391246248801c8bb3176400e45d18ba200722e7c5cf003917362e6801c8b6316c400e45af8b5e00722d6c5ad0039126e24d801c8baf175c00e448d891a007224ec49d0039125624a801c8d4f3d7400e450b8a160072309c7b300122d5a25dc613002a11243a040438976010a265ca7510410f8630484ca85e70bcc1f041eb8d7a07aa34ec7a9104d0bbe1dc82ee8d37005447e46958f4e2122044c77901111a4e18d8bb08d0f185435c4683865a492233fc00912cd10ce068843284d309a447044e78cf6139a33cc31b1f51)) (q (ReplayFast.packedGroup 6 0x1cc20bac18d0bf617f40f68097017b057c3398dd90fea02f2074c0f3018613fc07980ad00361aa40ba80b902d20aa40f680e90a923dc414e41ed8bea0cbc1f98c1081d316b425f85bf181e03a4560873104f61c420bac0f3015a006c0ba83c91fa607b405391d100f107b627b80fd03462cac04b85f5020a1f742d64175854a0d6400d8c0d015a0ccc14481ed02ea029c0d1831b182a23cc13e800b0742036c67d818883db0d6453984f70b6e17d40d180a702eb39c412d411f981a0ff2056c393003602b43408673012e05d41e2827b182a1074056865d0ce6025c0c68b350036041c05686810ce6025c12d8175023e17341e2827b182a029c0fe80b921720c1c0f6859d18da030a0f6c0b9014e01e41e4817d9d82030a08fc11f020a06342fe877f01e505d608285bd0d0a03cc45780c2815b006c0c686a902ea025c375801b0d5206a4606818d020e05d404b86b10d6600242de81c102fa002c13d8c150e76029c27c81690bbe179408280b9217201e447983fd06020f2412d82eb06b219a421787df102e02b460941a989e6138c398417d812e01d403985d10baa3d8407982bd020a343c33c820882eb1824435867d0336061453e83cf1eda18b2074c6730d02025c5ac810480f3006c3548299077e01e407481431f9e0d3c097817500b609f4105820f0e2a002c35384e309ba16420bac3bf053203a41a78fcf0286016427b81a9043e002c66685cf091a0ba42f785910a662262074c3bf05323f4c27b817d06ae04d407488990b9a142c077859101f6123400540e989ee0b8c17483ef07e203ec0f685f480f31aa400d81751fa613dc45b8079217202e408380a701d203bc07d86850bde152406180b11ca903ee13d82670e6d03be7e984f7077e0a6409182e907e2203429a85f481d33f4c27b80a701e6141c2df80e904f6116c56080970d0203ba074c0790172029c12d83071fa613dc13585f50316066c1f883f301f603a4548426b9fa60efc14c81ed07de2a44696818504bf19cc43541ed89ee2b0439b90730ce61c420becfd309ee0dec1df82990352087c0be81b505360ba41f880e9030a17d20d4c27b04c61cda0bec37b043e1a140da85f507e2048a0bac01b0d520efc14c80a7031a3f3c1a7817504fa09ec10f8ccd0e7e0ba41fa817d1132002c3428a6a82eb0efc1fe81a10336004409d80a1077e0fe412d82eb07fa066c0d0818b01f605d439b84f700b6082c1a9826b0276074416d85e50e6619cc3408097020a17f46ba84b701e505d603b82991e66098c17483530276486a07dc25b077e0a6438a800b0e02135c2718d0d03da17bc34082e90a9205d408240ef9dde041203cc3bf062a0de457483f9039a072c13d821f11fd006e354813d00f2006c19680ef0726041c36a811f01f60de412f810303520aaa081c5ad0b622ecc08142ab84be071443582ab09f20af439d825d0016173c0b684dd07ea164448e86a68557096c04b81db031a04143348c7c84bf103c0c64231812642941a441a986f2068c190816d0f360fea07dc0ef00f2006c1c981070daa04f435480b9050e122c07d85ad0b623f4c02d827d020619cc04b825b03b61eac6fe41039a1a1cec3cd915481f704f405c801b01de01e41c98107023e063436a80c30d5203ec1d2810303522a24053409ba272026a0e2c1350ba2066c2ca850b08a506a60d1816d0352002c2e881430bea13dc7e941a9842204140d1827b214e13dc4068ac108b6159432e8097233603ca0b6c4f30b9e17d2081c01b027a03ec1dd83b9074a02e407780790726041c36a818d03820d641ba88bd1016131c08181a319ce002c0a1c1350ba20d443af85948207040c005819b02ce0fea081c27b02ce0fe207dc0ef00360e4c083848b027a02e408f818d065a030c2a780fb0f6e30f207dc2870726041c35886b30f4e2a2415580a7034603ec5ea84ff08ca03cc2e685f281f7180c08140ef827a050c253818d065a01e4061854f01f602e414381a50f4e070435986b1044603bc1598503035202cc0e2414380360cc419680790d520484083828f0daa050c2d685b100b607346ec84ab1a0d050e0a186a900f2006c09081070daa0a3c1988efd046205b4198832d031a12cc211825f026e072c6ec84ab1879097e1498357003a134c3ad86a7153e072c85642319dfa0d1c0b684b3003a134c3ad86a70ba2173c0e581b51e2105b63a9818c82871aa403c801b0242041c36a8293028605b41a783df06aa05242bc812f026e016c24884f7084613120b6c1430d5201e400d8121020e1b54149816d1bb2303c0d78739032704bc779813682db0a3c198871f0319050e35480790036048408386d5051e0cc40c681cd0f6104862d78ad6803701e400d80fb90e6041a070c23104f205fa03dcce70015006e09e818d0d521b5412d807b0e5e006c0d0819b10d6025c0ed8b77115619a4214810509f21cec23e827d055d02be0548104803702bc03d83d7031a1ac40e086b30ff6209436a813d00f2030c196825b117a1cbc354811f028621ac0b1819307861ecc3d6801b020a048407984bb18ae0384053841d05f600e403e80fb01720314863813182620622070c3c300e630642b284f70be603842cc41218a0216fc2a587df085a0ee4405401b80f61b540c6813d00f20cb412d872f0d52050c09080a7005e006a090c4f90e76) (ReplayFast.packedGroup 6 0x14042a78c8f031a1e9c04b83010bfa3b941e48225072a317405c42258d521f14059c09f09e6012c354828f035612ac05985cf0ba608220d5c0770e021824339873511aa09fa059c18d0036012c04f8097060212ac05941a7834e06ac9268cd91155082e5d180a682df0c5c7ed40b38bfa041c14780770b3a1aa42a78457053202cc0798119020a1a046868d0b09a102ce2ce828f0a9e115c263813f020a02cc06cc523051e041c0d2842b1a0e03641d7881a827f01d419280df02dd02ce263807508aa07040d281070d66030c2a7859d0d52169478283a5075e202c45e813f0b3212fc0598549083a3fac06f81f50eb633041568630816707040548f31014e02cc0fa80b8815314042fe87a70eb202a428d81ab16ee116445542098eea03ca07dc673230a376204fc09f0bbe16f402581a5031a1aa407d85cd0d0a17543d6820b191e09e439b86df1db20c04104420b8096006c0c6828f01221c2a0afc18d0f5a153c02581a502be041a104cee521960f220eec05900aa166204fc09f01f703ec083800901e6153c2ce804b034a006c166818d0fca057c2d681ed1e5a2ffc54280b906b23c341e481cd06ce454c1618e03183d057e3f28779038216fc0af8371117a095434a415f8fca2ffa07dc0c301e613fc2a7804b034a06342d7887305621eb41e483a915e602e41ad82890f7614a2056c41d0a35027e00d86a9015a027c07d86730372303c45d8b4681f7002c0728c8f0e220af407d87370bce338c0a2c5450822113a07dc23b2251027e00d804b034a21cc1e483a9191e089406185af0a0206343d687b30a9e16743898073048e024418084ab01f6152404f40fb80e602441808247191e16bc2ce86a901f63fac06f875f249a05142a28ea909da405a07dc1a510e60f241d48225018614043d9854f0e2647ac27c841d013f1f7c2e185c51002215c04f86ba815b006c061804b034a06343548009020e02b40f680fb00160244123828f060212ac0af417583e609ba0afc1c10faa020e2e185c51016020a0a2c2e903c6099c12c924d0a82179c39b40fb8d52006c02580ad03da041c2a7859d034a01cc07280fb028a166425f8107031a0a3c22b829906ce0ba45ff8359199606b431841458b3a065c0a9818906ce42a41e440fb80360394354804b020e153c2ce81a501f6065c0a9818906ce0f241478a8481f719cc30480ad03da1fd42cc40ad8a9e167402c8055169e02b40728ce30a8e179c2b080fb0ce6112439d8b47047218ca07dcf6120821cdc22b823b05320f7a056c28f020e153c0c6800b08ae0a641b3820b1dee0d3a048c6090ce61a32025c04b018501e650080f2809702b400d86a9009602443e6810701f617d40b484f3017230341fd82eb0636029c03c8ec1079103ee02586a901221f34056801b0342066c0d180a700f20f2412f80fb078a30341f683eb188a13cc39b84dd02ea02e414882c3028a234a07dc1a30342057c05c8315052205a416188d303963a5c07d8f03065e480c6c08b2882bf068c05387cd02e9047e03e825a8123012c0488aad0122323c13e85af0a02006c2ce804b0a9e02b41fe8b750802303405c831b09e6029c2fb80b11fdd02f639d8d0d0bd6047a048c59d009602b400d86a901220824339886b181a066c1fd831b062a029c05c81dd033619cc0dc80e511760f3c5a38f6d0c650246025801b0d5202f4082815f1a4e2f44053841d012209f40f682ab01720c5414882c3039649343a342ab90ee041a048c25b020a349c5e880a70072107404880b1060e05d41e483bf15ee0ff20bac10706c605d2048c0b9062a0a445ba82c303963a5c2f4809082bf063404b85fd01e6152c0af825b0b52049468781ed8b5a16c402d415f89ee13cc2f58c0d07fa09f402d8d0f0b6104663bf825a817b02b435484f90d020af453c873b04f602f4079829d0e2213e42ce854f09c203be437847c81d3120c2708f14817b1a0427c873b04f629e401e82bd0ac20462025c0ad00361aa4074804b017a03bc27c86810ac21cec1f985f681df0d646938bd1014e03bc1bd838b079205d405c40ef81de057c6938bd1083a029c7ef81070b3a016c2d681ed0556305c13541ed9a4e2f4420e80a7020e187c0f682ab862a09ae43b80b883db140402d84f71a4e2f440f683bf07ce0e842fb837f0a6630ca0f6cd2717a2029c20e854f16b603ea077c15f1fbe03bc07d82a503da016c1d084bf172e0a6431983ef0e3a0b820f6cfdf02be016413e823f169e1cec68686330bce40e205ec6a90c1202f2025c01b01d202b435481ed009606e4304868d078e066c07285f514fa0f3c45d84f71eda2152025c1ed00361aa402580ef878a0f94622404b83da006c07486a900961cc439984f304f60fbc295800a80971aa400d80e901f6096c1ac854f1ec2012c13d8267182a03bc0538e750791012e07480ad0036002c6158079009507b60748359015a006c35486730d02096c6938bd1014e01e41e4804b181a369407d41759b4a096a07dc0b9062a05a484681fd01f606b2025c3c9014e096c1ac807709e617d42f784e507e2012c11485331b4a30cc05c40e9815a1aa407484f303da1aa405680e909e605d4079815f0412025c255826b09e63434398827d09c2016c2d684bf0b7e11f414dc8af020909ae340821f84b6083e3bf8104841313cc35487010ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x197c12d4079854a0c24185401b8036030a01ac6a70ec1006e03c86d5020e006c35483870791006e03c806f00360ac408586d5020e0e4c6b081a48037006c03c86d5020e00d403b8075010613c42b0832501be0e4c6824083831a006c03c86d5020e00d404185d300ee1aa405980ad027e106489c818f02ea02e404f80df014e02c420e8754813f174c520854701b2102c04f4175948206342be8ad702ea069422e83c901b2069a0c7c4fd0a0216420bac0df031a0a442be8ad7034a11741e481a702ea188416d87cb052200141108423037a038a0bac2910c4e1e4a09fc10504b6290408586a908f218ac0df809901b2031406f80a70072107440f80b90afa2af40d240d9879e0d92056c25b0ba629042a78c8f015a11e475481bf039a493405c89f917d6029c6e283c8815b16bc28085b70b3a153c20c8cad13f202b2059c079006a1b5408386a907260e1c925409f813248c431540838852112c21f810b020a40b404b403580f2042c00d86a9010600d404f80b30132112432680bf05d214ec69c40b3820a10a42d58609089218ac12d80bf083219bc6d180d8815f48cc059409f8852063422180971706042c331825a806b01e409f80350c1216d201ac0790daa041c3848393003601e409f856104b6020c08581a502ea00d40728229001602bc03c845d034a0f241d4809e806b150c1748545006a493209fc08300f2006c36a810702161aa4082825b0726069422e8175027e02640c780a713f2037c04082e8831f01e41808097021619bc0c681c1061a00e478283af076215640c7842f0e9d069e1d4871e82eb0a4414c80b91d560f2209fc01b00f21b5408380830726368c93c81e717220b84386826302e902ce91282e2815f057c5f5408380f2006c36a8107031a0e94606885308ba020c38f86090cb6326c5c88e4b162d027e0c68e430e3d020e606845d074a1aa404184430e3d020e2148c0d08ba06941b383c9074a042c082902d012e112412d82750106037c16c80e3014e44441868bab0171020e1d28c0d06ce0f2422e810b0852041481680970892020c04f825b0cde06940578419084e015c059864d027e30bc1cc87cc827f096c08280d9814e107463940b3817e182432a80811a7102be082810b04b609d4214902d012e112405f860908f218ac0df864d05ca0bac1ed835b01720c5c55e80a68107042c0d2825b04ea01642138082813f042c0d2825b04ea323c5a3808388f2073405c835b04e60f6a03cc0c3016612ac354801b0096027c03c87c3060204fc0c68225012e020c06c801b0096069404f80b3012e01e435487c3001204fc180828f095606345d687d70faa0f241d284cd053222ac0e882e9015308a43b04083820e1acc00480830a021da47f580a70bfa07043ac80a919c614fc0d3800b087e02ba054c5a10ed207042a4856101520412041c107034a0a3c00481c1048e020c0f142258f86025c0c685bd03c70a3c603413f8d52012c04f87c3051e02cc09f85bd096104fe354804b013e02cc09f41ab895647d209fd07701e61f0c0838097095604fc0c6810508622f84334825a827f12ac0d284f90d020af42fa85ef0e763d842b7825d10d2002c26e82a109a5046609b859481eb13e434090931c2d02763ee810480f31aa4025809f003603a40c687c3020e1acc05984ab06021d6c04b809d01ea13cc03c865d0c5a311411c8e1680f313cc07487c3020e1e9c3ad8ab10bea17bc2a48079020a1a0409f82bd0ade153c061862b01e6137443484191e8e134a03cc5fd00f215240e0850b0aca153c06180a70b4202a204ec301012e01dc588809d02320412074c7c3051d02763af875b09f21a04315840b01d21cd412b825905d20b8404e81750ade037c0848f1481d31d7c131826705d20b8404e81750ade037c08480e881eb02cc00d84ab0602025c04f804b031a1aa43e1828f01ea2c4408c810509f21a048d682bc823317f40d28bad0792057c08c80f282bf493410a920903c6391c06f817481eb1f0c14784ab031a1e9c180800b0e220af40828d150ebe025c0c680f50cba096c59a82e901ca33ac07940f58eb631147d7862c81671aa400d804b016619cc1568609055e057c8498107035601cc07a807504b602e413981bf05ee29341e4415f8d52006c02586090ce60ab4157827f181e057c03a809f05721d7c155865102ee0cd48828b2908c6089433e85f0866b175429885f08557030c354801b0166182433981070cae2e3c04082ab0d4d0ae6354801b0c1219cc1568c0f0572195c61b871c8573101c6cf419789da303a0afc6a90036012c05986090ce60ab415784f700b6065c27c81ab020e027c60782b901e61a6c0e78a2d0186114c0af85d0857303942ea8cad0a8e18ec2f9427f8c1219cc157807304fe1cca157ced91eaa002c2798faf0e690ab63548dd88557057c07941ab8d5206ac6ec4225880e13b4328842705d2118c15c41ab8166006c02586a9047e089415581ab181d0aae354801b009602cc11280f3047e030c083807301ea0aac61b81cb0d4e057e2d0815e855701d41cd83a305320aaa112c6730c1206e458a80910baa089460742ab86ce42ca112c0e5044a109c6568a7e844b430c451842306ce431c04341ab8ce6182476c8ef51eaa2c9c8828447192502ce35487c3013f012c354809f09e606ac05985af0186) (q (ReplayFast.packedGroup 6 0x186002802d02be1b14305839100c20bd45a981af1d9e42c45f581df0e1d06be1fa86c50ac206bc1b08cbf191e16e4926831c835f182c7e68389084a1d34008810e82bf057c0d78005005a057c14c826908ba153c1a28385808a11a21a2c54f07bd0cae28585cd17d608a42a042698cee110c5c7927882bf09cc1348157238e11742a789f713ae35740af426982ae471c22e89df1472057e3d38a3e82af00b400285610cee18bc5148425053e3f3433b84430c1211c41d54005805a1174158800502be21cc195815704d2069408583c9012e23ac1d48aaa84d300b4002887302be0cac6b481570c161b1417581ff060a015c2db84f5084a370c262887b092614941738269224d0cae158845d089e35a4158845d03fe0be418286d9084a11847e384db061e1d0a0d7cd6905320bac1c282c5058607fc05d873903961cb42c5813b0745057e00282b1005a117409081a5021621cc1e4815f02ae2da404b415f834a0f241d4810b056206ba0abc1570c161b1433b90611436109421090090826127a0abc5af0d8a095c1f8860b0cee418450d8c29084240240ab80bf14421a9c2c48345171d048622e8476800b09cc158845d0242042c079833102be3b2c0c688350d8a00b422e854f0b5e0fc412b8005052d095e27a842508b5057e198845d02be0cc40f0c10b035f11741ca412183c223ac1e68d3b0242182c362802d08ba153c31282df0dbe16f434f86a1035e0e6c33b8a1b1932102474c8077093d06be30586c50d421a7c2d783f1092a126c11a800500b6095c536815702a2478c0d781891436144c23984750b750bd630586c51f4e1a846478a6d06560d820f0c1210722153c0f083eb1339078609083f507220ac422e854f03c20bd400383988723182c3628061005a19dc8308a1b084a10847e6829f118e0e4217ac45d147249ba0f0c3f50f5226cc4b685bf15f1048622e917f0242438422e86251a76117415881e11f6a1b8c68b41e193723b2c4dd41218242117415891c703c2153c4fb84a683c3275c6ae8c3c82430ac422e82f508ba04843d3905a824300b433b86090242129c22e84b103c22dac80741e183c225b2258c45d0c721b8c70789c51c4a25d2090c5af05260e143d783a302422a4c1a490c50db22a7c0a480150942134a253c45d1f6a26ea128c17304a1119628585cd0a7d118e23184650e0e1a12232c4631df22a9a231c61108862e44725924d0d0a280a22dc495098911662858a02889f0694037876a8823456c18790a087d7145c064899887cf418c4dd406185260e1456b806107210d0e6b083c8805b0f9c016810b034a21cc1e4825b1dc6071e75580b882bf20d41fa40378ebe00da027d24d0f96323c2dc81c714b900b622e802d132626445eb899c805b1174208804f075200b44c08bd712fd00b61f583e70c161b1402783a508221174227829917d6077c926815f00163534016834316a5113e1d68fb287cb04bc02d43438e0a02bc6d1826e856f1744005404f88221dbc1f3845d009e08ce3eb87a907ea23aa027c60b0d8a1dbc36f86e50d3e1a8489c804f046606bc647836107ca0d0c70d9279056e073a1a1c1af136e49e415b834316490f96362860b0dbe1a7c89c862b0cba0f9212bc60b0d8a0bdc12b86a7089304b42ca442f91d600a212bca0f04ad10464dd89ad1f0e2cfa207c21b00610fd630586c5031e16bc1f88267092a3f32006c00d0df10fc62d787ca87cf0f9c082810b07ea069422e83f085c349e40f382e1079d0fc603783f102151016285859087cf0f9c22e854f080a26447bb893c880b2f5c2a789931eee24fa1fcc30f127d0f9e22e83e685c30b8406f826e87cf26ec4d6855707cd0fd6337825a87e3006c5cf825a87d7117424c83e78dba09821d1c3a302410f9624c826082331a9c08c43df8f122762001c0030c0d0c3618681350dfd0f162838ba087630ac44ac85bf1d0d0ebe4aa855d12350e9e3048bea874704bc540439ba4de20d41ccc04513850e56765818c87171b7c3124387803a37342ca42f5870e0bd44ca413f892e04fa1c3c7a90b7e1a0a17ac9c512de271c1d68eca84e70bd44f781a48473030c2808ed481f7214c7be40bd81f60e1c1e4838b012e323c36b854f1cae19cc0df81cd047208fc12d80b9017a0a240d2827317bd03ee1c58097191e1b5c72b86090ce6303c0e480fb09da1d021c3cc8f0dae0e1a1c5c7770bfa16bc06185010a9e1e9c3ac8c8f0dae3b9464783c905122bc405c42438f861f1c12185910b2a28d48be43758936164209cc05b1d660b14065813886cb16b40f682a904fa1b0c73b84008597402438c82ca86ab12543524347803a16440c08c3a803f007c506433b86f20884512879b001604d45f7430d825e0bdc6a7813686130ecc58c42f7893a185c34f42db987e0f2216ccdc907910ae610991b70f36161c8d442ad89361e6a155d21d084d09fe2b28685249a02cc2c94267a3fa3c0400586a70ba216420c7c49b069a3c040c7406380c6172a131cfd300610976374853884431844382822084af095c34f42598d3e235c12bc49500b5033e2d0816c808303440678040848f20f4202852e844b04bc87181610d4e02d424e801c8443126c34f41e38c122c520d3c05b025e16520c7c1ed0d4e05d624d813f8b9e1642059c565145102b624a8590813f04bc00e40838cc6) (ReplayFast.packedGroup 6 0x5d42c888f7093a151c072902701c51a3626684db0d1712fc341c6651e4919fe3328afa8cfb1af43058cff1185198e2e6883b040e09f40f642b5899a12fc25b8589056a144a32dc6670cca24f2060cacb15d6030428485511085179e0b68c0d07fd116635e845885e70bcc2f386f11016170c28e446f826a11bc00a84b48ca303fc4638dd68c9b264c30e893e88c30c3408786a10d3e096417b821909360df4230424392fa090c4c3463f808a25aa31dc59d0b6909467828c0704a22dda31ccbf3014d18de1df8bda8c4b171458c41c38036070a022cc3f0c6e15d2004c009008912be00484ae83bb00245644005800a077230fc0050f81166600285988c2f00143664607800a19fa176c00505d90bce00482f28033002400c42ef80120bba2fdc00918d517ae0048bb68bd300143ab45e780122a2a014c0090051179600489168bc300245dd459b8012166a2efc00515a9172e004863e88af001422b442b800a10aa2dcc0090c4916de0048a308b6b00245f245af801247222d5c009222916a600291368a230014288434b80120d2a19fc005067d0136002804c8b2700248f8458d800a1e322c4c00521fd0c6600283188b0f001486a457d800a46922aec00521f1156600291628a7700148614539800a42e2147c005051d14d60049124849700241254533801238720b8c00902e10dce00483728a63002454b45038012140a297c00915390b7e00482de8a57002464e4529800a2d3a293c009147d1486002889a8a3b00243ea451980121f5a289c00513c513f600487de89e300144bd4107800a041a272c00513411386002896489bb001449944db800a26fa268c00513cd133600289dc897f00144d844b7800a272a1d0c005074112ce004868e896300243df44a7800a253224fc005131d03de5c380f7158911d61868351218a1e6c395849b0985116637f87310e6613cc22c4473844237d2238c065013d11b687b899083ab0eb40ea44698df6113a230c03100150e2e0d0838a88b713e433d87da88b309ec005444f89f219ec398441380123342159c4130565113614482870792008409e44138a323102183c0a7060e096a204c0090eb101ae004806a861b04bc5a4830c819f167406743fd80123fa21fac22105ee113405f8b910d4e28821f8c5cd0a1615021f5c591093a04621efc5cd08b10e2e1be838a838b04d40e28c1f03d900260028008872709a480e4005872600121e6c79d168e303a1d5c67117910e8e3cd800b03360fea1cdc31b04810e663d68ab68473063404b85fd04710e5672480a68723066c1e383fe87171e6c1fe419d9b8e0f2208ec321033a02ec08e43899e0623921bac50b1d050d86583893e86bf1b745654305981a02ba17ac60b0572126c1a641ad84ca06b46174285981a379212ac50b0e560952140c49d098509561ba8595026a002a126ca15098508fe4dd855713590236311830a81131ea416683d70b7e022441a8255011a20e211ac50119e50786259849e835f0a4c138876682bf2ee408241578df63a4a074c157132502060e88e92809f176c3534027888a002a002c00502be0204002815f004d01163f4914d130e25744148a3f049a422a013c045000a1b3c0278027132603a428b85570ab6264449084f90d020af406f873b1ec20c943b640e9804e0014027899915e635a42a78f1d1275009e00286cf009e3b943b7854f0fd203a401381af0aae078411f8bad0469090e30e8938847f1fa48644235930e08ce333893881d31fa4002804f1dca03a20d7cd690fd2240a0abc7e901d31dbc069d1b50f0d02f620e8aea808b00140af8045010300140c680bd06bd011600280e9008a06bc57986bf1dca182c53287c3010232340ab8c8e810323bc7878a64808b02040228d3b01a603a404081af008a4384196854f0466264c4cd897d133214044fd4233800a09cc3678081008a438469d87e922f22cfc88a81e18dbe0af402840d392d225d44b987e91e0902ae05580d2835f16bc28585cd048503a600280e902bf1afc5798ee50c1629943e18c8d191e16bc11a8157847e496c35291c3093d03a60ab8081000a3b948708d3b0d9e0cb43f48285132a266407486eb0fbe16fc2d7415784e6001477290e10d9e055c1c582bc82af153c073c49915d50206002804f8d9e19cc3048841181d01167728004805b04d42e88594804f2bcc002c54f08ba00b40028027034a042c022826906020204362860b009e0a5c17a8beb16a649340ef858d035d0206134809700361b94030c88504b50116013810b008a025c3728331065a1174119802706620cb40f04045800a00b40ab815f0101009e002802d08ba153c3d98061004e09a402282810c16013c6b4876f0f122a92027c26901ce30cc926804f0f4a370a022c02d000a009c134806108ba153c1828d69008909a62b08677145202fc1344305800a009c030802d08ba153c148826901ce07fc022c7890089039e18285ff0db210946e14045a1c21dbc8a691c8804f0184002802d08ba153c073815f004e3394245876f11d617840228a6e804f0184073845d0a9e009c32e834584e62b2a0afc60b0d8a15847218677088618bc3828a1b14521194212849f2011039e0308005005a020469d845d21c211b2040c5611c8619dc22186090cae46cc3e4924d010201d419280e70db62a04647819f063d))) (q (q (ReplayFast.packedGroup 6 0x12842618c530d4d047e3398ed9023e0dac0058471075e16c40f68ad304f309e43994471909e1a9a1d7ced90c1219cc005825906eb11c4339860915a6160c399436b84b219cc304807709e6173c00b8329047723540f640e18476038200bc6090d4e005c0f38d36865318242ca8591025e026a08fc4f90ade15b408f417b8b9e128208fc6090ad6047a075c25902f60ca40cd85d1078604d40e28189053e0a6407543298ce63b641b581a1065105ee12c86730c12068c1ce836b06ea16b40bd81ec86eb04d42e8832f09a632e4032436b8ce63b6403d832995a61cc439984f7176501ee2d8837d02da01ea12cc6730c1217342858b150bb2047c09a802d096a16c437d86bd04b1047e339860906461d92073c00901ce047c174c95909c206463f08328823f13843f086730c1214e41ef80d7075e2baa073c0090a72047c14782e901ce139425b849f0ab20d6c7358bad0bc20a2484583dd099e208c0c88bf509b90646078819106d6136a073c2e90012047c147853901cd0cde29c835681cf039c33984f9065745ec57585170752422c5d6826d0dbe3c5c01142e98012182433980d707be047c14781c38a7202f206bc50b0aca035a08fc11f09b608bc0e184be8487068c0b6831b11e60adc18d81a302da179c2fa8c0d1bca1ca43af80650b2108be339860909f215ac5a1800b033617442fa85b103da2b4c711412589f229e410885d10b6207b476c822e823f047c29c87e1024a039a08fc11f07be074625f84db0387297c253411f8c1219cc352850b07be152420e80d7a366308c1f840cf8ce603fc35e80d71d323762004c009019e041c05c80970186047c14781a503a203cc27f8865027a070c107c2990c161af4186818f1ba20d9c0058c1f021e07b4353802c83a3033c083811f034a0a3c05c80090486070a08fc0cf012e02e400482e7031a12ac2fe825b023e03cc10780c304b6047c07984ff05ce06342fe84f90d020e74053803d03a204f4088848108520ba2088c42508423f4c4f58637025e044409b42e9877e0a641ce829d0a5a19140628acc83a30a1c2bf411f85ce06340618663023e041420e80a70cd202c401c80f91b522ddc062813d03a20a641df82e8840b19a42fe8da90bba0942067c0cf12ae13843f08f6f019e13843f0895d12ae002429c85cd040a254c1218f730d061fdc4aa891b06ea159c683420592ba14e4331868312a9033e29c8205051e033c33a8694819f08141478539019e26644db832b167e26a2195c999099a173419b892b06ea0ace0ea8972819f19fc10280cf09ca136c2c482b3167e12fa159c5cd051e0cdc26e83750bbe16ac27840cf8a16173433f8205051e002429c80cf05661a0c57589ab083a3fac30742b38a720024102867f019e0a3c4538aeb066e199c49d89190b9a0dd415986eb1a0e0eb449b42b3856625d2067c28f132646d406785611a0e0eb4195896c8cff08141478009048619fc34ac6e1138519fe004820504860a3c29c86758d5a1934230c8a7000e199c4a04357853a2baa121c6bd061a182c14785cd0a16165426185b103da127412c8213053e1b7c1ab83a51a0e0cfa102c205099a25144db87e104860ad600389c28487133433188e31351081600482e7040a090c15a85390fc20302121c009040a14e41ce829d0bca0814121439d94f2068c10885cf0ba207b41ce800a85eb136c71b893e85cf182c35e830d031e1e6c230810f0dfe1a9c01685ad049f0bd40f642058012198c08f841d0d4a13740b5cc4f097d047e2e681a3183215942f984f709e607b47e9879b02d5033e34a89a2801314e40048107038202e404b80c307920a240db867f020a1aec07984ff0a9610c42168141019e063402584ab0bfa22ac259824f040a19d403487fa819f030c07984ff017214e433f81050a96025c218852d018a22bc2de82890d7e1f4c3e780cf014e032c5d1859d0be6062c08f40cf8186041435781a30862152c083831b04b6227433480a50c86448c0e880cf181a0b9a35fc6bd0c1614e405c80c30cfe1afc28c86df0d421a7c46391390c611afe01f825a8d77030c28585cd0a7202e41e4810706c60a2435d86bf16aa029a35fc0970aca36d4357c6af02791aee28585cd020e0d8c14483b3027a3fac72680a68d5f31d412d41b7820e0d8c14781a500d635141d48bad08260f7429786f7036d19fe14480970cc601140c685fd06950026004867f0d5d1ac61478aea8d5f126429c86af099a3c6c25f46af89321a9629c805c8cff002427c86810cfe0a3c35286ad89b6001c25b46a5a37214e48bd8aeb0a920a7428b83a91cd62eb41ed85bd0dbe09b42dd900c8cff14e412184cd0a22179652c857b8cce129a022c68109f21af422c82070336174413e8044848714e43f0812589f22bac14e8a79042216f42d881ed0a3a2b4c36f8124808b07b42fa40098af60024147833e801315ec147800912ba254c29c80298c3a24d2004c57b23720a3c28585cd0a4614e40048acb048601144eb8999229a179401440098af646e4147850b0b9a1c4c29c86891596090c022899908260022022c0450cce24dc49f8feb066e2462014c413005115ee331857b12ae13844ae89550fc219fa2bdc6630a721a3433185cd0a721f845758549083a15ec14146638b9a20ec33185b115a51a6e4aa86958cca229a347c50b0b9a) (ReplayFast.packedGroup 6 0x27c147833f0a72002404f828f0c9a229c3338e5f1275027e00b8009017a13844ae811f12b20f144aa809f01a5047e270895d01021a6a05ec5390012051c08f8147002e002405e83c302f6061c26e816b0999061e20e86a482f717540cd856501ba30642f9818909ee054c2cc40bd828e14e43468147002e14e43f080bd0346033413d90a7158219746ee4147802e00240a380810a22133429c85e4810303440404147802e00243f0814701a21a5404fc0d1013d051e3f080810d2a034e040809f8fc2118417a40818d02003404f803d048202047e983ef172d027e00685610d0213e42418caf087e1664005827b0715020653c81a319ce1a1200bc0810172025c1e48017036e030a00bc081079202e404b80170012027c08280d301e61f7406140d38512073c04b409f83360f2408380b90512025c06880c301e616845d180a7042229e40028185030e096c39e813d063622741fd815d0741026e2d085b48103020404d84cd051e14e4107408181360a3c00491b90d26020404d828f002e058c004853900ba1524453809f01a60514284846d0cca0ea441a89a4828b01d42ea8ce301ca0512069c28f01a60acc4cc40d381a6229a04fc53900ba46e422a809f02f6051c29185bf1cd6145a0bdd1b906d226da0a3c05d076a21b4404884706d2157a040c09b051e0204004409b802e026c270895d0fc2255c778895901a238344aa40d1833613e40a3409b802e002429c809b02f6133426d868b02f6066c27c81470a2212dc26d84cd01a216748918ba3014a13742b78a79094e06147948117063613c2068c19b09f2051c25b868109b6084406884dd0c161af45138d6e82f71f8402e8363114e05ec519866506d2268a0bdc54906c618ec8f4409b833614e424f87e10136260427c9177028f17542b085f6802f002400b8107038202e41e4828906c605ec14781a5075239ac2d28bad170e2e2456283db045a051c26787bd0b462d320bdc009017205ec0828289012e030c3ee80f3039f073c12d8d270e7a2f4409e41cf81861e540834191803612c20bdc289012e1a0406181b708b208e200bc539002e05ec34640eb851613c2069c6650c7d005e29c8681039e005c27084b709b6034c22c828f000d034e24f828901a5005e0e780170322256200bc1cf0d0213e400b859d001214e43f080eb0fc21a0422c80d114f215dc7b281a8839f14e40bd84e1099a073c147820f8af62b2a0e7c4db099a1a0422c857b179213741cd858682f7005c2ce817b12ba229c333893482f71f845a68124813f1f84078855b013d04964c38233114d047e07380f7899a12dc1e284be81cf126402e401781ce0a3c00b853901ee133462f84be81ef005c29c805d1466196c45340e7802e14e434680170a721f8402e8549083a068c45385f30cba16f422c851d00a2155c8da409b930e2604341897e802f005c17480e7051e005c19b856f0d0213e4075809b093d03ae29c832a81cf005c340853908b2084406884e112b22fdc48d40d1853a0344144805d01a7133425b84db0a2617f41fe40d1893e247c5fb8982802f002429c800d002e13844a889571976254a00bc00d051e15840048017010214e404d91b915d60da404fc289132624941d480f68103127c4c085a10c0d005e006828f0ac2002400b809b23720204305836901a5026e34084f9099a13942ac835b21160f74136818b0be216f460385130d7a1bfc3994081801200341478017237202042de8e6b06d2264a040c5610d0213e42f8819f15a60b046298b2900b5005e24f898704663772006c56109f232d42f781a10d0a2b4c13d820680130024304867301ce02e4006825901d6026c04f80f3034a029c03a85d1026a2efc09e8299041e0d9c2378c1f002e07b4070400d81ce02e40048539001a167422b810707920d8c067804b09610036073800d00cb029c08380b907920d8c144853916aa030a006c0e70a72002405c800d00ca058c08383c9051203c4061814101a20a3c0d283a91bbe39ac0408bac81a3182433980d700e6090c69b406587920f7c07980c300ca16745d180a7024a115a032c0c307be1744083811f014e35140d2819b08a5003607380b9079200243398539001a01942ce85b115a621ac22b4081958a133c3b9406580123b6407386730c1203440538081027a3d5400586730c1213cc58a85cf01e6292409e865500ca194c0f384d3088e04b446a81cf148d034607380091db202e4339860901ae005c068800b1eaa04f4040c0810ae9034608384f30b9e05d4197801b051e008a006ced9020e0f241b186730c1218d43898e4301e63fdc09e83b31492362c2ba80a701a2049414781a50b72187c29788310019047e27c8107024a15bc14781a5075239ac56285bd10b1039e00480e701d60a3c04d8259066d038609a85d10ce6182401684d3082a2ca484286bd08d1027e04d82590ce63b6404f801701c216c40f68ad306d609e400540178ce61a9c275801681c3027c76c82590ce6182407083750015038633985cf0651027e76c86730c1213e4070823b013d03862b58470813f13e476c86730c1200f42b18b290ca2235402d812f013e05ec2ca409b81d609643398609023e01cc2e8813501c2005c01684c30b62026a070c199026a174403a867309f215bc2b685bb0be20a7c56985ad03da307c1e580e1058e)) (q (ReplayFast.packedGroup 6 0x30c01f84ff0a9619a42188d9d085a17243e7864303b207e401d403f808e01940798009000a025c18581050cd210c4180803f1706063201fc0c309fe152c218800909160bac16781a311e60c2c05c85390d7a367429687dd0b7a0314173889d0792333c01f85190dbe1a7c24d800b181a0622002c00909160bac16780650172041c29c82110b3a01241e4836303221a042b782110346116402280db000a045c5948f6680930194023830100920e72032c06509c21f84023895912ba002418586670c29019603c800880bb0d3c47d8fd3026a107c09b40478012011c05c86ed0172002424582eb00820c1a023c00909160bac6b4808d0083090480e40298c3a129a011ce191de9005e21d8cf8801314e400487490ede0ac41968301020e02e404880e5002e0a3c0d282230046026c06140238ce618240e081070e2609641f880d70792152405383a9018602c403580230a3e006c256822b0d12011a00bc00905620c0419680910baa19cc3b780b503360f1c45d813100c9002600b80090156005c147808700520024020804b851e1ab2020c53900821684575854d0bd101064d98d8d1325005e04380290012005c02081070172029c061903501e5010619b80730fc21f4c25b84db09ba3924278401780ba021c0048029046a005c31a85390ca201a405c80c301e604f4025818d050e16fc03f854b1e5e10b473784090c0a010412983b909f901fe083828701e616fc7a785a1020a29e420486030c0a01fc27e82d107321bcc020407f8c0a180c07985bf020e0e943e883bb077201fc26384870aee060434884b104061fc203fc041048e2042034c6730a7201a425b851109b6129c03f8a5f097d01fe27c82110b3a027c64f40698a721f8457587e1034614e42a484990aaa3e0c65a859d00d21534441895900d60bcc45e8bfa80d314e44d987750dbe113c3548bfa80bb021c014800900fe03c4034828f1a760174055c10702a602e202ec6ad1e86017435285bf0b8a170c2aa898312b226cc17680ab187d01fe032829d1e8614e457587e100fd01a600b80cf010e00240148068813f10a407740699e8608d429c809f017e041c05c810504b60f2406180f3027a06341b183b30a962c0c0a0850300d2132a05fc4990d4a074204fc53914f208442de859d013e041c05c83c900962fe204fcf430a72017429084e1093e12dc28884db094e15f427885130a0a0ff430186050aea17041cc81d680bb14e402e87e10aaa027c2a683091305027e1848980810f00a400b8009017e0a3c073808704de00f404f82990ce6176c30484f908be158c1e58436810f039c05f828f002e00a40048087013f056c083809f0171056e29c84991801021e339860909f215bc0f5856d08be036c1e583cf010d039e01480bf051e002429c815b0762059c073815282cf156441a84b682b702fc27c828f0052005c33980090762185c29c832b02a502fe05f8029002e02d40ac83c7033619cc30483e103ce3db46d88dd9148a0a9c2058d290ec21c8c16b8390817f005c01480b502b2066c05f8651078e01d4339860916523cac7e9827d00b6049c18181e70efa1c8c75a40bf89f2005c05a803d0ac602fc01480090ce6182414e87610a2a36c420c81670d4a056c1e44167853a15720adc0b902fa029a0acc6730c123b647fb8f551dea032c005844709be3fcc2f785f70e62056456940b583460c6c47980b500ea0f1c06d839107f6227413e815b01fa0e8205ac6730c123b6400586551dea13cc0f384470e62149456980b5113901ce03987e109c20a1c278407f8afa01ce3f084b709ba372c2784029802e19cc03f80290baa01cc0b388bb04de0a7c0c383e302d604f40bd8106830f0f2c546417b834a029c5b980c282d7005c03f828f005201cc33981150385059e00b807f051e00a40398673022a107429c8aeb00c9045627c856108864002039c5d500e619cc78985650332037413f8d27022a2a3c0ae85f2816719cc0cb873480ff005c004802901a202cc03f80c3014e1074135810680ff002403f8016816702cc0b5407f8052034429c816709c225544ab87e100fd059e01485d501a2066c039867303c614e40c3879b02f622ec32884a30262059c1d1835906fa3f4c27b921d03522b4c35a41a9839e12fc0d484da839f1f848b6413181ca0f3c09841a989ba0eac25340b38da2175406880730ce6078c30480b30aca3dc40bd84270e42303459d8a510ca9061e01480d10a7219cc0e8860900ba15241418a2917d105ae2ea80d1033619cc0f1856502f617cc60683cc805319cc0f18609001617b44278b4309da36c200bc0090052041c05c801702a70a3c04fc1a51cbe030a00bc029012e005c004809f01e616fc061829b0093041c06185a101e602e4105868109f2025c1088a790346054c1e18181030e063400d84ab1ec217f4398804902d5061e1e186810d7a043c7b68633084a1084131415394f2084434080f30b7e025c22c8577031a006c25581a90bfa2b4c024815309fa0e940b5c353040612ca04fc029012e02e4083801700120204061809f017b029c20e8876813f0204082844d004204f412d8c750cd236a41d2818d02f6182c35e8dd1019900a604f828f0a7202f44ae802912a5051e3338918823f168430940d389b61fdc26e40bd813e0a3c00480bd099a26dc72f8998817b) (ReplayFast.packedGroup 6 0x1174035866d0dba24fc04f8bed123101a603e8073000a01a203ec0111ad2001422e847700d6008400283df0db901ce0088005133a01ac336893a80d700440028d69002501a608f89ba80430014008845d060201a408580970dca008403480b900221bb40348097002202e418080c3036e0f240358069020e00440d28097000a042c07986e501720704180845d00e6166c6f18531102901ae14c80c3020e004411181a50172001422e80191882397c36a859d0b9a142c035849d0b2101ae30585cd008e095408c8f7503923552034c0111ad20014008845d00d100fe3fb892a80430cc428c401388ba14e45654011802200fc009803f00d603cc158800506320084008848b0a720a5c0468089018501ae0108011091600fc1c98012804300fc00880130602001418c803f012e0044245810b020e14e40d1802101e60a5c1ea836d06b23f4c07786d519a9008600283190022122c01f8539004100ee22385248043008414b40138076096a008c03f0172041c002853906320044158832d06020e4c12d80a70026030c058806b0daa14cc1ac8ee7077e0a6405383df0a161734082841d1f9e00e409a80f9018a023a035c06508c602f2009c03f00220c04158832d0726029c12d80050632042c05c81c1020e0f5c1e480c300d602c45a683d30b42169c35b83df0ff6041420e88250072059403e4011800a0c6401f810b0172070408380110026035c05a80f30b7e030c044813d01ca1472044c03f000a0c6429c810b112206342df8507066602e41eb82cd05320efc21586df0dd21b9c0958835011220e42a581631fa2041205ac03f01ae004c00880050632042c05c853901ce030c08381c1016a04f4177851d0b86171406c40b5816a02f2073c03f0a72001418c80110026035c05a810b0172070408380c3017a04f4072c28702e201cc12e40bd820e030c2d085010726029c20e8b5a816b182408386770ac2110c55d862f2366195c36f8425249a3f4c6858ccc80c71b5402ecee70185004e0028319007e042c05c8013031a018c07980c30a6202d401f805d020a018c07980050632042c298825b0cde004c03780d70666063408386d507ae2e642e48ecb1072092c38b405d807e030c03180f30022001400980d70632042c05c80e50b92171c02e813d05de02f202ec6770c120a641df808d007a01740f4840d0b65017608883bf053219dc304868700ba33b431540e5807e0014009818d06321d1205acb990b9202d205ec1c101b2041a05ac1c101ca041a031c011007e001400980d7031a041c36a8319021602e429183df020a096c337806305de2e6476583bb0992206a031c5230666070408383d701862e64765807300c5004e00880d701de3f4c009818f08e61e6c1278142802703bc7e986c91b4e07b40d0812f02c208940094011800a0c6401f810b012e004407983d5007e001408583190186004405e83c901e6025c0738105016a03cc082810b08621984372825b01de0024628813c81df16b430586c7092a063c13340e78a7200fc05c800502160c640618011017a03cc04b83d701ce063407780830a620942077c0970bfa0a1c1a540e7807e14e405c800502160c640618011017a0f2407984ff012e1b940e0825b01060254004813d050e076c17785fb0c02241c219864280133f4c00482130c6d02562d680e68027438c76b8013012a431401640e78d8e095a05ec0f30382041c03fc0490a6203b2008c03f018600140858097063202e406b825b0022041403f80e70186041c09e8021017901fe199803f07ae0194102818c80cb1734305804700b20d34364849d09361e6c03f4011800a00fc08580970106096c06b833301861b9418c80b9020e0f5c2b0806501ce04f400886d5031a147458682490b8a1bbc41c4011800a182c1df8beb249a353465f810f16a60df400840658666001401f810b020e0f5c03286d5031a0924568825080cb011c03282ad06990196285804706f60192023c50b0b9a07b402381a681cf041c0e081dd0b861714072c4af01b301cc40a40d7807e001418c8539052d02d6761818c80f30e9428c403f816a00fc002831900f225844ac830b0cda185203cc079016902fe1db8624816b00fc002831908ed023618d81a3152203f41b681231fa6079c2d685250d4e04fa01fc03f016a122c1c9808c816b035c05f80b481af001418c8005007e068c067853906bd033e2b28609019d02d60028319016a001418c803f0c1214e40d1856515d608fc067c8510cee390c22181b10c5e13ec80285ed084a16a4294831e817f001418c8539017e2fb41b040bf960e246205ac92f17da26ea056cb07094d02ae2218677171e0bc406c409f8cee1b2a01fc005063201a401f807912b900fe04f803f0156256432f8614815701a424582eb011a2f4406f8d27064a303433c8dad1c8e1d7c23389f8813f01e4034409b89323562043c50b0b9a3faa03fc37b057232fc08c407386e616dc03587fa80c705cc41b884b00c60ef2034c03f0a720e1201fc0050a72276401f8960805b00b40ba800a80cb0154364831c809317241db8b18808f142c056403f80f21e22004c3e513d5001600480050dea00246b4800580120c2c002803b8c461c9c05c40058012122c05a800900ca02e4183806501720024376804700ca03cc04b830100121c4c1858005020a)))) (q (q (q (ReplayFast.packedGroup 6 0x110c72186570e0e401401f863d14a228444288270807f0034029814120ea1d8c04f806b160e00fa0b3c0050cee18240ad86a703ce072c75a8d0303e5056e11b8004828300140b38053063200340a0817102b505ce3a5800482e3001433b86090b5213044698b5108ee110c3658d1a828300140b380530632003433b86c90d8e18f47598140809f001418a804f186d059e0028053063200340b38140815f001418a8291044230342b881fd246602bc44c81e700161a9c01981850501059e002800d021a0a443048161800a19dc8308b8b0c59014e0028053001a0a3c0a08053001a058478986a9051e310c14787630a2e2d8c0b24161800a0034029828f02820034029816109f219ec789816682d70014304909282cf34ec147876f02ce145c2aa81651abe09b45ce8d0682cf0a3c6214165978e26020b1c6110df6116c3504161800a014c147800d02c20502094c1ed0ba204a20b0c005001a0a4427c867b0c1215bc18b845f0bb605760cc80db022e15b405b40538fc2014a0acc0050cf618248498b2900b616c40ac4053800a0034029815b821a05020acc0050cf618248498b2900b606840a1815302da3b64005827b0b01054e0cd85d108a5050e33d811480a700343f08052824b00140928315037218240ac8b290f2d014e09281b900a5050620b8c42826700cc2b84125800a0a4430484e6810f001404c87a080d741d47a0403f923224fc49d87ef0fed00a6002806b021900362a7803f001a1394266828f005100fe01f8763001a021c4c3899906ba07dc4db4087807e1d8c006828f010e049430e8cbb127d03ae1928ab8810f350c453403f807e1d8c006828f010e0e144ec40e9936e156c4954087807e0e3c453403f801a00fc0438999136e25cc0748aa1138503a600680871332261c1ae89b7007e34ec3b1828f0b9a3aec1ee8b3f15d616740c589a90a923d42043c00d051e021c075846101d103ae01f800d051e022436f85b88113001435e860b05ee1a7c91187610d4e072c6e1862d0d0244e2043c00d007e34ec147876f0a46021c2dc8f05222e1bdc6408088810f003401f8d3b051e1dbc30586bd0b9a142c29185b905be14bc36f86f705ee1a8434f881b092a126c0b1800b1fae08340f6844900b500fe006828f01d626644db82b5010e00fa075c00d051e03ac099813f8932310a099c8a70cce0034147876f01ea24ec49c923f175903d6002860b0d7a03d2075c00d051e1dbc4538667026224ec49c923f0752341a006c00d099a03ac18c821d09a103ae006849f099a129c075800d09b6153c266811f0d1504c6285860b0119030600281a30642159408d400d8182003430d40858b5a015c042412d825a127438c412d800a015418a85af074a2f147f381fc8163001424e82ca810b182c0588495010a369c8c1408580ea173c04284d2818300343f087630182001400687630fc204b40868356825b047c07c88a68257001402b805503420e3409c411f800a05a418a868100d600f408f8057071a00ac5de8421181a10e4240411f800a01ac01e868102d22b4c46982bd040e109413d84811186337a02fc0d100bd044624e922281a3001418a8057034216c45de816d1819017e002806b007a0344340816915a6234c10382bd0b5a109413d805f098a136438840fd800a02c446940d1800a0c54340891d0d4e31fa035c005062a1a0414882f90f45003600287e10ec6229c32e800d1be214dc03580050ac20c5448e924d19c637bc04682290a85003600280fd114e197407c8041021a00f42b0800d09f202a4657848501a21664210862902ba488c86d40fd800a229c3f0876301fa37c4010810d00d72bac035865f0a79043e38d894881fb229c33180f98cb626a4338894481e30014305924d062a158467188e51bde108400b853f088a124c23f8c0d1cf9039e002880f20390346340856109f2081c15e848304f6337a063c00501521af4154805b039a09f465b81331d36297489c8427080e1a1478190db018e151c59686fe81531a040688458808300141488315008244441bf924d01510396002850b062a021c888874681b3165406bc49d025902f600285cd062a021c0b4837f182e444447281cd03da440c4698f3f0922134a05cc005002a072c14a922322ea024c2ca40b5800a0c541488055071a43ac68e40b180b2182c6d384951f21023e00280590a16182c24a91fd1f221cac00a8dc3168e1642046cc3300090226209842e80fb16f4197406b800a26dc519855b021a24aa034c0050b9a068c190856506ca17ca009c00500420c540094021800a142c2b08ce31bde1192009c3650d1d004615280058026004405c86ed0022004c0d2810700420014158845d0186042c05c80f303821784298859b01b1008600280130022069405c8107004218d422e853900d2075409e4069800a004c08581070022069405c825b04ea01ac1e48ddf074a01a2035c0050026042c00881c7034901a6008802105320b82009c0111ad201a40028961002619b449a4069800a01a4268806b00e719b42534069802235a4002845d08ee01a403e8073002235a40108635000a117429c808d011201aa046c069004201f40398011000a117472186df00d619b449b83ad0b55022633581d512d501f603e80111ad200140904013800a0044009407d80d200446b48021000a) (ReplayFast.packedGroup 6 0x369c32080988077001419080011fb60a4c1bc82c5115a02dc21186d10052303c07c81a319ce0fec1e180cd015900d6002800106f20a4c19082c5115a0b0c0d98034801b00142858379052611d2000c00d05d600ec18c800103fe27bc0a2809b0dba1044002829100d5026e0ae8145001a00044f781ff0076026c18c876f013e05e47e382610cda24ec1d48743106a059a0aec001001a25f41878938828b0034000803b01360c640ae8411001a00044f781ff05d605120aac3f91325026e7c3899c8003001401d8319001a0bac3b7854f000206446ad81552222065404d8609082e06dc2c6865d047a19b40dc85a1112220145cd8947014a10645158e9683731824353808c836f001400680011ab6026c20b803b063209a436e858c8137003401d800102aa026c0d4c65f1005026e000809b053a00ec18c858c832b24fc1898924825b001435388d3055206842d88e97025a37a204dc005001a0bac00091111ab62394926860d01190006002803b06320034000810d013603ec5eb893d05fa25aa07dd25d127d00de00282a900b60734161875f067a00dc32385d30d0a3a9c13b83f7048a369c07d409b9f4a25da026c0050346154c48e860b0aca04743278da72301000601d800109a2129c336831901ce0132000c00500aa0a442a7803b063200341758001050a0e4c0b286dd0135059627786770882109423e40ed8b5a173c24684d2800300ec18c819502ba0004130408589ea0c6404285ad0b2616f428740018076065402a80e70632059485d80011f06021452b854d11061dbc43680bf817e03b20cac0e700760c644ec8f6313750156002829111a60154759415d871e200a0aac92f06262522021c7050936233a01dc00d007627bc002803b02aa003417580431ab6182408681a30ce605ac48e81170e023b640ab84f70da21fd4607832f0846061405b889c82af00140d18bbd00b635f405d889c822f19cc08b84f70951045e0028673123a2ef48188e9281ab001405b80d5022d010e002803b001a0bac3b78d5b021a349c0c487e103461594021409189e20bfc26e407581ba308c8788ed91a5100ee0028155001a0bac148807503fe1824339816b123a0244693803b1bca0c8c16e8199032a2274569805b016e108c607403b800a19cc48e82910e02492c77a803b05c502460028673123a182427c856f02ba117a035cdab04ca30bc9258c8b03ce493406f8a7f00d501d6002829102aa0034175816900ea1824339816b024a04ac02d8ad30fea1cc4197870102ae3b6203ac1a700ea02420d3c00505220c120aac00d02aa27bc0aa828f001a0bac0ff814502f20604002800d032e07fc17582cf20ce197407c8667123a424c594893b127224fc02d80bb033e227429280710d522bba0cbc945061e26620bccfc70a9a0fe428b4145800a0a440d6826503ea037c2b2910f05861a141e88179229615042a280bb0a760514235852906690606272830f094d055600681550302064626e8313094d062e37f8b490e6d06060aa800d0302062627882fd094d06060aa84cd001a0bac01484bf01ce05ec1e284b682ab001400681550302356c0868188830305543b1818102aa00a40c440ad893202b20c4c0f909321d8c3f082a3117d060e002827b04fa05640f680af23320cba0c0c7e1023e03e479b417d800a05ec068829104f609f40ac81ed00b6114c0a983f30016123484f84d282f700140b481a311e605642fa85ad03da0aa413e8e7282b3173c15b4155800a0034175876f0082356c086856503461f84693804382360374066827b08020ffc15483a500862032056c763051901c63408cbc807f00149128570801b00fc0aa84b7001a12fc2a884a70ce21e42006c005007e055425b80ad051e0c640068511005e049426e815900e213c20aac0ad007e0c6400681d102873c4c0a141138dbe16aa056c54f007e044c05684d0822700fc08984bf094e153c6bb411582a2134a089c03f001a19ec26d8007096e3c4c08a403f82260a3c01f876302f60d7a088c0050222056c0bb86a71b4e00540f38295145a07cc0aa80cb0d2e17e42f984d51cc105de002829102b604c41fa86a7200a165c00a8dc30ba205dc155417b807e00343398c43000a431c30485490932493479d91b28227044c18c8113007e1d8c1af4175800a06841c6847a82e3001428585cd0eba3cec0b892230a8e12741264171800a142c79d856508c90446002850b0b9a1d74088859082db08fc355850c822700fc0068d270fc205b45698113188505b6002800d007e19cc86387e104be01d40b6813e828319cc304862b227205020b6c0050ce618249268f3b0f3104ce002831502660f1c1fd4157830a15c2099c0050ce6182431582a916a2108c398870102663b620a0c6730c1218ac0b5825f0ba2066c094921d00b5044e0028549023a105a07fc67302d603fc70081568213001418a829105ca29f42a383c71be502c61478ddc815f00141908e73034609ec13e816d07f6002c0c185d102260cbc05d831081570014911849d01620e341a3406b800a07d461781e7157202dc8b04053800a0c5414880af04420a1201fc053028241d423b8005007e003433b86090282014c2218e430f92135c03a924b09c602ac517922324f22474138856912460424241403f80a6050483a8477000a003433b86090282)) (q (ReplayFast.packedGroup 6 0x18340384091800e053426e84db0ab6153c048814d000e137426d80b101d905363f080071bba356c05881fe828b0bac00381b9000202ec05680eb1ab606b47819203046d02c600080ad000e061c0d6822103720804548409b8ce6182405d81910d4e015c0f381e3171e291c04d86550162321c1a840b38c1219cc37d81eb118613b4329406583221a9c0f381d4808f182c05d8065008e02cc10991871ee9048635381ef03a904760da80bb03120d3c0978dba820308840dc8388814702ec2858101188e18341148137014608ec0a28585218a1e3a087c05900ea0652080c50b17d503de305813117d649340ef801504820784780408d804a182c04681df007d03b6272828f0fed032607b80b301d902460488a588087184401280bb019208fc016840303da010c3cd40ed81760c3472d80f681d30f0c0e240cf817643140ac8594819302b4353821b21c632fc2c788df0f35026e09a867b1f7e217c7cf843d026d00d600380e8805302b410283c3081d00961e082190445001e003802509a201cc0128029000e153c22e818115950096014800708ba009441780350cba0324003800101760144304809b046a087408e84bd0c521b7423e8ff702ca321c6f2409b806a19740648007000218240b7862b084a1b7201ac7630052001c22e803518b2033a01ac03501da0094014800708ba026c4d940358ec600a4003845d068a009400080c9023a182401a86ab0d5200a4003845d020205bc08789b9128e3e0c18789f4821f28948028cef001504060128029000e11748ad40ed804a00a4003845d105e000406480bb00a2182408e819102de1a9c02b81cb03ce3c8c0a68101068203b2064c0c9000e021a064c035004a1d8c014810f02f203240cb410f804a00a40038120819f05545654035804a00a4003845d07cd009600380010176159401a8609004a197436e81b110a2390c317844303f6033c35c90051aaa49dc21287c9033e14a486b4025800202ec01a80250ec600a4003810e806b001c0438001000e00d40eb410f88ba0d12012c025036d021e0d4810e806b00d404341d7805211744f78ddc823b0f2c0eb4005823a0012118c231000906be0d78004827304e400242419b86001211fc33b000908f61b28004803f007c002423b8e8e00120b7c16f000908de1bf8004846b28440024233983a00120b4c169000906ee0dd8004845b22b4002422b8af20012112c8d30009088e47f800484433a5c002421d9fb60012015c02b000908462c58004841f39cc002420d9bda0012105c64f000900be0178004840b15cc0024203941a00120fec553000907e631e800483ef15c400241f5867a00120f9cde9000902de05b800483d3488c00241e3a18e00120eed26d0009076620b800483af325400241d5a1da0012008c01106ed07465898004839f0d2400241cd9ef200120e5ce070009072684a8004838f0aa400241c39d6600120dcd111000906de6178004836b3bf400241b38c4200120d6cb390009065677d8004832724740024191986e00120c4cbef0009061e18a800482db0e34002415d852200120a6c2c30009051615f8004827f0b2400240eb858a001205dc293000902ce1c0800481630e0c00240ad86f2001203ac1cd0009015e0e5800480a30c5c002404b86420012003c00500520004003818100a219cc02b804b1e26349c863807480a3153c00384a700521394147861d0999001e00280070002349c014828f00a2197407c805713de431c03a813e803b02c40f686a7181e00740c9838680a300043b18029051e014402b834480eb0014339860905262c542b284bb04fe493403a904f016e1c0c2c1814d15a602ca02bc0050ce61824149831702de28443688057055d01463b18029051e0d14002800700020a4c014828f062e0be40b786d1015a17fc0d68c2f1b56061c79181b5074a496c293917915f60142058c0050d7a2b4c1c1812f01760a545e54007800200a42b784f9028a027c14780b101d6001a0a2c005013e1a04304816b0ada2ca477e805b01760a5403683d91d6a1bec1a4410d800a3bf45f74007805227bc07d800708c2270a075cf1301d5003e002809f0d020a4c305855303de046c594807121da1bfc02d8127001d03ae000809f016200a408680eb01f6352427c8681051e1dbc29785270dbe046c91f888b0cce275c3b785a51dce1acc2e5411b800a1af43058dd10aa6499a086cd49075a3574333893681f724fc33389b681d7000404f802913de0a3c62180b1000203340758029013e27bc14790bb0cce118449f40cd8d0218240b580cd01ef07b400e40eb8b9a142c79c40b1800200a404f89ef0161033600286811652424c77e805b025e02ec14a8348813f001417c8b2902dd00d60028317052630bc6d580df030e03aa00ec00505260c3401a801c80d7001433d860908be015e1e58c94803b1a9c00e802d092a233201dc5cd080900d6002830d0436438c30c8efd0d820d52014c0050002153c01d84a70052134433681bb0312325a014c005007600041908fdb05260de416288ad016e108c3688029181e00d40d183fb19ce0f0c06680f680770014000803b063206ec08686dd04c20014000803b0376043469381a3006a0c6419085490932046c02b816d00d6026e2d085ea80d724fc4d180fb11c5015e00280dd1a4e0c847ed8057009a) (ReplayFast.packedGroup 6 0x25c00f818d0012007409e4009803e061c0108009015a06b4087823104410026000800b001a061c01081b90012007c0c68319012e020c1248301003603cc22a86e507923abc09680491002129442284e88043002c18081bb010a015200fc00b0002025c18c801f0016025405a82248013002c0038001012e0c6435486d5012a002400fc087002500260e3860b030e08841128055039200240dc9009093a07ca00dc001004204f400d818d001a000400ecad104b5006e005800d0002008409e8319008e067200cc00105b604f2009c001001a067409e400d80160004085400b800200a400580c3051e009c07982b1001a16fc00981050a961dd436f802280270004014800d051e00bc00d801e801b00040038029001619cc0b5801303c600ec006801b005600740d78359003100ae0008007001a006c014828f034a153c015400d801a002a01dc001000e002c014828f034a153c059809b003600ae5b183c88027001c000800b0ce605ac0f68029051e0694304854f1652016c009802b005e006c00c8b6306b20f24097805f01c2073c0a4822a805f00a407a402b800e00040058029034a030c06683c915de1aa40b1801a80270004005867302d61824594805b004e0ac401481a50166117c2b5812900260e5c62d803d1b7900a60008029027a030c01380f3001619cc01585bf005e078c1ca8029001619cc0b586090096068c08b87011db2055c36887f509ee303c2fa8423030a02dc44e402f8002009c079802b0b7e030c014813d001600bc1ca402b800200ac014813d0186009c07984ff001619cc0b581ed0076349c0a08ad302da068405784531812029a01dc22f001500ae000802701e6030c00581d90a9600bc0824029804e002c339815d024a061c0b481e302562b4c12f819b0265009e0058673028607d40f19278803f001c000805c80270004003800b0cf607e42b780510c1201ac2ed845f0792066406a91f5087a21c2007d2450279003606480fe8017000404b8301001a004c061800b051e003c07985bf003e000404e8001000e069434084f901d2046a007c001000e002c147800d0186003c00d8ee6801f0004005828f0026182c35e8dd101ee07c409e833103aa003c01381130d3d009e000809704b60414334813d03b609cc30588f7227218c40df8639249a1a142b2854501ba009c878400f80261af407b860b00161a0427c8b2901da07f400781b500b609c4015401f89561472005c0010186003404b802901e60274000800d005203cc2df80c3002602ec08f813d00161b4436981c30729002e000800d003e047c09e802901e616fc06182bd040e3d8413d800b09c629e41ca40298002003400f8097031a096c0098081020a19a403980ad030e06b40dd8100803f004c05680bb0c161af4012803b003e1bfc37e8029033632e467a83a300e217dc02580ca803f009435e860b015a02ec34f88d7003e1c5415e879b07da0fa4279848f027100ee00986bd011a07bc0ea924d0465004e0008007001a153c06185a108ae0004061800d0602025c00980f3007608e415d811f013900ee000800d002603cc0618097013a000400680130d7a182c07985bf01861404340811f165203b40fe813d03d2070c053829d1445004e000800d018614042a78301012e004c0c685fd008202c2009c00104b60f2404b8041015204f415d8d270002076c1d983390182031416a400d8002025c00680f3002600ec064818d095617f40348045043d01a6000828f0f1501160008301001a004c01d828f019212ac04f804500f2017e0da8189025e024c0e6805a808b13e434086d10b5a1094076824108fa34fc08c403b8002003407980c309fe004c0568091027a00ec0828d27086a029c0c1820e807702b405d8681073a01ea009c00106020f2400981a5051e414400083c90026069404480d28027000400680f3012e004c0c685fd0a9e030c27f803b027a0aec2fd403b8002003407980c309fe025c0c3817b01a2017c0b480a7044a04142d6807d1ddd004e000825b0792003404b80890dfe011400985d10cfa04f415d8725076631d419782eb04790036003800106020034147803b019212ac05187508077000400681a50792034c000800d034a0f2409887b8801b000404b825b0cc60414334803b001a0244067403b8002025c12d8663020a19a405e813d00da198c2e6850b0d7a01a404781c7018e16c405c80d9007503a636f82a081a7000400383010355033e039818c81630aec2044091819202b405d81870e7d004e0c3817b02d2034411e8b490026054c0be818a80e736a409e406d9b52063201ac0010381001e08380018122033c000807309a100060678001051e139400380d28003033c01a80910cba0004056860902d6129c33884bf165202c402d81a119ce01b42b583270f360e2c09383530e46219c75a406d8122197401a816b0c12033c00084a70ce212fc594805b015a001c01e84f90ac600ac6ec820700ae0fa4036810c819f033c3f080071ab600d40ec8c42819f00d400381d90ec602c40ff86b0806b024401a857b0999021e0908232806b021c147800703fe310c04880fb000e00d42ad8146810f1f840038091000203e404380cf01020a740a28c42819f000405680910cba001c05d807b81d201ec569817301da040c3538137019d01ee0d0807a81db))) (q (q (ReplayFast.packedGroup 5 0x7469386110aca068c02580c1000a03748028037004200541208b47227212e42f786a3042e1a12010c00900b20374802820b1ff2124c325401d801a0004004825b020a19bc693861103c618ac3a084190852007405381d918e5007e005800106321dc40058009000e0c642288e4280330024000800b002604f41e4825b02e203cc00c9235014e007c0ba8da6803f000402581050186152c27f854f003e1a9c1208daf0395007e000800900960414061854b0a9e184457681e90156127417b859d10de192200cc0010012096c33b809503fa07e40e19235014d004e006800700020f2400f8013034a0ea400c800b000e00240ae83190c2204c40ad817705621a9c6d3805703ce019c2d881bd0b7a044434c81148027002c000800d0632004c07982b10a62000401080c30792002c0068007006a0c6405f40218012061c0ae805303a2013a009c009030e057407381a7037201dc38285d30896493408486590026189c0d9401f8016000400380090632184433b816708c6153c06185a101e642a40d281870326236400486531fee110421e803303ed006e0f683ea802f18d4004c00b000200340048017215e117404b83310dca146200cc5e30185005e0058001001a00240d2845d012e1b94030800b0002001c00680c30a9e025c37283010012117435486d5002e03cc00c8775000203bc0c7836702390066000800d0686069200bc00b000e000436a86a9026203dc2d084568027038c01f924d08890026000800d012e00240828661002e04f4009818d1b52096a009c00b001a000400980970dca0c6418080191a0203ca00cc00b001a000400480970602041400b8099027a096c0ed8d270cc21b9418c8019017602b400d807904050076025804c8037006c075804d0125006e000810505d6012c0538093007231e409f4017801600040068013012e1b9418c82090016061c00480990326493411d40138002003404b8009020a1984009818d04b601cc0068001002606340048105012e03943bd40138016000404b8009063202640fe801703da078c00986a7004a00b200cc00b0002003404b86e50632006200bc00b00020034004809903fa0c6404b81870262064c07986a703da14d42de83eb0b2a164406b80fc8013002c18c8009002e002c0008063000d005e0058001001a002404b86e50632082400680010016158404b825b003604f437283190602004c0128685002e029c17d800d0002096c0ed80831c9e190c2148c7105a5005e056860b009608b410e8211249a124c00b401b800e002c00080090632018c0058001001a002404b86e5063208240c380e7037203c2004c001001a) (ReplayFast.packedGroup 4 0xd400a8003074e004c28a80f30b7e0ac400281a50632005c298801906de0dc400d84a50ff61a7200dc0090002002c006810500060e9c12d816f195a029c94384788033002c0008007002a030c18c8368802f00240018a250cee41841cf842508420f2c0da8030802b002400280030176019400a86c71b4e06d408e812f218a438c0ee8a9f0d4e1a6426140158012000c0328005017611cc512813501de05640da817f21c6084c353801a8027002c0048001000e001400180bb06321d7493c81d50436030c0f381e5212e05fa002c0070012000400180bb0c2202b400280f3002604f400a85bf0a9e030c2d08e49014e012c10e80eb0d8e02940b0815e802b00240218002802700240028003015a01941d38187035a0efc7e78a91197e028409d80db113100160048003015a02ec93c8d39041a08b42cf4003801a001c00083c904b6004c09e800311b60692001c001000e0f24009813d07660aec19680190a9e030c280801f020a102400181a300960014079854b1e5e3cc40628782800b00041e48013027a0cb400c854f01860ecc00f81050a020aec20480031a4e15940028da70029000e0008009000e005c01a83b30b42140412d8689014e076417d8f310a3615d4045841b03a6000a00ac0010012002c0098019079204f419683b3003e)) (q (ReplayFast.packedGroup 3 0x4f418c82d88027001c002800b00020c6402e80030012002c000800d000a096c304801302ba01bc18c83a70d4e015c0f381bd042a3d7c32e8015173e069200ac1870245004e000800b000a001c009831900b9004e00180070002002c00483c902ba01bc00981a523ea1d74158401380020f2406180130012061c0ae850b034e175c08480df037206cc0718075092e07b42698f3f029e05441104013801600040068007006a0c6407982b100fd003e00180010319001600180070016000436a40038016000418c8005034a004c0798015001e002c0008007002a0c642a780c300061aa47a740038016000400680070012) (ReplayFast.packedGroup 2 0x2c0008005000e0c6402e800b0006003c000801300de0c643c5800b000600240008007006a003c00680050186153c00a80bb0eba03cc19983d700de0c646708a830b6e052c00882270d2212cc301800b00020034009832d027a0c6425785310a562064244401580160004006800f0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474027 : (runProg 6 (evenMask 217) (s2474027,get4 s2474027 0) p2474027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h63 h84 h106 h112 h114 h122 h123 h125 h128 h173
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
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
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have good : Claims4 f s2474027 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3328,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z977 u148 148),(R Z1639 u128 128),(R u57 Z2503 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3918 u106 106),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1212 u84 84),Z1848,(R u114 Z2685 114)⟩,⟨⟨Z556,Z3997,Z556,Z556⟩,Z1386,(R u57 Z2070 57),Z2838⟩,⟨⟨(R u71 Z727 71),(R Z4079 u106 106),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1512,Z2306,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3446,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1054 u69 69),(R u114 Z1722 114),(R u114 Z2573 114)⟩,⟨⟨(R u65 Z412 65),Z3943,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1261 121),(R Z1901 u69 69),(R Z2748 u125 125)⟩,⟨⟨Z590,Z4019,Z590,Z590⟩,Z1413,(R Z2142 u170 170),Z2888⟩,⟨⟨(R u112 Z781 112),Z4100,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1532,Z2335,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3663,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1102 70),Z1778,(R Z2618 u179 179)⟩,⟨⟨(R Z472 u106 106),Z3959,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1312,(R u70 Z1950 70),Z2782⟩,⟨⟨(R u6 Z638 6),(R Z4038 u84 84),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1457,(R Z2219 u123 123),(R u57 Z2916 57)⟩,⟨⟨Z847,Z4123,Z847,Z847⟩,Z1562,Z2395,Z3204⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3866,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1150 71),Z1826,Z2653⟩,⟨⟨Z512,(R Z3981 u84 84),Z512,Z512⟩,(R Z1370 u123 123),(R u71 Z2003 71),Z2807⟩,⟨⟨Z682,Z4059,Z682,Z682⟩,Z1487,(R u112 Z2254 112),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z924,Z4159,Z924,Z924⟩,(R Z1613 u160 160),(R u112 Z2465 112),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1027 u5 5),(R u65 Z1673 65),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3922,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1223 57),(R Z1874 u5 5),Z2700⟩,⟨⟨Z561,Z4005,Z561,Z561⟩,Z1390,(R u57 Z2078 57),(R Z2853 u127 127)⟩,⟨⟨Z735,Z4085,Z735,Z735⟩,Z1517,Z2313,(R Z3075 u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3488,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1069 6),Z1746,(R u114 Z2586 114)⟩,⟨⟨Z425,Z3947,Z425,Z425⟩,(R Z1291 u154 154),(R u6 Z1918 6),Z2753⟩,⟨⟨Z610,Z4023,Z610,Z610⟩,(R Z1422 u84 84),(R Z2191 u171 171),Z2895⟩,⟨⟨(R u1 Z795 1),Z4107,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u63 Z1538 63),Z2348,(R u63 (R u57 Z3117 57) 63)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3746,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1116 7),Z1786,Z2626⟩,⟨⟨Z480,Z3967,Z480,Z480⟩,(R Z1320 u122 122),(R u7 Z1967 7),(R u114 Z2786 114)⟩,⟨⟨(R u6 Z651 6),(R Z4044 u84 84),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1466,Z2223,(R u57 Z2921 57)⟩,⟨⟨(R u114 Z878 114),Z4129,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1571,(R u63 Z2401 63),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3903,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1156 71),Z1830,Z2657⟩,⟨⟨Z522,Z3985,Z522,Z522⟩,(R Z1374 u123 123),(R Z2033 u48 48),(R u63 Z2815 63)⟩,⟨⟨(R u7 Z695 7),Z4064,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1492,Z2258,(R u57 Z2952 57)⟩,⟨⟨Z942,Z4165,Z942,Z942⟩,Z1618,(R u112 Z2474 112),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1037,(R u65 Z1681 65),(R u121 Z2525 121)⟩,⟨⟨(R u65 Z396 65),Z3930,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1246 121),Z1883,(R Z2723 u181 181)⟩,⟨⟨Z572,Z4009,Z572,Z572⟩,Z1394,(R u121 Z2107 121),(R Z2858 u127 127)⟩,⟨⟨(R Z761 u48 48),Z4090,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1522,(R Z2323 u125 125),Z3098⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3519,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1086 70),Z1754,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z437,Z3951,Z437,Z437⟩,(R Z1295 u154 154),(R u70 Z1935 70),Z2761⟩,⟨⟨Z618,Z4029,Z618,Z618⟩,(R Z1427 u84 84),Z2198,(R Z2906 u128 128)⟩,⟨⟨(R u65 Z826 65),Z4111,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u63 Z1544 63),(R u112 Z2359 112),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3757,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1127 7),Z1796,Z2639⟩,⟨⟨Z493,Z3971,Z493,Z493⟩,(R Z1345 u155 155),(R u71 Z1988 71),(R u114 Z2791 114)⟩,⟨⟨(R u70 Z667 70),Z4049,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1477 u125 125),Z2231,(R u57 Z2925 57)⟩,⟨⟨Z898,Z4136,Z898,Z898⟩,(R Z1584 u127 127),(R u112 Z2412 112),(R u63 Z3220 63)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3908,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1176,Z1836,Z2667⟩,⟨⟨Z527,Z3989,Z527,Z527⟩,Z1378,(R u112 Z2042 112),(R u63 Z2820 63)⟩,⟨⟨(R u7 Z704 7),Z4068,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1497,(R u112 Z2268 112),(R u57 Z3001 57)⟩,⟨(R Z949 u84 84),Z1625,(R u112 Z2483 112),Z3279⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3388,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1045,Z1693,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z405 65),Z3934,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1255 121),Z1890,Z2736⟩,⟨⟨Z577,(R Z4015 u84 84),Z577,Z577⟩,Z1405,Z2130,(R Z2882 u184 184)⟩,⟨⟨(R u112 Z772 112),Z4096,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1528,(R Z2327 u125 125),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨Z161,Z3610,Z161,Z161⟩,(R u70 Z1095 70),Z1773,Z2607⟩,⟨⟨Z453,Z3955,Z453,Z453⟩,Z1301,(R u70 Z1944 70),(R Z2776 u50 50)⟩,⟨⟨(R Z627 u69 69),(R Z4034 u84 84),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1453 u157 157),Z2209,(R Z2910 u128 128)⟩,⟨⟨(R u65 Z834 65),(R Z4118 u106 106),(R u65 Z834 65),(R u65 Z834 65)⟩,(R u63 Z1552 63),(R u112 Z2371 112),(R Z3179 u190 190)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3823,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1142 71),Z1802,(R Z2645 u123 123)⟩,⟨⟨Z504,Z3975,Z504,Z504⟩,Z1354,(R u71 Z1997 71),(R u114 Z2796 114)⟩,⟨⟨(R u70 Z674 70),Z4053,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1481,Z2238,(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z905,Z4154,Z905,Z905⟩,Z1588,Z2421,(R (R u63 Z3234 63) u191 191)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3913,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1193,Z1842,Z2678⟩,⟨⟨(R Z551 u140 140),(R Z3993 u106 106),(R Z551 u140 140),(R Z551 u140 140)⟩,Z1382,(R u112 Z2054 112),Z2829⟩,⟨⟨(R u71 Z720 71),Z4074,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1508,Z2278,(R u63 (R u57 Z3011 57) 63)⟩,⟨Z959,(R Z1635 u128 128),(R (R u112 Z2487 112) u128 128),Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3351,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1004,(R u1 Z1650 1),(R u57 Z2505 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3919,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1214 u84 84),Z1850,(R u114 Z2687 114)⟩,⟨⟨Z557,Z3998,Z557,Z557⟩,Z1387,(R u57 Z2072 57),Z2839⟩,⟨⟨(R u71 Z729 71),Z4080,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1513,Z2307,Z3052⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3469,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1056 u69 69),(R u114 Z1725 114),(R u114 Z2579 114)⟩,⟨⟨Z417,Z3944,Z417,Z417⟩,Z1263,(R Z1904 u69 69),(R Z2750 u125 125)⟩,⟨⟨Z599,Z4020,Z599,Z599⟩,Z1414,Z2170,Z2889⟩,⟨⟨(R u112 Z784 112),(R Z4102 u106 106),(R u112 Z784 112),(R u112 Z784 112)⟩,Z1533,Z2337,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3670,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1103 70),Z1780,(R Z2619 u179 179)⟩,⟨⟨(R Z473 u106 106),Z3960,(R Z473 u106 106),(R Z473 u106 106)⟩,(R Z1317 u122 122),(R u70 Z1951 70),Z2783⟩,⟨⟨(R u6 Z641 6),(R Z4039 u84 84),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1459,(R Z2220 u123 123),(R u57 Z2917 57)⟩,⟨⟨Z856,Z4126,Z856,Z856⟩,Z1563,(R u63 Z2396 63),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3868,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1152 71),Z1827,Z2654⟩,⟨⟨Z516,(R Z3982 u84 84),Z516,Z516⟩,(R Z1371 u123 123),(R u71 Z2004 71),(R u63 Z2808 63)⟩,⟨⟨Z686,Z4060,Z686,Z686⟩,Z1488,(R u112 Z2255 112),(R u57 Z2947 57)⟩,⟨⟨Z935,Z4160,Z935,Z935⟩,Z1614,(R u112 Z2468 112),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,(R u65 Z1675 65),(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨(R u1 Z370 1),Z3927,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1225 57),Z1879,Z2707⟩,⟨⟨Z566,Z4006,Z566,Z566⟩,Z1391,(R u121 Z2102 121),(R Z2854 u127 127)⟩,⟨⟨Z739,Z4086,Z739,Z739⟩,Z1518,Z2315,(R Z3076 u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3491,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1073 6),Z1748,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z431,Z3948,Z431,Z431⟩,(R Z1292 u154 154),(R u6 Z1920 6),Z2755⟩,⟨⟨Z612,Z4026,Z612,Z612⟩,(R Z1423 u84 84),(R Z2193 u171 171),Z2897⟩,⟨⟨(R u1 Z806 1),Z4108,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1540,(R Z2351 u48 48),(R u63 (R u57 Z3118 57) 63)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3752,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1118 7),Z1789,Z2627⟩,⟨⟨Z481,Z3968,Z481,Z481⟩,(R Z1321 u122 122),(R u7 Z1968 7),Z2787⟩,⟨⟨(R u6 Z653 6),(R Z4045 u84 84),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1468,Z2225,(R u57 Z2922 57)⟩,⟨⟨(R u114 Z880 114),Z4130,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1572,(R Z2404 u48 48),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3904,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1158,Z1832,Z2664⟩,⟨⟨Z524,Z3986,Z524,Z524⟩,Z1375,(R Z2035 u48 48),(R u63 Z2817 63)⟩,⟨⟨(R u7 Z700 7),Z4065,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1493,Z2259,(R u57 Z2953 57)⟩,⟨(R Z945 u84 84),Z1619,(R u112 Z2476 112),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1039,(R u65 Z1682 65),(R u121 Z2528 121)⟩,⟨⟨(R u65 Z399 65),Z3931,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1249 121),Z1884,(R Z2724 u181 181)⟩,⟨⟨Z574,Z4010,Z574,Z574⟩,Z1395,(R u121 Z2109 121),Z2859⟩,⟨⟨(R Z763 u48 48),(R Z4091 u106 106),(R Z763 u48 48),(R Z763 u48 48)⟩,Z1523,Z2324,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3524,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1089 70),Z1760,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z440,Z3952,Z440,Z440⟩,Z1296,(R u70 Z1938 70),Z2762⟩,⟨⟨Z619,Z4030,Z619,Z619⟩,Z1428,Z2200,(R Z2907 u128 128)⟩,⟨⟨(R u65 Z828 65),(R Z4113 u106 106),(R u65 Z828 65),(R u65 Z828 65)⟩,(R u63 Z1547 63),Z2363,Z3158⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3773,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1129 7),Z1798,(R Z2641 u123 123)⟩,⟨⟨Z496,Z3972,Z496,Z496⟩,(R Z1346 u155 155),(R u71 Z1991 71),(R u114 Z2792 114)⟩,⟨⟨(R u70 Z668 70),Z4050,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1478 u125 125),Z2232,(R u57 Z2926 57)⟩,⟨⟨Z900,Z4137,Z900,Z900⟩,(R Z1585 u127 127),(R u112 Z2413 112),(R u63 Z3221 63)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3909,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1178,Z1837,(R u114 Z2674 114)⟩,⟨⟨Z528,Z3990,Z528,Z528⟩,Z1379,(R u112 Z2045 112),(R u63 Z2821 63)⟩,⟨⟨(R u7 Z706 7),Z4071,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1499,Z2269,(R u57 Z3002 57)⟩,⟨Z952,Z1627,(R (R u112 Z2484 112) u128 128),Z3282⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3390,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1048,Z1695,(R u114 Z2568 114)⟩,⟨⟨(R u65 Z408 65),Z3935,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1257 121),Z1892,Z2738⟩,⟨⟨Z578,Z4016,Z578,Z578⟩,Z1407,(R Z2138 u170 170),(R Z2883 u184 184)⟩,⟨⟨(R u112 Z775 112),Z4097,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1529,(R Z2328 u125 125),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨⟨Z164,Z3613,Z164,Z164⟩,(R u70 Z1097 70),Z1774,Z2610⟩,⟨⟨Z459,Z3956,Z459,Z459⟩,Z1303,(R u70 Z1946 70),(R Z2779 u50 50)⟩,⟨⟨(R Z628 u69 69),(R Z4035 u84 84),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1454 u157 157),Z2211,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z835 65),(R Z4119 u106 106),(R u65 Z835 65),(R u65 Z835 65)⟩,(R u63 Z1553 63),(R Z2380 u106 106),(R Z3180 u190 190)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3824,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1144 71),(R Z1820 u164 164),(R Z2646 u123 123)⟩,⟨⟨Z506,Z3976,Z506,Z506⟩,Z1356,(R u71 Z1999 71),(R u114 Z2797 114)⟩,⟨⟨(R u70 Z676 70),Z4054,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1482,Z2239,(R u121 Z2942 121)⟩,⟨⟨Z907,Z4155,Z907,Z907⟩,(R Z1609 u160 160),(R Z2434 u127 127),(R (R u63 Z3235 63) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3914,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1198,Z1844,Z2679⟩,⟨⟨(R Z552 u140 140),(R Z3994 u106 106),(R Z552 u140 140),(R Z552 u140 140)⟩,Z1383,Z2060,Z2833⟩,⟨⟨(R u71 Z721 71),Z4075,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1509,Z2280,(R u63 (R u57 Z3012 57) 63)⟩,⟨(R Z974 u148 148),(R Z1636 u128 128),Z2488,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1013,(R u1 Z1656 1),(R u57 Z2506 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3920,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1216,Z1851,Z2690⟩,⟨⟨Z559,Z4003,Z559,Z559⟩,Z1388,(R u57 Z2074 57),Z2844⟩,⟨⟨(R u71 Z730 71),Z4081,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1514,Z2309,(R Z3073 u188 188)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3470,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1057,(R u114 Z1731 114),(R u114 Z2580 114)⟩,⟨⟨Z421,(R Z3945 u84 84),Z421,Z421⟩,Z1269,Z1905,(R Z2751 u125 125)⟩,⟨⟨(R Z602 u5 5),(R Z4021 u106 106),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1417,Z2175,Z2891⟩,⟨⟨Z786,Z4103,Z786,Z786⟩,Z1534,Z2339,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3696,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1105,Z1783,(R Z2620 u179 179)⟩,⟨⟨Z474,Z3961,Z474,Z474⟩,(R Z1318 u122 122),Z1952,(R u114 Z2784 114)⟩,⟨⟨(R u6 Z642 6),(R Z4042 u84 84),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1460,(R Z2221 u123 123),(R u57 Z2918 57)⟩,⟨⟨(R Z868 u50 50),Z4127,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1565,(R u63 Z2398 63),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3898,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1153 71),Z1828,Z2655⟩,⟨⟨Z519,Z3983,Z519,Z519⟩,(R Z1372 u123 123),Z2005,(R u63 Z2811 63)⟩,⟨⟨(R u7 Z691 7),Z4061,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1490,(R u112 Z2256 112),(R u57 Z2949 57)⟩,⟨⟨Z937,Z4162,Z937,Z937⟩,Z1615,(R u112 Z2470 112),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1034,(R u65 Z1676 65),(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨(R u1 Z373 1),Z3928,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1226 57),Z1880,(R Z2721 u181 181)⟩,⟨⟨Z568,Z4007,Z568,Z568⟩,Z1392,(R u121 Z2104 121),(R Z2856 u127 127)⟩,⟨⟨Z745,Z4087,Z745,Z745⟩,Z1519,Z2317,(R Z3077 u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3498,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1074 6),Z1751,(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z433,Z3949,Z433,Z433⟩,(R Z1293 u154 154),(R u6 Z1924 6),Z2756⟩,⟨⟨Z613,Z4027,Z613,Z613⟩,(R Z1425 u84 84),(R Z2194 u171 171),Z2901⟩,⟨⟨(R u65 Z821 65),Z4109,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u63 Z1541 63),(R u112 Z2357 112),(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3754,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1120 7),Z1794,Z2630⟩,⟨⟨Z484,Z3969,Z484,Z484⟩,Z1322,(R u7 Z1976 7),Z2788⟩,⟨⟨(R u70 Z661 70),(R Z4046 u84 84),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1471,Z2226,(R u57 Z2923 57)⟩,⟨⟨(R u114 Z889 114),Z4134,(R u114 Z889 114),(R u114 Z889 114)⟩,(R Z1582 u127 127),(R u112 Z2409 112),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3905 u84 84),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1163,Z1833,Z2665⟩,⟨⟨Z525,Z3987,Z525,Z525⟩,Z1376,Z2038,Z2818⟩,⟨⟨(R u7 Z701 7),(R Z4066 u106 106),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1494,(R u112 Z2266 112),(R u57 Z2956 57)⟩,⟨(R Z947 u84 84),Z1621,(R u112 Z2479 112),Z3275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3385,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1041,(R u65 Z1684 65),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z402 65),Z3932,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1251 121),Z1886,Z2729⟩,⟨⟨Z575,Z4011,Z575,Z575⟩,Z1402,(R Z2112 u106 106),(R Z2880 u184 184)⟩,⟨⟨Z766,Z4092,Z766,Z766⟩,Z1525,(R Z2325 u125 125),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3602,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1091 70),Z1763,Z2594⟩,⟨⟨Z448,Z3953,Z448,Z448⟩,Z1297,(R u70 Z1940 70),Z2767⟩,⟨⟨Z622,(R Z4032 u84 84),Z622,Z622⟩,(R Z1450 u157 157),Z2203,Z2908⟩,⟨⟨(R u65 Z830 65),(R Z4114 u106 106),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u63 Z1549 63),Z2365,Z3172⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3816,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1130 7),Z1799,(R Z2642 u123 123)⟩,⟨⟨Z501,Z3973,Z501,Z501⟩,(R Z1348 u155 155),(R u71 Z1993 71),Z2793⟩,⟨⟨(R u70 Z670 70),Z4051,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1479 u125 125),Z2233,(R u57 Z2927 57)⟩,⟨⟨Z902,Z4138,Z902,Z902⟩,(R Z1586 u127 127),(R u112 Z2415 112),(R (R u63 Z3232 63) u191 191)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3910,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1181,Z1839,(R u114 Z2675 114)⟩,⟨⟨Z534,Z3991,Z534,Z534⟩,Z1380,(R u112 Z2048 112),(R u63 Z2823 63)⟩,⟨⟨(R u71 Z714 71),Z4072,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1500,(R Z2273 u106 106),(R u57 Z3003 57)⟩,⟨Z953,Z1630,(R (R u112 Z2485 112) u128 128),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3425,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1051 u69 69),Z1704,(R u114 Z2570 114)⟩,⟨⟨(R u65 Z409 65),Z3936,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1258 121),Z1895,Z2742⟩,⟨⟨Z579,Z4017,Z579,Z579⟩,Z1408,(R Z2140 u170 170),(R Z2884 u184 184)⟩,⟨⟨Z777,Z4098,Z777,Z777⟩,Z1530,Z2329,(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3645,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u70 Z1099 70),Z1775,(R Z2615 u179 179)⟩,⟨⟨(R Z469 u106 106),(R Z3957 u106 106),(R Z469 u106 106),(R Z469 u106 106)⟩,Z1306,(R u70 Z1947 70),(R u114 Z2780 114)⟩,⟨⟨(R Z631 u69 69),(R Z4036 u84 84),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1455,Z2214,(R u57 Z2914 57)⟩,⟨⟨Z840,(R Z4120 u106 106),Z840,Z840⟩,Z1555,Z2382,(R Z3181 u190 190)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3825,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1146 71),(R Z1823 u164 164),Z2647⟩,⟨⟨Z507,Z3979,Z507,Z507⟩,Z1360,(R u71 Z2000 71),Z2803⟩,⟨⟨(R u70 Z677 70),Z4057,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1485,Z2243,(R u121 Z2943 121)⟩,⟨⟨Z913,Z4156,Z913,Z913⟩,(R Z1610 u160 160),(R u112 Z2462 112),(R (R u63 Z3236 63) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3916,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1204,Z1846,Z2681⟩,⟨⟨(R Z553 u140 140),Z3995,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1384,Z2064,Z2835⟩,⟨⟨(R u71 Z723 71),Z4077,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1510,Z2303,(R u57 Z3013 57)⟩,⟨(R Z975 u148 148),(R Z1637 u128 128),(R u57 Z2499 57),Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1019,(R u65 Z1670 65),(R Z2511 u50 50)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3921,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1220 57),Z1866,(R Z2698 u84 84)⟩,⟨⟨Z560,Z4004,Z560,Z560⟩,Z1389,(R u57 Z2076 57),Z2845⟩,⟨⟨(R u71 Z732 71),Z4084,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1516,Z2311,(R Z3074 u188 188)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3472,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1065 6),(R Z1741 u106 106),(R u114 Z2583 114)⟩,⟨⟨Z424,(R Z3946 u84 84),Z424,Z424⟩,(R Z1290 u154 154),(R u6 Z1914 6),(R Z2752 u125 125)⟩,⟨⟨Z609,Z4022,Z609,Z609⟩,Z1420,Z2185,Z2892⟩,⟨⟨Z792,Z4104,Z792,Z792⟩,Z1535,Z2346,(R u63 (R u57 Z3116 57) 63)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3729,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1110,Z1784,Z2623⟩,⟨⟨Z478,Z3962,Z478,Z478⟩,(R Z1319 u122 122),Z1958,(R u114 Z2785 114)⟩,⟨⟨(R u6 Z644 6),(R Z4043 u84 84),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1462,(R Z2222 u123 123),(R u57 Z2919 57)⟩,⟨⟨Z876,Z4128,Z876,Z876⟩,Z1566,(R u63 Z2399 63),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3902,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1155 71),Z1829,Z2656⟩,⟨⟨Z521,Z3984,Z521,Z521⟩,(R Z1373 u123 123),Z2011,(R u63 Z2814 63)⟩,⟨⟨(R u7 Z694 7),Z4063,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1491,Z2257,(R u57 Z2950 57)⟩,⟨⟨Z939,Z4163,Z939,Z939⟩,Z1616,(R u112 Z2472 112),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3380,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1035,(R u65 Z1679 65),(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨(R u1 Z376 1),Z3929,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1229 57),Z1881,(R Z2722 u181 181)⟩,⟨⟨Z569,Z4008,Z569,Z569⟩,Z1393,(R u121 Z2106 121),(R Z2857 u127 127)⟩,⟨⟨Z751,Z4088,Z751,Z751⟩,Z1520,Z2320,(R Z3078 u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3505,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1077 6),Z1752,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z434,Z3950,Z434,Z434⟩,(R Z1294 u154 154),(R u6 Z1925 6),Z2757⟩,⟨⟨Z616,Z4028,Z616,Z616⟩,(R Z1426 u84 84),(R Z2196 u171 171),Z2904⟩,⟨⟨(R u65 Z824 65),Z4110,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u63 Z1543 63),(R u112 Z2358 112),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3756,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1122 7),Z1795,Z2632⟩,⟨⟨Z490,Z3970,Z490,Z490⟩,(R Z1344 u155 155),(R u7 Z1978 7),(R u114 Z2790 114)⟩,⟨⟨(R u70 Z664 70),Z4048,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1476 u125 125),Z2227,(R u57 Z2924 57)⟩,⟨⟨(R Z892 u84 84),Z4135,(R Z892 u84 84),(R Z892 u84 84)⟩,(R Z1583 u127 127),(R u112 Z2410 112),(R u63 Z3219 63)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3906 u84 84),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1168,Z1835,Z2666⟩,⟨⟨Z526,Z3988,Z526,Z526⟩,Z1377,(R u112 Z2039 112),Z2819⟩,⟨⟨(R u7 Z703 7),Z4067,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1496,(R u112 Z2267 112),(R u63 (R u57 Z3000 57) 63)⟩,⟨(R Z948 u84 84),Z1624,(R (R u112 Z2482 112) u128 128),Z3277⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3386,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1043,Z1687,(R u121 Z2531 121)⟩,⟨⟨(R u65 Z403 65),Z3933,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1252 121),Z1889,Z2730⟩,⟨⟨Z576,Z4012,Z576,Z576⟩,Z1404,Z2121,(R Z2881 u184 184)⟩,⟨⟨(R u112 Z769 112),Z4093,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1526,(R Z2326 u125 125),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3608,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1093 70),Z1769,Z2601⟩,⟨⟨Z450,Z3954,Z450,Z450⟩,Z1300,(R u70 Z1941 70),Z2768⟩,⟨⟨Z625,(R Z4033 u84 84),Z625,Z625⟩,(R Z1451 u157 157),Z2207,(R Z2909 u128 128)⟩,⟨⟨(R u65 Z832 65),(R Z4117 u106 106),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u63 Z1550 63),(R u112 Z2369 112),Z3173⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3817,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1139 71),Z1800,(R Z2644 u123 123)⟩,⟨⟨Z503,Z3974,Z503,Z503⟩,Z1350,(R u71 Z1994 71),Z2794⟩,⟨⟨(R u70 Z673 70),(R Z4052 u106 106),(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1480 u125 125),Z2237,(R u57 Z2928 57)⟩,⟨⟨Z903,Z4153,Z903,Z903⟩,Z1587,Z2419,(R (R u63 Z3233 63) u191 191)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3912,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1191,Z1841,(R u114 Z2676 114)⟩,⟨⟨Z540,Z3992,Z540,Z540⟩,Z1381,(R u112 Z2051 112),(R u63 Z2824 63)⟩,⟨⟨(R u71 Z717 71),Z4073,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1502,Z2276,(R u63 (R u57 Z3010 57) 63)⟩,⟨Z958,Z1634,(R (R u112 Z2486 112) u128 128),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3443,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1053 u69 69),Z1720,(R u114 Z2571 114)⟩,⟨⟨(R u65 Z411 65),Z3942,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1260 121),(R Z1900 u69 69),(R Z2747 u125 125)⟩,⟨⟨Z580,Z4018,Z580,Z580⟩,Z1411,(R Z2141 u170 170),(R Z2885 u184 184)⟩,⟨⟨(R u112 Z778 112),Z4099,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1531,Z2334,(R u63 (R u57 Z3106 57) 63)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3661,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u70 Z1100 70),Z1777,(R Z2616 u179 179)⟩,⟨⟨(R Z471 u106 106),(R Z3958 u106 106),(R Z471 u106 106),(R Z471 u106 106)⟩,Z1307,(R u70 Z1949 70),Z2781⟩,⟨⟨Z633,(R (R Z4037 u84 84) u106 106),Z633,Z633⟩,Z1456,(R Z2217 u123 123),(R u57 Z2915 57)⟩,⟨⟨Z845,(R Z4121 u106 106),Z845,Z845⟩,Z1561,(R u63 Z2394 63),(R Z3183 u190 190)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3854,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1148 71),(R Z1824 u164 164),Z2652⟩,⟨⟨Z510,Z3980,Z510,Z510⟩,Z1365,(R u71 Z2002 71),Z2806⟩,⟨⟨(R u70 Z679 70),Z4058,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1486,(R Z2245 u48 48),(R u121 Z2944 121)⟩,⟨⟨Z921,Z4158,Z921,Z921⟩,(R Z1612 u160 160),(R u112 Z2463 112),(R (R u63 Z3237 63) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3917 u106 106),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1210 u84 84),Z1847,(R u114 Z2684 114)⟩,⟨⟨Z554,Z3996,Z554,Z554⟩,Z1385,(R u57 Z2067 57),Z2836⟩,⟨⟨(R u71 Z726 71),Z4078,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1511,Z2304,(R u57 Z3014 57)⟩,⟨(R Z976 u148 148),(R Z1638 u128 128),(R u57 Z2502 57),Z3325⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474027 ok2474027)
