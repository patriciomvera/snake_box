import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s1847690 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 17181941980) (lf 548871) (lf 548871)) (node (lf 88859811120685952352403462) (lf 12482723847) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9298023808194401632412) (lf 105180088500219139439820828)) (node (node (lf 1187977) (lf 3293455) (lf 1187977) (lf 1187977)) (node (lf 368677) (lf 116558433779736) (lf 368677) (lf 368677)) (lf 9445602263833815416992) (lf 128108474425541)) (node (node (lf 101715094462613) (lf 3227975) (lf 101715094462613) (lf 101715094462613)) (node (lf 12282388627) (lf 128655343566906) (lf 12282388627) (lf 12282388627)) (lf 5436448843) (lf 1925227)) (node (node (lf 14966841503) (lf 3375485) (lf 14966841503) (lf 14966841503)) (node (lf 106115288703145) (lf 131956697071716) (lf 106115288703145) (lf 106115288703145)) (lf 120960574963908) (lf 9372022478413690945710))) (node (node (node (lf 172037) (lf 141304358887615) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 15435874311) (lf 26940786663461) (lf 26940786663461)) (lf 69823216672815) (lf 69825498701911)) (node (node (lf 10403111059) (lf 3211553) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 116559507521576) (lf 7449468967) (lf 7449468967)) (lf 97926681079912863791333380) (lf 13208364209916567371814)) (node (node (lf 120407060603027) (lf 3277145) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163571348) (lf 139650862661696) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449862223) (lf 7584178253)) (node (node (lf 2617548835) (lf 1089543) (lf 2617548835) (lf 2617548835)) (node (lf 105016045559979) (lf 138555109113976) (lf 105016045559979) (lf 105016045559979)) (lf 8120967255) (lf 1153054011328954544))) (node (node (node (lf 40134926082057) (lf 141304224751857) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 12080783412) (lf 128104447385737) (lf 128104447385737)) (lf 140200551866527) (lf 139652943691934)) (node (node (lf 117108257235091) (lf 3260715) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416605737) (lf 12080300084) (lf 35737416605737) (lf 35737416605737)) (lf 56630687899719) (lf 1908841)) (node (node (lf 6241394717) (lf 3375461) (lf 6241394717) (lf 6241394717)) (node (lf 9076653869361651925158) (lf 126458065109076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 62128917192781) (lf 69826572574827)) (node (node (lf 1351717) (lf 589829) (lf 1351717) (lf 1351717)) (lf 68723839311931) (lf 104576584825608357357961290) (lf 16712130791))) (node (node (node (lf 918828892453732484) (lf 3449251) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204227498147) (lf 15301640209) (lf 129204227498147) (lf 129204227498147)) (lf 11806208974138999439392) (lf 6913024035)) (node (node (lf 47832446984211) (lf 3522871) (lf 47832446984211) (lf 47832446984211)) (node (lf 7084346957107568115856) (lf 12214599734) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 58829979639883) (lf 66528037642281)) (node (node (lf 2214846487) (lf 3482023) (lf 2214846487) (lf 2214846487)) (node (lf 35737953542185) (lf 125358956118106) (lf 35737953542185) (lf 35737953542185)) (lf 102157552558725185994768402) (lf 140203907735783)) (node (node (lf 125905692598437) (lf 16107044869) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472891) (lf 999919527894007962) (lf 140754200363192)))) (node (node (node (node (lf 1204357) (lf 140754468700348) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 589831) (lf 100617059377319) (lf 100617059377319)) (lf 35738356244535) (lf 139103053766861)) (node (node (lf 1204243) (lf 3178773) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 125354526933016) (lf 12684992683) (lf 12684992683)) (lf 97322144410151951708749891) (lf 127558718603460)) (node (node (lf 828746454143238280) (lf 3195211) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1482805) (lf 139650460008506) (lf 1482805) (lf 1482805)) (lf 14027432139) (lf 61030076801067)) (node (node (lf 53330676293663) (lf 3473789) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614280873) (lf 128658296356966) (lf 136901614280873) (lf 136901614280873)) (lf 120960574849172) (lf 62129856716849))) (node (node (node (lf 1220741) (lf 140203773386943) (lf 1220741) (lf 1220741)) (node (lf 57727649128485) (lf 16107044871) (lf 57727649128485) (lf 57727649128485)) (lf 106115691405495) (lf 69825364451415)) (node (node (lf 14161240211) (lf 3227941) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 125355600674856) (lf 12819243183) (lf 12819243183)) (lf 125908377182403) (lf 128108608643239)) (node (node (lf 120409073901723) (lf 3490139) (lf 120409073901723) (lf 120409073901723)) (node (lf 1499191) (lf 786504) (lf 1499191) (lf 1499191)) (lf 14966989007) (lf 8389484589)) (node (node (lf 6644097059) (lf 10200743941) (lf 6644097059) (lf 6644097059)) (lf 103916399583387) (lf 8120885273) (lf 811091))) (node (node (node (lf 756683911430455428) (lf 1157564759124345024) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8560118005452542083208) (lf 12483436602) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9371810785588751548590) (lf 6510338081)) (node (node (lf 99516339658901) (lf 3260721) (lf 99516339658901) (lf 99516339658901)) (node (lf 91880723694654925561987088) (lf 126455917625396) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 98531217785703672605851654) (lf 57731273498665)) (node (node (lf 10537361557) (lf 3359079) (lf 10537361557) (lf 10537361557)) (node (lf 9076653868811560468630) (lf 138552693194836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 114912791199888) (lf 69826572574799)) (node (node (lf 29140078370853) (lf 704517) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860077) (lf 104576584825607806998102042) (lf 16577781943))) (node (node (node (lf 1302673) (lf 3178761) (lf 1302673) (lf 1302673)) (node (lf 129205167055019) (lf 16107044881) (lf 129205167055019) (lf 129205167055019)) (lf 141300197744829) (lf 15772459235)) (node (node (lf 100615582834835) (lf 3522875) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691421747) (lf 131953610063926) (lf 3691421747) (lf 3691421747)) (lf 129206509478091) (lf 136904835916005)) (node (node (lf 4228112411) (lf 3473779) (lf 4228112411) (lf 4228112411)) (node (lf 66524279119913) (lf 136354072559706) (lf 66524279119913) (lf 66524279119913)) (lf 14698569923) (lf 140203907735727)) (node (node (lf 8412490009117514285188) (lf 16912523388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100906021037) (lf 68725987057755) (lf 8389615675)))) (node (node (node (node (lf 1335431) (lf 1720444884832075838) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 704519) (lf 127005338427555) (lf 127005338427555)) (lf 35738356211759) (lf 995415378645057692)) (node (node (lf 5570207763) (lf 3211543) (lf 5570207763) (lf 5570207763)) (node (lf 846773498580123812) (lf 136349643374616) (lf 846773498580123812) (lf 846773498580123812)) (lf 15235326147) (lf 127558718357668)) (node (node (lf 50031738724379) (lf 3211601) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464594523139899412) (lf 119859653066816) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832771277) (lf 129207851638955)) (node (node (lf 87045020344130017658339344) (lf 3383707) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136902151184537) (lf 139653412798566) (lf 136902151184537) (lf 136902151184537)) (lf 52232641470535) (lf 132507192074417))) (node (node (node (lf 73735) (lf 1153061708313116862) (lf 73735) (lf 73735)) (node (lf 89464347826474012186542088) (lf 16912449543) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691372703) (lf 69825364418639)) (node (node (lf 29139004465171) (lf 3227943) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 136350717116456) (lf 16040452267) (lf 16040452267)) (lf 1026937276495052932) (lf 135805324288167)) (node (node (lf 981886983818403986) (lf 3318163) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11437260579666835849238) (lf 16107044936) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040714443) (lf 8389533773)) (node (node (lf 12013838499) (lf 12080021509) (lf 12013838499) (lf 12013838499)) (lf 102816351084699) (lf 8120967241) (lf 2023651))) (node (node (node (lf 630829) (lf 3187075) (lf 630829) (lf 630829)) (node (lf 32438747504683) (lf 14227767313) (lf 32438747504683) (lf 32438747504683)) (lf 9371806279240076607646) (lf 12986944728738600452128)) (node (node (lf 6641530511650192507012) (lf 3424565) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783085) (lf 138550545711156) (lf 106114751783085) (lf 106114751783085)) (lf 126457193447558) (lf 66527500754985)) (node (node (lf 12684894365) (lf 3539303) (lf 12684894365) (lf 12684894365)) (node (lf 31339772813337) (lf 15301640278) (lf 31339772813337) (lf 31339772813337)) (lf 6107603027) (lf 69826438324303)) (node (node (lf 88255274414894044026257412) (lf 786437) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68723839311917) (lf 121510733373595) (lf 141303956300009))) (node (node (node (lf 1433759) (lf 3244301) (lf 1433759) (lf 1433759)) (node (lf 1053944579064430763) (lf 17046683665) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197728441) (lf 15504007363)) (node (node (lf 819738705199775878) (lf 3375425) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3959873587) (lf 105565599039546) (lf 3959873587) (lf 3959873587)) (lf 120410416439491) (lf 136904835915945)) (node (node (lf 10805829783) (lf 3375481) (lf 10805829783) (lf 10805829783)) (node (lf 106115288719541) (lf 15435874400) (lf 106115288719541) (lf 106115288719541)) (lf 6241820755) (lf 140203773485263)) (node (node (lf 1368103) (lf 1105937) (lf 1368103) (lf 1368103)) (lf 139101174472885) (lf 68725718605853) (lf 8255266907)))) (node (node (node (node (lf 1597603) (lf 14093884496544365527102) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 786439) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823350956063) (lf 53332690034775)) (node (node (lf 10134659219) (lf 3195163) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 100066832859176) (lf 7449485359) (lf 7449485359)) (lf 15235375299) (lf 61029808365607)) (node (node (lf 10404368998033204142098) (lf 3359063) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 99517816152213) (lf 128655746220096) (lf 99517816152213) (lf 99517816152213)) (lf 6376005711) (lf 129207784521898)) (node (node (lf 864779649745649808) (lf 3506559) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 94905178124558541550665770) (lf 139653681234026) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 5839167561) (lf 1153054011731804368))) (node (node (node (lf 1122439) (lf 141304359002305) (lf 1122439) (lf 1122439)) (node (lf 101716705222823) (lf 10200743953) (lf 101716705222823) (lf 101716705222823)) (lf 105015911309487) (lf 140202699612319)) (node (node (lf 46732801187861) (lf 3457321) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 102266661453876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 43435608825923) (lf 8781695141208057757862)) (node (node (lf 4093878299) (lf 3514795) (lf 4093878299) (lf 4093878299)) (node (lf 135802505339063) (lf 14227783764) (lf 135802505339063) (lf 135802505339063)) (lf 8781650092566125297862) (lf 13429734147099646853164)) (node (node (lf 15235080355) (lf 12482723845) (lf 15235080355) (lf 15235080355)) (lf 846779546229620890) (lf 1794139) (lf 1859763))) (node (node (node (lf 1679493) (lf 3260675) (lf 1679493) (lf 1679493)) (node (lf 10994736874783114616866) (lf 14630469649) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208975238779568176) (lf 6778806339)) (node (node (lf 30238247673875) (lf 3359031) (lf 30238247673875) (lf 30238247673875)) (node (lf 106114751766697) (lf 12214403126) (lf 106114751766697) (lf 106114751766697)) (lf 1663051) (lf 62129454227497)) (node (node (lf 14832607389) (lf 3375473) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023607) (lf 16643981398) (lf 66524816023607) (lf 66524816023607)) (lf 5839151171) (lf 132507192090855)) (node (node (lf 99517413499043) (lf 15435874309) (lf 99517413499043) (lf 99517413499043)) (lf 95509714830349899919622172) (lf 999920078253867210) (lf 140754200477928))) (node (node (node (lf 139273) (lf 3162383) (lf 139273) (lf 139273)) (node (lf 368683) (lf 100065759117336) (lf 368683) (lf 368683)) (lf 9445602264933595545776) (lf 8634112179769926238370)) (node (node (lf 18143619768341) (lf 3547567) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148170915) (lf 119859250413626) (lf 12148170915) (lf 12148170915)) (lf 981897982156300482) (lf 136905372803241)) (node (node (lf 12819095707) (lf 3506553) (lf 12819095707) (lf 12819095707)) (node (lf 106115288719513) (lf 16912449632) (lf 106115288719513) (lf 106115288719513)) (lf 121510330785989) (lf 9372026984762366017742)) (node (node (lf 56628540153895) (lf 11275395112) (lf 56628540153895) (lf 56628540153895)) (lf 139100905971869) (lf 68725987057741) (lf 8389615677))))) (node (node (node (node (node (lf 286739) (lf 17181941948) (lf 286739) (lf 286739)) (node (lf 96218610196643) (lf 12483354682) (lf 96218610196643) (lf 96218610196643)) (lf 9298010295745849426076) (lf 121510733455565)) (node (node (lf 1319057) (lf 3326223) (lf 1319057) (lf 1319057)) (node (lf 499757) (lf 10201251864) (lf 499757) (lf 499757)) (lf 1597507) (lf 128108474425509)) (node (node (lf 6789122479188201341064) (lf 3342663) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824099) (lf 131953878499386) (lf 12550824099) (lf 12550824099)) (lf 6241755211) (lf 7449960491)) (node (node (lf 8191210140627843104918) (lf 3391869) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288703129) (lf 136354743648356) (lf 106115288703129) (lf 106115288703129)) (lf 120960574963860) (lf 1974385))) (node (node (node (lf 303109) (lf 141304358756543) (lf 303109) (lf 303109)) (node (lf 31338833174565) (lf 15436144742) (lf 31338833174565) (lf 31338833174565)) (lf 69823216672799) (lf 69825498701903)) (node (node (lf 12013723795) (lf 3277089) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 11274993704) (lf 7449600047) (lf 7449600047)) (lf 97926681115943859833552900) (lf 13208337187768711561254)) (node (node (lf 120409073885339) (lf 3359067) (lf 120409073885339) (lf 120409073885339)) (node (lf 828761849185206420) (lf 14227767368) (lf 828761849185206420) (lf 828761849185206420)) (lf 100949364644900102929465414) (lf 7584178221)) (node (node (lf 2885984291) (lf 1106053) (lf 2885984291) (lf 2885984291)) (node (lf 105016045559963) (lf 139654620758136) (lf 105016045559963) (lf 105016045559963)) (lf 6510272537) (lf 1007715))) (node (node (node (lf 79791760533807327459983364) (lf 141304224751809) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6789194545579406164104) (lf 12214255633) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551833775) (lf 6510338141)) (node (node (lf 99516339626131) (lf 3309867) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695672361) (lf 119858847760436) (lf 62125695672361) (lf 62125695672361)) (lf 47834057990211) (lf 62129454243941)) (node (node (lf 4093878293) (lf 3391845) (lf 4093878293) (lf 4093878293)) (node (lf 9076653869361651925142) (lf 128657088397396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 62128917192777) (lf 69826572574823)) (node (node (lf 29139809902627) (lf 1089608) (lf 29139809902627) (lf 29139809902627)) (lf 33539064504365) (lf 104575551798932480008470554) (lf 16712130743))) (node (node (node (lf 385055) (lf 3482023) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 15302008932) (lf 129205167038635) (lf 129205167038635)) (lf 106115691421881) (lf 7181459523)) (node (node (lf 47832447049751) (lf 3359035) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855301943827497320592) (lf 125356540198966) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829979607107) (lf 62129453998121)) (node (node (lf 4228128799) (lf 3359091) (lf 4228128799) (lf 4228128799)) (node (lf 35737953542169) (lf 126458467762266) (lf 35737953542169) (lf 35737953542169)) (lf 14698586323) (lf 132507192058063)) (node (node (lf 125906229469349) (lf 16107217008) (lf 125906229469349) (lf 125906229469349)) (lf 103916399665325) (lf 1810525) (lf 8523849851)))) (node (node (node (node (lf 1335429) (lf 2089087) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 1105992) (lf 127005338443943) (lf 127005338443943)) (lf 35738356244527) (lf 139103053766813)) (node (node (lf 1543675923) (lf 3195157) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 126454038577176) (lf 11879686309) (lf 11879686309)) (lf 13356277955) (lf 127558718603428)) (node (node (lf 828750302635278472) (lf 3342667) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11363464596172608782372) (lf 12885491776) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 13758980293) (lf 131407411962059)) (node (node (lf 35736342732825) (lf 3506557) (lf 35736342732825) (lf 35736342732825)) (node (lf 136901614280857) (lf 131956831289446) (lf 136901614280857) (lf 136901614280857)) (lf 5839151127) (lf 7584161841))) (node (node (node (lf 1351813) (lf 1153061708850118878) (lf 1351813) (lf 1351813)) (node (lf 57728185999397) (lf 16107233392) (lf 57728185999397) (lf 57728185999397)) (lf 106115691405487) (lf 52232909938719)) (node (node (lf 7748434236364146507923) (lf 3309861) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 126455112319016) (lf 16040468655) (lf 16040468655)) (lf 125908377247941) (lf 135805726957799)) (node (node (lf 120409073868947) (lf 3178845) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437260579666835947558) (lf 15301640264) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16040730831) (lf 8389533797)) (node (node (lf 6644129827) (lf 10201636888) (lf 6644129827) (lf 6644129827)) (lf 105015911276715) (lf 6510256201) (lf 811059))) (node (node (node (lf 630801) (lf 1157564758855909568) (lf 630801) (lf 630801)) (node (lf 8560118009301034123400) (lf 12885426193) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9371810785588751548574) (lf 53332689952801)) (node (node (lf 117108525703317) (lf 3309873) (lf 117108525703317) (lf 117108525703317)) (node (lf 91882494582086001678942224) (lf 128654940913716) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 127007486173379) (lf 66528037642343)) (node (node (lf 12684861595) (lf 3408231) (lf 12684861595) (lf 12684861595)) (node (lf 1515577) (lf 139652204838996) (lf 1515577) (lf 1515577)) (lf 131955422757008) (lf 69826572574767)) (node (node (lf 55528894308389) (lf 1089622) (lf 55528894308389) (lf 55528894308389)) (lf 35738221977645) (lf 122610379350227) (lf 1144050661371723958))) (node (node (node (lf 1302663) (lf 3227913) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 16643981329) (lf 129205167022243) (lf 129205167022243)) (lf 106115691389105) (lf 15369789635)) (node (node (lf 100615985504407) (lf 3178813) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959857203) (lf 136351656640566) (lf 3959857203) (lf 3959857203)) (lf 120410282221763) (lf 128108608659625)) (node (node (lf 6375596059) (lf 3506547) (lf 6375596059) (lf 6375596059)) (node (lf 35737953443865) (lf 138553095848026) (lf 35737953443865) (lf 35737953443865)) (lf 14698569875) (lf 140203773485287)) (node (node (lf 8412526037914533249156) (lf 17046683653) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100906021021) (lf 53332555816989) (lf 8523833451)))) (node (node (node (node (lf 1597575) (lf 1720444884831944766) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 1106006) (lf 127005875298467) (lf 127005875298467)) (lf 35738356211743) (lf 1135028616763637916)) (node (node (lf 1812127763) (lf 3227927) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 138548666662936) (lf 1433647) (lf 1433647)) (lf 13624729795) (lf 1892455)) (node (node (lf 50031738740763) (lf 3342673) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608667668) (lf 12885688384) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832738501) (lf 130857656139978)) (node (node (lf 87046200935750735069642768) (lf 3408255) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 136901614182553) (lf 131957099724906) (lf 136901614182553) (lf 136901614182553)) (lf 52232641372183) (lf 141303419363505))) (node (node (node (lf 188423) (lf 1148553160883421374) (lf 188423) (lf 188423)) (node (lf 89464347826477860678582280) (lf 16912539772) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200686117047) (lf 69825364418591)) (node (node (lf 46732801122323) (lf 3375401) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226791) (lf 138549740404776) (lf 12819226791) (lf 12819226791)) (lf 8412670172895966150788) (lf 128108608413863)) (node (node (lf 1286173) (lf 3342687) (lf 1286173) (lf 1286173)) (node (lf 11437260579116744491030) (lf 16643981384) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14966972615) (lf 8389533741)) (node (node (lf 15235063971) (lf 12080685108) (lf 15235063971) (lf 15235063971)) (lf 855787295844221098) (lf 6510157849) (lf 2023635))) (node (node (node (lf 9887797121271134814212) (lf 3195139) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 32438613270563) (lf 14228267092) (lf 32438613270563) (lf 32438613270563)) (lf 1581121) (lf 1859683)) (node (node (lf 7822122132367603810436) (lf 3473717) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783081) (lf 139650057355316) (lf 106114751783081) (lf 106114751783081)) (lf 126457663250566) (lf 57731273269289)) (node (node (lf 14832378013) (lf 3309933) (lf 14832378013) (lf 14832378013)) (node (lf 66524279136309) (lf 15435874390) (lf 66524279136309) (lf 66524279136309)) (lf 5704933443) (lf 69826438324271)) (node (node (lf 95119098552483) (lf 1089632) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311901) (lf 122610245066955) (lf 141303956299961))) (node (node (node (lf 1695903) (lf 3260685) (lf 1695903) (lf 1695903)) (node (lf 1053944579064422562) (lf 17046839422) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197728433) (lf 15504007331)) (node (node (lf 819742003801809030) (lf 3408193) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3691405331) (lf 12482838586) (lf 3691405331) (lf 3691405331)) (lf 129206509461699) (lf 136905372803301)) (node (node (lf 12819112095) (lf 3408249) (lf 12819112095) (lf 12819112095)) (node (lf 101717107974313) (lf 15704342624) (lf 101717107974313) (lf 101717107974313)) (lf 5704933397) (lf 140203773485231)) (node (node (lf 56627600613411) (lf 10200743943) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472877) (lf 53332555767885) (lf 8255266875)))) (node (node (node (node (lf 873787397950718084) (lf 141304358953199) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707362447494) (lf 1106016) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216705591) (lf 53332690034767)) (node (node (lf 10403094675) (lf 3244315) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 102265856147496) (lf 4228243499) (lf 4228243499)) (lf 8338874188302428700867) (lf 56631493189671)) (node (node (lf 102815008792731) (lf 3408215) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447573) (lf 131954281152576) (lf 103916265447573) (lf 103916265447573)) (lf 7449747535) (lf 1071985919098699946)) (node (node (lf 864779649745617040) (lf 3539327) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 94905178124558541550665754) (lf 136355548954736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8120885333) (lf 1153054011731804336))) (node (node (node (lf 1237127) (lf 141304358969585) (lf 1237127) (lf 1237127)) (node (lf 128104984289447) (lf 10201735192) (lf 128104984289447) (lf 128104984289447)) (lf 105015911309471) (lf 139652943790286)) (node (node (lf 83417800140907063963435012) (lf 3522857) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 105565196386356) (lf 1450033) (lf 1450033)) (lf 56629748359235) (lf 9076843046387410583718)) (node (node (lf 6241361947) (lf 3195235) (lf 6241361947) (lf 6241361947)) (node (lf 105015642742935) (lf 119860995244116) (lf 105015642742935) (lf 105015642742935)) (lf 1712209) (lf 13429788190295175299116)) (node (node (lf 12013887651) (lf 12483338298) (lf 12013887651) (lf 12013887651)) (lf 855786745484361882) (lf 52233044189211) (lf 1728691))) (node (node (node (lf 1417373) (lf 3326211) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 14630920282) (lf 102816082665643) (lf 102816082665643)) (lf 11806208975238779568160) (lf 6778806307)) (node (node (lf 47830433718291) (lf 3408183) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030833321) (lf 116560447045686) (lf 132503030833321) (lf 132503030833321)) (lf 50032947060803) (lf 66527500738601)) (node (node (lf 8117414157133615939732) (lf 3408241) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339772715033) (lf 16912449622) (lf 31339772715033) (lf 31339772715033)) (lf 5839151123) (lf 140203907735787)) (node (node (lf 125905692565667) (lf 15436128358) (lf 125905692565667) (lf 125905692565667)) (lf 106115557187765) (lf 999920078253867162) (lf 1153058410315186360))) (node (node (node (lf 270353) (lf 3211535) (lf 270353) (lf 270353)) (node (lf 3288703013) (lf 102264782405656) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545760) (lf 1876069)) (node (node (lf 1677910037) (lf 3359043) (lf 1677910037) (lf 1677910037)) (node (lf 12148170899) (lf 12483035194) (lf 12148170899) (lf 12148170899)) (lf 1053955576194228418) (lf 1080992019110461608)) (node (node (lf 14966579355) (lf 3539321) (lf 14966579355) (lf 14966579355)) (node (lf 136902151184567) (lf 17046683744) (lf 136902151184567) (lf 136902151184567)) (lf 121510330785941) (lf 9372026984762366017710)) (node (node (lf 56628540137507) (lf 12080701492) (lf 56628540137507) (lf 56628540137507)) (lf 7084401006900703232156) (lf 68725987057693) (lf 8389369917))))) (node (node (node (node (node (lf 548883) (lf 140754468700348) (lf 548883) (lf 548883)) (node (lf 100616656707747) (lf 12885426183) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808193998979228) (lf 139103053766869)) (node (node (lf 1450129) (lf 3358995) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 119856968712216) (lf 11879686315) (lf 11879686315)) (lf 6644342851) (lf 125909316706469)) (node (node (lf 720660063086346376) (lf 3424585) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550824083) (lf 136351925076026) (lf 12550824083) (lf 12550824083)) (lf 630859) (lf 7181459499)) (node (node (lf 1318945) (lf 3416479) (lf 1318945) (lf 1318945)) (node (lf 136902151184565) (lf 138553766936676) (lf 136902151184565) (lf 136902151184565)) (lf 117112082825364) (lf 7584211025))) (node (node (node (lf 565253) (lf 140204310388927) (lf 565253) (lf 565253)) (node (lf 31339370061863) (lf 15704342535) (lf 31339370061863) (lf 31339370061863)) (lf 96111964126363120197550110) (lf 69825498701855)) (node (node (lf 14161207443) (lf 3178789) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 119858042454056) (lf 11879702699) (lf 11879702699)) (lf 117111747289283) (lf 13208364209916567142438)) (node (node (lf 102815008776339) (lf 3391835) (lf 102815008776339) (lf 102815008776339)) (node (lf 846776247694688404) (lf 704584) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027448523) (lf 8389484645)) (node (node (lf 6644080675) (lf 1089553) (lf 6644080675) (lf 6644080675)) (node (lf 103916399648939) (lf 139654889193596) (lf 103916399648939) (lf 103916399648939)) (lf 8120885321) (lf 1007699))) (node (node (node (lf 6198790635083801870468) (lf 141304224686273) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034123428) (lf 12215001142) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551833759) (lf 53332690051153)) (node (node (lf 117108525670547) (lf 3178801) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446957) (lf 12080382004) (lf 62126769446957) (lf 62126769446957)) (lf 56630687883331) (lf 66527500755045)) (node (node (lf 6241361941) (lf 3424613) (lf 6241361941) (lf 6241361941)) (node (lf 9076626847213796245654) (lf 131955623329876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 101553901283135817486237712) (lf 62129856897103)) (node (node (lf 29140078338083) (lf 14227767301) (lf 29140078338083) (lf 29140078338083)) (lf 33539064504349) (lf 104576584825608357357961242) (lf 17114783975))) (node (node (node (lf 647215) (lf 3547567) (lf 647215) (lf 647215)) (node (lf 102816082649251) (lf 15435874321) (lf 102816082649251) (lf 102816082649251)) (lf 106115691421873) (lf 106993846205060452603936802)) (node (node (lf 84022336846697872777953286) (lf 3391803) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8855301943827497287824) (lf 126456051843126) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 12175328513094859710530) (lf 66527500509225)) (node (node (lf 6375612447) (lf 3391859) (lf 6375612447) (lf 6375612447)) (node (lf 66524816023605) (lf 128657491050586) (lf 66524816023605) (lf 66524816023605)) (lf 14295916739) (lf 132507192058031)) (node (node (lf 125906229502117) (lf 16643981317) (lf 125906229502117) (lf 125906229502117)) (lf 103916399665309) (lf 53332555817045) (lf 8389615723)))) (node (node (node (node (lf 1597573) (lf 69826438225983) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 14227767303) (lf 127005875314855) (lf 127005875314855)) (lf 35738356244511) (lf 139103053717709)) (node (node (lf 1812111379) (lf 3227925) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 128653061865496) (lf 12685025453) (lf 12685025453)) (lf 13624713411) (lf 1044961022799544484)) (node (node (lf 828750302635262088) (lf 3440975) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11363464596172608782356) (lf 116561118134336) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832738507) (lf 131407411962027)) (node (node (lf 53330676293661) (lf 3539325) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288604825) (lf 136354877866086) (lf 106115288604825) (lf 106115288604825)) (lf 6376054855) (lf 13577312605488242360368))) (node (node (node (lf 1613957) (lf 1153061708850118846) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678582308) (lf 16643981319) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691405471) (lf 69825364451407)) (node (node (lf 1220629) (lf 3162407) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 128654135607336) (lf 11745452199) (lf 11745452199)) (lf 954875284410613892) (lf 131407277777095)) (node (node (lf 837756402579759250) (lf 3277149) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579666835947542) (lf 15435874376) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 13893198023) (lf 7584129101)) (node (node (lf 11208532131) (lf 11274616837) (lf 11208532131) (lf 11208532131)) (lf 105015911276699) (lf 8120967253) (lf 679987))) (node (node (node (lf 368669) (lf 1157563659344281792) (lf 368669) (lf 368669)) (node (lf 8560118009301034107016) (lf 589841) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371810785588751483038) (lf 6510321745)) (node (node (lf 117110136316053) (lf 3375413) (lf 117110136316053) (lf 117110136316053)) (node (lf 91882494649641645491191824) (lf 131953475846196) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 113263053914246) (lf 62129454243913)) (node (node (lf 14832345243) (lf 3424615) (lf 14832345243) (lf 14832345243)) (node (lf 35737953558581) (lf 14630469718) (lf 35737953558581) (lf 35737953558581)) (lf 1728595) (lf 69826438324327)) (node (node (lf 55528894341157) (lf 14630469637) (lf 55528894341157) (lf 55528894341157)) (lf 35738221977629) (lf 122610379350219) (lf 2039929))) (node (node (node (lf 1433735) (lf 3178765) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 16644186232) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557171377) (lf 15369789603)) (node (node (lf 100615985488019) (lf 3277119) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557187619) (lf 138550679928886) (lf 3557187619) (lf 3557187619)) (lf 129206375243971) (lf 136905372803303)) (node (node (lf 4228112407) (lf 3539315) (lf 4228112407) (lf 4228112407)) (node (lf 66524816023593) (lf 139652607492186) (lf 66524816023593) (lf 66524816023593)) (lf 981901281160872082) (lf 131407411994831)) (node (node (lf 8412526040113556504708) (lf 17046741118) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557138605) (lf 68725718605909) (lf 8523833435)))) (node (node (node (node (lf 1335443) (lf 14093884496544365527102) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 14630469639) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956087) (lf 1135028616360984732)) (node (node (lf 5570256915) (lf 3277079) (lf 5570256915) (lf 5570256915)) (node (lf 3288719403) (lf 139648178307096) (lf 3288719403) (lf 3288719403)) (lf 14161600707) (lf 61029942616163)) (node (node (lf 50031738707987) (lf 3227987) (lf 50031738707987) (lf 50031738707987)) (node (lf 101716973740197) (lf 125357211287616) (lf 101716973740197) (lf 101716973740197)) (lf 1695823) (lf 130857656139946)) (node (node (lf 106113677910169) (lf 3441023) (lf 106113677910169) (lf 106113677910169)) (node (lf 7084382990303170461848) (lf 136355146301546) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 12617996332616565440534) (lf 141303419314353))) (node (node (node (lf 319495) (lf 141304359002361) (lf 319495) (lf 319495)) (node (lf 89464347826477860678565896) (lf 17046683655) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200686117039) (lf 105784551419033653416149022)) (node (node (lf 29139004497941) (lf 3408169) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 139649252048936) (lf 16040452263) (lf 16040452263)) (lf 1026937276964839556) (lf 9076870068535266394310)) (node (node (lf 2214830107) (lf 3375457) (lf 2214830107) (lf 2214830107)) (node (lf 105015777091763) (lf 16912449608) (lf 105015777091763) (lf 105015777091763)) (lf 16040714439) (lf 8389435469)) (node (node (lf 11476983971) (lf 12214255621) (lf 11476983971) (lf 11476983971)) (lf 855787295844221082) (lf 8120967193) (lf 2023603))) (node (node (node (lf 1286277) (lf 3219847) (lf 1286277) (lf 1286277)) (node (lf 58827831877675) (lf 704529) (lf 58827831877675) (lf 58827831877675)) (lf 35738356260921) (lf 6913040483)) (node (node (lf 7822230220957683957892) (lf 3506485) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030849705) (lf 102266795671606) (lf 132503030849705) (lf 132503030849705)) (lf 40136939708425) (lf 66528037642341)) (node (node (lf 12684861589) (lf 3342701) (lf 12684861589) (lf 12684861589)) (node (lf 35737953558569) (lf 15704342614) (lf 35737953558569) (lf 35737953558569)) (lf 5704933395) (lf 69826438291535)) (node (node (lf 99517145063587) (lf 15301640197) (lf 99517145063587) (lf 99517145063587)) (lf 68723570810925) (lf 122610245066907) (lf 136905775456441))) (node (node (node (lf 1695919) (lf 3293453) (lf 1695919) (lf 1695919)) (node (lf 3288703019) (lf 92369177608216) (lf 3288703019) (lf 3288703019)) (lf 141300197728417) (lf 15772442819)) (node (node (lf 819742003734659206) (lf 3440961) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282405043) (lf 116560715481146) (lf 12282405043) (lf 12282405043)) (lf 129207314800843) (lf 132506789388457)) (node (node (lf 14966595743) (lf 3424633) (lf 14966595743) (lf 14966595743)) (node (lf 101717107974297) (lf 16107044960) (lf 101717107974297) (lf 101717107974297)) (lf 51132995624981) (lf 140203773452495)) (node (node (lf 30239724216359) (lf 10201653272) (lf 30239724216359) (lf 30239724216359)) (lf 139101174472861) (lf 68725987057749) (lf 8255135803)))) (node (node (node (node (lf 1089541) (lf 141304358953183) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 15301640199) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216705583) (lf 69825498701915)) (node (node (lf 12013707411) (lf 3277083) (lf 12013707411) (lf 12013707411)) (node (lf 7449468971) (lf 105564391079976) (lf 7449468971) (lf 7449468971)) (lf 1613893) (lf 61029808136231)) (node (node (lf 120407194837147) (lf 3424599) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996881045) (lf 136352327729216) (lf 103915996881045) (lf 103915996881045)) (lf 7449731147) (lf 7584178277)) (node (node (lf 864779649611399312) (lf 57349) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 94905178115550791936065562) (lf 138554572243056) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 5839167513) (lf 1085498367650955440))) (node (node (node (lf 1368199) (lf 141304358969537) (lf 1368199) (lf 1368199)) (node (lf 128104447402121) (lf 11274616849) (lf 128104447402121) (lf 128104447402121)) (lf 140200551866551) (lf 122610177917086)) (node (node (lf 83418980732527781374738436) (lf 3162411) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416622121) (lf 12080185396) (lf 35737416622121) (lf 35737416622121)) (lf 47834058006599) (lf 9076870068535266164902)) (node (node (lf 2214830101) (lf 3228003) (lf 2214830101) (lf 2214830101)) (node (lf 135802505322663) (lf 14227865684) (lf 135802505322663) (lf 135802505322663)) (lf 62127843434569) (lf 1957999)) (node (node (lf 15235113123) (lf 12885426181) (lf 15235113123) (lf 15235113123)) (lf 1548349) (lf 51133398278171) (lf 135255098540210))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 786449) (lf 129204361732267) (lf 129204361732267)) (lf 11806208975238779502624) (lf 7181492323)) (node (node (lf 30238650343447) (lf 3424567) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607917) (lf 12214517814) (lf 132504104607917) (lf 132504104607917)) (lf 58829979623499) (lf 57731139051561)) (node (node (lf 1302559) (lf 3441009) (lf 1302559) (lf 1302559)) (node (lf 66524279136297) (lf 17046683734) (lf 66524279136297) (lf 66524279136297)) (lf 6107586627) (lf 132507192090831)) (node (node (lf 125906229436579) (lf 15704342533) (lf 125906229436579) (lf 125906229436579)) (lf 106115557187757) (lf 999920078253801626) (lf 140754200477880))) (node (node (node (lf 401425) (lf 3244303) (lf 401425) (lf 401425)) (node (lf 4094042157) (lf 105563317338136) (lf 4094042157) (lf 4094042157)) (lf 9445602264933595480224) (lf 6778806309)) (node (node (lf 2214797335) (lf 3195205) (lf 2214797335) (lf 2214797335)) (node (lf 12550856883) (lf 125356808634426) (lf 12550856883) (lf 12550856883)) (lf 1053962173263995074) (lf 1117024664621465768)) (node (node (lf 12819095703) (lf 3187075) (lf 12819095703) (lf 12819095703)) (node (lf 136901614297257) (lf 126459138850916) (lf 136901614297257) (lf 136901614297257)) (lf 117112149942421) (lf 8855513644349823500462)) (node (node (lf 56628540203047) (lf 12214255623) (lf 56628540203047) (lf 56628540203047)) (lf 9298023808194401697964) (lf 68725718556749) (lf 1711436586065559612))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16980345020) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127004935774371) (lf 12886007872) (lf 127004935774371) (lf 127004935774371)) (lf 1564735) (lf 121510733455517)) (node (node (lf 1712273) (lf 3490067) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 10201333784) (lf 11611234469) (lf 11611234469)) (lf 6644392003) (lf 128108474179749)) (node (node (lf 828750302635278484) (lf 3162443) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 6863008549520194945170) (lf 138550948364346) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 761933) (lf 61030076801099)) (node (node (lf 35736342749209) (lf 3441021) (lf 35736342749209) (lf 35736342749209)) (node (lf 101716973658265) (lf 139653278580836) (lf 101716973658265) (lf 101716973658265)) (lf 990909030104334484) (lf 62129856913489))) (node (node (node (lf 1122437) (lf 140204310257855) (lf 1122437) (lf 1122437)) (node (lf 31339370061861) (lf 15704580202) (lf 31339370061861) (lf 31339370061861)) (lf 96114251522628260181950494) (lf 52232909938767)) (node (node (lf 12013756563) (lf 3195173) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 11275075624) (lf 11879702695) (lf 11879702695)) (lf 125907840311491) (lf 13208364209366475784230)) (node (node (lf 120407194820755) (lf 3440987) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163456660) (lf 14630469704) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448519) (lf 8389484621)) (node (node (lf 3422871587) (lf 1187973) (lf 3422871587) (lf 3422871587)) (lf 103916399648923) (lf 5839069209) (lf 1007667))) (node (node (node (lf 684626317392527492) (lf 141303956250817) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8560081976655523119240) (lf 12482723857) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7084410014100092207262) (lf 6510338129)) (node (node (lf 117110136283283) (lf 3211569) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446953) (lf 125356405981236) (lf 62126769446953) (lf 62126769446953)) (lf 56630687948871) (lf 57731273498697)) (node (node (lf 10805813403) (lf 3539301) (lf 10805813403) (lf 10805813403)) (node (lf 9076653869361651826838) (lf 136353669906516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 132505178595533) (lf 62129856897071)) (node (node (lf 55528894275619) (lf 14228168788) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860085) (lf 104576584825608357357895706) (lf 17114783927))) (node (node (node (lf 9961593105864873607174) (lf 3383707) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361715875) (lf 15704342545) (lf 129204361715875) (lf 129204361715875)) (lf 106115691421857) (lf 15504023779)) (node (node (lf 84023517438318590189256710) (lf 3440955) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 128655075131446) (lf 1466419) (lf 1466419)) (lf 120410416455883) (lf 132506789404901)) (node (node (lf 2080595991) (lf 3424627) (lf 2080595991) (lf 2080595991)) (node (lf 31339638497305) (lf 131956025983066) (lf 31339638497305) (lf 31339638497305)) (lf 14295916691) (lf 140203907735759)) (node (node (lf 6641602578041397330052) (lf 16644087928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100906021045) (lf 53332555817037) (lf 8389615707)))) (node (node (node (node (lf 1204359) (lf 1720444884832075870) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 14228185172) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956091) (lf 139103053717661)) (node (node (lf 3422724115) (lf 3277077) (lf 3422724115) (lf 3422724115)) (node (lf 12684992677) (lf 131951596797976) (lf 12684992677) (lf 12684992677)) (lf 14161584323) (lf 125909249589412)) (node (node (lf 1269787) (lf 3457359) (lf 1269787) (lf 1269787)) (node (lf 11363446580124630417428) (lf 12885606464) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432133) (lf 131407411765419)) (node (node (lf 53330676293657) (lf 3359103) (lf 53330676293657) (lf 53330676293657)) (node (lf 136902151184553) (lf 138553901154406) (lf 136902151184553) (lf 136902151184553)) (lf 5839052823) (lf 141303419363561))) (node (node (node (lf 1105927) (lf 1153061708849987774) (lf 1105927) (lf 1105927)) (node (lf 89464347790445215167578120) (lf 16644104312) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200686117051) (lf 69825364451359)) (node (node (lf 29138736029715) (lf 3211559) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226795) (lf 131952670539816) (lf 12819226795) (lf 12819226795)) (lf 1026932878448541828) (lf 131407277777063)) (node (node (lf 981871590655615122) (lf 3342685) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437233557518980268054) (lf 15704342600) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14966972619) (lf 7584129069)) (node (node (lf 11476967587) (lf 11275378728) (lf 11476967587) (lf 11476967587)) (lf 105015911211163) (lf 6510256153) (lf 1666398938913718322))) (node (node (node (lf 630813) (lf 3162371) (lf 630813) (lf 630813)) (node (lf 1400875) (lf 1187912) (lf 1400875) (lf 1400875)) (lf 9371810785588483047582) (lf 6510321697)) (node (node (lf 117110136348821) (lf 3391797) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318524526761) (lf 136351522422836) (lf 97318524526761) (lf 97318524526761)) (lf 1035941177349128326) (lf 62129454243881)) (node (node (lf 10805813397) (lf 3457383) (lf 10805813397) (lf 10805813397)) (node (lf 31339772813353) (lf 786518) (lf 31339772813353) (lf 31339772813353)) (lf 5839167571) (lf 61030076833839)) (node (node (lf 88255274378863047984037892) (lf 14630821978) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723839311925) (lf 122610379350171) (lf 206716307046456))) (node (node (node (lf 1695879) (lf 3195149) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 16912449553) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115557171361) (lf 15772475619)) (node (node (lf 711652314142883974) (lf 3350935) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557187603) (lf 139650191573046) (lf 3557187603) (lf 3557187603)) (lf 129207314784459) (lf 132506789404841)) (node (node (lf 10805829787) (lf 3252619) (lf 10805829787) (lf 10805829787)) (node (lf 66524816023577) (lf 15301640288) (lf 66524816023577) (lf 66524816023577)) (lf 1744981) (lf 131407411994799)) (node (node (lf 8412526040113757855876) (lf 139271) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557138589) (lf 68725718605901) (lf 8523833403)))) (node (node (node (node (lf 1597587) (lf 1720444884026638398) (lf 1597587) (lf 1597587)) (node (lf 6715398561535624495238) (lf 14630838362) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823350956079) (lf 1826911)) (node (node (lf 82814444134824463330082835) (lf 3162395) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288719399) (lf 98967321215016) (lf 3288719399) (lf 3288719399)) (lf 15235342531) (lf 61029808365639)) (node (node (lf 10404224882845128286226) (lf 3424597) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101716973740181) (lf 126456722931776) (lf 101716973740181) (lf 101716973740181)) (lf 5436465227) (lf 130857655943338)) (node (node (lf 725166411895472272) (lf 3473791) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1531963) (lf 138554169589866) (lf 1531963) (lf 1531963)) (lf 6510272597) (lf 132506789224625))) (node (node (node (lf 581639) (lf 141304359002353) (lf 581639) (lf 581639)) (node (lf 101716168335525) (lf 17046757502) (lf 101716168335525) (lf 101716168335525)) (lf 140200686117023) (lf 140202699612367)) (node (node (lf 46732801155093) (lf 3424553) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 100067638165556) (lf 16040583343) (lf 16040583343)) (lf 1630279) (lf 9076870068535266394278)) (node (node (lf 1946378261) (lf 3490145) (lf 1946378261) (lf 1946378261)) (node (lf 101717107957927) (lf 17046683720) (lf 101717107957927) (lf 101717107957927)) (lf 16040845519) (lf 8389435437)) (node (node (lf 12013854883) (lf 12214902838) (lf 12013854883) (lf 12013854883)) (lf 855787295844155546) (lf 12691900401952093700120) (lf 1859795))) (node (node (node (lf 1417349) (lf 3227907) (lf 1417349) (lf 1417349)) (node (lf 58827831861283) (lf 1187926) (lf 58827831861283) (lf 58827831861283)) (lf 35738356260913) (lf 7181475939)) (node (node (lf 1237015) (lf 3522869) (lf 1237015) (lf 1237015)) (node (lf 132504104607919) (lf 105565330604086) (lf 132504104607919) (lf 132504104607919)) (lf 99135754491495030974873608) (lf 62129454227529)) (node (node (lf 14832345237) (lf 3285391) (lf 14832345237) (lf 14832345237)) (node (lf 35737953558553) (lf 16107044950) (lf 35737953558553) (lf 35737953558553)) (lf 6107619411) (lf 69826438291503)) (node (node (lf 125905424130211) (lf 15301910628) (lf 125905424130211) (lf 125905424130211)) (lf 68723570810909) (lf 122610245001371) (lf 141303956185273))) (node (node (node (lf 927837191354318982) (lf 3326221) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3020251173) (lf 98966247473176) (lf 3020251173) (lf 3020251173)) (lf 7121298999747529801888) (lf 15772442787)) (node (node (lf 1253401) (lf 3522881) (lf 1253401) (lf 1253401)) (node (lf 12550840499) (lf 12482953274) (lf 12550840499) (lf 12550840499)) (lf 129207314768067) (lf 136904835899561)) (node (node (lf 10671579287) (lf 3449251) (lf 10671579287) (lf 10671579287)) (node (lf 136901614297269) (lf 16643981408) (lf 136901614297269) (lf 136901614297269)) (lf 12544200348022960848916) (lf 140203773452463)) (node (node (lf 56628003282983) (lf 11274616839) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971885) (lf 53332555767837) (lf 2072701)))) (node (node (node (node (lf 73733) (lf 141304358887647) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 15301927012) (lf 1384489) (lf 1384489)) (lf 69823216705567) (lf 53332690034719)) (node (node (lf 14161191059) (lf 3178785) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 11274879016) (lf 4228243495) (lf 4228243495)) (lf 55530236715075) (lf 13208364209916567371846)) (node (node (lf 102814874558611) (lf 3178841) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163571364) (lf 138551351017536) (lf 846777897163571364) (lf 846777897163571364)) (lf 7449731143) (lf 8389533803)) (node (node (lf 1335331) (lf 1105925) (lf 1335331) (lf 1335331)) (node (lf 105016045559987) (lf 139654083887216) (lf 105016045559987) (lf 105016045559987)) (lf 6510272585) (lf 1153054011731607728))) (node (node (node (lf 1630343) (lf 141304358904001) (lf 1630343) (lf 1630343)) (node (lf 101716705222821) (lf 11275477032) (lf 101716705222821) (lf 101716705222821)) (lf 140200551866543) (lf 139652943790238)) (node (node (lf 99516071190675) (lf 3195179) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446959) (lf 116560312827956) (lf 62126769446959) (lf 62126769446959)) (lf 56630151028807) (lf 9076870067985174806694)) (node (node (lf 4093911069) (lf 3260771) (lf 4093911069) (lf 4093911069)) (node (lf 7010591510958326464662) (lf 125358553464916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 62128917192783) (lf 62129856929895)) (node (node (lf 8338730055520019054755) (lf 12885991488) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738222026805) (lf 51133398212635) (lf 17114800375))) (node (node (node (lf 1679533) (lf 3416479) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 1187936) (lf 102815948431523) (lf 102815948431523)) (lf 11806208975238511067168) (lf 6913024067)) (node (node (lf 47832447000599) (lf 3473719) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607913) (lf 119858981978166) (lf 132504104607913) (lf 132504104607913)) (lf 50033081278531) (lf 66528037642313)) (node (node (lf 2214846491) (lf 3457393) (lf 2214846491) (lf 2214846491)) (node (lf 66524279136281) (lf 14630518874) (lf 66524279136281) (lf 66524279136281)) (lf 6107586579) (lf 132507192090799)) (node (node (lf 99517413531813) (lf 15704563818) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187741) (lf 990912328639266970) (lf 136905708339384))) (node (node (node (lf 663569) (lf 3260687) (lf 663569) (lf 663569)) (node (lf 401453) (lf 10201137176) (lf 401453) (lf 401453)) (lf 9445602264933327044768) (lf 13134550210374361710628)) (node (node (lf 2214797333) (lf 3227973) (lf 2214797333) (lf 2214797333)) (node (lf 12282388643) (lf 126456320278586) (lf 12282388643) (lf 12282388643)) (lf 1679437) (lf 1117024664621449384)) (node (node (lf 14966579351) (lf 3219847) (lf 14966579351) (lf 14966579351)) (node (lf 136901614297241) (lf 128658162139236) (lf 136901614297241) (lf 136901614297241)) (lf 121510330671253) (lf 9372026984762097385646)) (node (node (lf 88859811084653856798556166) (lf 12214919222) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9298023808194401697948) (lf 68725718556701) (lf 141304224522429))))))
set_option maxRecDepth 524288 in
private def p1847690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc144018ae1158a006c41c883516262ddc1a686cb178e25c443389490d3e12dc24d851300c2183c5d345c3839a046c134826b04c6170c5af87ed0fce2dec5bc88fb0e26207c40148fb8f72200c41183b48b87297c50d89d30bbe1e945bd87e316f2170c3058060839b046c134826b14be286c4e983a911f62dec0e68b790fce2d7c28a85e10f4b18e431b8076839b23ec5bd811b07420ea41d283bd04d6098c52f89d307d60f841f3806116262b140e687a49233217c467830c8f4b24645ba8bf916e21e943df88350f7a1c344164bf98f8a19bc3de4919906e1d6c41687b10e251e965bb8365077a1e9c3d28a1b13a61b2c3e7897112e6219c42f89191292233c18680ad17f61cf438987b117c62fe441980ab0c2e035c2ca8b4e97f71e8c34f8bf9969e130459441cd89fe2b1452f8a1b0f6e1c4c5a7873d17ee1d6c3b5815d16ea2dc40e688010c1a2f7e59e85991651215634786890dee079a0e6c9d314362d3c3d987a70f46297450c89d1106a2ddc36f86cb06ca25c44b9886710be252446786a10d3e0c2c18681f1098e13140d081cd0036022405280070692214c570885503fa2f420e6c1c10f6e297450c89d10aca123c59e868f017202cc5b78007039a2f7a47dc11b075209ac1318a5f1436274c3f187ed16f22d7c1f580610b8718242ef85158ad615a400d411b94be274c08d85150f6e1ee41dc85c311f62dec3f187ed16f22d7c1f583e90bbe2fbe304806091f7170c08d85150f720eec52f8a1b08822fe22e1c11b0a2a1ee41dc83bb14be286c4e9848916f6110421f807709d213d42e145159436297c28a8b7b11f62fdc38a48fb8a2a2dec08d8a1b13a611041db83bb06060c1400d87190d8b297c4e984f709da170e5af87e716f20fac1f480608a2b046c50d89d30fda2d7c38c84f709120ee41818305003512263f18b7907d62fea08dca5f1436274c08d814b091204a40958be30e2a2fdc5bd8bfb17dd1226362811b821e1e9c3d287a314be286c52e8a1913a2046c044812b060a02a408f809b024a2d7c1d987ed0fce101c5fe8b7b16f210f421f842f15c201dc5898bef0e2a145427484d90cde201c4018b71169e178c3088837106a2dd45bb83590dbe25c443388d911f6248c195832d0b8607ec0fe80e30b26019c43d885510a6001c2448bc1893a161208dca1b13a62f8c08d8be500360c0c600411b823604bc0a68b5f0fce22164038b7882372d7c3f38b790fda2dec5e08b7713a6286c5f1810f0f4e1e943d18a5d143227440ae811b08820ecc5f787150f760bf418182f709b21cf43ad876b100e2b8400d8ac516ea2dc42f1850d090612341a986cb0c221f3c5a7897110ce221449189490b861a8434f86270b2607ec0fe806710f621544298007012e02b42c24bc193a6286c60187b506060eb400d8be516be2ffc3f687e702f62dec5e08b789807274c50d8be318030ecc5fe871497ff2d7c09787ed0fce05345bd8b79106a20125fec17914be286c15b80770a622fba362cb5f0fce2de43f68b7b17de297c50d89d3077a0e8c0a583a707c20fa41f38b1300c22b14276850d09d21b14092817b003619dc38a873d0eb61dac5ba8b7111422ddc3df8bc1906a20ba450c7a70f460d9436587cf12e225cc433885f1292233c350830b03e207040df46c596be1f9c5bc87ed16f61e9c52f8a1b00ee04bc3b980a90e2a19a4337880116de20dc41a8b750d8a2ddc1b28bc112e225cc4ba886710be218446c8949119e23d4185830d039607344508aa697f7297c4e987e30fda2de45af83e909de01825f7ca5f1436274c38c87170cea19dc00d812b024a2d7c3f68bf716f5228652f8b5f0fe22dcc3f68b7b143604bc0508bef11422fe638b8bf78ee61dc403b48a1815a13fc52f8a1b14ba274428684e90a1601dc3b9871505721ec415d8587069211642308b3d15c2104c09e80b700a6064c437897f11412fbe05684ff0f4e1e8c52f8a1b14ba28644e881f117de1434274850b00ee0a4c105820916e22b84350832b0b0e1d142098b3d00ce02e45fac87b17e7014c5f8c85510dd2fbe3d187190e2e19bc39e86a116e12fae1d481290256286c4e98beb00362f945f44beb94be286c5f581bf17de2dcc38a87190a620ad403b4bef83e20ef436a87a70f461f945bc83e107ce2c4c5628365178225c44b9886710be2524467830b03962a9c1038b7117db1cfc3504beb8cee2fa638e8b7297cf213c0034be58cea13dc38c4be38cea19dc00d4be1800e2f7e029884f12fa21b25eec32b12e22f6e4c888d897b30fa44034bd785ee0f6c1da4bd5883620425e9c00700ce214c4bf887a97a321ec0334bcf8e562dd25e6c861130d2f2e248848d0e252f2610386ba978f1b2c3e74bc583821a3a5e1c4a90d1d2f0636a87ce977b12a42c246df977a1b7c50d89d306960db41b78365154e2a1c5628ba70f7615942b380cd00362efe0ea8322977b1b7c1a5835906de0d945708a87158a0bd45d380cd0b061ffc19046df8f9e1b7c5944bbb819a16125dcc36515ad2ede5d98b4f176b16c45924bb38b422ec62d28b28975f2b642d28adc975b0d4c1ac8aba8d8b1b145c18b8d0d862e6a362c6c516fa1b2c5c046c58d8a1b545c54bab96a216845b74ba7974e2ea459c85a116792ea62d6859b169d2e9e5a38b590b2e2dda034c02901360524096806900c1) (ReplayFast.packedGroup 6 0x1bcc3ec4c6b8dda1f62634c3770fb9319e46788f291d715dc4e2451b8a36203a1ecc8eb07b125d61c287dc919f26144674943930a250a459cbdb1165236646c899111e121864308974912f25f444b4c65902614844084c6380ce046443d889992fe226262fcc5f11993186612881298bf219c4c7881298bb0bf41a14c5b89121a8262cc4ab00c1315e3e182f506ee0d0a45cc3c10ff9218e43188b898ab1ebc466899112c5314e27a85e098a30f844014c4f8de231361c787da989722644bf889098931d844164c478c1a20024c1c9851305217e42f89830ff931161c287da988720ec3ec4c4197b6233261fc85f129530f630e8812987719ac3474c3987ce200a61bc1e30d1530d627b85e09867210c4014c31861e30be43288d6985b0fcc0304c2b90861f72614c3890fbd309e3d8868a984b25c4611c991131d30862f487fc983f12fc34f4c1d8caa19fa458c96f1161306e1bd87da98330e64471c86711c5305e1758c15804600841874c1386f61f72608c6e90fb1303e1c288470fb524064b78900981b0bd43e183770689302e44e88c192ae2302604c2eb078e0c2a603c2e9069e07e418786a3119a2fee4c8894897d7144c030488582b2184c2868718906f0fb4030481b8a1a20023d2c2e9131e26544338861119a23c446e830d08b603e419645158a6a145236fc2070de21aea304c7c10f79145615b8076839b1efc41d882a8237046c5b987e516f218244038515039a182408d8b730fd62dec3f28b790fe22d7c52f8a1b13a60fac1f480610dbe176c2ee87b309ce2fec41946df82362dcc3f28b7907d6297c4e983e900c20f8458986df0a2a073430487eb16f61fc45af8a1b074604ac41988310f621ecc3df87c5106e17645bb8b7116ea13ac39f881b00351b7e28a860902362dcc3f88b5f178e221228ac5150dbe0e9c44246df82362dcc30487e516f2200408d8b730fca2de444283e7158a0ef43f88b5f0a2a175409587eb16f61e9c50d89d3107220d441b881d16262ddc5ba87bd0dbe25cc42f88cf06ca0c2c0e08beb16de19ac604451582362dcc3f58b7b1436297c3f88b5f0f4a10fc4e98c070f76145413283ba980f046c5b987e516f21fac5bd89d314be1fc45af8609100220dc5ba883510722c4c5bb86df12e6217c46787a70bbe201c1de83eb07ce0fa4562806106ca142c18680ad0b0e2e9a450c73f16e10736304811b16e61fac5bd87e516f2073440f8800900b264445941cd8c12046c5b987eb16f61f945bc87f116be297c50d81cd10422fec29885dd074620120e6c73d0c12046c5b987eb16f61f945bc87f116be286c4e981cd0eea14c43b38b710bb217745ba87b30f6e1eec28a882f107220d45898b77100e206e08d8b730fca2de41de83e70752228456241cd8c12046c5b987eb16f61f945bc87f116be22145e381cd103620025e3c7bb074e176a0e6c11b16e61fac5bd87e516f220bc41c8b13106a2ddc442883716ea301c52f89d307d6018430487f116be286c5e385db077617743db85150a1606bc0e64bc782362dcc3f28b7907ce2b141b283bd0e7a1fac5bd87f116be1e9c52f8a1b13a60ea409480770eee2dc45e3897310be233c18581c118161edc45085149817046c5b987f116be04ac3048a1b13a617643de8beb09d62dbc604c66d0035301e08d8b730fca2de41f488858c12046c5b987e511092fee220843f00ed073634781cc8c13046c5b987e516f21fc45af860914be274c305806107d218143f58bfb16f52ff633687bc91f72a1c05b8ac48d8b237c244c961129d073638e8b6e823712245bd811b0d8a300a08dc48916f6297c50d811b04d2301c03b8441039a1c3c3628bfd11f62de2603cbfd16f21b142448b7b023607341318a5f13a613a403083eb17f5301605187bc8d8b2ff45bc81cd0236098c52f89d30d8a143430780608d8b2ff45bc848916f6046c0e6871104d209ac1318a5f1436274c40388010d8a0e941d483a107c20fac00d80610ace13a428587bd00ee161c40e8099018206740c1448997fa2de40e6811b04d209ac1318a5f1436274c3f6848916be13dc27a84ef0a2a006c03b806102560c143058bfe98071efc5d348fb91f620b2397c86d0e5d2ff60e6811b04d209ac1318a5f1436274c3f187e716f62d7c27b84f509de145400d807700c22ff40958305088230060ac83b497ff0ed40c085da97fb073408d826904d6297c50d89d30fc61f9c5bd8b5f09ee1e9400d85c38256176a0e6c5c30f6e07343894bf781be0cb25f1c1f9065507364e98a1b023609ac2e1851516be1f9c5bc87ed16f61eec0e68a5f17ee200c2208835076a02a400d8565174d1cbe39780528b87046c134826314be286c4e985c317fa2dec3f187ed16f22d7c094812b024601dc5f180610e26182429b85d897fb170c52f8a1b13a62ff45bc87e716be04a40958bf717c61c4a5fec1cd100e170c08d826314be274c0a680610c1a07345fdc80311f720d45d345c391f6286c52f811b039a170c2f08b5f0fda2dec3f38b79100e098c3d389d30e26200c3d887b90cde2f8c41c8837106a20cc5b88b1316ea2ddc203843d15c20d645e3897110ce236419680d70156055c030860d174d23ee50d8a5f023607342e185e116be1fb45bd87e716f2201c13582630f46274c39e870d17ee1d6c3b5844116ea2dc41da82fd05ee)) (q (ReplayFast.packedGroup 6 0x380e0c7836308b538060ac86151bff017c2024dfd89ea1c626fdc59f164537e627a87129bef1e6c29587a09beb1cf43cd4df38de21f7a6f8cc77167137be3108b389bdb1bdc3ef4deb86a22fda4acc959168923464bb88d09bd307843454de7828e11ea627c7c1189d21ee3df882c90df1f8c6ee875100ce21ec4bf886f0e521c9c0294de58e26142c3444de38f821f7a6f0c17b0769377e13183b290f321e40334d25898234926eec5fb07ae1ff26edc2a305420caa6ecc0b507ae0c326ebc145061921d6029893110e937562f48b3a9ba71efc3ed4bf196722c8c2cf8b3c90a7214c00348c78592014c5f888c6991f323c1d948ff92de23fa47ec97f11f9374604d814901a9373e2f188069b9b06dc0da83b29b97037c5404dc9850e0eca6e3c725168537160fd86610d41370e3a6880e9b8309ac1d94dbf87b611ea6dec353157d36ee0b78147032d36e637c87da9b6f1bdc3ed42df85be1e6a4acc71f168525264ac89489b6b155c59d495b9306256a6d9c66f0e2936c615687148b27164c1974d35841a0d0263dcbd51022112e2078ad68893084c1a44347889601c4224433f868e1ed419f494f8f9231ea4a6c6a5129a253c4bb8961132a237c69a88109b5f2a9c5ba8b7b15f60b1c20784589a0b0bf43de83b3077210ec6824527899a149c29a879c9b5b0ac41374dab8c1e18340304da980ba017c1fd4da786460c7c0aa80d29b4b10c407583429b472c041e08b189b430d546cfc2f108120caa67cc6f919f125964b287ae9b0707e46c1869e9b3b20ec6354c6f807a31ba6cdc769087e20b26ccc029005a16126cbc6f30d21365623187dc9b270aa43cf4d9185d60ba456a4d8f802e006467f4d8d8caa195c5c4487992fa21e26c5c48d09f53626014802d0b0d039603380e510fe255c44a4d8785d60c2a6c2c43d0691360e362832a9b0320d43df882a98871efc6214d7f8fc633ba6bec26b0e31245e4bb89169af713dc3894d798ed620aa4a2c977128935966b289969aef20f43ee4d75908e31aa6b9c3950fbd35c642389749ad30ba4668834d1ad135be37987de920b25dc4824d6d8f1e1c4a6b5c65d0e9a346a6b4c98711ba0cb2470c8f911c1359e33486889acb122434f4d638fd620426b0c7110775357e0f182429abb029c0964d5b85ea1ef26acc7a710213096612880e99ff0c1c3de4a49810a020c2038a4919fe11fa635c7c118d5292604280831491355e689880e9aab101c1a04d5385ee32626a8c6e90d6d353e61287ce9a9b06c43474d4b89b21c4a4afc96112bd30463e288351821352617d87bc9a8f103c408456d802a00642b64d458f560caa43ec87d00cd350e422879e926f24e449b4d41802e04ac67a4d3f8f7613dc2f083b117c934f63dc87129a77295c527859f14bd34e637486670d1534de3f483c70ff922e63f488b89a6b1e9c1954d3383f20cba402c7af046220144b14d318e86203a66fc65519bd25664c889589a5f1dfc3894d2d85ee0ed2695c0cd021934a665387fc9a4f1cfc692c65d0d3d348e174830a978302b45e04d21818e0c9268fc70d077534063f58d009a3b1ba43bf4d1b83f21a8261fc1f90f5e1a8461f89649a3310546508d17865634564ca88dd92ee2372689c9951a2325dc4a64d0f8cde1c4a686c015002e19e2685c3bd0ff934260e583129a0f32941864c698f8631a2682c0a9025d340e1be8c2c9a031d044074cff86f6291267ec37d068933ee1de880699f30e243ed4cf784261afa67ac4fb0bc130f62078c3c91ef266c22d886590ca23da679c4c119e31d3434f4cef8c42203a676c2f1065933ae1bb82f5063d2926203841b08fa0f845244ce98e9a1a82673c32b04421162672c55910a1338e06f8ce188120cb266fc1f90d45337641a880099b71814400485392fe214a66cc18f08c12fd65fa806699af0ba419644138312104c22f4cd5816a0c32669c3bf08b52f9e1b282eb077e0c2a436c86d00a521464288be699a30f3c3fe44e3816e0c3212ac25504ae17142e08111022a138c26e8be0902b103c40a490792fa241a1ffc48d0a1612ca1fec3ff00b60ff2667c5630bb5333642283f59006311c1fa4c2d841a092a1fac3f51859332e28786889993206c27c4cc78a2612b2662c5130965330e4ed89d71983199c3464cbf9002200c1f98bee8dbb32fc59686dd155532fe36386c9153d2fbe3058bee992b10cc41748d791ae32543e74cbd8fda328265dc66d0d1532e63db868a996f199c3444cb589521a22659c1dd0d1532c620d8c76995f0a3c0304cad882a2042655c38b0fb932a633786b4994f308c4c04ca5877a200a4c7c75b0399219e433898f18ed328e3108ca1882a204a48ec9771239327e4e489d10b3e2702212c067084a21fc4ab88ec993b130434f4c9b8cd21c5264cc6690f79325e30288068a3719a434545198a32146a64ac86512f5220e17b83db063d2176033885d1105324e3e187dc99230f1c1cd4c8f8f721c52646c755101d322e1bb87de98eb31d44e44c8987ce201a643c12b077522ee43288ba916f25dc45b4c85931e219c4a0867e99070184255868e983b00940118c1c979b2f344684c818caa1a7a63fc6550d4531f632a87430d861a8262ec42918b931ee10686b698f30bf421e83b498ef18844094c758b4e2702639c775105531c64078c23126931be159807698db) (q (ReplayFast.packedGroup 6 0x24944c94e7d8322216c4514e7b96be165c5a64c5b83f2316a73ccac30c322b0273bcb550ed62d4a62fc40f18be27ea73ac89917a139ce48484e486db39cc1b68365152d39ce54e836915750d76739835d06d22ada739ca9706a62a62738ce71089527ee1df89fa9ce31fbc3f68af89cdf1fbc2254e6b9cd639b45af8629169d39b630e8621169939ae5bd8b5d0c322db2734c2f10655399e12e87169ccb2ddc2f48b689cc71f3c5d586db1cb114fe2a0853f17e9398649e872512c9397e06783ef064139763d9857f091a177a72dcae70e4a2b8a72ccaa71caf16c454f4e5582f604ba729cad91c622bca728cb7b0bd22db2727c175032d393615882b5037d392e10886be9c932e0c3928b949c8f09ac38a4e458a5e1c4a721c7e90fca2c02720c71f151d38fe0bf80f29c7b063c3284e3b8fce1f945b24ce98cba33a2719cb730bd22d92225c44b1c6538e6207841b15ad112e4098e31089538de0bd812c9c6b2e643928b869c672bc46508ad49c3338645c98725170138c620d88129c5f16cc59b4cdf970e2ad45c88cdf15dd38b629b877f1c5701c43204e29805600a41914e278cee18fe17c87bc8c7718fc039863a9c4b01bc03586409c471fa43f18b089c43159433a87bc9c0b05fc0774a339c0a28ca70fc17f01e9387633886b4914322845b9408185f21ef40d9831e809302040244e1b9c362a641ab8a749c370dac1aa8a789c331c7c3958b7e9c2f19a46bd4d359a6a1cac70acb6f0bd22d82709ca8501be2b7a708cb4d0bd22d3a702ce05169e16a45434e0f9c16184c2c04e0d805a12a45154e0b8b0a055c2c04e0985f6159c3de4e078fce1fa457c4e058b4216d45414de592d636962d0897e9a8324c42f4896a940f005417d8a069a6b34dc51bc72b158d28ce5bb8b590b462a42517cac5158216845674a2b860e00ec01e833e944f01740964a23807e00f435f4a1f95d625a40da834094371a3c4cfc1af133d285e0e58c0894271b0c5554a0f95c60dfc5444a0b8b9a1c4a503c0c714070c8c190828f03d127fe2b184f709de1734257858093f70bac1b089f983960c2a4fac40906aa11624f8cad905fe0c044b149e98cd2158c25489a789ee126a4d1c18f06d611824cfc28703cd2646178840906aa07e4195898591b2116200dc9e3003525fe4e5898492fb271c4bf4977937e25f24b7c9b712ed25b64f4896e92d7274c4b6496993ce25aa4b3c9ed12d125964ef896692c7270c4b249619366258a4abc9ab12c124fe4ed8956927b275c49f493b935e24f249cc9bb127524c64e7893888931f2422440438f82010a03bc9a700ed23be4d289308073009c01c402f934200ba03cc01d11dd01260138048808b009c0224047804e011a00fc0790062007a03bc9a300ed004e00980768023004403b400f801e01da00dca2b00352616509801a92ff283c00d497d940e006a4bbc9ff003525be519801a92db286c00d496b945e006a4b4ca370035259e513801a92cb282c00d496393f6006a4b0c9f50035255e511801a927f287c00d493d93f2006a49dca03003524e650b801a926327c400d406d80da006a035c06b003500fe01f801a807b00f400d40398072006a017c02f003523be4cf801a80df01bc00d403b8076006a029c8ef00a5001e477800680cf24c4033488192ae2202439c95710e5216e4ab885a90b3255c42c48c992ae232243fc96f10fd15864b7856090af25bc42b48a992de22a2449c96f112522364b7888c90d725bc435466592fe1992484c97f121122fe4bf88be914f25fc453488b92fe222a45ec97d117922b64be88ac921f25dc4874925930a2592491c985124923964c288e4921b264448648f99322248a474c8f911d1025e49c8096925324e4494452392c2148a3d7c96d0f5d24564b587ae921f259c3d7490d92c61eba443c9690f5d199649d8664910324fc332487f927a19922b0c9150ac1148e487852290ef24342914097910e025a033c88100cd21ce43f806680a721dc029487190e2014a42dc87300a5001e42d800690b32164003485790ae001a12ac7f304a91e961a887a48a4f00fc2934cc78ad63502427c023109d33163348de4902b1fbc40a4cb18fde32c2624c7c51891313637b8c4c88930bfc2244c518f9234d25eac3791b49039e01980e6859b01f416642cb80fa0b2a0c8c07b0321064e03d8192817b008405e46df8fde2f52164c07d0591074601181d0839f008c0e741ff806a07fa100c0350401132601b84c88943009425044a3804a128a021c6730dbd007e00f80428a8b01fc2a240bb804202ea441c84318a1152e1c288828a9300b466344d3805a3312266c03f0999134601f84d0899f00fc26944b1807e133a172c02d0961012601c8048810f021c2a542e1810e1522068c02901a1034e01480d281ab00a406a4085810a0b820cdc08505c9020e041819a808b00e4022419d81060672023c039008d065e04181968a2b00fc28a40ef807603ba079c03b01e503c601d80f0843700f410d4217807a085a07ac03b01e912b601684ac85c7021417141ef805607ba0ccc0830331087601e821c843300f410c44b3805a12ca257c02d095d12d601684b483db00ac0f641e9805607a20f5c02b03d5079e01581e69b77020c6dd4dd1805237426c5c50b1b150ffe01683fe909f195432f8661000e073c427897d1149) (ReplayFast.packedGroup 6 0x1282620cc4113f53c463ec87dd1d663c3c1c88a8914f21ba452b8a8a9e1f3c3452b8ad69e1b2c543748b169e1716ac5854f098abe215a783c71d155d3c165328a2117e93af675e8ade9e07072c5e04f018e3a2e7a5e0c943119e19fc5e0830e97cf1a2c5f38b129dff16c45934efd8cc63bee2ae89249df307dc0f98bd297cf07045f34c25984a1f3a77bcbe70452116277ac2c708b13bce1e181c906153bc616389a2999333246d588009ddf2c2c1bd8ad89ddb2e4c2a18b2e999319a4401828f05121a3c38a8719095214c46644907921e17042e28bb30cbe140428b811109ca241c4364eeb8dd21bcc7678543171509d613a8eac9dd32dec5ae859716953b9e473892704aa0e62756c36d1d5a2ce2772c40f161d339e1a582eb072e0dfc1c88adf162239c471c83bf132a266c46888dd10ca339c6c34dfb8cd2200440186890a262f7e0ac861090cf085c0d6868a86db2f7c2cb8dfa84eb0db443382751dc72de4770ceb516b53b7e63b8e031dbb21944cd4a579c62106c1a781f914ad09d613a8edb96f63b665ae859f166d3b5e334868b1002200c1478daa84eb09d476acac51da33a145604a579a2a39a213ace6b1d0e0e5c1758275154e2d7c5a7855714ae2c4c20783bf06c2204c4ca899b11a2243c4328d870ca636bc0e08ecb8de61a2a52bca5f13a60fd24e7c6e90f821f6213ac2eb1cd63a1c13a8aa3139e26544cd88d111ba219452b8b0f081e0efc1b084591b0e0b1c1108eca94af295c4e583f493873acc56e42758b3e168c59382eb0ade3a1c2ab89c31616103c1df8c77132a264c4cd88d111ba243c472886507320e6c0d58111022a3b4476a87e106961164186829504ea02f444788c10cba096276ac6f316622a7c769c2c706c21162768c3bf05d63b3c3f087d906961f043e184591b0e2aac572822106553b3e3748b2c9d9b0e443f04ecb96ae0cac3798add0f861f6260dc7c318353b264ca89931336234447288651d8f0c341cd8e0308b604d4046815f1d8b046405e888d11353a0e20d832c976719743a689251326203a527c5350999270e4e18a4f07e92eae33386e90f821ad2433cec1145e219c5d18a6d96f6298e2d08b5c90cf219c507cbb716b1273e52b89cb1026103c741486794da39ac5d58e87139e283c4338a62941f2ecc5bb48678b42266c4328a0f11ca233c175856f13ca28b4433840f06c20efc701830d07360e646c38459022204540d181c9057a02f444488bd10a2198c12c4e7b8aca12a424d49cf9d0e273a536ca6d154d2eae1758e87141e24942ab8b5f14c716845b44a0f9326273e409840f1766219a1b6ce6b0c763a1c1cb8e7b06da2e145548b6f158e2e1c1758bab1706273c4ca899b11a223744328a63162a103c1b083bf1c06361c22c822106562b8c5078c9294c7275c53183f49d87168c54449cf93ae298c409840f07ea2c521b6c63b072e39ec4e7836d1d832de45d08eb18b422d6a1b6ce6b1d0e0db44e58ec116b90db61b68a2e9cc7107c20e8bf494db1684558486794da2c721b6ceb11cd63a1c1b685a117450db67618a3f135e2ac41fa836d153a398c207886712e13b0e62f8ec30b422c72761c5a114db279c53683f49d6339ac7438eb0939f39ac74389cf13962d745ad8ec19546295c5608c5f1d070fd45874a5b96ae1f0c1bd8eb916a5273e7438e8316da273c5528a5b15862dac62f83f516213afe05e8859111d3af65888ebb8f86304a75cc6ed0fb53a0e7418eb796f23ad62cf8b349d073a0c74acac51d0b167c55e4e838aae3a1c1758eb10b3e168c7428ab51d2a24944c988131d06103c7594e85966e3a1c62f8b0b1d0a3a7c69d87b31b320fd2741ce871d06204a759c7c30fba0dec1bf8a7c9d632dec4e98a5f154e317c1fa8b129d5f1f0c1bf87dc9d4b04545f04e9593ee26bc4d68a3f05d615bc32a86590cb62aac3e083f5153a103c1df8c77132a264c4cd88d111ca21941cd8e030222045442888890fba02f41a5830c9d0b28ec4d583f49d07106c71c89b7148a0fd273dce83080e3a1473d8e949d232dbc5a8861916c139ee74887f51cf62cea748cba71d4a3a4459f4ea58f7e3a9c5508b3d16762ce455f8b490b46155c1758d8115021f747528391121a2c3446689fa9d4f3a9c756cb4f1d5716ac5924ea9858e2642753c5990b2e2ca2752c6550cae2d043b58b429d4723841954e859d2a3a145d34ea185d62492742ce6b1d0e3a145a58b3f15422cf459d8b39157e204c62f855705d62654586890f0caa2d043e085a30fba0e445404e859d0e39ac7428b5116ba2a8c5a68ac1169e204c62f855105d62654587890f0caa16bc5a98a830f823a7e1c887dc9d0b3a1c742859716dd3a162a78597154e3a145624e83974e3a0c74ec7bf105d3a6e5a48b791d33165c5ad4e978e3a2e72741ce831d2b2bec57a859715ed3a0e7438e83157e3a4e562859715813a1e3f787f516d93a0e1758e6b1d0e2d2c59f8aa1167a2cec59c8c5f0aae2c342d18a8107221f743e087c316823a0c56d4e879d0e3a465b7859716a13a3e33084c881cb10740724e8d912621f2743ce7b1d0e2a9c745c59715453a2617f82189d0f15441758e6b1d0a2d745a78c5f0b5e2c3c54183910fba1f043e18b531d062b72742c2eb0b3a165c5438b7b18be2c4c1c887dd0f821f0c5b88ae11d071954740ce311cff)))) (q (q (ReplayFast.packedGroup 6 0x238c79e839a9e8f0bac1e385f51a6e26044718c2307360e64408881318ee18941f985af1546261c2dc83c71e8e0d3c1b089c29e8f0a7446882eb1b0e12841868f3d038615cc44e890f11821c2412c4f4381720c4279ec2eb1e660c3405981189e7308a420d840f07e63ce479e8ae09e8312244434f3d9d762c4a79cc40f08363cf479c8a989e7b3d041b3840f08363cf27a0c5f51a6e261c468840f08360bac1e3830d016e3cf62cb89c29d273acc53c427584b20e72114c27504522b447498cdb157d3c3e3e086be9d1b2b2c3a08acc94af196c32c8852845309d41148b7914ae336c59e4a5796f61fbc5538a5d14320bac2dc839714ae2c4c20783bf06c20fcc29089fb1b0e2dbc0e08b4f0a9e3a3440889951336243c43286531d9636ba746cf1312671a2c333866916e218d63a68b728a430d841df840f0fde0bac46688cf11c6308c479839b07322044409845b02d60a74290813510f2217444f89330326167431a4a5794be274c65f4a5396ea1d045b9422994a608a474c45538aa6155442940e5883e0392114ca5304ea08a43f78a48845308a4524c59716b92876590840915dd224e17f830112cd198e08785da85430a64150822c845308a41f9460b865a376c74680e687e715bc5d342cb9136227442b88c10cc60962114c2cb04520d3c1b08367143a0b2c1b38361069e200c40083f31a763d045f7422985962924114860b14ae18844494a57900620041de83f31a76361c5f788cd184638c475d89b68c170b2c524822914ae185c310880d072e1cf4175880310020ef46d4860b1b0e0fec46688cf051a0a2447188f30736043c79e8f371e1e2d4279ec73d1e7a2c6c3a08743163236cc58b4f3d88b20b1c5ab4f0f8f361e7c37682e10a4a178438b854d1b1a243252bc2cb04520e5c40183bd1b0e2334611844b1026103c79c42298382072c114880310020fcc69d8bef005a275c3488d970dd2278c3a189da845308a40e58f0f0c4a072c0e0873d072e200c400860b07f60a3479e8b1514ae3cdc3458b1b0cce3cfe3a18b169e7b200c14683bd101a18840e5873d1e7a233c479845916a20b1c79b8b569e7b200c14683bd0392070c0e5873d05d616e4799830d01662d4479b8b57058e1d043a5845911e623941cd83991817046460582589e6f1bcc3cd4f0f872e112c40987c3081e295c3ed837f0b5e29f252bcb151e1a1bcc3a18b1a8453295c114841f1e7d34e65c0874116fd295e2cb8892845316e452b86230c4208a252bc99b10ca264c47289951e6e295a652cb190e822c6a52bc1cb162a07041758f3d15ae3c3c52b868b0cce2c5a524ca490c4234e46528f429e8b0e441bd8a78994b32944ca4d399492188469c8f43912620442078c7b1e7316bc7594d398596292431086230c4a08a4449c80310020fcc69d89cb17dd08a64ca88d11e66264c47281c90386008c17585b9045210742078a4b140a21f45e88803077a0c340598f2b0cc6215a114c99511a23ccc4c988e511ba07240e181cb05d616e440183bd061a0e6c1cc80b3016e046444d889d1132224c46080e7065a08a450eceb315ad08a64cd8865132a34440e0845b08b201ec15e822104522f4412c8ce9143a34e45104a499492107c4078f3f083e266c4328f3b132623944ca88dd05d6200c1de8d3b07363ce47a14f3f9336219479d899311ca265446e82eb10063cf41de8ad707363ce60b3832c949316e4165880f132a264c472899b10ca3cdc1758f3908363cfc524880f1e872654468880310020ef41f9830d17de02dc7a0ceb3136d3cfe2dc880f132a264c472899b10ca3cdc1758e391e7b26544688803077a0c3405b8eb29e7316e4165880f132a264c472899b10ca3cdc4688f3305d6200c1de8d87061a0e6c059811911363c2c1f98d3b1e72070c0e581c1132a23441758c15005a26844eb88570aa6243c329868e9e6f234479982eb182a237420783bf18be380c22c8d87061a0e6c1cc82c7057a0b0411081c301660464734889b113a230412c866310ae27f44f98a1d14521f0c1bf86f30fb5198e2a98663121d0b2e1658f1d8c422a8a73ac67704c21c52165cf1d153a103c4098f37133621944c988e5132a23441df840f13ee26b451e85b91b0e3cec73a82ca9e770efc0c4845a9e732fbc4004e75878626bc51f82eb04ee0e6465f840f1539232606f8a74859726544688f33133621944c988e505d6103c1df8e7508b20e6c1cc8d87061a019404681a30232226c44e88a91192216c0e7872d05953cde1a5834d1e6b324c54c4f3385d60f14798c0b906193c764d78a3f197d39d64cd8865132623944ca88d105d6103c1df839b07320c3422c808d02320a5473a4a5384ea294c3f78f1d17493cbe009800f00793cb6186813707353cae44c88bf04b20e7404681189e5319a43474f278cce1b9c3454f258cde1ef417f83011af625b2791c1910ca1235e0e586db11ae361a790c8d1061a3c7e056858294a709d45298ee09d8f266c432899311ca265446882eb081e0efc7634a5394a63c7666d8b4a94a7336c5508def14a53b2614e8c62994b23446528d8694a7271c52982eb0b7232fc586840f077e0d8476488129d8b02347624f1b8a5e362a78cc7590d693c5e37486889e2b23a44cd4f138dd21bcc2fbcb710e862dd22f9c5f70be62fca779c36909430bac7794485890a) (ReplayFast.packedGroup 6 0x24ac5bb892d130e260446888e318460c341cd88111026319409b808d1ea605ac631492d85d60f1c69b85071832180409d814507360c3446888e692572cf452e89d105d60f1c332892b1302238c611839b02d6204a495c2eb078e34dc2f1850718323c8430088e702760e6a440c41b081e2b84589888106d20d9c5bb86958d2a2a1a440c40f1626106c570841f0cca3aec5bb46018c02216c49646658cca1b964c388610dc9199659e83c711ae29744e882eb1a6e178c79088e70cca0514186887f985e25ec372c7cf0dca2ca2332c50705d60f1c300892b125e24b444b8053094209e439488cd185e0e744bd81190f9e000c00280950da22204486456184a216e41758229078e0e5c71186650ac22a8443f834b1e3a204c4ca899311a2260c4728d3707360e642f1810f049e395c5588e5d14ea0d4479a4e5d8ac61f742c185810f621ed43e087c31cba02b40608ccf0bbe24ec7b183109ecb004449d487f935a28f417583c71e5a21fc4098995132623444c188e51b0e0c3469b839b073209dc0d1808d0bf221c443a885b1152230c44e81cf02321c94764c06304b121fe79689f7147a0bac1e386250c46304c4c3898111a2238c611830d07360e64408808d1d91158617583c7072e388c43f856106960d3c1b4836106ce1c24409899513262344472839b0732260c127810f0ac60bac1e38d370bc63d343ee8eb30b0616043d887b50f82397453c80ad0182333c2ef831112de3d8e29781c10c8206fc038821a9ec30c4404680bc938700444b447098c42270c381456190fe158c2dc82eb078e3cb47af8987130223444718c23182a361c250830d07360e6463b88111026070c046829d0c4a046444d889d111a230405e82590e12243c2b0800114aa3d6a7afc2eb078e34dc2f18c1310263c844ca4f2d85d60f1c7964c138c8634da43fcba718260d3c1b0836710fd304e17583c718262b6c7af8f2d9bba261c4c088d111c63cb27afca51138a16e417583c71bde204c4ca899311a223744c188e5065a34dc1cd81670bf20fca609c5b91be21f0c7638c1316193d766ee8bcd1bb13d6e311862505d60f1c7ac8987130223444718c23061a0e6c1cc8811015e3b227acc6230c4a0bac1e38d370bf230645f9887517a2254c7ac8811132a264c46888e507e60e6a7acc2eb078e1d4c14e874b07321ce447388d1142d30661758c188ccb106c207866515322a7472b89f39d762ac2332c40f083609441cb82291c4619941b389f31eaf3acc7aacadd1ea3167c56c4e538de6306a4f9c229072e388c12889f30cc931d678f831093e70da47a649b583920c42381c62116b11996207841b141e19945258ebb14851996507840f083a106c20f85b905d60f1c33288d1182a361c250830d038602b43818dd90b4616cc07f8b390ac6160c2f18d371302262c4718c23126e28247a58651101e146429f8bd114921d347954703881e106c2dc839713e61c0c437898118463acc4e1859f1ca521fe7598ada90df0f1c4688d870386285c175830d0942305420e841f1a6e37742fc83f310b621c4436888f117a21e405e80050122243c382839d11d2266c4078c8d10de21fa381c41b081e18844e146658b72239c4c389950e0634dc46988cd0c86218c4da85a318ea2844407840f083616e43328c8d0e9229265248f50936b103c20d89b50836103c4f9880f0b72199464687491d663d465748c6b15c93d2e20e841f05d60f1c3118f4a8e0b1c1412c4a5b89de0b82524ca5b161d199620e841f10e62f4444e866493e728144fe869513e526d64d489bd136a1a563e18e9e8ccb34dc2fc83c71bba107420f82eb17e621bc0e482790e6e09fc1ce8119012a000c002890d0cca1a5434c822c8e07261c69b85f9078e37744ca88e7083a107c1758c151b0e128452483f3038621b41ce88bd04b228443818d7e9e9b2ccc2cf8b589e972f445f987271e553d1e2b185828b6316c45264f3981ee28ca524c99511ce34dc2fc8ddd083a107c17583c71b0e12841f981c317e621d41ce8bd11186188c12c886f101d283e5248a0e97ab16845164a498b42167c59947579b0e12840e18be08c6712a42c043f385d61284186885b011a227408c425184a20a4e5248b7a84a30bac11483c7072e388c79c8f4713a229741288063169e153c3198f51102509461f98aa714be29744e885b905d60f1c7a682931e960d2c1a7836106ce2b845898a870f862d3c2a78757102226544c9890f130623943298d3707360e642fe85ff0e0a093c128885b16e62f9444e871502321c64044853112d60bfc5ea80108eaf1f0c3a5875716ea3ae45b84f4b94ba274417583c71ea63d2c4084f5385d60f1c3a587530eae0a745ba8b7316e20e6433786ed11ce23446c38a1703821a2c5b74f4d87e62a9c52e89d10b720bac1e38b4f0a9e3d347a8c9951326243c4c188e51a6e0e642fe85ff0e0a06ac13c8875118609627a6ca1913a229747a6836116260d3c57083c710223194439806710f222744618f4f1a6e17f42ff886d0e6e2dbc7898c1a9e9f0bac4c3898111a2243c471839b073206ac3848259009a072408c80b306213d3617583c71e9231947a5c995132623444c188e51e66128469b839b0bfa3cf444b886c9e930bac1e3887310f222747a48d370bfa17fc4368c19894209e460c88cc9e930bac4c3898111a2)) (q (ReplayFast.packedGroup 6 0x1712281c5c50a061722264c5b11e99001605e8005011613242ca4d4b85d6233c4918311017a001408a84e50b91339e49185c899ab1f2433785630c0a32e43de830105fe305c5114cb98f9219bc2b186050f7a176418082ff09ee288a2d8c5b11d6130960bd80aa8b6316c472b4c179c8a13dc3208bd582f6177a548c53f1e4528b61758a90832306444bcc87311451c0e10a86be8b631fbc3818813174e001c51685b5184a0da45ea86e10f9e25cc4bc88cf124624dc77985b1182e1fbc40787430e92340439e8813081e107420f890110e6228c2d08b5516a62d343378cb90bd604446a585c6997314fc5f981910bce1942649c20f068131b60a4809b01a128b61b482eb145a31b25eacbd5142131b63f78813184b16845b44a2d8dc21f3c4b988cf15211c0e516870297bb05242c34ab185d60efc701839b11ca23ca516c621174e2d6c31080071546185c3f7836915621f3c3708b691cd60bac3028a91199e233408788e314592da62078a4095630bac4b988cf1cd62a462b1860514c7160c0568a4999f60c32520cb57108a2c3a1e2c2eb078928b667d839a943f2ddc5d48b3c878b0f146eb49f38a0e2fca4f2c8bf04b124be17583c519a9241e1cc824f0e29001e0038ed487930f2413c83989203107c20e8bd091af0bc4741489f881e08a2384c2ff0685136e36881f917ba1f3a128c50905c108a61e080fb831e116a072ca41001e004c0088960800f08a41288007156a38bc55a83c71ca234dc4c088e3072e388c175870916da0e6c08881150526263443288f9130e23744688b7b1b0e12841868a1703862e1c5318ba31cd6136c0728aef01f60cb226dca71146a27ac05e8889111e2d74428885b0aae136c2e04709956a38bc7288d37130e23744688b7b05d60f1c18680ad14c624bc5d140e58f863aec59089a3058e31b45cf400784a20e5c1148e23000e0d2c0728aa7154a012c20d8a991cb2324c55840e5800e0944114834f06d20d9c072889f072e388c025870916d10396003836706d20d3c072889f95c22ddc7578a8681cb001c1b38361069e3d5c072470995be3abc54240e5800e0d841a7836906ce08a41288709083a107c17583971c462da473289e5145a29ac69b89871302247447c8c23101e2d642ab859f121e17042e2851d090e04545e8887d01ca214c4808e8f0b2903fe2fa8dd4800f094411483971c46001c5538aa50096106c2078a99153a39644f9400784a20bac11483c7072e388c0038b5f01fe227c4668c2f11c6308c4c6839b102616ec69b489f81fe0de41e383971c46361c2508a170382070c5b7889f0a332d7c52e89d114320bac1e383971c4634dc28385f110e239ac5a788130aae26544c9890f11ca194c1cd868b022a1ba442b865f16e10de65af82eb078e0e5c7118b7711ae2dbc5d3889f1a6e146446688e306f1227e4c08c2310ff39ac4094519878e0bac18680ad1b0e070469b85e30a321f3c36086e59972160a28cc97312e223941bccc23073616ec40940ff872e388c20d840f15c22c4c75d809196ee21fc5bb86e5078e361c0e181c105d60c342508b7711ae2dbc5af841d083e29744e88a191a6e141c2f88bf310ea2f4446189530c5a03fc04887571dfa1ce43708749184903fe4b989930f9e203c360893281232394048400784a20e5c1148e2301fe3cb402589cd142a296477f8b69000e23346178c23131a3d6440940078096296450a89cd1e5a001c17583c71b0e12840e18379150a3d6c40989951326260c4728d371ebe0e6c1cc85070a9a21d41f9890f1186018c382437980960de44c08c2318ee2d321bcc04b14b228544e68f2d1ebe3d643d98ce70fb903fe20d840f06f203fc617898d1a6e17a475e40ff800e0de4207841d0836107c17583c7182a361c250830d0386227c2f4861d1a6e261c4c0898b11f2308c49b8a1f1eba02bc2d185b301fe2824328807f0a3214fc5e88a4910a615744834a1f9a6e260461180ad142e1fdc1cb8e931d663c4473887b31e8a397244fc40f08363af21bcc40f0836101c00382eb078e1fdc44f85e91a6e261c4c088d111f2308c18680ad176a3ce458e8aeb0c3a203c39e8a9106f239743db854d0f661eec2b385650b82243c50f84d90e0e1c6c5ca4e5d8b06161428986130092054c0864bb58b422ed244fceff16d1001e17583c7000e012c4e68a1514b22cec2fa8d371302238c61183991022204c632829d0c4a3d22025c5e90c3a34dc6538812800f106c2078ba7000e2cec56d8b0d0bd2187469b8987130223446118a17101e2cfc60d86e90de62d043a18b44800f103c20e841f05d60f1c2fa8d37130e26044c588d111f2308c49b8c151b0e3ccc250830d142e070c05980b71cba18742a8880f0b82243c28e8707090e012c272890b00a627bc003404b8096140432885970322227c50888789cbb02dc2fa8d371302238c207841b142a296456f8f4b0f863c42717c34f06d20d9c5778ba31d5e2a52699c16701260462631c30d015a34dc60cc5e30b0509461288eda925f24bc55a8eaf15de01242048b211d3e0e443e081091722035c699492f9c5e2a52440c59f16b91a5632a86c90cfd15860b483f281230234048839d124a0a6c382425184a216e41cb82291c4615845538b3d0ac62204495834f06d20d841b38ae116ee1a54589492b94ba274450c82eb078e) (q (ReplayFast.packedGroup 6 0x398a26bc0070122211c61e4031908e0d9c558803109ae264c4c18d370b46384226bc72b0fde38c440787431cae2f52251c5e91a6d00c622983c705d61f5c0188995132623444c1830d181234dc69a80ad0382178c37240318fde38c42d98eee8003024400388470ade01a41e387ef0ac62f9c48f89951326265c46889051a22260c472895f1a6e37742f185f919f61ccc3958e930c9a00dc4ce89ef000200c443888ff1412128c2a186e309ad19363f783c70e661c7c69b85f90bc637742b182eb19aa3d7c1cc8583015a0c44115822714ca1d0c3264a658ac6178c2c180ad0622070c0118a650c9b19343c64a65849e1cf43a58259118621d45338db314c933563f783c70e66158c69b85e31bba0bac20f841b083a33544e485830a7e02b418683110456089c3c687490e863a2a66ac41d0836107c2b183c705d6160c056830d0622008c113853f04561e343a18e5719a914fe03f853e9d271fbc1a58f4508363d7a67dc2eb13c229a454783910b0602b41e1830d062221d41a7822b0446072c4a98ae917021ce43e18ce90fbe1ba45c5491f923e28242cf8a10923f1fbc7188f451026107420f880f0ac6211c22987cd187a34043a487431cae33ec74589871302262c46888e3126e295420e841f0ade0f1c3f7890110f222fc48f8e930bf63a6409ec04d05d604f409a83111d630e740e182589d2721e448f856f03223a4c74cc6510a8616da749c5e30bf2160c4e480ad07862fca745ce570fbe34dc6ee85f90e661cac4e48f050dd22d4272bc7c10f862b9267dc7ef1c623d144238c3d101e1d0c66ac7df0b3e3b3c65cc72b1655318e4ea86e913b130f65ab859f1661306669b8ddd0bf21cdc4364be78ac601a41e382eb06ce2f9c4ca899311a2260c6314c17815a30625f3c09100d2001c42385a30fde38c456e87ef101e2ac43a1872b0f860dec5eac5b30fbe3b3c5954ab18b662cc2507ce8b154101a6034892f953e0b2e2cf8aa280d30244003806905963a645a442cb8fde0bac4218841059624bc531840f077e0d84163845911ea23cc47888d111ca308c1868d8709420e6c409881118ca04dc0e1816b0c3a1d2c3a08a1514b23cac5e8492f8fde0bac5a28b67145227845348b1b141e18742a885e5081e0efc4c9892511ca248c329839904aa17041278b9309b21c62165c5b9125e26544c9899b11ca21941658bb514c517ce5e888730be6228c54842cb91a21fbc1758b451452278458d840f077e0d8479d8459061a361c1cd839909420af404681c305963cf2497c5b90fde0bac4978ab10c4a1884587840f077e0d84163881108b21d2c3a088f511e6234447284a1061a361c1cd8399011a04dc0e18c0a95631fbc409840f14c73c2c586492f8fde2c6c2078c7716ad1c2618082ff12ed01a603487091dc121fe1b3892f09422fca384c56f0122001c42188410e1221fc4ca8993133623444328ab114c62ed62078b77877e3b4a558c8e50fde0bac5b38a2913c22c6c20783bf06c2116c22c830d1b0e0e6c1cc84a1031a0af404681c3017a222445e88511dfa096243fc7ef1562103c43f4ab1800e0244531c84314932c3c520c59f1615283e3f78b67187a2c6a4dac40f10251c26003809110861c244cd88651cae287a384c3671082210c38487ef05d6204c4088c650c3a189450a8a5916222d9c1df8e5715621d2c47a887311a22274497830d015e0462384c8430ccb103c50f40699dc219942b185b9012215bc3f782eb000e210c420860500d220444ca89971cb223444af8b1b1482160c05689b5149101a630280070122210442185630b7215bc3f782eb072e1cf43848069132a39644688ad7069e298a034c5630c0a362440986170bb2333c2c185810a16123463680cb018201a4096807300d639d46c547098b7215bc3f783970e1239645074a2d9c6e177a384c7c30c0a158c4098c770c2e176466785830b0231b406580c1091a0dfc096897f02f205dc3844a1f8b662c2a507ca1f1635199604880070cca26544cb88d112be28b4770840f0ac60bac42188410c0a38e458d8a410b0602b450789b5936a33ec18849b5844e1e342a18b0a87870bac1e189b4941f26fc39e8741141d28b600380910cca26544688a2d1dc129063718b0a943f1f0c4df86050ac61cf43a08a1e945719bc3de871306020bfc27b8a2a941f1d0c58c8cd5162d1996207841b0fde0e5c3328621161e210c5ad46658ac6203c39e8a0f0c0a2c7c57688470f862e7468087430cc9283e407873d0ac636245078b1f089621043e18b1b1a02287e3a18b19162e19bc65c87bd06020bfc60b8976941f1cf42b1884710862e745768d010e861f0c332cb971e4a2e3a264cbd50bb102460488379941e2dda048c4c9176a2a9c1b480910cca287a048c7ef01220de2332c56f06d21fbc2dc85631256107c33246e198ee2a8a264c00709922654468886114822de45538b7706d21f3c36086db0da21b845b78b7116ea199c4228be69d1f1a3c4cf87189d07267c3454e718ad60c043de4a4194823d322d8c5eb0b61137e5f9886d17a221443a484df0a45397638e8b949caf103c5b4c3bf1c0529067588e5709922654430899b10ca234400383690f9e1684370836914822da41df8ef69cb31fbc1b08ec6899313245db8b769ca30bfc717c6770f79375e63685829bab0bfc5fe45b18222) (ReplayFast.packedGroup 6 0x14fc43a8aad15521d24465866905921ef43c6830105fe38343608688800b158c55789af101e340439e8743155a28ac555400180d20f1c04887ef05d6001c0008005009600c4423807f0bea34dc4c088e318460e6c4098c7718ca20440b581c880ff1fbc0258b0d06c23b1c6f840318fde012c1e3803100fe18943118621032217d469b8981184620440e4ca1114aa0bac4c088e307320a741cd898711a21934033887317a2230c44e8f4f0aaa154c08c81c31e8506460188def00ff0f1c3f782eb102626544c9899911a2260c47289370c9a34dc6ee839b07320f2403f85f90bea03fc1278871168a223438f872b16862cfc3348be50e3213bc05c81c11ec102e6256868e80631fbc02583c705d602e440980310bea014409ecbcd1a6d00c61b380310fde0bac7ae804b138a28347ad40b986ce00c41758f5d078e26544c988d11306239432680511812128469b839b07322d140e185f90e3e21d41f988c31d910016207800514c501461b384e2800b211c002862100a22ce452a8a110c422d5c17583c71a6e261c468898111c626244af880d027a064439982eb1a6e260447187ef078e107c05c86231202226430e80b302320e744c388d10c9a3d2c0d58573121d0646188822b044e191c2d5878d166104f617583c70c9a18743f78c09061a128479984d680a317d459c404d979a0c32018c5af14a1001620d83c700623d14112898b126e01fc00285e910de1fbc4c08c23101e0bac4c388d10c9a262c49b88f911c6103c20e841f0f9a01342a885ab0b62243c2e085f30c8a121c38380511ce62402026c7ef101e2344207841d083e0bac5a28d010e921392002c86f044a262c49b807f0fde2604611880f11c6261c48e88d1116e103c20e841b083e0f1c175813d009a01440e483c3090a001405985970b561584480885d10fa064444c891310d622c43288119003e15141ce874305861e1c1298201045d15863a48b56800b103c20e841f168a1d243a1890110ba064444589030ca202f42a18b390ab60012242c41d083e17d45a287490e86240442e888b120602f459c855b0b3e001209ec225131624dc03f87ef1302308c40782eb078e261c468864d11c6158409e8785009e02e418881c3039616ac24286451201121648b88fd0aa6243c24285768f0b1fbc40782eb078e2344326840f083a107c2d585f38c8a17cc598413d8fde203c175864d081e107420f8b451a021d244808873117e228c548813d0f0a19422b0c5fb0ac121be50685ab141101fe52885f500fd19163a48b308ac317e42fa8e630e922d12112c41d0836107c3f78d371bba17e42fa85e9138a29445068adb168a1f0c399872b0a7e398c59f8749101e26544cb8d1110de257c32187df0f1a1ba45918225168212fc352403188360f1c3f782eb06ce00c44c3898111a2308c50b830d101e02dc56d8b45167e1f0c1bd874316821ba43ef40318fde0bac1b38f5d083a0f1c69b85f90bea17a44e28a51141a2d1438f87331cc621d43a488c3101e26544c988d111ca30242b08eb0800301a41e387f701221fbc17580070ade000442480310c3a18943108ee50cca19144608f2d1ebe261c4c088d111c60c34762839a91830d8458746458fde0d9c3228f5e8ccb158c73546458fde0bac1b38f5d0c3a0f1c4c3898d11a221943268229149628147ad40318ade0f1c3f782eb006219140258813132a264c72c88d113062c4469b85630bc63d7c2c1834b069e02b456b83110f86072c3ef86f3162919161e387ef05d6107c20e840f1c7226f45258a0514fa1f0c1bf87df0d821bcc3768b15162e2c2c0e586550b6e21e460c8987128a2344487867f06221274056854d0b0916de3aa84bf1aca3232018c56f0fde0d9c332804b1026264c72c89831622158c7af4001812201a400380011cd61884312861d108e0f1c3f782eb0ac616dc46080310c8a0d3c6098f2d130e260446888dd11c60c34196839b011a039c6258d328c8b188431186250c3a0f1c3f782eb1e8a295450886451a6e261c4c088d111c6308c1cd839910221d2c3a0806710e6230c44e89050232013409b825903860c42482c003011a0f0c12c46458c42190c5088a550c4618941e387ef05d6178c2fc85fb0c8a160c0568905102226544cb88d112be0c3418882270f1924163a5874317a2395c3ef87330e56318c5f948c18c420e5c203841b1e8a2d5c38f872b0ac62b745aa8b510f8619a43de830105fe25fc7068a1b17c91b963958a888c9b008401183108c871b043678e570fbd16de312861d108e0f1c3f782eb06ce3d7401885b71826261c4c088d111c60c3460484a107360e6405781c3023222744608c2310221d2c3a082588b6f0d9c3f782eb1eba0f1c3218d37130e260446888e3182a0c3460484a1038616dc2d98a088b6f188430e87ef14aa3d2a26bc1c31e9500c63108b56800301a400080311326260c3728d36806301a40008031006e00cc50a85e9142234dc2ab8987123a1652018c4d70fde203c3a48813083a107c680809100d20004003803108a615bc1e387cd05d619344c389811316234447188f9126e1b9447f807f09cb21cc4808921117e2424272813d0321139632885430a8216dc2ab890f0b82121c272407f80fe01ec32848ff964e167c5a646e58bd22c9c2cf8e108c9b1fbc69b8ddd0bf217a439989cd14b2))))) (q (q (q (ReplayFast.packedGroup 6 0x18c60a58404816f1f0c3e08b5d0faa1f4c3d8834b016e2ad43168b9115de0ba44018689077a2e1c18586c911a612243188cde816f1f0c5778b5d0fa61ed43d9834b071e0e4c05b8b208c5b07040e58646816f0ba41848a7313da2a5406f80b70c9a2c2437088db065a101c316859d16951b8654a80b7119e341a326c2e908120efc196891911b5191e3468b868c871ecc54a80b716ba1f0c57780df05d20c243e08b9106962e9432188cd0b3a2f6c5a5832f065a161470581f9080e31b455a838f0c8a2c842048b088c8b1ed41da83bb05121012321c7c315de0ba43ea87b106960c3c18681c1079e1a345908b87071e072c55a463189822cda316c5850b0231b46d58601876a0a241dd40b7815a02dc2c28b4a8bff0f0475445fd8f560c2a2fdc43d076517e608d87f515f517ce3f485bf82362bea2dbca5f0022003c4b545778cde3c622b9c37706811586338867312c91556106837d0491127e05782ef061902d61e7836311a22514189830b016a02bc3d582ed0cfe1cd439b849f17c1154e4238e528a7b160c2c2815918b1148e72f88368a4319745f645198022004c01d44e58c5a3232271c7590d6d137e014802d0b11135e5b0862916a112f616e879e84ef068c13b8258834b06940e744b991d22632250c71d16a912161f98b548863203c68087431711107638e8aac87e71c745a843c3839608c2166c02b005a1a3a164c87910d2007a161c9fb16c109d63e086ed0fbd094e1b5889e84670bfc649422f846608c413d82cc8123024476a422b8b3e2b02113c36b031e117a112c1f91cd107ce33081f30d41070e24681ab8a1612ba07dcc6d0b0d02ce20780fa8123001476d40658c0a1602028c10f073900c604580e6800f158c3028582800b0bac00387ef0122000450c89d114ba2a9c0028b79078e00c44238b13081e0d840328b3d0166204c63288111ea601440d589871302263446888e310ca3ccc1cd845b02d625e40c941ab8fde103c4e88a5d016620441b08a191a6e17b429089fb18122dbc0e086f3126502ce1b083c705d626544c9899b11a2260c47288651e6634dc1cd845b0bda17f40af83f280cb0d8420787ef0ade0194332822680cb15bc1b0840f14ba27443f7881318be26544c98b6f11a2260c60484a1125a07040e185b90a3100c60008007012200145bc8aa70fde21245ba803100ca02cc408874116e61d0c5b8866f0e7a1cac5b787151e263a0a028c3c705d60d9c02888cd185e238c4c6839b1a6e05ac2f68f4881672cf41e38a5d13a20bac4ca899311a2260c4728d3707360e641e485ed0bfa17fc38f872b049e2d7c42d887516e62dbc44e88c30cd22f9438c84ef0172070418880b30aea04644878063032306ac38240658fde019430b866504560d2c1b3834f150e2b843e187df1cd608944c08c2303222042112c3971a6e178c112858308620304065812d199d08ae03286650ade1fbc113c92b0b7239aa111c8d1061901962b783c714ba274450c87ef05d6204c4ca899311a2260c4728d3707920e6c1cc87310e3e1cac09d860110e221d40298b7316de21b408a85bd111a230c4858669121e06ac12c885100ca197c5b886e90d16070460483671a9500c6018800101630db45a74031800e024400080051092106c570837b0f8610745ba8b79078e2a9c52e8a190fde00c440682271a6e261c4c088d11a22238c32187df1cd62d3c39985b90c6224040588069117e274450c82eb0dd22ca45b884c10d3e1a9432f86610cba088c4298259062202341ce40b18e66107c1e38a5d13a22864175872b061a30245b781c30dd22ca45b8822b09821a7c35280b10cbe3be2115c41d083e1fbc4808e630e423caa113c41b15c21f0c20383970bc6089c5438e6b044b1c7c3958b73044a2dba113cb290393169c5a74031812215bc0038001000a212420d8ae106f61f0c20e840716ea2de41e38aa714ba274450c87ef05d60e5c01889951326265c468898311ca34dc2f187310e661c7c3958b7316de2ca437181c9150e1f7c78986e916e208945af85f1169e398c43684bd0a7a16dc45e85230cc216fc13a42258cd2158c2c185810f7a030417f8e0c8393107420f83c705d60d9c43f8dd918120c34480860110e2070c057853d10ae12e426f4031883600c457041919e2601a63958b6e80631f0c3f7880f0e562dbc78987de800b2a9c52e8a190fde0bac1cb884310822c4c5ba840f077e0d846d788f511e623c446888e5184612846c3839b0732204c6328811038605ac14e8bd10e822792000c001141e000403487f701221fbc0038397000a012c0188aaf108e0ff43708847153a2a942b1856f135e28fc1e387ef05d626544c98ec711a2260c472834b06c60d3469b839b073229d454c85e3021e093c3e185830b021f7c05680cb0f2a0c440e0829100c201fe28585de80631fbc02586e1154a158c4d68a3d078e0bac4ca899311a2260c4728d371bba0e6c1cc83c90bc617e438f872b021e093c438885b155a2aa4454889d0cd21c5466785df0a6200c408c8003011a073c188403182ba1902002c091000201a43f780070836103c54c8a9d0f860dec4238aaf1e3a1f7c0028d371302308c407874315561ba43958aa8800b2abc20d8a99081e107420f840713ee26b451e87ef072e17e42fd85e9154a158c002899712be1ccc38f872b1cc6) (ReplayFast.packedGroup 6 0xc2c195822112130f3c22c4903820a03d470f817d105d24061e68f30917b0d342048cd290a70ed449c483982e203d22d4c5a912fd108e4e9800d00160024211481d80120034005897f0b46274a2d6c6f907290006006800b001200042d689e7103a220c4b6481d8016002400687f70da2203626f897c8dab1ff41de805689bf0154016802900b2161426f85630c251b460068009001622f44b146cb8f621f622dac2170d7d11c6016802b0d821b444f7442388e2350206ec42301ba0cb22d6c9d3001a002c0048da4871b3ca44b24353805a00a430282cd8ac6161a02bc61d0fda204c2e28407021e0ed2000c9b700ae26ec16685ad0b6a26ac006800b001225a44b68903001600240068a0f12c20d4c4f6841b05e200a4013897d13a600041c6890913da1fbc46e89951c6219946cc45b5801a002c0048a1512d116b6004800b001a274c2d685a312fd16b64d58029004e00241c8810d0212065407a42cd80ae27b44dd87ef136e106c006800b0012274c1668961009624c42388d371302308c63b897e88e3003400580090bea24b42b1897c859b21fc014800d001600240158901064625a41c185b512ad015e4db887f00ae00a4006800b001200ac16689e5107225b42388407104610bc21a8437104e09b403b85ad136617561918463064916b6004800d001618dc49889cb0aae3504297853313761fa430b8853078e16b438b89648b5b0bc44d289a1003a3b9c46e890f0656194c32e81f10d7e276a238c0090016003441c896d13ca0b344db887f00aa27d44b48a0d12f220fc36a801b12c21b2c3e78973130616b449c8471126239546a087e71a160ed2238c9e50012002c006883912da26dc16689f512d228344bc881d107e006c36a89610d961f3c4b989830b5a24e4406887f0052009c2ea89cb1c3e0ed42d4847508e22672406c87f001a002c004871f12ca326440649798012002c00682cd13ea25a441687b312f128562d489ca940b238419749f58f7e20f4416483980120034005892b139620e43df89d30b463a7c4d549e5859a27940058009001a27d450287bf12d225e64bc89ca940b279441549f78e3e006a4fac7b31055214e1a58353069e279c4d787bf0fb6313442989d693cb002c004800d107a24aa2d6c9d3001a002c00485ad1a6e25f42f18d410ac6362236ac87f005200ac191847106490b364f282cc8d971b04016802b0daa1b2c66149ef9982276a4f2c00b001a00244f2892a92f300b4014800d001600242cd897893cb10dc006800b00121efc41e882f02fe05d44e989cb13ca168c4ab49e58052009c4efc3910205240643f8029005627da454cd0b06490b364db89ef0ed20ac43b9877711520b342a6800d001600245028900859b277c4fa82cd0f6228544f2800d0012002c49f801b005a00ac34886c1142e1b0432e8a0d0f9e24344b84a1793ce31344de893a915327bc3b989df001a002400587691151285643f800d001600243f287f312da285449c4a05801a002c004854f12fd27be4db800b00ee1d9c29b87750ee208744f7800d0016002400d893f13be1cf44fa8a04942b10bc1f083b2941f21fc014802b07e20c92506c87f06960d4c71489b2940b19740168027001a002c004802b0d221b0438f896d0d1e200c3d883e107e220bc4dd8961080e11942318243127607e41a786a10d8a39a24fbc38506452796006800b00120bc44f2842f127127d64ef800d0016002400d88390e3e25b24f7c0770ee2277c006800b00121d9c45449e590fe0034005800905e20ba449c89b3138b0f6c1d949bd8e7e197461f440d881a3cea07ec0fd08b504fe22f813f08b1267608189aa92f316144be493384d21c52496c00d001600242f185f51b1225f2495cde512d124864ab891f81be25fa07ec18501ae00a401380fd020a26aa48cc4150655244e3f78d4692171f8c6684909865a035c0844905830205ec1db47358e421cd40cc49038b3625fa480cd9912f923f635a86bb0eca085a465c3930fb9230616389f4917f130469348bd8b32272a458c10d021205c40cc48a993ae1c7400d487f93961eec6cc885d13a521be3da8869885e20f4417485d8b2e271a429c00d0016002437c88378e56006a406c72b13ad1f363dd819902de1c842ed4787908620023c2c52f0bbd1cd60b9882e8e4305d40cc47078f6a1f72382c1f90cbe0cbc07088568dc30e2c323c0cd0641131e26284c717a518c61fb83f900c10b26401880107ee0fe45f540b78f821f0c5ae87d50fa60d2c05b86310c5a2a541c982c90c8e2cda326c80310021a2c0ac8cae8c8f16645a542c997222bbc55a81f9093a0ba453989ed19b62db42ab82c9170e3b5c5cc8b370cba1fc426086d3124a252c351462d8c5a2d72321c8e10f5d18c65ae86430f62191c5c387d50d1607045d287c315de0ba418487c117221ed41a5839307222ad44cf8b2103f20f3c18588cd17b60cac203840916120eec1d9828f0c61191e1a587c30f822d7405b849d05920e4c321ca950c5b169c59b42c99722195433d8aef05d229c451a8ab503f2072c36486951282251c5fd8bdb1176337c350832f046213042638ddb01c6037c16440b78f862bbc17487c117221f543e987b1069602dc5d2864307260e4455a8b2103f218b41e7830b11a6218c2448689170e1954364872b045a1a845cf82bb1be9)) (q (ReplayFast.packedGroup 6 0x3341c38322979313345e44db18f8a1ef26d7c41513dd36ae0db82169b4f28144a84da58dd2378a6ccc8471d9936263df883d1d3d35960d781e89abf08141a04ced881233b26acc42f1059352e174832e91670cbc45982309a8f0ba46f54d419d3e25d40684d35802e0342457cd291021080645782009a171f0c6454d078caa1a822b9c2f50ae533ee3968879027e1cba66ac355082a195436481f90d42254424488e1132e356448c4cbd8c3a32f2258c4930961334e4208800999b1be46144cc9879e330e174830c99831dfc38a4cbf92f23282657c37f0fbd0b2615f82c8992b0d0c744833e99271f1c64a4c838dd21f6a632cc0d089d318e2b487bc8b8715ac2e14c5f8fc6203a62cc41517ed312e27b85d8987b0b1c230448f891e1ef260cc323013226da609c12b0771301624489971afd2fbe24884b297db04ac2ef4beb892212ba5f3c92511b62fda26fc5571cfe137a5f0c0a518092f562b187bc979b0434085809901e91af63d886bc95631f243de4a91819a160a539c2f705ea2b5c1e08ad48db71f1436d41ab979606aa532cad5161235ac58041a1868a06841a14a5f82ae152400b80d2948b0bdc18f83e587c60f940304a3f86060c144b74a3b8de230a251ac7b5076a0eec0ac828900c128ae1c4838b0089288e4948998943719b43474a178ad615a44b7455d8aba3c2250ac2f70c8d283e1f4880292ab2b9c38f8ae88e7320f46274299948a0044007801312dd05964088c6502ca0a645e8405380a6255439c4a0d8cfa17f23c2c5630f0a333a4faca3b0022004c007895693df0ba41a6832a93db1cfc56549e796ae2bdc5bb8b0e93cb0894195832d03f2037c54549e3952e2b2455b8acd15763aa455c422596a6089457b42c9858a2fd2000c0010591148e00085228c6300043184519800214621fac00107e91936000864c8a7b000429e49d780023cba4e9c0011905272e0008cc880db0004036406b800201aa01dc001007501be000806e807b000401e403f800200fa4e3c001144526fe0008daa936f00046d349b3800233324d7c001197d26ae0008bee90ab000442a4061800201824bdc159029a0eda4b4c7ed0c52203a498c96b12fe167c4b149218a1613e248fc28d05c5240e0008e249153052c096487f84e60a4242ec28704d920360a7847c8edf053409746d18702357a238c66f0f8a1afa150c321064a0e240f4400d83ee0a84350400b86fa002637c87e080031b44004800d001600044be40278b4a25fa000c00d001600246f289cb004e00044f3413d827a3022013c00d001600246f2847113cd000600089d30b4626ac1bf80268e6b19bc3b789328db71dac41645a982ee03ba2d0c5e319a1155610c82b51b6101563a68d6280530aec22c402780aa00a401388b089bf1fb4314881288e3000475d884309bd108e3788554871b176414fc5370e250a5e3b88637106505960b181651025069e419878f105d0686159821881fb25243c640778f860dec6154059930623ca015c29f005500b60d381a1061500ae14b8458803b022c5f040018012002c006801d136626dc00082f1127200ac4b68423005900ae43f802900560f9c192402d801a002c00487f7101a274c004800d0016168400e89b310fe00a4015802d130e218423889e70b520c8a016c0010f4e00744d9887f005200ac4544001803a26cc00089bf136e21fc02a802d005200340058059001200ac07e84070812105449c89ed064a0ef41f3896d09be185421186db0ffa01dc3f2838d13ad1b6e00e89b30012003400589b7000226fc07e8409127221fc014802b064a0f9c26f89c713a60c8c2d0898710c211c44f385a9871616bc4ab4077877a21fc006800b00121ff439587250fce278c4b289310eb616a431c863700ee267413485d70e2d16a641987b10f661c541d485da81fb03f42d0c01d136621fc1a58e2881fb00744d98001137e21fc014800d0016002401580fd11ba238447a897b08e2279c191832507160ef44ab845b031e274a238c87f005200ac00e89b30646003400580090f9e11c44d783870b52255a07ec9b7001a002c004832d01fa23d443085a112d200744d9887f00520034005800900560c8c39a89ab070e24ec3e784718db611c44eb4735936e00340058009123d16864db832d003a26cc43f8029001a002c004802b06460e2c49043538bda1f9c3fe40fd936e0cb400e89b3000226fc43f802900560c941de80fc803b00044df89b70b4227b420a801d06a6266c432873486a726dc4e58001137e16844f689d3001a002c0048ca30fc61fb41a9896c803b272c4e985a113da00044df89b7082a0ba41a6800d0016002446e801d132a25b465187ed06a724c41a9885c90a70b1c40ec5430f191cd64db881d13560ba400089bf069a01540148027065a035c39a810484f70f2c185827b08b11cd60c2819902e605bc42945a18012003400586d112fa272c4e987350b4225a239ac81d1356000402a8029004e00243df84df106a1cd448149db906a200a429c001137e26dc1a6887f001a002c004845b117a0ef442949a584d20eea4d0c8f31306334200ec7e3079e26944d0801d11b623744c188cf11ea2654485830b1212116c409881118ca0a042838141053205945fa49bb856e113a4cec269087e0eea4bcc3cf082a0ba41a68995133624b646888dd10ca) (q (ReplayFast.packedGroup 6 0x50c144826e9fbb2c0438f8b029fb700f41a44fd985fe01aa7ebc66b0d113f5624885809fa71c7c5c74fd1888611140094fcf8b0a382c0684fcd8bc616026e3cb491b8e2cfa7c1cb571f062d427e2c3cf08b53f067e08fc49f9710a41da4fc985ba393c23e4fc789b217027e2c1810a6e0adc7e1c00f0026259a7e0c53703020adc0084fbf8e3a2e1a7dec71f15593eee3928b7c9f7313dc7b04fb793ee25927dac013001e00444bf4fb391720e6c331c5e30cc53e7e1e082291f3e23ca171c24b04920a2c1714fb18ee220ca7d7c725165d3eb60ee83229f433e845aa4fab842a110c1a04fa983ca1a3a6efc43d106531c6638865093e706dc0d88246914b366c41687670a310fbe0cd829084ff1e54148422187de0fb4030416582ca176a0ffc563199e05962ec812309de0182015c3cf00561164185827b044207fc45281ce803b1f8c20a86990cbe00720a0c3cf0fc623d44c389951212116c668827f02ca05044f94c6788b2319c185436f87d2377a1afc35f14fa0d6453c435f86de0d7c56b4fa78fe61fc457c4fa5900620047d1c60d0c6100761e7834d05d220444ca89931336234446e898310ca0cac1968cd104f60c3401681450a0e00727d0c71f16ad355e3a68d5719d13e7e4c18c209f3b0b1c1134f9b83aa0c7a62ac9fb0caa31527ccc84307e93e5e2d98b249f2b1c945a84f938e562d42133c26700213e46403846910013e3e3bb882c93a7084c10286fc87f33e3c1fb83f913a53e3e3dd83250af6201a7c6c71f16a93e2e1ef83dd00c115e63db868f095615e47c4c8071f0f0fac7c2c3e900c1137626e8bf493a71edc4e94f838e562d6a7c0c7b70e293dfe40183e9137d3df63928b54949f1adc52786ba9ef71ecc3db8775106614cc35f4f7988520d027bbc12f00c205e41f48f7584be0eca703c82d105e0ac429b800e984316e47038c209a7703042c14a2b9a7628aa51acd3b1469291669d8a44800334ec00045239a76148a318cd3b0c610fd669d83f48c9b34ec326453d9a7614f24e9cd3b13a5272e69d89ca802334ec008400f9a76003a009cd3b002526fe69d89be936734ec4d949ab9a7626aa022cd3b0089011e69d80468a2b34ec28a40619a7601823b7c3b9076605e43b74f739a76181c30180609ee303340a881530c8e1eec2c14e83819a3a0a7b7c363093d270e69d801313853db64168e7306913dae2cd8b5c9ed32e7c20a8b1a9ecb2b840fc8b709a4f349c362832c87cb34ec1f24e839a76191c1918523051e05642004de19a76004c7b24bfb8bea2a9a351cd3b0f920d1435d8e830d6d147e0f1832288af1c7c5c443d9829a3bca13ec43f07660ac4419414383023782006c34f03f21b2432a81cb0cfe25044a38bfb17b622ec6178d070d460cac197800d045a0c2c187851f02da09f422b814310f20f6270ec7b50f721aec70e82b5042d3d9e30185de902f105440b4f639ec62e943f38b6c9ec71f8c3f68b6a9ec31c6438982b104d93d7e69d8011001e004c49c4f598e263d6438b4f5d8f6220943894f5b8eb61c4c38b882d1eb319dc157826c935f34ec42189ae9be71f046f94f578b3e2b126bbc7bf1aed3d4e0fc86d30d4500261c78847001130963dc87b702fe30927a7c52d092613e27a6c7c10de21ada7a5c01701dd3d263bb88329de705dc7794f4584c61c52796cf2d15993d0e3a68aca9e5b3cb456348ad87820d4a452c8ad11493cf6222844301c93cee38e8ac69e731c7c5654f358ece20aa799c52504a13cc620d82f106653cbe0c4853e9e5b1cac5684f2b994e26d2792c74d19a93c8e1bd83409e431c945654f1d95720bc455b4f198a1a13ea670c34d19c13c4e58d8f118e562c52785cafd03962a6a784c34d06c22a62782cabb15720f044f14efd82fa111a77cc5e10bb205340964ef796061cac57e4ef3814204b2777c357081208a228ccd3b001e14622f6c6550bd927b656689ed159117b634f86c90d862aba07fc0ff167a17b45af4ee584ca0eca76bcf411a4d3b4e10483409d9b05542024ec986fa0eec0da82189d8f0abc38a4ec582fe39ca75ec4431d2d3ac621b8441163e0efc5834e998ee220aa74bc77310593a4e15b877c9d1734ec0088013001e25b2744c7131c313a0e0be85149cf720ec3958b569ce70ad44eb4e6f8b5e2a0a731cb511cc62d6a4ebcd3b13ad398e392872b16aa1d6c5ab4e0d9c1a2e124dec6cf1379316610f84c6800b0c24002477b86ae316235ecd3b0292018235cc6bd0d711de63bc80750ef5131e4058090806f00dc26343c98fd20f22025c7e900950016405800497671fac5d94e59872e39ba63dc7ef18f526d63f789b48b631fd42d84e458a6e3912678c65d19e1392e36688be89cb1fb42724e318ce6392a6bec7ef1c6117ee33b8d7c88e31dac238427985fa17ea05bc7bf016d064613c81909caf19ac73d44b18a5a12c242ec1af10b9158633785609cab1c7c5c54e538e562e2a714cd3b0022003c009893e9c4b1cac5574e119a760044007801312ed383674b8b968b5302842d44df59a76003c0098011138d31be69d8c6e93af00444eb49b7802a07744db4df1879e348e1a68d229bdf0c0c3de423580820dac11a4d018c4234026f5c7c705fa10f41a04c1985ea26dc60c8015034137963798c0e9bc71f8c65146978d2e35fa6edc3c1118137663118c8c9b67) (ReplayFast.packedGroup 6 0x412c80c8ff30746201c2b180d51b16176430b905b002210e421f842b080e1b045d0835f15221b045d086b10c2e3b045d28b1f15da204c1ac8d4e9d832e8435886171c6a204c4ca8baf10c22eb43e7435f8d620d7a724c99510c20d72630c583019a3b043588e4906bf29bc630835ea097035480c905b2096004282dc18102f2333a82cc2c7162929b676e82528cff2e844258a6d102619fc4ca504ba096413e33b84daa09701c480c8563002a412c7f9501981aa006482790190cda1a1c8058011025206042ee8d8b09de12b2805c3030566099613281be9cbb10fc220801086bf0d7c3e74b9b900e0e8c2ef4b83a01639bc2cd8b9b1cba2e0a82acaa916fa2dfc57180551a2635aa4e9c9d317151ac63589054a09f035482750579c461fbc5834ec7902620443f287432051136e15b8ec686d32ad45d18ad306d22ad45c88ba309b62bba829cba520a62e1a82ad01d1749414e3958b9e9697308c4098b4aa09f006417284ad0cda1a1c02e850b209e41460c081790bb9413e00a801118de04b415785df0f7606fa826c44508860042825d0450b0541260029047960e2bf43928b00a08b052409650438dee4106048903f95e62ede57b859f15f50de65db83788477024458340d581aa08ec03980150f0a04b40a48f4689cf0bac64841b78f8a1afc0db87bc81ab006406a84e7095940f638f8b18a0733e345ad4cf38cba1a82201cb7115fe2c5c5648b6915150cee38f8b7284e33d9455340d5a0321a1c336823b00ea01cc00c801519e6114422682ff174e02e41bd805d00be04b42ee85370e2609c40df833b0f0e017437b8049002a100c18f80d502124046048900795e62bdc518c5a714f526de57b854f15e9119e51885dc8807100c233810b136d33ce11d80730032005416c8a31825a0174256433da0222cfa16cc6370bb908ee03a83030476401c3c28563075e0b6433686870dea1b9c19e42d9a00e1e141d188070ac608ec00c8407093a1b0451886ed095e017c285850f0bf60b642ec861719e60704537901d2072212c33fc9451a2219fc81a4cf38ac6176437685370c2e17ec37c87850746201c1818397080e1b0467984290a9640ee00686b114de40dc81cc995102540de4a28d11206640d2679c6ed10961be403a84070d8202143cf87d7063e29bc80e8813132a2514688903520662cd45ad8b9719e62e3a819c84b206540d65bf8b5116fa2cac2608cf0a06719fc3928acb03962ab2518d0070f0a0e8c4038a310a5e17ec818cbb717410d761ae87cea03b1f8c3f58b9687070e0c3234a319462401a5d0cb9517061c945d0500996fe1d345be5007847600645d386f305c93dae5d18b4b9ed62d2a537ce3517490b6631b900684770c0c03a82d904761e142b183af0d6629bc33686870dee40743de4a6f84761e141d1880714de14bc8044d5783f2355a7cdc3891f3540be5a88b7d1c962caa537c23b1463158c00c85d909ce12ba006cb85146229bc5c78ab315da2b44174800ca05b2e945ad862116f140ae3959015a02a2d42814cb710c422d4a3f2cb9f16ae18845ba46b38ce6182211dc2d90476006400a90190d0e1bdc25686b3009201743f288831912200439080d50fae04342ce50278d4a2cbc2608b549a032e4458b8b7116a62aac5c48a8b1a023b747ce47e58dee012400a87e50b3940965cf8b8b1aae2e4a811cb3516b6169c54950219c822a3280fcb8b09822cc280ec7c32037086c0df501980320b9280bcb7f16fa404e3f58d5693a71c745c4484b9b1a2dfc32e8b7c8fcb01d403987e5089e387c2a5839101aa04223f2c42910923aba19ec1bf04360cf43de46b18fc61f945cc42d984760c0c039884b0cda1a1c5d387850ac612ac1d783a302461ef40df80610d62274c7fe829105b21bf2359c6870cda08ec1818019095a1acc28585fb0bba1de41d786af037d212e42587850746405c27a9012a02f212c3c283a3100e4022425c23b07fe17ec706880710020f8442550158c422dba809c8071c1940462fa8b6ea01f2fa45b7500b967e2d0c38e8b449cdf2d44250c4a116ad3866546871d151108ee1818075003210f431b8e1904761efc737866d0d0e1ba437b87bd0436158c0df84ad075e142c2ee4e6f8c6e386411d87bf060639bc2b185d90f7a139c5f54e6f8c6e3864805459d9cde1674806ca810b462cf22cec5970b3a2a1a737cb4f1cde2ce270ccdb109ce3e226d8c5dd0746201a11dc3031c3219b43438ba70f0a158c25583af0746048c6d886fd037e018411d82909e733ce456646b38d0e19b41818019095a142c28785dd0a720ebc26886b3037d402e1ff90098bf63832639c7c518e5386631b80191c32401e2ec856305c9386627a8e0d9c32383279dcacd1e762b2a013c06f004e270a802c71f1d15400e0918155077120de41b893ca003018427787129fff05f40bb83ba9ffb0acc2274ffb82ee028407a440380ba017c2014ff9821a37b40244ff783960d841184c4b8ad2312a7fac1f70e9e1a827e1c0111f853b5e32e8ed69fe7158c3c28d8b0bbd0a963cf8799054a0a1437a80849fe3098438c4fef8ed620ca7f6c7b906453fae0f186eb0d153fa60ef83269fcf1c745744f2f9e5e117a7f2c6670dd61ada752c1111d493f8e38f8ae69fc30acc10b4e5b9cb62bb27cacf9516a93f7e18082ff1261050e0bd82fd0776)))) (q (q (ReplayFast.packedGroup 6 0x145674339820625cc16c8081210210d421989730d0215c46018338844b2b741128aa28b372dd45b88b7315c22bac5534571a0c615342b4856b20da285c4b2893912fa0bc42b886f30dd21bdc00d8e29137a37822b8cfb50b36270a19cc97306b218dc0098293801e16dc7da859712f9040e4b982d90d0e1a040408103068e113403a904f1b160a4c40385df02964114096801706021ef419c9089000e36a4256429392e6040c2268081209e0aa415782d90d0e0a4c25484ab00da160c233c0c7018a0ff41b2c29100c10a4e4b98103089a01d46c58081209e0d1c3f982d90d0e101c36082930f861f2419c85df021e41148448f6b10120d945a3429388ce185c4b98103089a0acc1a382d90d0e101c36086bf0de61ba437b857104761fcc4ac8a2f0526204c59989950b32163c6888b2d19e22cba517c7f30526204c4ca899b123a2194599854f0b3228bc5858af3157a2ddc54f4b3395ee00145604571981a0ddc17a80d7063e0ef474d87f312b20a4c4098995132624744c187fd0ae228bc38f8b2f148f16645aa4a2f96ae407c2ca46bf88ce185c4b98103089a0acc15b80750fe60b6434084070d82291c83a86bf1ed62d1c409899510c21f3c1b2ca2f17520d945864a478206020416c868112e611348278d5b068d1bfe30b81470f9e2d2c4b8446792e6040c22680751b16020482785d8828f2e8c5ca8b3316b22e3402a84c11a2633c2081c97305b21a04040840708ce12a42b18ff3021e411437f88230c6e209c66d87bd20c60b9c053812d00da25dc4b68039007624e44b58147088e0f046ad833507363cf408188e513ea23cc70146ff8dfe1f1c1ac446792e60b6434386810102101c23388230c6e20a441388011b1631bc83a90630d7e2e9c37986f7148e1ef42ef82e7014e043c8228e3700ba052c05c8fd1060e0c9c1a5838b204640345fd9006a01b403459c4bfb97f640ee58c871f16352fee1e0839b11ce23a446e898d12aa22e44f28bfa948f15a42b58a019f6e25b24dccb0f16162c5c7258b1a92e701cc6c590509013418c7b58b470f9e25cc4b8886111ca308c40888091e863ff44dc8a01148e05045834ffd85d60efc1cd4b47968e2c145ca8b59171a2b3c175854f0cba39fc02a4c858476318479c80051fb931860488b08908b2e6438f8b9e90132c6402a8b1688cf020423386ff0ad215ac827806b088d1bfe2ed85d902f2362c33fc075088d119e16c8681010211143e383590ad215ac845846686b31ef42ed85d9014e422a16cc08105b2158c82d83591fe604ac1d18123075a201c84585d90cfe10bc1bc86ef8c82240c29b8529094a12440308465097a383233fc2d90ac60d640408ff30256422c2ec86170746201c1d68123075e0e5c82d8407093a4234847844f13763ff4154806d091612942488061052219fc78786ef0df6077c81d46ef83821ac436086f914de212c4098c8520a919fe0e086170d8219fc37786ff03be3cec42288088ddf185c36086ef18c119fe358867e98c331840f5508f887e41bc834508d887a4232834c01320d142362b183790f861ef42488902a117362c246806ea1130bd41914f0b9e162ae2843c56320e617727a1cf43159142062b19080a10b211c75d508386fa1f72840c583208a3fca83fc72520fb2cbc5b9907b8b662a3283ccafd162a2e1c5548b6f151229b653689b4a0ef1afc83ac48b099941ce8228582a0e32e5c3a68b8ea0d70aa43cf8e0ca0cb2cac5a885a715112ee61c383209737143c170435985b23fcc0bc90451e8d0b6616c83ff06b236c4400882301022ee42b48b9aa0bf07ac148504b9846204c08d90198fd63b065978d438b3e2d525dcc3ff175b41c42ef812b12050d661ac8e0c8b6b1bc43e085b497431f0c17e87bc963b20dc4b6435981020b641ac8ba7163a1ac41cb83ff20a24064203849d0d821be437682e5096a15a4009849100be177c2ec853703d20eb430b84650f3e0214214854b1d812e0e00982e4963b0ffc828906f20d52bae0fc852086b30b641ff8081080e0adc215843f055210e482785df0bb204ac1d183ad00da201c1ac4845908a2bac1a68b1c908b2eb45dc43598922406470686170d821e7c232880917422ea4586835915b520263588a6f1026265443087cf174111963e887bc85b30ffc82890190102417c16c904b089a41cc513906d0bb214dc2328787170511964228d4308ca2022825c3ff20a241bc51390650bb90b661ff905105b2412c839c3ff0bbe17742b490718ad6240a16cc3ff20de289c16c506f8c6e1764836c5690ad601ba16cc2d920d7004c00790699cc23a2a833c7251279289e009800f144e12ca3f9c7f30fde1fac58047f396121fcc5cc50659046200282fc3ff0102413c82f85dea08b026c82250639c862c1c3f98b96a0c30bc42a789bca0bf01c4825504994de02448248ab8a09f15a42b5806ca0970b9425a8017144d406628784b4a0170aa415b822108d2143c3cf40d580ba017c200408181aa406482d801120960d7c827808086bf19b4343900a8103412c06a901920b6004421f8ff30746201c2b18d8b0bb2185c181839708720aa415b8407093a0d7c359808120771b0481d86f91c19417658a83cf158d3b060068e35102641544ca89452065020635980190102353c7cd86fa9a9f1e7c28784ae81031f5c3e8808086bf) (q (ReplayFast.packedGroup 6 0x1904821897106ee4222231c0270a923dcc2bf86070f96051c0c085cb0d0e1a0441188270c6e0de437b87dd0092218421a846308d6004443f48618f7a0cd40c0872110c2111a422c8451fb91bd60368446828f009c0a380170ad21bd2422cd371e710b660ab81590649051e3e58687004e144c36085490afe181416c8c1906f21ba437b8147068e211482141478d0e051c37b8c84828f051c517497180e625c265fc373211130663e586f306f10b6601385490c0e1f2c2b1868103560b641bc87bf0f7a35742f08d8b0a6201d4415883d088d300e57b80df14f52fee5cb8b3516b62e3c7258b9c97df0adc41542d988861f1c16c45498a92009a422c4070baa211417c86fe97db06fc03642d985b2174c3de484585f617523e5c027108a1f2c0c085cd02061aac5e58ba98a6e004a256c07300e22ea417f86771cea12b43de4baf84c2004433b8dfc975305f40bc806b060202aa5d1c01116952e561df892a971b12e41cc4b83878e0f0455d4b59815601aa5a5ce8b001e20da5a3cafd11722c52422c027010218147b988450f9606041bc864100ea14a429b844d12e63832582c221064d2b3e15b8d92945f0d1c513c84918d126f60348b7892e7211c25e497180ea1142422c027010218143e5863717362112495cb0715da2c7c5c78b9d1d522aca430c7bd125638240518860925701b407a82f910c304141ca48458c6e20a4411818120d63a2c412c0130022003c73047cb8102158c01386ab002e1bd6246807e8d57009c28984ae8ba70bfc180806e85b306ac6c5800f00fd06ae03981791b16178205fc63119fd02060138513096901fe2f0814d02f204b2013c081017e06ac03f86810d0e136c01384a920b60b642e9852300de19022e9c2d90ac6136c2e181ff199e01bc13183a3075a1c541488c990f2212b6355877e85b3158c16c8829104e1c541d587bc85b3158c0ff8ccf04c60eb438a88251931009e16c8181035602fc03f868109b6148c2e9808110121f2c29b801312c612b401345d380fe1a040d580bf05b220a441387cb0e2a174c1d58c9885b306ac05f807f0d021a1c62582d909de02e21ffc3e5064901fe0d583ff0ac61bd440383e907d60e8c03f80608deb21141ff81ab0dea218405f80810d82416c29186170ac6101c0e187cb0bbe1cf429b8fc1075e004c74587e30e32258c329866f1c5220644ca8d11193a3ed2422c1ab0dea02fc414884490c306ac05f82b7108b070c3e547cf8fc632fa37ac3ff0ac6070c2ec43ff835602fc04083ff20a200b416c86f50f9614dc5c147cb8e261c5c3db83af0bbd1bd615b8bcb00d90b662ec85dd0f6e0ebc38c4027801e009a0d5c2d920b602fc0d5868109b6020425484a71c8a003c373c96312fe167c2db44ad8de6347216cc0bf03561a0426d8081095a0604722801305b112b605f81ab0d02020462582d886cb05e4035856b0bb50b6640482d9095906ae0d58081017e0d9482d85630dce003c83987848dcf020405f836520b6158c0e185df025a017402d8beb1ec1129e2b190730bb506ae05f82b70356040a1b2c3ff20a2040c1b2906d0bb2391429b8bef00be3d621b2c3ff144e004c2ef84b30f6e0b6602f8f6082070adc7338f58817f020416c868712e602fc1b286e71002201c1d183e907d60e7c1f08ff300c2142c253802d1b62177c01e803b10461ecc22783450fae040a373c08105b21a1c05f836512e61a0420386c10dce12a42b18ff30ae204ac1d689630f7a209c01386f30dd21bdc3e186fe8dcf020416c8687017e0d944b98681080e1b045d386f30dd21bdc0248809005a1b9c37a844f0a961bfc2b485710bbe387c1d68dd10f7a1f54084859c8dff25bc4b38965003624ec49f8aeb0dfb344c02a46f585fa1f0c3de856914011b9e016906f0da3004c7db8e8a8ae3170c84585d886cb01d415782a9209e362c01685df00da0e8c09184a706c9148e007852f0059040e404892b005b15ac5f6402b805a00aa05fc1031f2225cc84080be86bb088419cc2fb1a41051e17a83710a460c7a05fc339020625cc16c8687010228bc2288075209e362c05f86f30dd21bdc0a387b506ba177a0a3c14712e6114403a8d8b209e0e14582846912e90da65cb8aed171e35ac559435da08a17540a34359869e360a0a3d06307020d640a38ac086b336440028b01136e2b5457f8a9b137a2c0a0a3cacd15722adc5658abf152e418456440bf867225cc517845100ea362c040904f02060b6434384070d8202fc3da85d90bbe185c82285d506d2051c1ac86eb0f950d661ae8570828f418c4b88c2310260e0205fc339145e25cc22882b3056e01d483182d90102101c36083590c2e02fc56781471dd2204c4ca88610f9e2ebc5d48dbc870321145d243698c2e418c36086f50dce0da45a38e49102502fe04082d902060ce4517835912e6114403a8d8b05660adc56786ff209e0aa415986870dfa0e043688b05008e0884253806d05f602fc2ea46ff867225cc517845100ea362c040904f02060b6434384070d82402c582834b20c61bfa582c327208a177a567c68120ed0d664b98451209e1a041ac4a6595fe299454d436996122bbc1788368945f28bc3e18ba6945f040c19c82d90d0e2e9c37486f720860dec17a831f183211a475749c39d1a2b4a404c50b091a12b235fcaff0e862c0a2b8cb051746) (ReplayFast.packedGroup 6 0x1e8c3f48af320162bfa828c7fd1b461c7c58188b91635403676e8912a017327457b4ff18f923f7c3de4f3f8fde26d479f880e8dff0da468986fe9fdf2c045cb8b7316322ab41298a8c9f3b2bcc2078b0a894f204c7ce84a69fcf275c28c833e9f3b1d347ce4fd9960600145664fc1814200ea50eca1d16113ede3d984c89f3b2bfc2078b168bbb05fc0bb85dc9c93392440742a5854a1c52413cba712262c1c4138afa97db056c030438d89ea0e32168c2d10521099e1338bec853f13d414f4f3f9e7e2c6a5accb5920890dce17a8373063d2fb638a8e7317da1dfa7c8ce73067d3df62ed85df0c6e362a3abcb71193a2ca21cdc65f0ead0a6e1ce839b053609627b5c11d00c1331e3f48cc69eb30f3c57849b1982a26c26f3c14b1bcd3c762608f529e0b2bdc56e8b0f0812089277ec0df150d20360aa880c9ddb362c68e863710613bae58d840915d13ac682c8aa89d1b026401d4e6195c63f9c5734e4b8e260ac438c4e499c6e1d0c5748d7d160538de57f8d7d15c9080e12e820300d938063b98e668407080c0df4b5980e21dfc5ac4dfd80e21dfa6e8c7fd0fd23bda6decb031a6e2b326d8c77304ba1c526c9c12700d536461808fd89b07004441b4d5d8f8a3fba690c2d308f125c65e78b6e86b30d647f989710b0534762988d8a99df2bc420a8ad4998f0f1c1ce4c858cee099c38a4c538cee3fc25d4cb8d0b052d6608e812716b201825d3cb21161e2c4c82b8cee971b17644b885de96b339d40354a079b223c724efcb5516e6129c63b497182f64112497cd131031085610a834891272d447be8b5a90ff1d343928b8e90732c1c20d8aec8f2b0434503883902111bfe5838b8f172e2bb43a686de8ddf2bf42078b148d57070c25785130bb1174e583840f163d129e580840f163112060e58ad085af0b5c3cf435f801e04b21acc5d9094e01cc6c541738cf206f400881b90ed220b43ca82b8828f102458a4081968e1ff43928da2804f1b040138513028e0de41ac8569091a12445d381ab01021a1c25486f30dd21bdc5d0835f02e6016c240844f11061852295cb3116ae169c54744b389661d0c3a08b8889672e2c3a68b92890310ac3cb83e507d238020b9c0490ad2005c2f1840713560184358812302ae054c2f083ff0702185c4098995132634444c1859b06d23ce46688a6301ea277c2ce4081828e0d645d3802701021814706814706f20d642b48491004e02045d08f730afe2e9c0d5848b091a006437c84810966113c1ee817310fe07ac13fc385064105ce01380811ee6051c1bc83590ad212445d08ba70356123424584810966113c16e86050c0e006400b81730dde09fa259c6f90552224c232887f02e5120621f8971171a0734295801286bf15a45c687bf16b10d661bc8147004e144c5d783590d561a0434386e90dee02e42b18f731752174a1acc0270a260de45d78147080e1b0425986810d0e1ba437b80b90ac615fc3028f7303560ffc5d486b117420d7c22783dd18a612042e88ee31daa0ee41ac825f1d8e1bfc4ca80ab11ba344406b859b12aa0ba4196834f125d24d62cf8a9e8903158c36084070dd21bdc3028ba118a61ef43ea84651ee6113c1ee86b1010e178c2688ee31daa321430b85cf0772097c14286ff090202ac0c280d706b23b1c8258995126a237468889550b360ba432883331dda3bac0fc871f155d0d665c88b37173e2bbc5ae8b99156a1974260873f05d20d62642c7790a72331c00886fe98a70c1418186fe86bf051c1bc80270a262ebc25986810d0e1bdc05c85631ee62ea41af4c198f861ef25d4c43f085e1efc0cd81730f7912ce013851306f22ebc5d484b290ff0bdc43f4baf8de612ba3cbc2af05520a4213fc5690bc20ebc1d182910f2e09fa5d4c6051c192e9e248848d0ad21c6426d8bcb075e17840c08ba8971b10fc31b801296b317841d687bc941f098c38c427f84fe0a4456787910a72004a4b8c43f0882004c31b87670a7124ae5aa862116e506ae0c081aa86bf01d4038835f0c82331c036489380ea2e6c567487f860607aa3e5c7b90cee2d622eacb5b15a22bb46a38a9287ff0bdc1ff45d389b6098c256c7150e32114627a877e868f283c4d5417387560e7c1484147804e144c3e586810d0e051c26d817310fe0de437b80b90ac615fc7b984ad068e11442ea9040895b158c37b86f309b61f0c2568d5b0f7a2ebc44985d3060224e400280e490ff01fc72281810025175623587b50ba9209e6bf8af682e7051c3e5868109b61a1c01385130bc6209c03f83790de61ba437b80b90f7e01242b186070afe18147b987bd05ce21fc4b88173086e2ebc2a44173880e111c77e83fd033605cc1488105049e28bc5d38b8d1d6224aa5d3cafb15aa2c0c54d8af114f60d3c4f288d91f392e363f48b83171a34da517cf0515a125c63df846b088e20f44ba487f880e11142198d5b0ba60bfc18087091ebe3a2c5c18961003624ec5bb87e910c301643fe48278b9a20a43894549860e3574629800e80ff15a403f446b8f7a389c17d806a88c71f1c6ad407f802e13dc03f41478f961a0401381470b96118c1bc81810c8225c43e18d5b2085118e3e584630952006400b8147004e172c34386810a26208c41386370f7a3f4418380010c2a055c0ac8327174e0e2c2ce4463828e060401387cb0d0e15242bf846306f2))) (q (ReplayFast.packedGroup 6 0x201c3e787bf10761d6c41647cf86f21bcc08581c3005a24f437c893b0dda24fc24e817312c2072c34a894711762504611896d00de01b401d803d1b921aac30b84c9175e017c02e80270d82259c3f18c5f101e1ec43dc873d069225bc3e781f9069e211c11682bb1a9d41560168b1c9f870ed41828b1c9b8317ec2eb81b29ac31ee42eb8d6098bf31ec8008fc30e7a317a660c3031b810e9618283a500da3302819c5df07521c620d9c3030365148e31c8305025626742914fe38cee2c727e9cb8f20662df241fc4b3101d0b5e3b4883f05ad3da62ec85db0a16048c0304f3195ce105458c4f2582520eea786cdc902162f640b24e55860a1ef23e7c6170a4603947e182991d1637843e78e10842319cc1328211002134065c88b8b146634026e4c5631d5936fe7e98b8a890312045594c3d9ed22ba2519cb17082a2b92269cb93163230f455641b384d60eea0b9c10b004e0bdc75681730a2615fc7b983e51b920ffa0b9c10b1d5a158c5198e5519120bdc2c180c702e61bb43598b1c82e73ab42b18583018e042c5198e55004e070c3558173120628cc0858ead1912158c72a8a91004e160c3558617038605cc2fd8e0d0df21ac40678e4f095e017c26480c70d82134c3208c5700ea14dc5378dbf0366152c73a907d0e4a2acc5c78d5715d939d65718b15082a41526dfc6f905ee1ef423287d51a9e36fc04241738ac613242c180c715220bdc3df86370f7a42643df8c890bf605cc7064e5585ee1a0434384ab0f7a1f54522438385ee0f6c1c14e4d962a1c7458c4a339d5a158c5488a329c5717d45a14ce98022099472682a70f3d33865a98aa3161e2d547928adc8a4334442904bfb932a34445fd8ce91ca9253658c8b2f17122ab45aa8ae709820d544a6426584ca004263dc75b20012d663898e4b0efd2bc62cb8b528f0f01d471546ff8dfe209c4ef844b0e9a40a2085c78702163f8a532c7b50faa426c14783208dff1bfc4ca899b1a2221945328fef0e4a0d724bbce8d03411e1e08582e486bb2b8c20d90548217028c1bc867b0d021bcc37486f700920d7475685630c0a336c40384ab08ca1e1c3eb83bd0c620b9c2c185dd02aa02741c680610f9a24c40688b5902160bfc73a85db01ae278c4bb873d0c2e31ec54d8aff15e22b540fc8817082a34544f74c7b9c7231ec4ca899b11ba219484b8f3119c242747865097a12e2ba284ec1f919c22a7284bca9916ee2b5a582d01f16ad25de5848b91173e2ad45908ea915dd0d761bc86f70dd21bcc343868101463ab4255835d0afe410484d8977070a2c124bbc5e3109231a44bb9050929b10544a65051a0c63b8c84b84b3104e264c4c1905092ef158c4bb509b8f6a1f54191435d86f21bdc051835d208117762b18b8d1fe6362c039904486bb3ab425583790d0e17741c2835d04420c9c18f80cd05f242664bf89572103168c4b545dd9d5a158c1bc86e90de61a0405185dd1a5e4202849cb1915ce2e247548aaca103158c26490809a5f392c1c68d2e8bbb0de405186810d0e1bcc3748ead0bba12ac37b90931b1601cc840509796122e445cf8ab5164217fc57750938ac613d44bb87b50faa160c18f80cf16b2100466782891c5a1c524bbce091c4e25da2eec5630f86356a269c5dd01dd028e1bc84d301461ba40e184af05ca144c5d4c5631751134e1bc883519b62004401851309a626ac14786810171028e75680a31fc5423e5ad85a3152541be38587bc9fc7158c0e184af0a262ea268ecb7d15562c5c4fd8ac8926b0bd41bb90890f7a06cc50140a386f23ab40518d892046401c3df883d12ea009c416882f0c6e18e46c485630d021ef437b86f30d823aec49a85e31ee617347f1906f1a3a41de5988b750b3e2d5a837cecf16e2416e2cf8b529fc7392c629800f060d34764f38d37130e34442cd89551a3a3bb62cf8dbd8b662a0a68ecb2f15d62a7a4f3cabd1582169c53b49358ac6160c5c6809d1dda0c1c1f7c7730021028e1bc8ead0f7e158c34087bd0dee1bcc343802720ee0ff449a85e30c0e15fc7b983ef207e028c568905b1729028e0518b8b155e2c6c6de898711ba368457482ff0602006a051d06f07fa34745178d37130e263446e88650092423c18380a70146178431c86370e42003c0828db113ce3f8a847c049002a06ec62982911fc6066c03880f5033204144f3d093211e279c551508f8b3e351c53f4d1d86520bfc180908e87df17344198d1d0ee61c3c1f7493586f21efc75685630d021bcc37b87bd20ee24d2849d093200d425658b840915c9424e7f1840921232c2c58785a714f924d62b18583207e027449a8ad112da0bfc5ca4935813a02b41738b83126a2e2c5578b1b00362b341b082ff061a2ba45edc8cd17b6368249acb83013a02b4173893515562c5c49f8ac906c20bfc1868ae5119e23cc4604f51801e00441834935970641bc848893515462c3c7548adc926b24d45208ea91ea1424604e832905fe423e4f8908d8b3e25fa837cb7116ea41bc17f830112d541de2318e0905f225de49d8939003625bc4bb893f0bfe25b24dec9bd16e92e565ca8b1ea0df2de45538b1315c22e0c754506b864a0c7c1c580d29e573cac45c50619c461ff255cce230ffa2e0c5848ab912162bc26d0c1f91b41416e17f830112d941663fe8b8315723344578505797063d6455c500b8ffa) (q (ReplayFast.packedGroup 6 0x13d41338601074a0eda6abc3c11611353e2f082670c020c1484544b58dd212d2618c2890e31174e5578b8b15d207e481245cb955e2e745c08b03159a2a3c0e5836702790a7e7c583b6817f0de401c85cb0a260a7c3df85d31356181441a880307d2028c00b8019092202fc757859c8ba73ab42e9829f186200e47b986390c6e009c2e785cd1a9e028c0098e011c19353e30087b9141e3832618c0391ee6009c1bc87bf0b9e172c29184a90216099c51ac30512610a7e01c829f125f1814756429f8072144c51a84b5146a174c70680391ee624bc1bc8c310de20124248857f146a174c30b85e3004e2f9414f826305120a14320817f02ea04146a08bc79db62f1c77090791dee1cac7958b1a9a8311f43eb8476986300e47b98a350ba638b46188ce99dc6317e2d78725127d24be01c85cf004e24ba618c0390b9a2f2c38b8263021528d675680390b9e009c2548f73125f042c1338601060a240a2e9c3790072144c0138baf0ba620ec49745d380720de43798513096a18147b9857f0c0e2ebc00b86f900922fac37685cf0b96185c013849d0d8230c451a904914ca24d470f8d710e4204142e94a358c2e0e5c5d08a350c020bdc537887f108e3e2c74f8fc8986300e41bc86f30a2612d43028f730afe1be40248beb175e1bb42e685cb0c2e178c0138bcb17ca0a7c6b6873d0f22098c14482870c8205fc0ba810508fa404484d8935064e0d2c76d8bfb904e265446e8f0517d2167c5e34be995e62a7c5968ad91b422c2a5e3cb7915f63cac589452996de2fa45ba43a7855a14a2133c30304be0eea01cc039002e15a4246849106f20e9c13385d891531c945b943a7900e20042ef84c908ca0e9c45445738f8615ca5d6c72520692c1617b87bc937326e458c4a2d9f5e2caa133c2671d5927de7158b7284cf00e42468267092205942548e0c85a33e2c1688060925f1efc4fb42678072123413383790ad2005c49749f78c6e18e441687690025174e8318a6f0dfe315c53790630ba640dc4ca84a6925f1bcc5d484b500ba28b2133c37919a63ab401c848d0ad2177c09184a500c212441bc8ba1099227dc0b286f3002e009c24e8583125e099c53749f78c6e0b94009426790160e5c37686f90de6185c360864110fe0bdc1f2846507660a14133487f9cea40740069037132a203c43f8172925f01844238f8b05ba35043ea84788ba72e5c59a8b8f16b6174c3a6892f1a4925f6407874d02e525b6392901492cf2c5458c871d1635251e3e28f8e828f051c57e47038f921c0a253c4a7101d1f4655f81cb1541191640384a51f0914a6153829087530f941d942d184b60b42133c5290a6e1e7a0b9cb1919422b9a0b2c56909920e34725801280730de46e4810b007205940b985d90bb615c47b48bc70a16362c1d486b307d20a3c5d780751c1a1a0437b826682e7059401c83791b92042c30b8f1b005a177c1d38173100220d43e888410a46240c35986c10b5e202432287eb1db2046a49fcb51165621be2cf8b6e90132dc43e7cb530f9b167c59646458c8a3c045c346458966203c4ca8d11206a33c438e8b048b5f2cbc0decb550b3e2dca0b9c10b02ca372401c8f1b0bbe0e9c2648379037a05cc3df86370022148c1728e0c8a471a043de42e58f7e20ec6cd4173821637241bc816500723c6c2ef83a7037a0ea426481731c1a1a0434386e90dee099c03a864084231ac48128381096610c45fd894c82e700e43588027021605cc6e4837902ca06f478d85df07520e9c09184c9005a185c1cb849d0d821bcc37c86ed175e0b94537805f0a1e10140f78847042201d429b8d4f08da099c3d881b91d3e0d040069037132a203c83f900884cf2e8480d4211908e33a43d88e9f01a2160a0decf1b005a06f20b2c03906f237240858173004e201c0b285711ed20c0c7ba41659e3600b426481650c6e06f41818ee5002106f64b2896d13ee1bcc83341659e36177c0918165037a0c0c1d9825f1c1a01842558eac837b3c6c0168a0082cb1ac478d8617072e127436086f30df21bb4172816506060ecc0de8ba1001a160c056821115562b245be8fd315ca072c4a382e9069e30c2108c2111e422b1a108c6b114de40dc10889951b862ab2108c84b206e265440790090e9a072c5978ae716aa130460341658dda1be4379802d0d8219e44b28967127e24ec5d08d5712dd00e61bc8dc90216009c01c85230b8617642ed81651e1a2f1c09483a9051e08443df882f10661c2c23242118a162ebc27a810b0b5e19dc10882668b5f142c5d784f500da425c38a86811639148e01c83790216009c6e0852307d60fa44008061106a142c5d64523804e042c6e085af0072148c013810b1b82191482a81c30c8b009c0858dc106f237240b986810dd20e348198809074a142c2eb83bb19323e2c131864502aa14f22d7c03906f2372408586f303860b942ef83a90e2e1d6c3c78cdb0f9d00e61bc8dc9021605cc0138cc118be201c7e185c30bb2176c0b2806d00d600e4037812304c60ecc64787b505fa425c437882f12d61f343eb8bcd01a2255c2c185af12f9425e3bf86e903853f0e013810b19823f0c291c52312613f0e62f80270216330484b8fc320a9426638c83b10f793f0e2eb8fc2a12f317c013810b19820de46e486810dd20e3469785d7076a0c14035864098bf009c0858cc106f2) (ReplayFast.packedGroup 6 0x21143318c90a06f01cc038877ca06717846298d92a03b3724794901b850e2f92808c7b90d060c7a7e1c6691f853fee7b98f29050e1c527e9c7711bf13f2e38a82890801360e21a84371d1531ee009800f1b05296e2b180270b09185626085219b421b147a944bd888201ac16bc56b0c290a96334852084db19a43ad8c7b14b61c5464282a5097a0b5c1364c3d8fd230f27e4cccf059a05e48224fc38e2a2174347490787821fa4472890684a30aa41578250914b0bf445249ab93563222452c43d0f8e22947b645cf8022004c49e44b58b9e12d26efc7c71bbd33d600b8019093233fa1afc35f002633d24fbc44310590cf68318081067a1c944fb4fb995522c546d08ae29f1f36ec0364ebd8f8e3af27aec5630bb641142c34a5b94b618dc1704c7b80ba017c63d4a5b8eb620ac41887b11eba148452d41658cea13dc0b2479180b61e427adc7c7105a2d1c8264c7b98f63d6c0304f85886e18e441849a78ad2269a7adc7b109de3d6a7bac0cb1e8d23de47b80549a67160c6998c6d1fe53da6131894c9e6b0ab40da821c9e431c745c54f1d825601ba750c7ef1d413c3627b806c9de713bc7c34ee584d606fa770c14f02a20c82128c79f04a21c5a76ccff31a81395618183b89ca70abc1da425b84b60eca2dbc0130b6d38e66868e549b871fac6e14e2d87d2098c50787b9077138ae57b82eb1581387e57d82eb1589380659286211651357e17f8d5e959f0b845674d6b85fa10a47c58d6a9bc30f8c0ef82f7063d372600c86751f71074e0e982610521244627785fa80cb158c0324545922215126e0c601174d35ee33a8d7a9b7719dc7234615860a18522a2cbd10a8a062432841ff9ee607fa6b6c00f1bc118c631888069ad70ed41d981231ad516fe3f785be934f19d44d34d6b84c601826b2c2871ac9353e2b18605004e16026a0c0c7059934ce2b185808ff319a43fc40e981d200ea4bbc2f50d1e0c8c3d8866b0cda25da683c65f0d3d2eee2b18bba895b1554683820f09592f164678bc481f72e9c7b980fa8f23158c3c84a17942e35244b74791819e1e425e2cbc5181134b644c8d329a0f06d42aa4c3d878e0bac1cc47058cc21c120c5c18b17e9304e5568a9f0e9a34945514bfb9026203c61e874314652f1e2598810975f0bf47e54ba79ee6333a5cdc2e9157a3c7454b4b478c6e3cd2539c5a713e90d1e1a38800947f10ec21c801092e7101c300492b9846412c8148055125525361828c1290ff15a43fcc4f709361c4c29a8b588f233dcc2c3426585ee04ac13285c28f0307847b946ff8ad2176c2ec812309d6018230ac12b0b8618041da85e11ee6056428686148dcf3dcc2c040bf8d1e267c05f81e68d0f0bf451f45238ebe24ca290c4f50eba1c4a25cc3d50ff912d63008f7288f30a3c7b943a9954e2dcc6b58ae084cb178428683e502df34b41dc82af04dd02fe14783b6807319ac336803a804f00e4289800d06f21ba405f84b50c0a1bb4013816f1aba38320b7c00d06f21bc402480390a2612d430385630dd2070c05f85e104ca3bcc2bf84af002e04b40b781050f822fac3de82e7021e18147b986ed0bc6009c1d48bcb17ca1cf41278289050a35045e387e5205a37245d3899313061cac5a343a98dda0e9e3748e0c84cb00341bc87c10072144c25a85630dd22fac0e180bf0bc218143768264874b15a400981290bc10b461d38218848738e450e41a795462d4c5aa8add03f233ca006c00d1d59042e55081f915b5028e5cc8acb12162c62006c0bf0072178c01386c10ac6181c2bf8f730c0a0de400687bf1d3a069c41987d7107a1cf408582d10146005c24684910bc21ef437d810f1de604b4173807300e205bc3be810717ca011c1278289050a0a1c193824303e23b8c1d28e531a0e252c4c18dd10ff241621d2cac715fa2d1c25c8cc685a30de405f80390a26042c00680270f7e069c302856303862fac2f08265a1323832085c00d06f21efc2b184a90a46042c11dc303146908460ef8322801b02fc01c8211001a181430385630476042c00b848d09221784096807316b2383211dc0390422003430280271c1a3dcc6e0826317c908461bc8039001a18147b9857f0c0e158c05f85130bc6009c36086810d0e1bdc2548049010e042c1d28ba10ef21ac46a7812b0ba204a42688ee31ff608ec29c806d05a2096c181826503320ecc0f88105077a34041c082110ffa12cc3f289870a42253211dc77909a214e400886e6801b0de405f80390a261bcc5d780170df201245f581c30c0a3dcc2bf86070ac6009c24e86c10bc208ec358800d1de604b4039807102de2e6c3c0810512e629bc37f8c57209100361cb8ba108f20ea40068a6e87530ffc17b82870751003673a8ce1001a21fc31088a888f3211c16e8f8b08fa11e41c88dba84770de437981c30ac602fc2f0810f0072144c37c804917d62ebc3028f730afe181c2f180270d822f2c5f28e4b141e35b439e875d0f22093c144828700263bcc0b78d41020a08ec6348325064e0d2c5398b7916b62e943108bfa94e70b9c11d8dc914e62e9c4ca899311ba34447828be91c02260c6ab8b469c032aac5c88a3313c9355e32a8c9c974f209c6ab8ba69b93388c83089811846238c413839d161108ee11d8c611c46416465388269b8318147b983a50f7219dc300812b16390e9650782630ba2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19a43de85630b0216147b9809d1e52076c18345498ac61efc41e8e9d10563f2421a84370ee2181c00885488d8b3b8c1bc8521001a3ab40de888704a61efc37b80c3027a418c7ee8f390d8a3ef41e382eb0ac616042c285e3015a41644c388d11a220c341b089b88d8b0f1c1758563155e2c6c1b085810b0a178c056804d20b1198e3df8e9d1056101c39e86631296349209ec5630cd240743de82ff06023644384893b127225847ae83610bc604f40e08f28844b069c3628224930b0d3c1b38a7892ef26144f7488786f214840619042904f3d0464e468389a214e21aec83d1b120d7474e8a7b1602101c06f83511a4d148677181bd127e1146395907686bf2e5458342d1801e24f2108c0731bf9080e33a8fe282070b44081834881873ab42b1800d0b02030c101800d0d063ab41bc81bd1ee6079479482110fae0e1422842119d5a3dcc101800d06f2079479486030186158c3df863f0f2208440638c3b06bd0c666888887034d08865818b5717262abc598901f15d22c6c32e852081870de47568203001a1bdc3418563037a030c11083851f9a4142110c203001a3ab42b182210f6225da110c2031d5a00342b1863f044235041668f5d00d619ac3de83190d1d08861bc8ead040606f400686031ee607943ee884904424044347463f8cda18fa108c1e51fda1a3a061c00d0185080e0de8ead104e080c01382111c190d7e035806f00da0d7a228c7bf178108461bc87bf0ac6389c1c481bd0f2208446308b1c8407209c7568ce9004e0de41c48563037a1e446308211163a19dc17c81d51f3616043018f730442080c62984511f9508466a082fb018e08447b94c61934e04b42674bc19d3a20ac33f8e9295fb12cc39f8b988d073ab42b1837906ee2bf400686f70d0625de7d486e68d071a0c4bb4afd86f23ab40de8afc87b30bd43e187bd025a12647e883d918ad2bf667482f506ee1f0c2b18e270dde38843558b1d1a82031c7b981df211129b68088fa8940b003c7da908113e903f62a182c701fa1a9243fcaa715c217fc58947f98e3e1f566d18b00895b1c7c59740c390fe0de425686690dee012400687b30f6a1f543fc8fa90d1e07747b084f509de2814030807100da3b840618121179a03cc055487f8cd21a3c43f81e503ba3d8427a8a05209e35240364a058efe3f0a256c6690dee00343e18d5b0ad615a434784ad03ba00ec6064827837a1bea2e7c4db0899166600785ce86bb1efc41e8e9d105610d421b87711ebd094e41e8c92837b0de437986f9009206f44c7825315fe2aac5c8835d0ac640a404886ef15ca1e5471b841b05e22a2c4ca835b11ba27921aec253165a0cf65a0859916a5094e0de8379131e1be402486f30d82094c59b8b09067a158c5ae84c118c22d7455a86ef15de1e5466f82f103f22a544a8835b01be281219ec379037a263c7748253837a0de44c786f90de6094c5838b3506ba158c5ad84c116f22e1432a8ab301221bbc19e8aec86bb3a6c129c1bd06f2263c37c80490de63ab42b1882704a62bf480a809120f21bbc3ca42538ac61be4379903f00920244377879504a60d7454f8b0b165238045368a7e84a72d3c5518b0f15ba2a0c1298bb791b236821aec35d136f29d42d18aa686bb130432a85a706b91e56066838b0f29209e1bc81bd1d5a263c37c86f3108e26dc57e8b6f16a202444138ec2936f0de442381bd1d5a158c4c786f90de626dc54f8b2915e62c9404886ef104e2b6453f841b03f2037c1ad8cb11a2a0cc24dbc9b7176d29be5e0894a936f0de442381bd1d5a158c4c786f90de602443778827136e29966de8b4e936f26dc523c5a714e926de32a85a709822a1c19e8a78904f158c74f80cd152229947b946ef8f860a4a1aeca7d0a4229e219eccb11a263d4a149c3771c4e0bd449a87bd034219d474641bd86f21bcc4db8379037a211c14986f310961b0419e8b07174a2cd48388b1f122626546888c9d16b50cf60de802706f2211c14986f3067a158c2c085e31c6a418c04089811846277c3a68826837b3b8c36083790de61be4149835d1f5e06f436083790de61be4149872506bb2e1c57e835d18d2024219ec3790de60a4c5378dc7067a260461186ef148e2cbc7ce80548ddf2dfc3778054948f1c945234e5b96ba1d345aa4d83965e1d3459b4825a0122e1a149c3790df21bcc360883b0f7e3a745a3882b0e7a1da401382930ac63f242f186030c0e0d7c2228437136e360c57b8b5b104a069a6c1c84b20c6185444389870101221e46e8d11213d18565838b3515662c7c30a8aec904b254447090610e4a3ee2149c37910761efc41587691d3a2d1c37c86f30d8220944438445209a3f4414948878e7a398c4db884b20c6221c82382f11cb526de5c48fbb171d221e443854f1b0626da443c8870f5e1224470909f993a2fa26c1cb0d16462b6c30a8aa0904b10dc4128d82a13b22a45bc4f85a06e3e1284dcf411ea50f662ec83d90bc142661ad832ea12f076c34750938a6213ea83fcb8b20cf2c6c5748da1155d41865c48b1915ce3684556505596aa2fdc5464cff96e6063c54648bf95fe2c0c5798b01117e2bda65fc1e3197d302e00c866b19fd19fe039867e852b1f1c2218832825b01cc00b84f1025a17820afc45908b60a540af8c0aa0972c6c1df8acca0931c7c6d1cda32125198e175898311ca) (ReplayFast.packedGroup 6 0x112a6a7cafb1a9e2c4a6c1c66d1bdd1e6672983b8810b1e843cc82ab0109335666a8b2a87532dc455386d3075133565968d83153e335456c4e2f860638ba519c98719a125f64be8a331025425e1e787a4a0ff41fc58150938dee1f627e6c6f707123f32840cc0d18de315a6adcd5b17162aac3718b2c9c7f38fc5ba4f1986fa36da769c5e11e32176a6b1c4b316fa2c545c08ae3165610543668d6299e30bf421c8ed28dfb1bf46784d6396fa2dfc6788d131ac541e61a68355152d335e1a68cd692932524575506d900e13ac7c3506989161a220f7c28f03dd404601d803d0689345e68b8810809b01343fe4f69908e306a3f0c8470fc139d627a906d0bbd38fe19d8b789acb1efc8084d5f802241a267cc7bf107633e2632d09d16dd134e58c8cff09a5280621e8d5e92232df45c08b8715521b3c73a452385ee19dc13585230e2a1d740088129077224441f24817901e1f8c58f881715d907a66b281e9051e25324d5c2f707ce26ac7b4836f007a01b4035803b18c90996336866b140105be17b8265025638fc0b7831b0155291646c833081930e2c17b83e5148a0c840f280c900c1419e34780270d154046172883b168e254c7da4fd38cd226746c284411fa63ed26c2c99d052e40447da481d8d9a2072343c9d70026146414c86871b0941863df82e510762d1c8058e110c7220ba828c60104dd413e1e78ef0a08f104415f845e9a0f150c164878c902f2e948168816898b13146834ee98e3e2dcc334899d1fa63ba42db50338f86407e1be8deca03b1efc54782e510762d1c4a989f48e131bcc6b3401d85d20d3400e870892a718e4220882e8e7721d4436895310a21cec1778bb299fb1f0c17e8cfc9dd31104808499d9dd20c14095899ca02304a40d984bc85a310fc72e844100260b4225ec0710c72402425e500b887e1104708500989ee0e92774c77304d23ba433a8ffb89ee1c6a764c7c305fa0d0c76483489feb0d0c1a4837d04313fb6407873d1b751c263f182e9082a0d343844c638cea318a7f1c6f7186d3f763f487ef17493a063f782f11d013f360f18cbb1f97093412482a704391f8637987e09f87252c7a94fbd85ce3c8c5034fbb871237b27dcc83b0f7e33e472186550f56194c4258b8515c62aa458a81470eb636847d7c90711b53eb631b86391f523d7a377cd450ddd3eae7778a829f531efc2218f8e8c2b18545ad4f9f856a20b200ec01d123102de3ec80b70fc12bc65788b409d2f10d474b4f9b8f7e10d47c74eab9d562ce27c7c83b0ed220b25edcbdb13f53e1656c8ea9153d3dde41a8eae92c7003c009801112c53dd64fa8ebd15193db61b18a789d7f0d34691830d038e3afa773c73f16853b1e146879e9c871bcc62142a58ac60a926abc80b1d8d33de1cb8f9e926b1f0c49a4131802a04c226fc7ed09bd050e0c081428d8f1b1c6ab4aeb8d9e2baa3e5c6750f952bf63c18afc93971f2467b437399b6272a1acc7f11dcd0a961ac858084db0a94136401d806a00721b8c37106e50d765f2835c92ef0d344bb4b9b8f562e6a040ce43010104c67bb81309ecf1f1c7b64e358fde38d20b7c2f702dd2e8e0098ba2836f19cc0db414380e2050a62cc30918b13d263348ffa8bbb15fc2ee4f418ace160a1b2c18106c91f2e3db87ca9e5319747fa4e1d803238726fdc9cb1bf53c563038f749dd31dcc7c74afd8d262bf2663c2eb198d01fe03f8c4a89cf1fa42734cf78ce633da770c7c71f553b3e2b18f669d871f147a44243872e090a649c45319253a6e33690969cc70be47d64a5f8afe297a490c48d1241392e3a28bd08e9f1d3c0fe8cf29c6f023414d4e35881e244c78a8ffc9bfb2d5c2d18a8e9bef1e846fb82e09ba7168c53b4dcb8f7e25826e3cb6911b2351a6d1c8350fb136466e58b38913f345446b44739172016444f437383c60dcc239824c9ab7356c36986cd155d356e59886cf153d353e5708da1154d352619d8b7499cb1b3c553455b8ab633926a2c6691ab532ee0ee8cba86671a6c1994ce38f860dec3ef4cdf96a62d5c55186cf044932ce0fc83551a8a346a649c8e906ae29da648ce4b10ba1c62346c68d060d319e33f883298c305e40d585db0bc214347eb84fa8d1b06c4345431590763a743df80c30fb607343b3898f062a1edc2b58569196601aa18ac1790356176c2f0850d09f619ac3de83150d19302e2ed85e10a1a13ec09e8c0a988323645664bc18f861f7a5cac38b0fbd2c763e183770fb52b36178835719c5258606187d891d30d341a88a7c910f20f46e94709921e0502111c22302811b1614780608cc70e4c3ef45498da62aa2061c0c31a9e3ab2290c1cb18cd0d7681987b70e310cf65578b0317162e045668b1b1882419a09ec0170ad6424c2f040c386f206f41ae8b8b171e0cf44438521001a1bdc061845715562b243318aff078e1efc2b186690f7a2f14479813d15ca15244608b16827b1efc129813c867b0d741bc8521067a3b3a331c34f06c22b941298b1686bb3b8c06186c5140e0de4290800d1d5a06f444386f70e12418c79c86630ff20de42b187bf0d8220f47c28e9d10563d74203873d1d26178c29885e1021e23a457b8ad515e613041ae48e9878e324447388e91a22263480546639e72158c1bc86c116062d5c5988221172620f4331470986f2148444386c50186003475685630f7e)) (q (ReplayFast.packedGroup 6 0x28cc072408181f202043df82d3105e0c5631c909c85a7111484e40818f0603e43df808112a63594690901c844b0cb446c8fc48103336c07c806f0f7e158c129808119f21be450387db0696089441786391c2227d42db8e8b1f6a0a647af840917ee23641144225888e20a40bc85e119ea3b4a040c06f01f2094c66d87bf01021bcc3ed8395044a20bc31c8e291ebe3ee418c4225888e20a418a408180de03e4129873d19b61efc2b1884b0a92088418c86391d3a030c20381ab0fb63f241a585e3044a0b4c04043199c5227d44b18fb505323d7c6b682f11b4d094e3df81cd105a18e422340f981f21efc6cd87691f1e0aa4129879b0ac61e7c01382e10b0e14245c64317962e29f45878b0b153a369c56b42d3930e2634688831910ca1d5c5458b1715fe3bbc57242538c062b3a110c615171d080e42588d10632065e68e8afe81f301c403787bf0ac6065c416843f088631bc66d906301f2232c3ee8cab05a60d2c5038a2f015a17741af85810bc601345c18f5881f30aa4221843f080e1efc2b182030f7a03e40378cdb04a60542101c407087e110c15480f919b6088207cccdb00de1efc2b182030f7a382407c42039a1a408c8038151008e1bdc6db8fcd048e0d2c79c8b830382302446988cf091223cc4dc8e3f1c0640820cbc7bf056e20bc0cb82d301821f64465856304061ef42b184cf0df600342c085cd1cae35340364203a14e1bea0cbc2b100e20adc3df8563032e080c3de87d90fba009c7e783170b0910d62548fce84cb336c706425399b6011c70686f71f9a27cc183420380e20adc158819719b6080a110d0a71c19080e1328e0c832f1efc03785630dba336c0cb87bd1c1239c407cc2e7013a029c10185e320c6401c8118b831e7241644c3898d11ba344443289b912aa22f41a690a1081235a482a80f91c81080e2b18f7d0599065e3df8d0d21261efc3dc806f19b605447b380990ac61f64006858482a3401c811904901a308845c5406f907a437c03780d1032e004c00789d70022054401f8470832f18dc6394151907a01bc0688e4f1f36437c00780110da1034621a894680df20f43df806f0c6e21a44b0406f81a201bc3dc86531c9e3e6c86f8d89107a1efc00784351d2e05444168e071ce60aac36e8f232046065c622852b1f7a115c29584ad0e3e25545aa8aad1b4e2a320cbd02320c6158c0068a5b015a203406381971f7a11fc23e834b077a16042f1804d1e71034686f883d0f7e158c068863710d213c2068c0d100de393c7cd90df1b12094c1018e9900da19b47064e9980de3e6c0688e4f0cd63832101c0110405393e41e8cda840720f43df80130efa0a6433c882d189a10bc75182f1127103460378f9b107a0fd4334820280df437c41e87bf0ac61ef4037801506060344008863709e320ac2988ef881a31efc41e90df00de13c42b187bd19b606c417c80151f36362421a882d0556034452d90c681a3203406844f19d2e004431b8e9880df158c3df883d00de1ef404e82d394b61f62037d0df0f7e158c169863700de13c44348ef885a71efc86f8d89107a094c1698e971b1227d4009897f1a43169c4b14253a1be20f43df825308660dec4168e051f210b4e870838f1aed05461c7883d0f7e10d469082d3105e11fc0a88e4ea1c31efc2b187bd05ce3e6c86f8d89107a3a8c21a806d105e133c8708c45060e220c65a8e0ca1c3158c37d8e57001a17342c04ea39ada004c4fa8e290efa0a6400d896515d620b40fc835b12a2101c7514f9ba1be362441e87bf168e3e6c84e4a05802628126d3c4c103f20d6c06f8da71ea5437e41e8639086e3a72304c2fb0c11314626690b08d4708341be86a318a143762b484f71df104b62f085d9029a04b2718c019002213343bb8e30a1b720d47064ec3887e3b0a86cc77509961ad286bc8dd19ad4356038806b060a4142694c7e31a52203a869cb1f082a2bb2868c5330a6e1ad2787c2ad05623c3a867c7fd0e564172828d0510775433615582a70d6d432e5a88ae31a8e2a22864cb5d15a62bbc6a38a94a18f1a2c70650c596621d0459750c39a722e1a6ffc05d1bfd43065898ae113de2b1285fc71d166114b6298852d139542f612f83b88a2b42c463785150d6d42ee01e803f0d7542e6249803ea16f0bdc3044c4f9086313a85ac3030d6542ce56382e915c5294e5298b7aa1631aec73986b4a1531bc43e084cd008642a2857c5310a5a1ad2856c6b70a6a1aea854c4cd007a1aea5a5c441087e39740098b4a9edb324c7b64c878bc204ac1d68c870f793f6e220843f080e039472e900b0d0e004c0078e291d1635b4854801a8a3333c428c8fda99e30df467850ab8dca2a4a656c6b1171e2e945ce8b1f15662bb45cb8cad1a262baa854c3cf058e07e44bb494d8f322534181806c9cff0ba473f50a78cd619b40364c878cd619b403746dd860a321a2a4c6dd165615245be49338f6224ca852c5a9077522be3f188aea147037c53e44fb85fa1f0c5d080390cd604ac27d802c9a430e3c690509d9f6a29cc4b14fdb85fa1f0c1be8cfd18de0d0a27dc4fb0c024272372c6e5151d00e66c182fd174219ac01c8fda995b12cc65650a185d20d34026509f872637b284ec05d0809394e217882e97eb27745128a6717e936e61c788471b7137be1c78dec85ab211c706424b85aa08241254d159a2a) (q (ReplayFast.packedGroup 6 0x3812009c6370c72004a00dc011106a006c771421d879e42820a8c48b0d55006e2b187bf003608746c18011106a08f44ce8fd302a2057c101c2030b6d08f6008883b043a006c41a90771dd21c7c76042258b3e2cba10ec01b002220ec41a87bf0ac638344ce8e2f02a231ec0afc5630c6e1dc427a8df90bc219d478e415180e612f207ec65505d23d4c0e58a6e81a312f4343401b80de0abc00d815101861efc3ef8393002220ec037883504a628bc1af8d5b054a0f3c0688af715fe2c0c56a8af31536130416381f912ee101c419873d01f9034600d815101861efc3ef8393002201bc41d883504a628bc1af82a50696281c2dc80d10f9e0f3c7c282251d520b2a068c3cf17162ba40688eeb155e41fc380899111b6237416088cf11ca23d4185830d079e3f1461e84e7031a068c046815e8037004441a801b204502d62b18ba71ee6375a00dc06f2122006c040cb4f150e00be2d38b288037011c0a880c3002220ec03787bf0ac600bc00d80b5047a20cc10e90370cd21ef40408de9174d08760a887bf00de00440618047005e02d411e8833003620ec41a8563043a19a414b87731ea21ef210ec0470186158c8318f39079e3db415480750a62176477c85e31ee6005466881e1043a263412388650576336481042a98186158c739877d18160aac82282470f02160a11ec5630cfe08f40bc8ba703c2146c630423d8cfe158c2238c6f0552091c0f08ba71ee641ca05ac01b02a2030c03787bf1ae5020633481270d19006e008883b016a011c03787bf0ac63f3431f801b047a19a47048081052e133c4f48a17127617fc49c40818cd238242b1863f0cfe133c4f48080847b02d48249006805f004441d802e8453005c00c83071c410546008883b106a01bc3df86370c72208c40f8151047a08a4157ca49162508f61298ad1173a3a2c1af8393213e1f7c5c2871d172e27fc5d486071ee61c8412e823d1799097612e82cf057108a611482a596e22dd457d887f04db427c034422984a6158c114826d0cd21ef4505858301823214183426d93fe09b42b18c7b0e563a246428e670cea24f47b98d3a853303042c2426d84a6158c19e83930fbe31ec0138e670dcd08a612990631e720f3c7aa82291c1a427c3fc425387162eec128c0270fbd08a62b180d107261f7c01382a5177616142f18f39015a4282112c59f15b9054603781512121088650f8b1282a3004441a90230ac61efc0378011106a20ec40f8151044a19a43de82e704422d3c5708afb150e2b342048fae84430884008883b0ac61efc03788350c6e18e440f8151044a19a450587bd05ce385c04187e90782321438a8713049e13bc2eb822908120e6447188f11dde255c04e8f40845318e431b8299142e25bc6d883fd013a2fb2112c22516363c4458f4225a04600be05a8ef70e562dbc5448b51005e2b8a110caf70b4629ea0a8c011107620d403790232076004441d80b500de20d40a88a07200e3ce47b689550e3e10245468b5519fe037c11241bd802220d441d8e0c82a338340a880471f9902d65478ae916ea2d5c581802f98823bba00dca8b15562d4c57f8ae51882376a008c7bf002200bc00d81bd19b602d475e8f1906fa1f6c06186370c722e8a0dec7bf0022158c717899d12a6006c46581bd10561dc450241bd8c6e427205ac7bf12c21efc00d88cb002218dc31c80b5105a1dcc84e40b580de18e40088829088e02d41578c9a81cb2c1c58f8b7915da2a4c5688dc716b502d6008882900de18e422382af13fe1c5a00dc0110f7e02d41948ebd0036254c21e82970d0d006e2b187bf002202d475e8eaf005e01bc66d801b105e0a5c18a401b8f7e1bbc75e8445003620ac06187710fb6003c19a906f1df1006e22284070c6e20a47af8e8b1c22003c2db801301ca41344fa8b6900360bac479872b120e19a42cc40b580221efc05a8953068e26740de82970b6e3614101c59f12c506f60de8011016a0d1c3df802f00de080c41587711fb5080e31b8fda837b1efc0088563016a38bc4ce834712a600bc03782f71c42326465581bd052e2e8a0dec99d12a6080c0de882a84071dc45a541bd880e18dc805868713ea3ed4714800f0b6e35b470d818f01be006c16381f9148a117a05accdb005e004403787bf0fb2030c31c81bd0c6e20b41f780b4837b1efc3ec80c3005e004441485630fb21bec0068f490b0102d6417882d052e18e43b98e8b1c2238a40078d6d00263d7c14c85ff0035020623586f480f3070c38b402f805e1be4621402f8f7e00443ad882d080e263c31c8b4719b601bc2b18049005e0b944528d6520c21a1c74589631c5235b426081f90da601e407283cf13de25dc46f82bb09123cdc63f82d080f30bdc64c879514e500be3df80110eb620b4203898f0c722d1c66d870100de158c13685490102110c1498eaf1eb63eb47e88f751d16258c708800f0b6e35b42cc8f3d06c608a403c802f11de072c05a88f4810300443df875b105a2d1c037825104a500463df8563002218dc5a38e9d1056336c2988081190e383207cc3891bc1020600886371b9500463df80f901021df441586390026003c00889650036336c802408181f21efc2b18cdb18861bcc04089531c72357a040c08118861bcc42586c10f7e32ac4658eaf19b603e4037906304a606f415282210e7a18e42f182031c22) (ReplayFast.packedGroup 6 0x105466b4599909612cc6b185b50b3216de3f587ed16c9166640788110b322c4c30e8b108b6b2654688869f13a5166620a8e608ab70c0c85e45519dba2da214cc5670531153e396872e810705c40414509835a293a25dc4bb097e2f4a27dcb7516e22d7c2fc8d3116f513c607f8b6b16f217945a44223879e088a25ec7c10de21f6a24dc6f10d45062e22c845b057a062a23fc17f08cd11c63dc87bb0935119e31e800d0c81117e2a8854f1699111e00b80f4887f427c0248435819e0e2c7b8810c87e30fc4619440395a6432454a88dd11ea380a1ffc44b194e2ae21f7c3cf058e268422c43d9879e10544858141125a26321d2c363082a1dec1bac8dd02810d7e40f882103050d76334868f03ca07747b083478a1a01820b1d01b1b9105860b1816106590cfe3e28d78852b1dcc14a433d8f8e10f4417433785b241aa19ac49309990c661a8804c862b04a47694307962e2cb44298aaa86032ab47838aa885cb425420142e39a9e2dc2169c64b0f19003e3e384451fa2003c808413f827e3cba0efc2f501d6077a168c6671fd50b3e38e8b2e85970f047d942c195f62b842048b12801b003475642ab8f8e27da152d0750d110a5e137827884e700b45d4420f8f8e110c10782ff069109967128ab284bb2e045b78a8915523ac44d18b1484a33dac5d34147828e2b1a123c5dd000d08f681b81791065051e5718147219508ce5a786c716dd08362ad8924841318145ec41df86ea0d0a0a8c151171106de16d81df0499057e392905c82a32d5459786c716fd04b60938ed2801b00341bc40a780fe2f24035407f8ce219cc035406f84121ae2036cb0b15b2230454f40138cce12a46c180130f7900f616d879c80270c1485d40119fe61602006c00d00de1efc2b18011007a19bc3b5801300fe18dc31c806d1bea41d4787871480ff1dac33787bf1aba083403f84cd08e21ad40db82b30b6901b601e8013001a158c5fc876b0cde1efc31b8639141638c46fa8587171a02747864013801a158c5fc876b0cde1efc717899d060a057c4e38013201100f6008800d00de1efc2b1803d0cce1ba43de806d0d1212a4096820d1da641d462880a70d7601c48548daa825b18dc31c8c5080db1efc2b1800d0037199c3de86e9216a0c1400d403d807a01b40968011001a1efc2b18027046605443558017003219c43de8e1d07120c1a119c06d007a070c00687bf0c6e18e483a8233175100f603681c3001a1efc2b18027007a3b0c355867121b20e9201ec06d004e158c00690b503861efc31b863920ea08cc01687bf0fb242c440f8671007a1ae2119c60317d6009c858406d801a36740364215831a116a09ec2f707fe0f8c14383b8825b00346d2800d027a04b2106c77518cd082633884cc827b1efc41d8eb8825b436c13240d18cce3c5a05ac761039901b60328e0c802300343df8563037a0044337876b17f239c44e384f71a7900462b1800d037a1efc008837f06ee01b433386e91ce210d485d406d802200342b180b5038601b4068863720ea04b43018ba8825b12bc5f580130eee1c0a068c1c30f7e05443558671025a3f443de882f066e1f5c35d406d8386158c00681bd06521efc5d0867117d61aac30186370c7200b40368686816b0ddc1be837f016a158c00681bd03d61efc03285810b0a3f3c3018c6d0602026406886370c72003c221821481a3005c03785631da604f403a81cd04e6066c23340b586ee0dfc21e82fd0ac601942c08fcf096a0b5a00dccb5217500463df82510ac60034008801b001a1efc2b187df0b0a034405a86370c7238148408fce802300346d28010837b0bfc3594103841a0b8a068c00d0f7e158c3ef8e0b0b0a02d47e782f507b21acc80840b5860239c404c86a90689006e3df843d17420bf433983431dc216a48284011801a3abc13a90da801b004441a8ee300360ca43df8563001a394405a8d450cd208cc3de8e71086a27c4846896a816b158c3df801b001a3944008883501a220ec037820906fa0ddc0f583fd016a18dc31c881f13fe2ea47b9860314161ee433a8beb106e16140078099020502d6008883500360ddc2b187bf1ca20df40f5883b069606f4068806f016a08f435581c3002e388462585e121ba0b9c2f1810f0b9628dc78883cf1ba2261c4c088d111c60c2c7858cc7049e0d7211ec0b500de158c3df8011106a006c06883fd107616147e78c6d1ce21784385871110660a44221819a841300340de85630f7e006c008883501a220ec3ef86fb047a030a0dec5630f7e004441a801b01a220ec1bf87df0df6030c31b86391046207c4ff8fe71752082412e8f7281a30ca421e899d1c5e0a5c068400d8036004441a806f0f7e158c0de82471baa003417a837708c619ac80880c721120c840f286850f221002006c7bf003606f40088835048e418c119883b00de40ec79c83cf0ac60aac1e785631bda1f7c6ad800d054a0d8c15cc36114e903ee2b180fa85570d2c1be8d5b054a17742c185e3108a263443284d305531c7c83b42a58b0216142f180ad108a01344c382eb1a2222fa123c01b002220d40378563087a0bf4123812b05ae31e431b84b51db213ea119c01b00221efc2b1837f0fbe00342c085850182091c06186370c72208c2e684cf1fce395c119806c848f1efc21e8038847b18dc31c88231fce082419f83410602)))) (q (q (ReplayFast.packedGroup 6 0x1b745a9496196562af45798a9f16161b7459649579082255666d8eac90ff210443f88028aa3190457b8b4f15062b045878add0aa23282055c0ab126101fe612807e8fb720b40c0882a8ed3080c2338769039903b60c0882c807703b401d46cb9f4e2c043fa8b648c9b2b9c58c8b73197a2d921f3c38906410a364208801051a1834756428d90822004401815900c20a341f3446d96a618a45b143e7908237da11fcab715c627e454c408590821bcc32683e70f621f6c400880302b20a3423680610a2614446cb823f01090f9e379884107cd193642086f30d96210437987a1199619324a9c7bf107a356221bc43704051bae3378ab0844f103c3758edd044d25365078f450a622482201cac11cf218840068ad28173100c05c49479d522a9a31fc56d0c7d24f60c08466927720045ef880286bb0be417d8930800330e44008803000205641ae48538dc6214a49cc83510373a7441690370a6e119a373c6f316391b463b58d3c8c0f19a476540b98cd2200c400815900c20a3c30380b88807200440d85130dcd06ee4a68799037628d2121cdb91642090c3688ad3077e100c1c9827488072dec2018b20925f00643398a4e860b19a47178c990d120c142548930925b42b415286ba92231d743af8202863f01cc18f49098f823ae2483c2f70771240e17886431cd123f63db87150a621c62477ce7f194123562898584917f10e44d24887819605642c1487f9f0e21046234869871603340844845872230aa316c62d15291dde30e87770c2318445b34837966232e459a48298e3a2d82411c3b9076605e4227481f872637ca406c74312d1031606289308b87312c2e189308d631ac441f47f98f860bd41bb81a100e205f410c85728ad315a461a47c784d639523e2c65f1df51e6e345868903ca12ac0304781952a1d04546477b89d2080a3bbc4d7170d1dd621682028edf15ac2b48930823b04742ef447d9f1610b423e47618eca1d8c10144e38cde138a397c7ef0fea2d740068b4c8e432bfc58b8ae5159a2a2a385c83d183501665ad8b4d0d0a2a0c5608aa30fce334402c904e8e07005c7e74599952215ee2c2851302b2184a01acb21001a2c42019c033006a352c4fe42a3901e0a8c40945498de20012247c6f7110d11162ab882687cf200434485130c990ce6222820285872c441618aa4866f3b9c5a2425f8cfe20b429b882e81f30e1461540d387ce0bdc0698015002e097c07c8567018e0a8402f84af0b090c7e03a844e85b30ddc190425f81f2034c1f38567018e0ce40f289bf0b0503e6385859c805b034c00b8015187220d44218ead125e170c0168d4113563c6a069cc891872210441a88430e160bdc1f3892f0ede034c4df80f904c60a1c12f831f064a0b6449883770fae1f4c2bd86910f7a1c0c33889111a0241f478089110a92166467084c119a9034e19b81af050e24c406981570e420c8433587d70fa6123c34440d39262034c03083210542144c3eb8fd68e43016c0ab82a08e170e2c1f38a151d591c0e42183e716261c0c1c58a1514c51c0e42190908deb293c24a86ba8dd718744da42cf859e2caa373c6691d1d127e37586670d75036e4088edd121102be2608d26812f0bac2ab811501b602bc24f809711a91b761758c54874b0ba41d24223882a0d3417482228407080c7da463d8c7a1f72368c38904e91ace1c988cb0c7b1f7c37c88488c231cac5b542d98a260c9416c857f0c2111ce0ac867508e5181e0ac86750d1e11ce289848d1862018210bca59001a29c20f4c6210c322bbc0068ade82e7301464e416f8a26184a01fc6ed007e05bc6218b7a82df00fc0b78d9d16b905be01f827507161bb42d18c43152900fe13a838b007e085c37687c1181e3ab4303816f02e6122a0b7c80b07160e241bb834b0cca18743108b0f169a2a0c2398af705ee42dc359866f0ce225fc0f483e302dd05ce303827506ee0e2c0b98a790ac3168c56e4173901609d41bb86070fee3ab43f1838b069600fc37687c1181e1b443fe8725077a05cc4ca88dd0d7219bc3ac86b703e21584320863c8ac309d41c58389042e1bb43e0856105ee0054063856703d216142c182a10a261a3602d86128ac3158434686b882e7203c22581730e7a0bdc3378dbb1c4238244e346d19302308c6508a1f14f91ae65aa85a3151907a60f483388d5333fc58c46a39e9e1c4a346c5770eb236ec85c87128d0f2c4c5708a87159a2bea01fc6ed0f82322c01f4685969e2d6c2f48b4c807f1bb43e08c29007d18de3db85690ad642ec1038a4e807f1bb462185e319a609d41c58607211e178c75686070bd200fa245ca890b462d42035c5632116240c0358571210d00fe303827507161bb43e086090ac6160c2c08637018e122c01f89030ae21772245c671091518de2b182f90d6518265a685a31509181e37686068917122c47e403f8dda1f042bb866f1c4e182401f445f8c6e117c59c4641943a090c677463d9cd2300c19846399c262d3230acadf082a2c4210bc21703ba3c9a10bc6670dda185410b90691755085e10b86148c6f117c6da46158dda199c3e090bb1c123ab210bc6670dda1a243b28c370f82122c35d8c8b042d181e3e087df071602022fcc6011d9a0ed22f2cca1082a435c4ca45cd96422b4c5778cc91749172e56c8a790b662b822dcc799089d16d65628b1315c2) (ReplayFast.packedGroup 6 0x70c257860304e5049e2c085850bc602b463685f91572261c4c088d111ba308c2e6856b028d01fe11a86730f7200b400686f10f821f646f9838f10920df440f902307f6158c0578127025a185c0c0807f20a217742c085e307fe090c58442398ac61adc35a8239051601cc2668423a0ea1c0a145c2030996149a053c63700e604b411a8d8f014d07b62118c2d051607b22b5c72513bd04b62b5801700e604b2236ce0d005b00b475643fb8f8228ea123c37d1be508d633886731261046e1c48bbe80d70554147831d07f500b6016824700c900b62d7802d023601ac0428235170200345cf8563015e2d5c3f2846d216a20fc5c584b3132a34443638b3088db18142b18581000e032c0608645126108d63028563046a160208dc6050ac634ca035c11b0c0a158c04280af0b0208d403581c30bb2185c41f89951a221c74817406b8c0a158c2c08ff3024604ac00690b50c8a01aa08dc6050ac600342c082351f7d02be057800d0fe6046c80c8eda846b12ac7c440af8b6e08d404280af08da1cbc36587f116aa089408d44bd872612f2397cb65182220a211ace3b046a2e5a057c0af0efa2d0c3978b548efb1b2c2db86dd906a18e2057c6cb01a61fc456185b70f7e021441a80a115be220c588834d08da2d8c3d3811b0dba2b7c5b18835010a1efc46580ae8e5f1b2c2cb811a8c733dfc40040af8c722d3449c8b27080e1b3405740a185fa10f419e882d0a6e40dc3be8f67056209e41dd83eb014204ba2dbc5b717321fc45b646dd8fe21cfc5938aa51292214a2d6cb2f10a62ab2159c2b30435138613588fc87b30ba41b083d889bb0e3c6f944d59b720242025c41b0095126e3dd87b709350ae626a8a7d057229da26ac4d506ce0d8c54e44d595760dac54b446d96ce1fc45c9428d8fb216b43ee42358fe22daa100c7710ee6080a0e6c83d1d75042e64988e9157503f627084dc812f19bc36d833f0302391423340859082042c75d808510fe3ab2042c10b108207340428af71d5e28c2042c1cd0216255c4208eaf010a26445a640858fea0734236884102163abc19480fd051a1bb437c86c1010a258c26a89d916fa28845558a8b162e3474564804103960d9c4698c2f077e0bac43187af012e3fdc11a865b14ae0af410044d5810a0a3437c86ed01fa1fd40e6846d12c621040858eaf0b4e2a2453a8eb30dba29da236c84118d2042a0e6c10b01fa255c14686ed0df202144208b2715e61fd46348960821703f44ab828d0df201243768085021625bc756887f0f2a0734593896b15e507364b78ead051a1be4042804902161e5443789571d2225bc756828d0df20214024810b0f2a21bc30b86ed10fe073407e89570d8221043d6846d0d8e1cf46c089650c521352236cead051a1be40428049021625bc3ca887f12ae252c4a888cf11c225dc4b78ead051a1be4042804902161e5443786ed10fe186417141cd9d4e0a343768b4113663a9c14686ed168221fc596808502161be4024879508da07345c8446d9d4e0a343768b410216255c37c8049010a1e54236886e82170a34376810b04632cb454585a716a5042e08588411f4a042c0698ea7051a1be40428b3f16462a8456d8a8115ea19541788da71671042e753828d0dda1be436089ab046221fc5918aa116822b6c5408abf0fa2042c1b3804105d2364445942319d4e255c14686ed04622cb45a0897f08da2e444d981cc8463281c4d58ea701fa255c14686f90d8219541188b2316762a845408abf15ea1f44085836700821fd440242318b960a3437c82310c872a7c18bca47154508c64d58655140e03f44ab81f904622c9c5928af3157a29fc06f87f5069e190c197423193561954503823114ee369c5604231851a1bb44d58655140e03f44ab86f90d82072c1a78231150a29ec3fa86dd13660c5a118c1f90082369c1188af70e5e22ec3d749ab810a419249dc8031b5224ea007d04d001d073607e8957051a1bb437c86c1010a21bc5038617039a263c39e884b0d9624344b188cd104e065a481c409120513565b08aa515be2d8c5b68b1115860ba40fc84d481fb255c07e845e89ab0d5426a891893432d4c8098b5481fb210407e8eaf12ae26844d2ca65164916462d98b4e81fb21fc2a68957051a1be402486ed0d82021442089b3134a1eb43ca855710de2d845938aa515862b7c5b18591069e03f24d2c9b310fe255c14686ed0df21b0404288410f521eb65878b51164a2b745518b5315ee368426a8fa515811ea63d687a90aae2c9c5528a8515be369c5b149a18aae267659389918b4e2a124bfc86f12df26cc75649439656167c5a844d591be122443188db128619540fc8f5303963fdc26a869490df255c14686ed0df20214756887f140e21bc5958b2515e62c9c5968be90aae1fd432a864290df02144b7886f16a125be756887f051a1bb437c896f15ee2b045878add15462f6c5a9496f9d5a21fc503828d0dda255c37c8085108225bc5648aff16c62c5c0cb90950aae1fd41df88cd11c623e448683990ca6212c12788010e32178c7e3496f9d5a21fc14689570df225bc56b8ab715322b5456f85570fea1b724b7c28d0df21bb4756887f12de130432a8f530b3e2a9a4bbcac305862be24b7c95111c2167c171496b8fea25824b2cad3170e2c245908ab517223a1c36e496396a22bdc5608b0f1546)) (q (ReplayFast.packedGroup 6 0x1b1421e903f0866101c30b802d0df6272c46f812f0ea620042f1907d217e41f418b867b0e3a3cec51489e114d22d9c58d8b57209627ec175855711a20d6246fc835005a31a449d43a7973e2e6447786e90e3a430a11cc3a7047116b658885e9163d05de1c58176847312cc3ac90770fe6383437b88ef001a1efc46f88a108ae0124057873f163238cc2d98a8d087e2b2c11c88e0887f2ab41638cd1079e0d844c4898d12be2194230818d031216b211cc38b087e08e2477cafd1721237e83b875911be115a470c5ab1685237e57e88a10e7e1fcc6c4907a8fe72cb439f8b2e8eb32e3c5ce873f172d1d4e3f9893486cb1f0c17e8c630ac61f0c5d08e510b8604ac2e985df0f0a080c1b28d608bfb1d6438a4417882e1e642ed85df0a5e080a20bc12917fd0af61ea82810bf9036e1b082bd082e1d4c06d48d3804e1f623a3cc6d0bf114f638f907c86430c8c0f2853d0b0a0c84254835c86471d1c19140358c32188401a48bf817a000c71b48bb901a344c63e47459d5a1f045ea46318b4629f216cc2f505b10fe61fc83f7937e0fdc3a243f987f218c42c0477d8cda1df2318c4ab0c611d164df81e50e8a0c943a3c7b917860d723a2c9bf03ca15fc3478e9b0ef912e62f484b88b5b16b43a287470e621ccc5fa48b3a07e414c0028f2c8293052400b487f8e8e392a05cc98f18bd000600080b890df261453b835b156d219e433892c8d4f07c46a8459383f2164c35347358de2253a296c66f05fa2e8439a812f0bf609ac2968a3f04063ffc22441738e9a05ca434c8471d5e366437c80f490c704ac055484182522f5a41cc3cf1a5120a675685631da52096635883b0121205e1bb8274886b211c4844177819a10d44584017802e05dc00a40179f8205dc00b48058f6616023aac755183d18be317841910250d4e1e78352814f011c0534109903e03d2075c37705ea207c75780cd0dc2012408484351a5603ac23a81988fe70bd43e081bd0f7a19c406347d182fa03ba3d7c6e90cce1e6a3d6ce27018d1b5e24685808d971b5c683874b0d951e9e3678be30f56346a382c7430d9e1c123d1cc37197e32ec3bec66b018d1d961be863c8ec700b464b860500ca001c5d4806b004e146c0e1472f8f561a6c197470586c20ba420a81f917c6345c46f87a318b50fe61fc81dd025d1c0e05680aa88270b1c2098cfa8d9721e42a742b385663e7c10d46c5906a21ea35fc12f0f79062e1b5818a85971fa41654273869a09ca2a8c80b0aa1132e22984ca8143003405042e585ca2bfa358c80b102d18de4058bfa8c6b1eac3824633810a24e2316c80b0d6117fe0068d2e87df0d841f7423d82f608f22b8c12521a90ffe3b7857085f30be41ff411b85f2046a2eacd3f0475174e17e88be8ba31dac68745678aca18ca097c565025d031e0638930823f047c4984125824a24c2060c0c1126104ae0958930813b027449840a9815224c204fc09f126104be2b389308137026c49840a5814a24c2044c0891261005e00b812e81e3005c0784015802a04ba077c01501dd0a5603a807108ce0a522e6c23b193116de4078f3f0d7d16be8698ba48ad72d4c3678aa2886f20f43df8e97105620bc3b884368a4f2f8407845158b4629fa265c42316ad12262048cf688f3386c53e8a9d06b62b5a211cadd16b62d4c57b8aa30bfe2c3a1ffc1dd037d0fb633f8fb0878738247108930870318a456e8415161d089e5c58aff16c62aac5458b1716e20b1c113437590721752090c12112610bee7ee8e23160d05c630c81710fc90a663d887b9068a06e40d04171801a2d9a07ac0cd0716012421a8d2b10d205c414c80f50f2a0bec25586470d8a0c8a14cc869071634ac0b8829901e90da65078f7285bf0ba432a834f0d923c0a16bc1f9069e1b241e1428b801a2d9c2f48b7484e70dd44f742438fda23ba0a3c7c1190502660c0851480731f7c016800d0de60e0475685630fbe009c2c2802d001a1f7437988491bda090c0a390430ac610a462e80990071051e379802d1c7e3ab42b180270b021614760800d0de612cc0568ead1ee6009c360802d015e0b7c32e8273051612240e0899f051e076c4cb8147107e204430b840701860b5c1db89310ba20ecc23884b7158201fc6038aa285bf1bcc6df428b8de612cc01386c11d5a158c01680af04e612244cb883f1022185c20380c305ae360c61d893084e70034259802d015e0da4139871f0ba509ce31081a684873ab42b187df004e16047b9802d001a1f74379884907da29b211cc0cd116108d62d18b5484172dc431a8b7a83db00340378825005a1c9483841e98df2211c16f415f8712158c12980cd15221ed45dc84790645051e31086b0825b36e4706410b950e0d4457040a78de20df40f640a3821629e455b836315ad01fe57081e915b901be75686f10f8200b40068df30fb20e3c03780a310921d943b1807e814701bc39e8ead0de21f043ec8df306fa0e3c1fd881f0ac600b400680af204621243b1876101461aec2118a4e814700342b180a70c2e05ec09680a30bc60042096c9811846205c31640a38ffa057c05140a7840e029c093c563025a17848458fce814f04a4053407f80fe080a037c6f1024e01d4105806f1e99049e75686f10f821f646f9837d071e0d2c01683fb103e158c00680af2046212411c87b90ce208d403f844f024e) (q (ReplayFast.packedGroup 6 0x1ec47282eb0046072c0e3867d10ea216c461889d0536043c2ed8617012a085c3e18e5101120464031841f04b230f204ac41b1d0230f404a8196842f2b5c0048a98841b0d4444f8d7c828f11440a3419784ee018c08c414793061fa41e387fd0bc63ab446782eb028e2dbc5ba871f000a2dcc37b86690d1607040eb8311025e3c7a0a3c1471d5a260c3f483c70ffa178c1cb8c21000a1bdc47f856305d6233c2ee41918cd20e520a3c7f7027720dc03ec59f1f0500ce756840f11ca260c0a3867b18be00cc17585630596139c087890b0bc6177c33d89fe8067260c48588e5081e30f4127807d028e19ec62f81910bc6139c229813b00661ec43d987150e321d744908580827719ec46787e905d60c241cb82c30b7a065a019c07d0df2260c485845310161fdc73586850eca26d44ca88dd028e260c48588e5081e139c09d8507187a0bac1e4807b119e1fa41e387df069630546048a0d006621b40d1820c832319bc2fe414793060bac472840f0792242c283807b09ce04ec4678147182a21d46048c3d1156068c62c81ce828f01f41a58361028e3c2455487c31add051e4c1890b00fa3a9c1a6834b0bc60bac46783c7072e1be45e08adb15c62b843ef84a30f66177456f407d9306242c472840f09ce04ec2838c3d05d60f2403d88cf0fd20f1c03e8021011a21d4438886d1156230c446889720ee1cac0a38d8706c602f445685750232018c0c88924828f068c0e7890b0276103c1848397043e3f6438f8b7704ee23c4031874b184604642dd881480fb0c3418883610046068c83b88750e56051a03dc9830fd20f1c03d807d0b4a292c2fa8217094629722fac40f08ba23c461185f48d231f0c3b245f594aa31dc52e45a58b4a29ac46785f50d2230240048a3d039629843798d99149a29542d38a388beb1e2405685a514d617d4528898314d21e1c5218a690bea29442d28a6b119e260c3f483c7072e1ff438f872b0bc6299c53086690fe630240e0906714b2308452e47f3869e0d4451e8a39213e1f563d985828f1317d452885a514d6233c4c183c705d60c34188834b03821a44534878714860d3c51e872b14c21bdc6138dec8f0f1fa41e3839714ba30843fe871f14b21cac2f18a670ac62984334816507291a463488a7100120012348c7bf1b1236e451c8367147916f632a85bd124917762c180ad0622070483386910cd217722d2ca4d0b4a29522fac9831a6e17d452e41a58cfa069235dc6f902be011c0db46118f463ab22ecc12b077112c60068eda87ff1dbc1ff8f1b0bbd11ce334823720cd11ae26484670bb106c62c1858508e612ba0a3c8ab039d04763b7815902aa047427b80aa813b03042c2406b803219dc32640078cd2419c006809d10921814003806b100d027633490671922058c2b18395013a1f0425884ef001a336c0d880611ee63c542c181470d7a2e9a0d8d03f03c2079476d8005145d02762b1800d0f7a06c404e80070b0a212446943959fbe306211bc1d703c201840908ba6828f19a48338c9109ea058c006878708ce217438a877f0f821ba40a386bb08d608dc1ca44178ede04ac2ef8ef3082d0e0640783811021135e26b86290c211dde3bb89bc8f0318a441c4759951e2c6c5748acd16ad0e061c086148e93183c4df83e905fa098c71082ab1a0a0ee447e8677013616123a0c23b0f7919162b285830b02032c3224321819a0c8239fc0c10b0516ae3e18ba105fa3884097826b0c9a23f42d546a782f200521e1c2f71c8e0f0a326c7150e3214c427c45ab9bfe0aae1d9843b0872080a11cc56b034d08d63e08d8101321b12112c22520ee08d411c82ab2072089411a823905563adc83b833b20ee14ce2cf84ac8967169c5434457969e2b845af8ac5066e2a1a11cc239166e2204529443f8a663602209c3910fbd0aae3e08da2846b08e483b88ef046a1d643df82251b4508d622b823520ee1cfc112823911de12cc3df87df1b120e4c1bf87d4846b41dc39f823911de228400684130f7e089439e80af12a61fcc11a89ed05562a343ef8393087d08d611c907711de1cfc3df8225046a2e545464235a0ee1cfc11a44b3a0ee1cfc5469077046b08d4450445788ae41da209c8a11c6617a439f8b62874f334418bc71f1c650aae5658b1919a20d8c4c5898d126e219439e83cf031e3f1423084070f1220cc30b8650847341dc25987c11016089411c82ab0fbe1f641c8884885571d045b9880b062e1e0211cc7411016294c11c82350f0108e601682ab101612cc3e0822514a6187411c8ca50e921d2c3a0873d015e1f7c40f834b06fe0e2c5568ae713860e9c1748d391a32199c353423989661f0411288430fb10896112823916e608946a190c4874f0d8453389dd144a114c3268ae71e62266c4328412862f16cc86242ab96ce1d045b242398e8241da112c2390e7a0e9c41a87bf1b021b143ed82ab0b56119c1128b8b11be19fc31c831691bf16ac1128b5304720e9c5b887bf106a168c74f8a8a844b16ac83b873f16aa089445047f396362c6439f8b168b571ba43a985ab20ed1d4e1678b308b571ba4242859f201d0cde2ab835105d22f9a155c3a7047220d475782aa862f1fcc4508af10b560cda155c7bf047220d484182ab062e41dc3f988a120b61cfc35c43178dd224fa155c2390e7a19ec6c087bf106a1f6c15582030a66) (ReplayFast.packedGroup 6 0x1c64629903f19223cd4144828501ca01240488795064a297c4d380c681cb1be43d087d3048901961e283c907b2244439e80650f7e3b6c3e187c10f6a1ecc38780e5025205bc1dd83b9080e06041de85db0bc622bc5c78b5b205a2e1459a86b11a261b1a072c3c907b21c3c0e184f7078a088402f875f0e7a019475683a50f7e3b6c3e187b3207e106c36f8993130616042c285e3037e0244004815b157203920dfc7c11d5a1f0c3da87b1018e07640df821b07121aea110c3c507920f64488873d00ca1f0475683a50f7e3b6c3e187b51ee63edc27781c30e1e1f5403082510f22032c8018617207e0bec1108d7d15822af456483fd878e26521ecc3c90f621c4c3d883c9078a0f648008ead0f66070c70543d98f6a1ecc3d887130e2a3ccc142879f08ca1e721e4c06507b20f2463243d980ca224a1e4c06518be3ad21e3cd110b4e1b1c54443c580ca04ee09d89bc80cb1f0475687b30f620214016860500ca070c2ff43a58f860e767aa8ae087371ed43d9847303c2075c23f85d700c2031405543758de61e6a1b3c6d319390d8e0d282c313922b045518b0f16b60f6456e4351834a0b0c55e8b3513822a7c58583d915b10d162fd850d00d50c461a287d10681017602e864c83eb07d40fe8aaa859b2cec30c8b3c85872844504859f14310a2e2cb8b3a84ef1dbc09080aa84b3100c562423580e201cc1558822844340fc10b8995132623740058374842f1b7c03f880e8067207c01942098e563a42019c6f10cde1dac11a828b04ee0a2c3b5866f0e6a00cc2b08ae080670a2c39c822105161bc43b5866f0f821adc0f88207046a003412c835705662d3c06f821707f61afc56282091a9640fc01988da85670a2c2d18f9685172a0c140ca870b3e29fa12cc259150a1f9c549425984b209de5ad85a316f108d63e086b5087e08d212cc7e70c1217ca10bcb3d0de21ce458987c107f6368c5628b7909e2087440f88fa841319bc3e086f10476082476d876b0d6a124c2e84209969e13745898209162616fc1948ca1132a237410b881f1df9085e1fd85b484130694337880b13a2286430b8e6b1d5a1d1440f81ff05ee0bf45438209158a2b841d28b78841b1efc41a88ca83ab1edc37a41d38fd6204a0e7cdb303aa04ba0e6c2fd1ef1072e024817701ea210c63441c98bd2242a0e3cde7002d06965268a5d0b3e29520d1c4e90e2d067e063858282df10b4792415f872603343238a9102be1614443816e82b70024042815f1e2a03041fe806105b6074a0a3c6f70f45051600980d0821719a483340b780160de204cc65516a102563458c5e801f02b40074033801a260c3f483c70ffa00cc5af800b1dfe3992019c00d0016260c3f483c70ffa39943fb839718422ec4342400f8a9a160a005c00b001e260c62f808311ca0254019872b16de128c5b040958f7e20ec4c7875b105a101c0c08c3d049e1c5c29787688017002c76d4083801612c203dd0d10131003e00589831db6003404a86f3001e00ce5ba84a316cd003e01989830fd20f1c0058edb039a1ff42f187f7001a13c42b38fdf0a0e0e5c18483fd0f8601ec47288cf05d61c7c3998e330cd20e540978295033e003c1a5837f182a0c341e28bc5015a21d425588c30c9a0a6c12781b504c2043c1cc8061080e056c0418348801f04bc3348fdf001a02dc47e864d001e12ac1a081ad0d1d02de12781b51aaa0e6204ac03300163b6c00687c3119e260c3f483c70fbe310c1a590770ffa302438f81c10a3638ca019c8cf13061fa41e382eb006602543ef834b0ffa302418685e3038202b434587b70b063ab204ac095001601ec47288cf13061fa41e387f705d61bcc37b8edb09621ff4283828b0e3e1ccc05b830d1e1216b458940b78fd21ff471986690fee13c42f18567072e008405681450b12160c43a885b095604bc461889d0c9a067c14d824f011a0e6416081691842046204ac8cf078e0bac00580331bde3b6c6bb834b061a02b460481c1182a20f405b89cf001a01ec47289830fd21fdc1cb87fd0502178c28384f1078a21d442d85890b0622ac44e86810a9a1eec0978925056606940df824f07320e740b4808d0232308450c839b16e100ce00587bf1db5009e184886f15320d4453a400b8066233c1e38147004e2c4c423809516de065c6c381a3154e1be40058d990215068e1b3834f150e3abc5704197839600245534095828e00cc0138b130de63664040405183922a1a013c1471d5a00cc03d88e513061fa41e387f705d637743fe85070bc6009c33d80950382008c1408d970c0e21d44558005043e00240e785ad034601447f94095828e009c37989830fd20f1c3fe85e3072e308475680331016233c1758311015a3d1c5888b4d1cd602542a98d991c26083454240959622154c56f402793061fa41e387fd0bc6141c6ee83971842051c3c18ead006601ec47288cf05d6317c3808095162a2d844ea884700a60a041e48311083602b457182cd004e306a04ac98318be1c043f483c70ffa141c6ee83971842051c756803300f61cdc04a89cd162221d442d88471186223c0cb81cb00122a920cbc56f11ca233c3f483c705d6361c18888bf06a20d9c56f800b154902564c18c5f0fd20f1c3fe85e3028e3ab446782eb0ac631d44c187e9078e1ff42f181651d5a158c39b87010a0e37741cb8c210066))))) (q (q (q (ReplayFast.packedGroup 6 0x654389877b00c1038e00f89a480a73e5c541401f81663adc07387bf00ca39ac1ac83a505d23b6c1ab855717660ccc1b680b31ec6065c0298c9f01c603842c78255101e0a8c4068c8d0e7a0784435826120ee07a42cf801f04e21bcc6cc8a7e84e30e943d98a9f16560b5c16f88b484c31efc0328e6b074a1f0454384fb001236645538b290de611445b74255932a264c487898312461f1433087fd0b8208841eb83d50a0a05ba029c0e70f7e01947358359074a0ba476d83570aae2ecc0cb87c100a60d3c12a8aa7001213ec4ca8b29123a13042ca42558aae0e9417487bf00ca02cc7b18edb0f6a012c81f821b124a245448789931252261c36a421b8aae1efc0328e6b1db6086c48d89930d2e165210dc5570f7e01940598f631cd60e9476d87b51306248c3fe85c5077a043c02b83b5132a101c46e891d04a9014e07387bf00ca39ac1ac83a505d23b6c1ab85571766065c18480b31ec61ed4029804b207e09844c188cf124624946ee87fd097226c42e285c10a0a0ef4091810f00ae0ed44ca84070435098646d891b13260cbc2ca869d1afd014e07387bf00ca39ac1ac83a505d23b6c1ab85571766065c0598f630f861f04029867b0caa26f4492800911b609c4197405393a21efc0328e6b074a0ba476d8557176602cc7b18b290982165448d891d1306233c4918925132a1ff415e85c1101a14141eb8052832f0ccc1ac836d01ce0d5c2ab83a505d21efc03280b31ec61ecc3d885e31c6617a42c18581150e032c24e819716de159c255864d0182098403041978cf619544de890d0012065c4a08695154d0d663e087cd16e10d5e032827b91fe2d7a073ce9501663adc0738ead04f60cce2d1802e84f702cc1c287c10f6204843728a8b1fc60d6a090c7b50f662a441c180cd11aa3a0a073c0e71652169c0588869150d039e2cf85a314fe21a475640b3874a02cc178903f01a60ba476a40b38f7e019476d80b30b7e1fb447f40b39d5a1f0c04281410f7e01947358edb0f8218dc4ca88dd01ce034c090827b01661a1c5a7427b8e422d4a059c9951492021446e80d3207e1f0c0908759133621943df83a51db61d0c0c4827b0b3e2a0c4038357077a02ca13dc99507ee0f1c6de41898a2a2c92090c7b50f662a447d186e081cf1f0c04281410f7e01947358edb0f8218dc4cd88651326248c4ca88d10fee0e94073890f024227245a78b4d16a62c3c56087c50cc2195420a834d04f608541ac85050bce1702090c7bf1db60e94090841514822c4a090c7c30f7e01947358edb0f8218dc4ca83a501ce243c2b7899b10ca2374468899320ee06244e88b71158a2c4c2da821b1a8e0d3438280e1111209ec0908d23061e0f3405e41899d0a327c48788dd11a21efc0328e6b074a1f040c487cd0437247446e86610cbe086c0708255866616520c4c189069a29020c4cd470ade248c195832d0352038c0708a41111209ec10a8123017a0c3418783bf03122d8c2f385030b82045c2438255113906265f1812081cf18dc4cd8865133224dc4ca88dd11a2264c1fa80e70aae2c4430a858b19ad039e4e48b4f169a2d4c5878b570f8a157c20a8daf19ae0d343a181fb04f6086c12a8895042a048c2a085e718e238f40c480e6842b0f3410a43f59582155c56140019bf61bdc00041419d4e210c1fa8bf0813302645a9401d869a050446e801c88e7086c091446b970202145c244658f52130452385a72136197454644518caa1ecc16f8fc2887f27245ad82231581108632a84de86b71f046ad87bf00ca3d8c76d864306b618a44ce435b874a1efc76d80d90e8614aa06cc1f9101e265446e8d110d42371435287ab087e27245928a8306b6345c06e872f084203641e2443f83f2130453f858f21310cc626b8f82834b037c1ad833080a706940294425834a39f2161c2c3034a21fa07ec1a5058603f220fc2c3034a1b2a1ecc2c3034a1092139c2c3034a09ca1e4c1a50a9d0f1616181a50975088e16181a50445062e16181a5031504fe161813e87370b0c75f438d834a231a1acc1a505861cea00ec2c3034a0072164c2c3034a0b22192c2c3034a151217dc2c3034a3a920a0c1a505860502170c2c30ab90a261618634806f069401b4287858614fa13bc2c3034a182a12ac2c310b109460d282c306b10886161885684370b0c42841e5858606945e841e18586069443e41db834a0b0c43c41d98586069443940678586069403341bf834a216a0b7c1a510e1056e0d28bf28247069443641218586213a072c2c3034a095201acb13006a2c3a032c12101ca00b403287c11d5a0e943df8edb0f6a1ecc3d89067038207840f28287051e048c34486f320863b54771858507660ba4056840720ee24ac466871f061e0d3c5564123824201943d8906703c20a3c14381e50f7e3b6c3da81230772131c81f41239d5a019425481210f62419c0f081db03ca1efc0959040824303940328ead0f663dcc4028ff309561af42c140e580ca3ab43da87b30f62042c0728f7302ca0e3423584ef00c2048c06781dd04ee048423f8ba682473ab403287b30f6203947b9838d08d613bc0b2810b073601843df81e7208207fc091893d03650396032810b0f7e1ed40f081e5050e076c1478be50bb24102032c7c11d5a1efc3e187b50f661ec41e283c907b21d74267822100be0b84032846b141e) (ReplayFast.packedGroup 6 0xd430b865d0caa2dcc5b7898f02021bdc5ba894700fd0dc600686ed0dd208245ba436d86da2dd43608693169e003413d85570be6007c30b871f16e60404415807f0e7a0bc4413828086db003430b898f0de62dcc3928e9086d31bcc62f4233965208cc5b841318c1a26fc3028f870262156a1adc7b70b050d66097858286af007c3ec42dd976e3bba0e3c05f05ba098c035905e837b007c1bd8c5d0852071c5d740a7893606f405342d1803e198a0ebc669003e1bdc345868903ae12a411d86be854f12a433386f302ea0e52124c1e30dee0e24124824d054e0b4448f8ceb1f950cfe21e887b0a6e3ea4452817f02f63b22080c33d131e040203dc669003e1ba419f807b0db5040675e801f1056040474e43398c723ab2000c37300010cce238823a864b0bdc4e2407580ea01c423343238ada389a190ccf3204d0c5633385090d150c461c7848e861f20ec3734285950a18645434101850a1dc408042ff85fe0c42179c3771cc50b7e2be8a1a85af429462b42d587760ab482842bd818e1fe47a5429f803e0bdc13586be8517007c40d421b8716086a142c21108990a0659386191651054638e815084e31e6405f4261803e18cc41a8085032e3a4c3ed4235819a26fc3ff823484b704bc2c3425580be1a3211ac3871fd1086e06683211cc604ba103c07500e231420b8c17116ad07a603a87bd1b5642b20eac1751fe1040e3338d03219a040a0e9c79704b506ae6e98ac081bf2a1c5a78ae101be16d20cbc01f08ce080c5f78e9c832b065436c8a12832b2abc3648b8a82eb1f24097821303a90586066838703c60c8a082c7b3020a04ba0a1ce3d0a02145c2d9815b064904f600f909f008e31341fd83711f9904a62d18a8a823b04745944127964a1b4c5a9412196522a9c3718b74823b1b4c5b84105840e24ba080c443067102fe17e8121040501964f589d90e9a2772008c071025202fc0088019024e019417b90510302333c5d386050c0604f406681aa80cb00442b180650c0a41b42644065824e04040088019017e04a40388563001a04740328197030205d40bf814320a20b9c0b08c5f204606542bf8105020e0e4c02441ab98be408a0cbc129024e04740068065020202fc008801900e6158c2f08d8b09322e8435f82e718be065676d8b97205a2b4481185af163e2bb45c281d3069a26542c288d1015a0c3c3598480823b0474093c0110ac613dc33a83690991048621d9050823b02fc818410180220064094842d108204740908101032a049a080c42d108204a40908ccf0c060a7c5d38285023a01cc2b185e11b160f740088019030611dc09381010b09048608e8011003204a42b1812102c30ffc2c04121823a05d42168129017e18147b98603053e0a1423e82d506f1047621680110252158c27b84c91d9e3dcc131829e80230de4094811d199e18145d3800d04761804216801104c608d41f183bd087605f420385e30ac6019476d8e2f015602b406090230fc61ff44c08c23102601fc01a843f043a328c562411d802208ec2b1818102fe12d408e84c88023158c11d8073062a060425a81290021047609483b50c0213bc0d9811d00c102fe1bc812900e2158c0328d83017e3dcc5d384c9030204842c3816109d613dc030826f02aa24120b0cd830b9a15c2090c563095217347f940bf80ca04a42b180bf095208ec2e681ab0c0102fe2b180651b0604a409086010f720bdc34486f7017d04860068edb00ca04a40398563080e060421d842d199e04842f186050dd21bcc37b82111e9202bc18a8bc7195a24ac335899513022c146888ed5121626e2090c0730d12359c335831481c719ac33685d881771dbc09585de8167148c1f282630256241a058c7290e4e048a031c5c90b8e0b842f5816e804b371401b8c80803f02cc00f8b791d6a018a00fc063003e01941d287bf1db61f0401289d116be2dc45898557082a02c405d801d158902c60588025803e00945208062804b018c3df80b300ca3d8c1d28edb1bc6264c4c180250176038c2f48cd11d29038e05d87bf016601947b183a51db61ecc4e68ac319a2305c11140bb81c602cc3e187b50f66057c07a4025874a1efc76d80631bc6264c4c180b300ca3d8c73584f11e561ff466883d107a60a2c3df80b3003e01947b18993130613c43fe83bd207e117c4918995122e038c07b8e6b0f861ed42e285c1021e14141da8799089e057409081171136227444681bf01760094475412180ca02cc278845f1326018c3df8f63074a1f0417980e1124a165c10d8b4081c7038c140806281cf167c28a40e38666018e4d280b316b61efc0328f63003e2c3c3428e6b1db60e9465089931306334456087b50f663ab437080cd0b31007e00f8b4f1d561efc03280b31ec63b6c00f8b5b169e39ac3e08b5301c603dc0cb90770e86203c4cc8937132e257c4ca88dd01ce260c1c886851392114c1d28121164a2b042a1881d05d2377439986510e6210940318161069e0e320cbc0e3003e3ab44348ac101ce038c3e0801f16a60e943d98d9900121bcc55182df16a1039e07183910166007c5ad87bf1db6019434287c116a62d347b18e6b074a1ecc3d889931afa204c6e1880f207e101c5aa873d0e8641dc42380e7077a3e2c3fe871313021364285850d11f217042c0845e81cf1ed43d8871504c624cc1da847b1bce)) (q (ReplayFast.packedGroup 6 0x19ec68888b7006a0db416387e7061205c41e8808908aa01fc0fc8dc5082208b40e888a703c905c6592885312b61ff20a4c03d002639ac07187730ee2080c034883b00be01543b5856b0e0239dc410873d0fee1a145a78d1111ba0db413d87e7006a007c1f78cb304b201fc0ef80891506218477840e381c601a40098e6b1076017c01a805506da09ec3f387f70d0a185c00f8833080e2d3c16388610c921172071c069002639ac41d805f006a01541b6827b0fce1fdc342803d0c2e007c419840707de096406383bd078240fc17b827d0882080c33487150e260a7c27480c90b39031e0098e6b00d220ec104805e807b01a4009803d1cd502ce059805f82e22dd202ac01304f601a4735883b00be3a4437b80e30c322dd402a825903c6031a02ac069002639ac41d827b01c618645ba89d10c4e18ac02f8e910fce00d402a88e7130e0e9c1a9873319a20b342dd85ef0be2075c091903f03b6102c2734055806a0f3c02a837301c6004c13d855700be3a4437b87e711a2052403f82e91a46243c0e0865d0a360cea0a4c01300be40cc74840fb8296005a071c01300be3a4437b827b0fce00d43fb868501c603ec3348c3704b233444c388d11be240cc03f40fb802601a4735883b01662d5a071c069002639ac41d8b5700be3a4437b81c1018f146c059c71f067502261de83c105b240fc21e8c790292315a02fc01304f601a4735883b00be18645e7405f802601a473d8e6a80ab01a40098e6b006600f619d883b0551004e0348035003e1fdc00688491db61f8c009903f007a01fc02a86f900be00fc12c800b11b6264c6d7821703e21cf42718fe503da0cea02fc0690fee003442480550df200f403f8013207e3b6c01a82d100be096400588db11e6037c0808faa80bf015403487f7001a212437c8ead05a2158c01e8013003e185c1c486bb008e3dcc7e68c5f1c4e312c5d386ab1b263d7202ac013207e00f403f82f1001a00d476d80690fee21241b68091007e3ab48148da111b6260c4728563081e185c165403d801a3b6c009903f00d21fdc424803d00aa0cec02f800d012201be7568563003e1bba02ac03d06da00d40068edb002640fc207801f0c2e01bc0619029195e19743a68055132a264c68880b70e4a096480a837705ea32ec70081a10ff21b4c1b38f4b0dfa07cc79489c9169e022431283c480df00f40068edb002640fc03487f71092017e40b800504b100f6756837d00d21fdc00688490df200d476d8013207e103c00f86170ac60b44023824b00be394403787b90cd219d4355803d04b206dc3c880c708020a8201ec6f905a2011c81f800d1db61f8c184800b01f6264c16d8811049a1cf442e803d1e661c5a037c01f207e003476d86170f7a0e5417a856909ee09640878d3d0e7a38d202fc6f905a2011c0068edb067601bc059805f205102ce1be86f9185a1e4c39a406f8676003476d80b32052199c03740b38df2003476d805f80aa264c05b872504b2184480a4013801a3b6c3f180690fee212401a801f0c2e3ab4008856300be0cec0098ba101661e3c65780e3053233f428c81b90a621784095866b12d90a6630b801f006a01a43fb800d10923b6c3f18ead00be02cc009878f195e038c00887610ac62e841c2829881c73ab42b180110b523d2c2f08531105102ce756801f006a01a43fb800d10923b6c3f1805f06d201a43fb800d1092007c01a8edb0fc63ab402f80130166158c5d08caf01c60e161a5837704b20f3c19d800d1db6317c33383a5070e04040c78a8281c7007c3ef40b39d5a158c5d082fd067600440068edb003e185c37c837d05a2146405985a906860e8c1d780e312d902ce2b185e1174e149401e4013803e00d403487f7001a212476d87e31d5a017c2b180b3205201a43fb88490dda007c62f8013196d02ce0068edb006a01fc20a801f00d21fdc42487e31d5a017c19d85630022015439290150de6360c059821b05ee2c14079866b0efa218a059c07f006a007c12c838512f21f7c1c9836c80bf158c008861703fe2444717805f04c635ec2e185d50e2e02cc09585e309ea09643008cd10406101c4c385d311ba01fc66b821d01ae1c0a1d2c563001a007c30b9029012223dc81f840705fa1ef46c1838d8cd604ac6e04387801a3b6c700856306da007c30b8b4f012240fc17e87bd1b06199c3359029023a04ac2608ba712e61bf21c2c07f006a10544ca88dd01be0404201909715050dce5b8810116a50db6553810115450cee5b9810116a901a603483568203188430c80b99db6003413d407b803e04047564069803e185c034807b1cd63b6c31080b902e21c7c3958b55202a1ba475680c30203158c1b640b980f63b6c03486211cd6007c30b86ed0de6030c75683711f2901ee30b807b0de602e203dc03500d20cec006827b0c32185c0b8871f0e562d54748807b0dee1fdc26581011f190cee006827b0c32007c30b882f105611040cb87670ee23e340b84069803e185c034833b0de60dcc417882b08821d9c0cb437396de007c30b8e6b1d5a22a41b8c0110ac607fc717891104c635ec2ea87170bb23ccc763433b803e1fdc30b8b75067639ac4de8ead0ac61c7c5b9836d8baa326219dcb75003e185c417882b0882065c3b8833a80d3185c1b68e6b01861bb437480690fc90db601a903f07820dc45b8836d16e2) (q (ReplayFast.packedGroup 6 0x101c10585e91216260447c85c100ae171428e810f0112099c44c840501fe04cc0dec04d05de045a0dbc3090fee024481f856304f61edc76d82af132a264c46e8d111306242c34285e916e2037c55385ab1c66082c32e83671651069676d87e30fee0abc184801f0eca06943db87bb1d5a1afc2b1866504f6002c81f81b7132a264c46e89830392037a0dbcfed12f906963fb801f0c7a1d941a58013055e3b6c7568309034a26544c988d111ba260c48585e30b06037c0568cc91ea906961578edb0fc632842e541938a26184c0a68c0080173b6c3f187f70612007c1cb809100161d944c9844a80ff0bf40088563003e38bc48883651c4201fc7b9418b803e1bcc182418784d633046ff806a82e32ef42e640b1830e106447b401d8fc6261c4ca890b02e217c4058400f882a088c007801c82e318bc27281da82d342bc19a408b81160cb20adc01f06f610a40de834306820f7c00b81b30ba6086209ac4d90bf501160228a2b0a3d03b641d801f04be03b43b44123869e2a72090c83b189102a641d833f0679029617e801f1026203c203873d1e8636ec384866919321c545e580a904d202947644119984623e4409880f054617042e281690a3a0f6207fc08d026e045a071c11911320792064c953107a007c1bd833d039a317429b8ec4818f021483b40c392aa0f840de40b58caa30fa059c01f0e7a32a411240898c5e0a8c0f2407f84c604ac38b85d309ea080a03dc20710cd01a63748ce280bf13e438b404f917a2364676401b80ea20cc418801f1099004e756803d0026007c00d804f004f379462f401b807a317c12c8013003e185c00d8e6b107a394c81f800b1296236c1758d89007a0cec188836d009e02d42a9837300fe009c32e81f917c6101c418873d0b26049c350404f807a02ca00dc03d0676004c00f801b1b72017a00dc00d1db6158c01e833b012240fc027896d003e006a027c00d1db6185c01e833b0ac60db4048903f20521d34027807f03f21c9480a825905d202bc1a78d17080e007c6c180670d7e08ec25486890de6017a033c7b90719013e0068edb0ac6004c00f861706f610a45d082fd039a06e40278219055a0eec1d9812b07ba3dcc37f404f802610d4333804e80bf1c7c02f403d8026007c30b84371cd63b6c7568563007a042c334807b02c632443de903f09de0d7411b8090809f40ac02f403da02a013c4058e6b0026158c033803d0cde007c01f8db90dda15dc7b4822903d21332033d03f101639ac009801f0c2e030c39587e5181e1352027c80b1cd6004c00f86171d5a1cac3f2884706e100f6395805e802701a40098e6b1076017c1048067002609ec02785e913a21fdc34286270c5603fc2f885ef007a261c47a803500aa0db40348e6b1076017c16387e704b20f3c1b083a70e661164334812303b61044205807f0b5640fa033c05506da00d400987f7009e1a1407f821b050a0dac13d85e913a2189c31585f10bde00f447a80691cd620ec02f82c70e3e1ccc3fd833b0246116433481db080e1044205807f207e0bd414f82d6809f00f44c3895d11ea00d402a836d00d2004c735883b00be0b1c13d87e719a2096402781010c3e186c39589c91d221c7c3fe833b0e661cc41e98089026a048c0ad807f06e615ac0ed835505860b4c823404f80262d3c140827b0fce01a4735883b00be00f44c3803500aa0db466882590e62189c31589d111ea1ff439983d3011206fc091807f1146076c1aa90470b4e064a01ec069002639ac41d805f00aa0db413d87e7006a007c30b88dd007a031c07186190c56274409a837300ce0b0c39e8833080e04841f78259009e0f041e883d3011240fc0ad807f1eca13fc0d280c90509013e03480131cd620ec02f803500aa0db413d87e7007a185c00f80670e7a20cc203812107de0964063813501c6189c3158373058618644e88733036e013c0e888f3031605c20e8c7e710bd06de399873102b504860098e6b007a031c09a806704f6038c31580691076017c1b982c30c3227442f785f10e66056a033c0e3002639ac02a803d018e04d41b9827b0c322744313862b1a220db4034883b00be019c2f785f102420a0426086a503ee076c3998122826b19a4374876b175633143514067802609ec07186191cd601a441d80550242019c07180c7002600d402a836d026a0dac0b8c2850293086c756413580ce004c13d80e3007a031c3348e6b1a22237401a805506da01a441d805f058e1f9c00f8617026a05241e08089207e01fc58287a706e61ba43b58d5d1756354424a83151fc105264308458826b09ec30c89d10c4e18ac3348e6b06da007c30b84071aba3ec441983730ee60524101807f08c615cc3fc81ad0c7e0b7c1794067802609ec071861913a2189c315803d0e02344446e803500aa0db40348e6b1076017c16387e71016185c12c83cf06c20fbc6688407130226346ae88e310ca0dcc23086cf098a1ccc39881f30292019c0fb858d0d49019e0f081db03b2019c110812311da230c17781350536109a0a4cd1b08220a240f040e3807a00d402a836d00d2004c735883b00be0b1c13d87e70fee2d3c34280e30e7a1dac2b5814904b20f3c1b08cd1131226344af88650f1a192c2304149829201a40098e6b1076017c02a803d01c61dac2b587011cee1cf413d8b4f0c36187c3fb8685018e) (ReplayFast.packedGroup 6 0x28633c849103a21602043c3e904c60a440e9819a8077007c80f80031dc63ab400f82fd003a1afc33380851ab604bc64c8779044a19ac31c80c301a609ec76d87ed1cd618ec268883f132a264c4cb8d111246257c4dc8121007607c405085570232178c3ff860d0b8a13f4043810f0a7209c2050caa3164a214c5ab401d80063b8c06180d3010a09ec76d87ed1d5a0bf400f801902620074050866d17fa199406d8137023209ac47e80c71f0104667718085044a046476a4137803e0df484f82fe8233021476d883f132a34444dc899b10ca265c4af801f1ab641dc090803b060e0464609837f10a60d8416381f706822cbc4e0878d080e1c8c09f412196e62dc45a7865d0ead04661838c1310a60b1c4038a7f077a268a06dc6e903a9028675680031dc60214050852d20ee121404285290b3e0b3a050c01d05fa000c771808504f63b6c3f6801f01420df4735834105fe036c51f8caf20ee26543608d110232138472841199dc6021476d822502a240d2050c01d1d5a0bf40018ee30262034c0428edb04f602fc294861d014102fe09081ef100d028600e80031dc6030c0698085017e07bc0908967003a000c77180d3010a02fc0f78121003e04640508300824319dc0db411985fa0fac1d180170691036e7f6883e814300740018ee301a6028433b87c703de06da050c0031dc6034c042827b1db61fb417e883f1336219405f83bd01420eec2038f3b06c23bd483b40a181423ab205fcead05fa04c4403401d80063b8c042827b1d5a0bf400f81f1042606e40da82050f7a199400e819f01623b8c0428edb0fda405c81289a11176274a058cee3010a06542358b7d0d9e2aa201dcd5b204a0c84183401d80063ab417e801f1dc606e43de81ad0af1000e001837b003a02fc3f0801f039a00ec00f837b18ba07342148ead05fa02c435f866b1f820b52058c1b51b9a0eec7ff83df002900ee75682fd003e19a435f826b033d007600180bf05fa007c00e8db918be211c0ad401d80061fdc13d8edb0eee26f42f4801f06f6317421484530fee3b6c3f68ead05fa0ca41cb8f8318be155c710811913021ff41de8cc11f822eba001c7f7000600744de88491d5e1b942d18f82803b000c62f8003017e1fdc75682fd003e388400e85ab0cee00ec6ff80db0386143c31d84d101620ecc1da82691f82047600f8ff4816310ec21c80b081b700ec756801d0fee16ac33b87b7003e0bf471080bf013a160409985110a1a10ec21c863b09a202c64888539040500ee756801d0fee16ac3db8e0f1d5a007c17e8e21000612ba00ec003003a3ab400f82fd1c4202fc3db86770f5a0a4c1f3863b09a20f94058803b0a32244427485470a7102c617e8c57074602aa00ecead05fa007c35f87bd053e23f451f81bd18ad000e05f87f71d5a0bf400f80030cd216ac35f812103ba181a001c0bf00061fdc76d827b1a92187431685e910923abc3f68a27026d000e05f827b003e1bcc657800304162dcc5b8865d1db62a1c5948b1313a21fdc3f6801f19161d9415c8ac5154e0f3c06d811d016200744688d111ede07cc0e240039db609ec2f4801f0de632bc3f68c8b000604de4c98983014b06ac66882ae80071bcc00f8c8b1db609ec30e85e91d5a32bc05f87ed0006029205fcead05fa007c05f86e90cce05d464c8069026e0a9c34441378fee3b6c13d8849044a2c7483b8317207a1c7c79c878116a9048675682fd003e0a7c35f819f05f1031e063877e817f3ab42968c5e815310f409080a880e301cc03880be818f10e409b40c39086030a011c9d50d863072010c02100460c4a050c639108600b40508e6b010a02bc76d883f03a20bf40eb81c9100e0ef44cd8865003e06d41d0834106960df41bf825d09a61c7406341c9803e07220ebc01f003215947ea86be83a300b40508e6b010a02bc76d8639107e264c491863b0ef20bf400f85e30ffe183409886bf0cf2125c24c81d10f3202fc043853883a309ec08785c50aae39ba050c085003e20d405041c98cf21afa047c3cd0619022e047808a8263183c098417b998206cc0bd814b002907161e2869e837f0f94255868f03ba0c7412d41bd85fa0aac07dc0fb077500ae1e7827305d200aa0c0c2b7030214dc101416b88561dd209bc2fd05620ad42e983b301f60d22071c897079102361df82eb11ea23cc46888e5061a0e647fe829d02d6023409b80e2836f0c0c77241a5930e260446e8c23102643220cfc7190e2a08442988e72832704bc0cf41658022059411d812b07761e141348202828718140a1823b082d062e12f8260828718140b240bd803e0e3c61540898df20b42032c7f1121e094202bc1fd08220caa001c2af1db6242c4c388d10fee1f8c4078ca106120694048903f00ae0ae41e7827b00ca000c10540659026101c15c813305ce0bf411f818b0c6d000e76d890b131a21944c589370fc6203c39e83cf1d4e20fc2188065036e000c0c6865108c214ec15d8c5f0de61e72001c7e30112222c44c890b131624dc4c088f9130e2344409841905460f3c0c9800305da045c186830b0b8e02f40e28142836f37643a88b888327242c4c088f90fc6204c20c82a3079e02240f0889905c2171407f81bc82671d1c2c181930b09015e18482b91db61f8c3fb82af079e15343dd8563025e09ec048903f036e204c407862f1fda)))) (q (q (ReplayFast.packedGroup 6 0x1f1c03f806b0bf636ec26d88fd0a161cf40b58e5d1bfe3b6c04287ed1cd641dc3bf881901a226544cb88dd12be021c00c80bf03e2010c1748daf02460caa021cabb157a214c54b40198032133402140878006037c860881f03e202fa03fc26b0689019e00f807f1c420eac1cf867500ce006c00b827b080e000c1ce8397010e021436e8e6b20ee3b6c18f87ed1026264c4cd892310ca201c2f189bf09b61c5438c894d04061dfc26c815d01a217042e385570abe0fd45a789c916a22c3c1a6821501c6045a043c01f00fe38841d586750e3201fc097801709da1234707407f80ce04bc00d801704f6101c001801f047617343a0865300fe1c441dc80951dc6021c6ff87e709f214bc4c7809c812b0ef400f812f0e8219bc329827b00060e7404286390dba3e1c3ff8edb0a1601c43f68d570b0e028c22b8995015a06ac4688cc280ff007c09787410ca6173411d80670036005c13d8407000601fc36e8ee30fce025441d809d813a178c2f4807108ad027613d8ee30fce194c1ce80a104f63b8c3f3812f073a02ac06b9077146e35a41574095802e01fc36e8441003e04bc3a086530b9a08ec033801b080e000c04a80a5015601d40798beb013902962f18ee304f61f9c1ce80a1815a030422b8ed1013f0874157409584f63b8c3f3812f003e01c405180f308ae02ac2f480ad051a41dc39590b320ba0134563407f80fe021c71689bf100e0e8438b408780ce000c00f812f0e82194c00d8017080e3b8c043827b1db61fb401e8457034a17a40524087847604bc00180c100e202ac12a817d014216e203fc01f025e1d0433786530476019c00d8017080e000c39e870d003a0ee4220817d0f9608441de8edb01820214771827b0fda115c2f488ae80cf007c03f806708d2365203fc16b003e388433a84f307561c62033c003073a10bc00b8f99085a05ac097801b003e08ec2e687410772194c33782630e221c3403380ab00ea12bc7074075825e03cc46a807080cf3d8c13d8407018a0304030863b00723cb485583371f0500e62a386828037007c17b8e2100360f6c13f87c7013e1eb200dc01704f6034c77187e7003e101c001801b0f6e1534097829f0f8e0f0c39e801d08823b6c40889951326344449183450bf606fc26c803d0b8217a470a872b16ea00fc119401b803e0bdc71080031c5e2c146a987ad015605f400d801d0e2e098c1d082a0803b08044dd401b8e22241c1f2850d0a16161a00bc01f0ac638bc00b856302d639d427a86031ee617847c5826303020ee43dc8df8802f0044006840700060c7c22789bb002e333c0088466802f003476d801f0ac638bc0a18ee30fc6178c6bd81bb077a1ff44c08c230026204a001c01f05fa3ab4001800d0ac63b6c00b8e2106ca394464c86050c063dcc03f812b1dc635ac13188491e2626f430087e307723abc20383bd07ca42ac7968edf1f05005e001801700360dec1bb8003005a3b8c05782fd1d5a007c2b187bd001a3b6c008866d0cce19ac095801d080e10e449582031daa26043c285a1055d0076335866d0256414403a806680373ab400182fd003e158c3de801b0cce00e200dc003002f00b4674400385fa007c001843d00360df46788a0106860074828801700b6052c14b401d803a000c00f843d05fa006c1be83431d5a28040978e211f823a3463c857b0b05007600186dd1d59006e0018ead0dba3ab400e812f0036000c21e80c905fa007c12a808702b202842b98c57002e0eec15682190dd64142043c43d05fa09e463c814d002e0d2415682190dd609ba00ec01b000602a421e80c91d5a0bf400f813104aa025400e8087014231e411e814d002902860ac8404810f000c21e82fd0ae6021c62b4095998219dc13588848037000c21e80c905fa337400d80951b7609ac1008fff18ae061a04acead0006007c17e801b1c42337421e80c9025e01c45fc8c99052604ca00dc00319ba02a421e80c91d5a0bf400f80950d7e0284097801b1faa3f0200dc3bb0c0241446d6801a8143000c756801f05fa04bc66e843d0192315c1a1837f026502560018cdd015210f417e801f003a02541a4820f1b9a3b240a5823d0029025600180a9087a0bf40438deb06fe03bc81b817f1bbd021e0da80fb1b9900760018ee3087a11243398213216a37ac7bd847f037a0cf40d787d70129000e75680870006007400f82fd0d7e19c40508071825e1cfa01dc81f014d000e0018ee31d5a183c2f18e6b010a00ec043852d044a007c17e801d0d7e19c4061827b1db61fb4737855712d2264c49185c5021e01c40cc80a106fe03a406081068143000c771808500763ab4043852d014214a42d18e6e8143386483b40878076000c7718ead003e0bf400e86bf025e0284756801f010e000c771801d00760bf435f812f04f63b6c3f68e2101b6160c06080c681b718345f58748818f3ab400f82fd1c420df43ef86c119e21afc329812f0186034c04285830b023a34403811d19fa0ef420383a103e2355c03c89950e7a344411986a113ce2c5c5a98edf1515021e0018ee3003a00ec756812f0186034c042827b1db61fb417e801f03d61bec65782b9018e388404389bf0b0616040568c6d1d1a174c403811d077a101c1d08d5700f226544cd873d11a23444432823313ce09746848a9d15463b7c53a40c79d5a007c17e86bf025e) (q (ReplayFast.packedGroup 6 0x34434584a9051e0c540f3403f81a63b8c008803f1a923ab40698ee3000600fc00e80f5002237f438f86b8807329d42d18aa2803b0fec26e801d1dc6004401c8c5e807b3b8c0088c5e80733ab437881050de23ab400f8144803b207c00180a30de20044057839d003e02140168225067220d476d8381132a237406f81ab05d2017c0f8801b0cce127c85682a48037000c1ce88351db600440428225005a02bc1c0899511ba037c0d582e904f6122c25085570b46243c32b8a8c803300444ac40178e3e3b8a00ac7ed05d20d3465085e5048634644ca8993193e06a446889230b8a17040498167090e088444d80ff011e045a008cead0006005c00c873d002215342b1827b025e06cc08780151f321b7476d86650bf61fb41c084d919ce264a00ac017002204bc0d98563021e05ec13d854d00323b8c00a8187086e17ec76d803d0fce1cf426c80390b910056771803d0022158c13d87e7002e04bc0d9810f02f609ac2a680190e7a000c00f8325002a20bc76d86b11326248c09a85c8802b3b8c00b8011025e06cc087856304f61f9c2a6803d0bf613642e489271a2233040a5801500e624843db807f037e006439e801f0b120c6c066831d0fbe06dc3c786af046614ac395848a8023006439e8017003e38bc00e801104761d0408f812b024a1c3410083b30036178c1de8edb1cd6010c3068d291dc5010e7c386128037007c717801d0022006c3a04011803a005c00f8e210cea0ec438c848d002225ec5ee4011803a007c71083b10cea1c6424684ed09b238bc008810f0b0209ec00c873d0bc6184c36e8edb1cd61fb42e380399446203a00ec01f002e006401c8e210086016c2c284a5003a0182033c5830b0a1294309405b803e38bc00b80190072004413d80431c420bdc17386750906000c1ce80ad1a6a019c771803d00b61f9c035826304d21c3c03084ff094a0ccc2c088550bc601c43ad8d8920ee027c51b40718a6a12dc39e801f00e2104c74f878f0d5a1dfa038cedb073a155c77187e70d6226544c98d29123a243c491828320ba16542e2865b193e038409c847280d719d41db8719110a1b5a008c01117c9016e00f8e2105ee2b0400b80671dc6000c1ce827b0d0a016c3f38d89013d019e31c86450ffe26fc13183b680b73b6c7358003003e388417b867500321cf400b839d1dc61a1421f8d29161e0ef42098e9f076e1e3c13190770e5601845a884a510a9010e00f8017003200e471082f70cea38bc001804302aa055c065814f076e0594403852704d21c3c70584a900b5017e48c832f21462c3a02dcee304f6016c3ad805f0bd22f3c70a405b9dc600f413d87e70e7a3b6c31d81831222080c3b6880f04623e0c1fe88368087007c00b80190072010c246870f12f6161a021c01f1c5e005c00c80390cea1c64008805b1c420bdc2c181710bc626fc0a9804300be18ec0c189110275017e771827b0e7a007c2e882010eb60d7c38387d90df60e3c02f4043803e388417b8ee304f619d400c873d0006035c22380f100e605fc02184370ba21d6c02fd07700ce017c4c340678fce433a02fcd1104660176395894280873b8c01e873d003e010c3ee87df021a1e3c02486f116b1010e76d839107261ac41a88363132a23742cf85b4807308ec68f8740803b1ee411d848d141d006600c801d04761ee46dd8263025e1c4c5e584ed1c16018200ec01f002e36ec00c801104d204bc71086bf193219bc388801d076a00e40c985810b062fac2878e8d09a2017c6ff8953008618ec02e405f803e005c6dd86bf0cde00e471080710032134409785831d1a031464c858117d6143c00e8711002209a43628f990c76067402ec5390306080a01cc017003a0ed46dd812f0032098c0ac80610a26161400c82690072080c00f80171b76004413189bf003a0ed40978e210f5a3a342fc8953008618ec0c14043803e11bc23a87dc8073007c00b8dbb0032004413d8263137e3b8c3f3801d076a056403085e3077a1afc388866f025e32647108003073a01cc02180ad0f5a03042fc89530c7600e479690ab05d20c62021c12f00ea02aa00ec019003e36ec0978e2104c6047c04d806111aa007c6dd86bf1c42006e04d835a802309a4131801103fe3dcc101852f0f0a02ec1d88c628033005c6dd801f0032006c3dc8ffb0475006e710812b0775006600b8dbb003e006400d8e2101360eea00dc01b1b7604bc3dc823b0dae1c6a00dc019002e00746dd8c8f0e2a0f947c38f8b0f7219d404d85f88033006c00c801d8a1a1c5a00cc017003625ec00c401b9b760d6200ccdbb025e007c00c87411796161200cc01700c21ee41b7861306b5005e001801f002e0eb41d781791c420064095809b0d7e006c00e835b00861b74306831f00bd010e00b83af0032007c1d68e2101361afc0018179003600741ad811f0256010c0d186128087006c0018017075e007c1d68e21003204bc095809b02f2007438b84f9124214342c3401b803e005c1d680190d7e194c710812b04f604bc64c811f01360ebc1d1840700060e747cc816b085e09fc00d80431b7201e40e38717068e161a021cedb1e5a3e0c17484de80373e647b18edb04f6101c39e875d06623e0c79688190aae39fa00cc01f002e0eb471083af1c5e19dc2b1805d0d4d005e2038003073a007c00b827b0036019c717867704d6) (ReplayFast.packedGroup 6 0x2a9c005808520ee2c4c001903f158a00445b8800f00023b6a007c00f176900460018a87001600441608aa70016021483b8003207e007c01a8b6f0dd2368c048403596262b141b08003207e0efc70f82c70a410046001903f1d5e20d4048400b950e2c4c7718ea7167a0044020800b11e62dc401e8035073a0dfc13a8da512e100d65538003207e376c4128b7480232a1c771801f213e02244b8400b950e3b8c7538b3d0d26000c81f8011007a2b145948013001620ec01a907680832a1c7538b3d000640fc05b8ac5007b01240bb4011800640fc00f8eaf19560042000ca870d26000c41a800111b600f47bb82e2807b007c4654001906a007c46788cb106a1a4c589800d000640fc00f8aa71eee006c0008cab16de27ec56240358d9a2d3c2608693001a09ec2ab8ac50006387c81f87f5003e3b8c05b8ed711b623cc48d8b730b2a035c1368b13000640fc00f8aa705c62ddc1bf8295080e3252013c2b30101007641a8000802f20d4001893a802b000c81f839d05e2279446b88c91e09003e3a1900c80130ca400780151546005c0048018802f003c55180171f320c447c14017801e0ca400a8aa3001a000c00f80170cd21bdc28d86891922248429783ec802f003c551801f134a232c41a8f82802b003c006827b000640fc00f8b4f154600540428db919f202247718b0f158223a42448a82802b2d541948b57002a005c00dc003003e20d40c5401596ae2a8c5aa831107e5003e10f8329000640fc007801500322c3c5ab8ea908460ef44ed40198006263c3ad80ec802b36244d2400f843e0ca4001801f001e3b8c04282250c660984203867f19be36241f8886e801f003c5a7401185c62b1405b88da801f087c001903f0652007c5aa8b25024e003c56080f515060b74587871f004e2d5a007c65d03f2087c001903f05e20ca405b834f116a236c4a58d4b17c6367c7828f530e9e2bac0b68d89097e076c54188c5008208ba001c01f003a0054423803d00063a7c0294003803a0054423800f003e000c74f89b6800700f400d87cd007a007400a8847003200d4771800f00060e74174801b002202bc00f8e9f008a2a3453f865d0da6119400681731db501162d1803d803a0054423800f00060e7400c82e90036004400f8b4f16e22dcc553865d1d3e2ca46d38a86802b00d47718013003a003c00d8003002202bc11280151db620fc4ca8d1120ee08e401e8b7119ca166a01ec0351dc60044299403591060072007c00f007a3b8c05e8b0f162600d41c98630806b0044016827b001e02f4587855700362c5c58c803500060e7400c82e9003e1f7441a8bb31db500f60078011003e1fdc1578def0259006600c801f003a211c01e8e9f13cd00f600f80851dc60044013401d801e0aba00cc00f0022006458d8b191576034c00b4019803e00640698ac1158a21146e940199daa152c00c81e300790066771801d1d4e006200ecee30026005476d83830022089400d80af00060e7432182311ab6036200ac01b002220f4217828a801f003c33d8011003a0052015c1cf02bd005683b800f0cf6004470680d31e76000c1ce82e908da09ec112801500363634057871d0d862d542228b2e802b003c00d801117123c84008801b1712003c04287251dc5003e0088015010a3b8c62f8015001e390c76d40159d5a003c76d80110dba3b8c7d0800f1db63ab436e8ee30022352483b859f001e3b6c75686dd1dc60044256400f80360044057800f00060e7420a8ee3010a355c4cd8865132a344446e802d20ee202c7358225003e00ac1748c9f069a00545a98b51169e08e402b8215213e2a0c70180dd031e0ef41e582871b9e31c200ac003073a003c771802b069a003c00a8ee28057034c76a401581a63b54008802d04f6155c00d80af00060e7420a80851aae266c43289951a2241dc4058e6b044a0e5c00a85e3100e0ef422c845b0f16193c090400f80060e7420a8453002202bc03089951326266c46888dd1a22260c4328ead008a016c1748cd1069a305401585e3001d016e0088c5f00060e7420a801b003e2b245608ac50356427c54b907917362f8a022c453000601844ca8ead0022317c10d801b008e3f3402282251ab6016a022c0030022317c00d8ead0436011c7e6806b08a6000c03089951a22006c756801118be0ea410d804500bf04a45a940459a22006c00180110752086c405805f0b3e396c022406b83122ca202fcd110da600e41d4405b9a222374001839d082a006c008801f04363eec1188cb31825011600d800300220bdc10d805b008a3f340d381210b46145402f8d251515018600d8003002202bc009897c80bf2dfc10d8a8c80b7033c3be8374803b0214674401b8006007c756801d0036010e37480d1007f12a4333807a8037006c01f801100060e741cb8c5f1dc602140168883100e200c79d827b0bc620d42948edb0c3a39bc2ab9077002a393200dc01d00b60124008804318be3b8c7568f870c1a20043eb8003073a20d476d80af010a0894016827b007e220c294861d101e26544688f3b05d20fac1de801b20ee22c472680ad20f20c3202dc0110086317c7718ead1f0e18344008003073a20d476d80af010a0894016827b003a220c294861d101e266c43283bd003e41dc3ef8e4d0696105422c8eb1058e1072021c03f003a3ab400f86670dd2))) (q (ReplayFast.packedGroup 6 0x4542068a070036008454489a905ca1954361892512960092010c0071db6000c000801d207e0efc006827b130e30840108ee280472a0c010c20d002d001e00c839d003a000c81f83bf08120054503800b0056007c00388e7132a0e646ab8913049e152439e8225016619bc0b4871a800f007400c839d00020d34001903f077e102401580070042187431180231506380c3d280448047005c01080551dc6202c73580010c4a188c30e800700320e74001903f0812237400e834d002a281c1df88d1061a022c46b80f70ec609dc0188b391c6a22444808d2c8043001c00c839d003a0d3400a8003140e237481f88d701ae0efc468830d015a005c0158d7d0aa2266c1c98865117a06140834007803a001c00c839d069a000c81f83bf11a2102446e8015140e0c3404580210002008c65889931336219410a80290b3a15bc1cd85590cb23a82014c019073a00741a68003207e00041df8cb11336219445e818511a2237400a8a0711ae035c18680ad002e0e4c0834007800e250c000400780320e74001903f000e35f40148994800f202c00b80551cd63b8c0038eac805300641ce801d069a00540018a0711ba24640f888d1005e40fc1df8409002e00ac6be8551133600b44328028805f00641ce8001003a0d34001903f077e102400b8015140e00ac0808cb1132a266c68c88d110ca07c422c82bb01ce00b637b8003207e0e4c12281c11b0d00ae001903f0fea1fbc05c401d802a2b047428000802f005c01540078016000c003802c802f005c00c801f003a010c0174037807e1a22017c01d001641dc0178b150e561c747718b19106a025a017c01d0016005483b802f158e1cac7718835012e3cea017c00b000640fc00c9077073a10241df802f11822aa4132800d04f62a8c2ab8019135a2aa400a836d003a000c503903f106a025c4008aad0bc6195c032402f803a000c81f800b000223cc05b8ee3106a025c737859f0ea50076404800b002a000c81f801920ee0004349801d1dc628bc2119057016e167c479806c803b00641ce8693000640fc006827b0fea002c00a9077002e15bc5038001003e1fdc41a801b04be200c0588197077a05743ed89e30e7a007483c8ea915462aa44d685570b46195401e8925120603844a581fb03ea00dc2f6401d961e2a7458a85570169005e00e80171dc50076015800d005e09ea00bc02b001a005a00dc00d0032007400d402f9d4e00bc5864045811a244a01ec655077e10243fa8cd7009e236c0c688cf124a1f142af839a805f00641ce8003207e10243fa800b002a000475385e9168a2afc1f78aa0802f005400b40199d5a00540008ed10016006483b40238fde103c76f4019800640fc1758045003200f40058001003e009c46582d1213e1b040178edb10921d8c13d8e6d1e7e26544cb89451a22257c01180470b3e3e742108b2a808f1d0c5878b2501322d4471a87550e5a044c088841e805f0064013801f213e232c0178000807b207c023803c808b00640008039056500f61be800b002a007c3788103007500e6000881f0f9d006600c80271d5e0abc015800d04f620d440480011dc617a400980150006415c81f87f5001641dc1bf801f1172263443280391c562b045518f93058e0d84230804d030a02b47fc4039800217a4001903f1172260447c89870fea155c2cf85b10b8a270408a803905d6243c32f866104421cc4399816e8073005455e403585f6011200cc02b0016000400c86e9004e3abc83b802f906a01747714019801a002c00a8001003e32bc0ba8357106a3b8c83b80192076039c02c4019803e19bc3b58bf90d6a05a4368400b810a3b8c00c8edb005e022434880150002000c81f80130356002c72c402f803200ae00a801080330214771883b1c8600ac00c8c5e8057000475782b2802b3ab400a838b003e05dc3ef80cd04a60124120811b00ae00ac193812f06ba221c0334015802a007c666803d000200bc7768752805f005402386f71976092200ac0350002017c0008035005e0e7400a859d01ce0022017c03d005e3b8c01c8015061e317a00ac02f1dc600d401c8013007a02bc0018edb002a129c4ca899b1a2221947f78d0b0d821bcc5d64039a0ee00bc771803d0a7900be01e8035005e006c001903f005e0e741788479007a00b401a8085044a02bc0008edb0c82345c11381f9007100be01e802d010a00d40018c69106a3b6c113803d005a09ec63488350b3a00d40428d5b07f200f41128377006a212c057800100063b6c30e85b7132a344435081f1181a15cc0be80ef005d00560098003207e1fa400a403d800200f415940159db6000c32084791a2a005201ec003003e0e2c01e8ead02ee1f7c066821b0fba20d4024824102360c9c09780d5036100f60a4803d00a63ab402bc01f019a232c08d8235025e2a42029c01f071618f201ecedb006a000c00f805300de39ac01e81cb05260c8c3db85550ff2173c2b9403d800640fc771803d09e23a9c7958b0c80a703d4756404580c6179c2e34035806a00047538b25167201046de40359d5a00d4020c0eb021100d60738000805f0bd400f8a03057a0682007c72b1dc5002e05b899280032d3c0178a87001e207c005801f150e003c0428b13000640fc5b880011db61fbc20785f71aae2654688909f046500460019040801f3ab40058a870396) (q (ReplayFast.packedGroup 5 0x40018ead000a002c421859f150e086c4de400b803e00044ba80028013002c004800d800e000c0008aa31f061bdc09e400982820002003c001003e35c4001cead0012001c00080030e7200ec6278edb073a003477140038006001c6ba80008007000c83b400f8b3e0012001c0011f32003c004800100063e644598d8920c9002600380010012210c771883d1db60034034839c801b004c0028003207e35f44c980b71eae2b02004c01f0002001c3748667189a306c01b40078002001c0068009003e36e40084009800e002400089af1dc6001400980150456003400089af1dc63b6c75680050056000c81f80831326392403e85630006042c0b18190802b001c0068001135e3b8c76d802b000640fc2fb8ac5002a203a004c001000e26bc771800d1db600ac001903f001220fc76a80158106264a004c007000226bc0098ee2800f001c00080091db636241594009800e09ec0028003207e00241ce80151dc6012c1154015800e000400f8845056500260038005000201dc842859f0002000c00f8f831bde2cca003c27b0012001a005c5a7000900260008003207e210c423883d1dc62b145b88b4f16ea3b6c05b89931019001e0028001003e2d3c74f84b2800b3ab45928b290002001c03b80071dc600240058edb048e0012005c0010e1620f421986e90db628b2002c0091dc60004003837b086a2cc4001903f000a2af465c800105ea0dec72f87ae80130004001903f003e00240738d891d3e3b6c4238005106e086c55e4009965a3b8c0008007000640fc00f8db9166220dc18881471db62af43a180b7132635fa003c101000200ac001903f003e0e740738d89108a3a7c76d8ee3108e106c4098993016e2af407a8161106d0006157801700320e740038edb0002009c7538b39103e00245a940018002039c0058003207e00641ce8409003a0d3400d88dd1cd2001c76d800d04f6155c00a8017140e00ac010890f0d3600e2010c0190002344400b80150006281c015801f0b3e427c48782d10d822cb459586991901002e00b881f000e3b6c00b80330de2000c81f8019073a102400e801b11ba351c0059077003e2a3438f8da31dc5006e000800b002a000c81f8019000e3b6c006907704f60e7400e834d077e102400b8a070056007c47388f5124e261c1cc8b69081a085445e8459058a0afc6108ee3106a097c01181970202155c3ed873d003600cc25e86a91352039407e8257050e179c01a82c9098621da00dc0071db6000c000801d207e0efc006827b0016005400c9077130e30847718835003e097c0cb87db0e7a0e7420488f516d2008c2ab834d08b20afc01588e71ffa) (ReplayFast.packedGroup 2 0x3791d5a000c0008041000a014400280031d5a00040208eec800300045a9800f16e1000600280070b220002003c0050b4e00060028001150e167c54140018012087c34980071d5a000c000801f0826086c37d4009803e0004001800901f20032004c009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1847690 : (runProg 6 (evenMask 217) (s1847690,get4 s1847690 0) p1847690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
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
  intro h44 h54 h58 h59 h64 h100 h107 h112 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1847690 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z924,Z3951,Z924,Z924⟩,Z1531,Z2351⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3388,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4021,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1639,Z2570⟩,⟨⟨Z556,Z3645,Z556,Z556⟩,⟨(R u121 Z1258 121),Z4085,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u6 Z1909 6),Z2700⟩,⟨⟨(R u71 Z732 71),Z3873,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1412,Z4149,Z1412,Z1412⟩,(R (R Z2164 u108 108) u122 122),Z2858⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3246,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z952,Z3967,Z952,Z952⟩,Z1552,Z2388⟩,⟨⟨(R u65 Z405 65),Z3470,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1129 7),Z4037,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1716,(R Z2616 u59 59)⟩,⟨⟨Z613,Z3729,Z613,Z613⟩,⟨(R Z1318 u122 122),Z4101,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1978 7),(R u54 Z2756 54)⟩,⟨⟨(R u1 Z795 1),Z3897,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1456,Z4165,Z1456,Z1456⟩,(R u44 Z2229 44),(R Z2911 u118 118)⟩⟩,⟨⟨⟨Z161,Z3301,Z161,Z161⟩,⟨Z993,Z3984,Z993,Z993⟩,Z1576,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z451,Z3522,Z451,Z451⟩,⟨Z1174,(R Z4053 u107 107),Z1174,Z1174⟩,Z1754,Z2647⟩,⟨⟨(R u6 Z648 6),Z3775,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1370,Z4117,Z1370,Z1370⟩,Z2025,Z2808⟩,⟨⟨Z845,(R Z3915 u100 100),Z845,Z845⟩,Z1485,Z2297,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3333,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1037,Z4001,Z1037,Z1037⟩,(R Z1613 u64 64),(R u57 Z2503 57)⟩,⟨⟨Z490,Z3579,Z490,Z490⟩,⟨Z1210,(R Z4069 u112 112),Z1210,Z1210⟩,Z1866,Z2665⟩,⟨⟨(R u7 Z691 7),Z3830,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1386,Z4133,Z1386,Z1386⟩,Z2086,Z2837⟩,⟨⟨Z884,Z3931,Z884,Z884⟩,Z1511,(R Z2328 u125 125),(R (R Z3104 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3210 u118 118) u122 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,(R Z3955 u100 100),Z929,Z929⟩,Z1535,Z2363⟩,⟨⟨Z368,Z3412,Z368,Z368⟩,⟨(R u70 Z1091 70),Z4025,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1661,(R (R Z2588 u118 118) u122 122)⟩,⟨⟨(R Z577 u108 108),Z3663,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1269,Z4089,Z1269,Z1269⟩,(R u70 Z1935 70),Z2713⟩,⟨⟨Z749,Z3877,Z749,Z749⟩,⟨Z1416,Z4153,Z1416,Z1416⟩,(R (R Z2169 u108 108) u122 122),Z2869⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3257,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z964,Z3971,Z964,Z964⟩,Z1561,Z2394⟩,⟨⟨(R u65 Z412 65),Z3491,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1144 71),Z4041,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1727,Z2624⟩,⟨⟨Z622,Z3739,Z622,Z622⟩,⟨Z1322,(R (R Z4105 u100 100) u112 112),Z1322,Z1322⟩,(R u71 Z1993 71),(R u54 Z2762 54)⟩,⟨⟨(R u1 Z808 1),Z3903,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1462,(R u44 Z2233 44),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3314 u112 112),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1001,Z3988,Z1001,Z1001⟩,Z1582,(R u44 Z2442 44)⟩,⟨⟨Z459,Z3548,Z459,Z459⟩,⟨Z1184,Z4057,Z1184,Z1184⟩,Z1769,Z2651⟩,⟨⟨(R u70 Z664 70),Z3784,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1374,Z4121,Z1374,Z1374⟩,(R (R Z2059 u100 100) u112 112),Z2814⟩,⟨⟨Z856,(R Z3919 u107 107),Z856,Z856⟩,Z1490,Z2302,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3351,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1045,Z4007,Z1045,Z1045⟩,Z1617,(R u121 Z2519 121)⟩,⟨⟨Z503,Z3596,Z503,Z503⟩,⟨(R u57 Z1220 57),Z4073,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1881,Z2675⟩,⟨⟨(R u7 Z700 7),Z3839,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1390,Z4137,Z1390,Z1390⟩,(R u121 Z2107 121),Z2841⟩,⟨⟨Z894,Z3936,Z894,Z894⟩,Z1516,Z2332,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3233 u59 59) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,(R Z3959 u107 107),Z937,Z937⟩,Z1539,(R Z2377 u112 112)⟩,⟨⟨(R u1 Z377 1),Z3424,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1105 u118 118),Z4029,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u65 Z1676 65),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z590,Z3690,Z590,Z590⟩,⟨(R Z1294 u58 58),Z4093,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1946 70),Z2745⟩,⟨⟨Z760,Z3881,Z760,Z760⟩,⟨Z1420,Z4157,Z1420,Z1420⟩,Z2181,Z2892⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3261 u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z975,Z3975,Z975,Z975⟩,Z1566,Z2399⟩,⟨⟨Z427,Z3501,Z427,Z427⟩,⟨(R u71 Z1152 71),Z4045,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1743 u100 100),Z2629⟩,⟨⟨(R Z631 u69 69),Z3756,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1347 u59 59),(R Z4109 u100 100),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z2000 71),(R u54 Z2767 54)⟩,⟨⟨(R u65 Z826 65),Z3907,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1471,(R u44 Z2240 44),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3318,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1006,Z3993,Z1006,Z1006⟩,Z1586,(R Z2459 u64 64)⟩,⟨⟨Z468,Z3566,Z468,Z468⟩,⟨Z1191,Z4061,Z1191,Z1191⟩,(R (R Z1796 u100 100) u107 107),Z2656⟩,⟨⟨(R u70 Z673 70),Z3792,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1378,(R Z4125 u107 107),Z1378,Z1378⟩,(R u57 Z2070 57),Z2820⟩,⟨⟨Z870,(R Z3923 u112 112),Z870,Z870⟩,Z1496,Z2311,Z3083⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3375,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1054 u69 69),Z4013,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1626,(R u121 Z2528 121)⟩,⟨⟨(R Z524 u107 107),Z3614,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u57 Z1229 57),Z4077,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1889,Z2682⟩,⟨⟨(R u71 Z717 71),Z3858,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1402,(R Z4141 u112 112),Z1402,Z1402⟩,(R u44 Z2118 44),Z2846⟩,⟨⟨Z898,Z3941,Z898,Z898⟩,Z1520,Z2339,(R u57 Z3122 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3237 u59 59),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,(R Z3963 u112 112),Z947,Z947⟩,Z1544,Z2383⟩,⟨⟨(R u65 Z396 65),Z3443,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1120 7),Z4033,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1685 65),Z2607⟩,⟨⟨(R Z602 u5 5),Z3716,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1303,Z4097,Z1303,Z1303⟩,(R u7 Z1967 7),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R Z789 u112 112),Z3885,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨Z1450,Z4161,Z1450,Z1450⟩,(R u44 Z2225 44),(R Z2906 u118 118)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3294,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z982,Z3979,Z982,Z982⟩,Z1571,Z2424⟩,⟨⟨Z440,Z3512,Z440,Z440⟩,⟨Z1158,Z4049,Z1158,Z1158⟩,Z1747,Z2643⟩,⟨⟨(R u6 Z641 6),Z3763,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1355,(R Z4113 u107 107),Z1355,Z1355⟩,Z2005,(R u54 Z2776 54)⟩,⟨⟨(R u65 Z834 65),Z3911,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1479 u125 125),Z2276,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3323,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1027 u5 5),Z3997,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1609 u64 64),(R u57 Z2496 57)⟩,⟨⟨Z477,Z3572,Z477,Z477⟩,⟨Z1200,(R Z4065 u100 100),Z1200,Z1200⟩,Z1852,Z2660⟩,⟨⟨(R u70 Z679 70),Z3826,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1382,(R Z4129 u107 107),Z1382,Z1382⟩,(R u57 Z2078 57),Z2833⟩,⟨⟨Z876,Z3927,Z876,Z876⟩,Z1505,(R Z2323 u125 125),(R (R Z3099 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3382,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4017,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1635,Z2537⟩,⟨⟨Z528,Z3620,Z528,Z528⟩,⟨(R u121 Z1251 121),Z4081,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1900 u69 69),Z2691⟩,⟨⟨(R u71 Z726 71),Z3863,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1407,(R Z4145 u112 112),Z1407,Z1407⟩,Z2148,Z2853⟩,⟨⟨Z907,Z3946,Z907,Z907⟩,Z1526,Z2343,(R u54 Z3167 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z925,Z3952,Z925,Z925⟩,Z1532,Z2360⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3390,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),(R Z4022 u107 107),(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1640,Z2571⟩,⟨⟨Z574,Z3651,Z574,Z574⟩,⟨(R u121 Z1260 121),Z4086,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1914 6),(R u54 Z2704 54)⟩,⟨⟨Z735,Z3874,Z735,Z735⟩,⟨Z1413,Z4150,Z1413,Z1413⟩,(R (R Z2166 u108 108) u122 122),Z2859⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3247,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z953,Z3968,Z953,Z953⟩,Z1553,Z2390⟩,⟨⟨(R u65 Z408 65),Z3472,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1130 7),(R Z4038 u107 107),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1718,(R Z2618 u59 59)⟩,⟨⟨Z616,Z3733,Z616,Z616⟩,⟨(R Z1319 u122 122),(R Z4102 u100 100),(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1979,(R u54 Z2757 54)⟩,⟨⟨(R u1 Z798 1),Z3898,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1457,Z4166,Z1457,Z1457⟩,(R u44 Z2230 44),(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z163,Z3303,Z163,Z163⟩,⟨Z998,Z3985,Z998,Z998⟩,Z1578,(R u44 Z2436 44)⟩,⟨⟨Z453,Z3524,Z453,Z453⟩,⟨Z1176,Z4054,Z1176,Z1176⟩,Z1757,Z2648⟩,⟨⟨(R u6 Z650 6),Z3776,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1371,Z4118,Z1371,Z1371⟩,Z2028,Z2811⟩,⟨⟨Z847,(R Z3916 u100 100),Z847,Z847⟩,Z1486,Z2298,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3335,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1039,Z4002,Z1039,Z1039⟩,Z1614,(R u57 Z2505 57)⟩,⟨⟨Z493,Z3589,Z493,Z493⟩,⟨Z1213,Z4070,Z1213,Z1213⟩,Z1869,Z2666⟩,⟨⟨(R u7 Z694 7),Z3833,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1387,Z4134,Z1387,Z1387⟩,(R u121 Z2096 121),Z2838⟩,⟨⟨Z886,Z3932,Z886,Z886⟩,Z1512,Z2329,(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3211,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,(R Z3956 u100 100),Z931,Z931⟩,Z1536,Z2365⟩,⟨⟨(R u1 Z370 1),Z3413,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),Z4026,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1670 65),(R (R Z2589 u118 118) u122 122)⟩,⟨⟨(R Z578 u108 108),Z3670,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R Z1291 u58 58),(R Z4090 u100 100),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1938 70),Z2738⟩,⟨⟨Z751,Z3878,Z751,Z751⟩,⟨Z1417,Z4154,Z1417,Z1417⟩,(R u44 Z2174 44),(R u54 Z2872 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3258 u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z966,Z3972,Z966,Z966⟩,Z1562,Z2395⟩,⟨⟨Z417,Z3495,Z417,Z417⟩,⟨(R u71 Z1146 71),Z4042,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1736,Z2625⟩,⟨⟨Z625,Z3742,Z625,Z625⟩,⟨(R Z1344 u59 59),(R Z4106 u100 100),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1994 71),(R u54 Z2764 54)⟩,⟨⟨(R u1 Z811 1),Z3904,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1465,(R u44 Z2234 44),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3315 u112 112),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1002,Z3989,Z1002,Z1002⟩,Z1583,Z2444⟩,⟨⟨Z460,Z3550,Z460,Z460⟩,⟨Z1186,Z4058,Z1186,Z1186⟩,Z1784,Z2652⟩,⟨⟨(R u70 Z667 70),Z3786,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1375,Z4122,Z1375,Z1375⟩,(R (R Z2063 u100 100) u112 112),Z2815⟩,⟨⟨Z860,(R Z3920 u107 107),Z860,Z860⟩,Z1492,Z2303,(R Z3050 u107 107)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3353,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1048,Z4009,Z1048,Z1048⟩,Z1618,(R u121 Z2522 121)⟩,⟨⟨Z506,Z3598,Z506,Z506⟩,⟨(R u57 Z1223 57),Z4074,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1883,Z2677⟩,⟨⟨(R u7 Z701 7),Z3840,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1392,Z4138,Z1392,Z1392⟩,(R u121 Z2109 121),Z2843⟩,⟨⟨Z895,Z3937,Z895,Z895⟩,Z1517,Z2333,(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3234 u59 59) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z939,(R Z3960 u107 107),Z939,Z939⟩,Z1540,(R Z2379 u112 112)⟩,⟨⟨(R u1 Z379 1),Z3425,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1110,Z4030,Z1110,Z1110⟩,(R u65 Z1679 65),Z2594⟩,⟨⟨Z596,Z3696,Z596,Z596⟩,⟨(R Z1295 u58 58),(R Z4094 u112 112),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1949 70),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨Z761,Z3882,Z761,Z761⟩,⟨Z1421,Z4158,Z1421,Z1421⟩,Z2188,Z2894⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3263 u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,Z3976,Z976,Z976⟩,Z1567,Z2401⟩,⟨⟨Z431,Z3508,Z431,Z431⟩,⟨(R u71 Z1153 71),Z4046,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1744,Z2630⟩,⟨⟨Z633,Z3757,Z633,Z633⟩,⟨(R Z1348 u59 59),(R Z4110 u100 100),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z2002 71),(R u54 Z2768 54)⟩,⟨⟨(R u65 Z828 65),Z3908,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1476 u125 125),(R u44 Z2241 44),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3319,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1009,Z3994,Z1009,Z1009⟩,Z1587,Z2488⟩,⟨⟨Z469,Z3568,Z469,Z469⟩,⟨Z1194,Z4062,Z1194,Z1194⟩,(R (R Z1797 u100 100) u107 107),Z2657⟩,⟨⟨(R u70 Z674 70),Z3816,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1379,(R Z4126 u107 107),Z1379,Z1379⟩,(R u57 Z2072 57),Z2821⟩,⟨⟨Z872,(R Z3924 u112 112),Z872,Z872⟩,Z1497,Z2313,Z3085⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3376,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1056 u69 69),Z4014,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1628,(R u121 Z2529 121)⟩,⟨⟨(R Z525 u107 107),Z3615,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u57 Z1232 57),(R Z4078 u100 100),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1890,Z2684⟩,⟨⟨(R u71 Z720 71),Z3859,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1403,(R Z4142 u112 112),Z1403,Z1403⟩,(R u44 Z2121 44),Z2847⟩,⟨⟨Z902,Z3943,Z902,Z902⟩,Z1522,Z2340,(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3242,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z949,(R Z3964 u112 112),Z949,Z949⟩,Z1547,Z2384⟩,⟨⟨(R u65 Z399 65),Z3445,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1124 7),Z4034,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1687,Z2610⟩,⟨⟨Z609,Z3718,Z609,Z609⟩,⟨Z1307,Z4098,Z1307,Z1307⟩,(R u7 Z1968 7),(R Z2752 u125 125)⟩,⟨⟨(R Z790 u112 112),Z3886,(R Z790 u112 112),(R Z790 u112 112)⟩,⟨Z1451,Z4162,Z1451,Z1451⟩,(R u44 Z2226 44),(R Z2907 u118 118)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3295,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z984,Z3980,Z984,Z984⟩,Z1572,(R (R Z2429 u107 107) u112 112)⟩,⟨⟨Z442,Z3515,Z442,Z442⟩,⟨Z1163,Z4050,Z1163,Z1163⟩,Z1749,Z2644⟩,⟨⟨(R u6 Z642 6),Z3767,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1365,Z4114,Z1365,Z1365⟩,Z2011,(R u54 Z2778 54)⟩,⟨⟨(R u65 Z835 65),Z3912,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1480 u125 125),Z2280,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3327,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,Z3998,Z1032,Z1032⟩,(R Z1610 u64 64),(R u57 Z2497 57)⟩,⟨⟨Z478,Z3574,Z478,Z478⟩,⟨Z1202,Z4066,Z1202,Z1202⟩,Z1857,Z2662⟩,⟨⟨Z682,Z3827,Z682,Z682⟩,⟨Z1383,(R Z4130 u107 107),Z1383,Z1383⟩,(R u57 Z2080 57),Z2834⟩,⟨⟨Z878,Z3928,Z878,Z878⟩,Z1508,(R Z2325 u125 125),(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3384,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1069 6),Z4018,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1636,Z2541⟩,⟨⟨(R u44 Z531 44),Z3621,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u121 Z1252 121),(R Z4082 u112 112),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1901 u69 69),(R Z2696 u100 100)⟩,⟨⟨(R u71 Z727 71),Z3864,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1408,(R Z4146 u112 112),Z1408,Z1408⟩,Z2150,Z2854⟩,⟨⟨Z913,Z3948,Z913,Z913⟩,Z1528,Z2345,(R u54 Z3178 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3207 u122 122) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,Z3953,Z926,Z926⟩,Z1533,Z2361⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3401,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),Z4023,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1650 1),Z2577⟩,⟨⟨(R Z575 u108 108),Z3654,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 Z1261 121),Z4087,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u54 (R u6 Z1915 6) 54),(R u54 Z2707 54)⟩,⟨⟨Z739,Z3875,Z739,Z739⟩,⟨Z1414,Z4151,Z1414,Z1414⟩,(R (R Z2167 u108 108) u122 122),(R u54 Z2862 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3255,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z956,Z3969,Z956,Z956⟩,Z1555,Z2392⟩,⟨⟨(R u65 Z409 65),Z3488,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1139 71),Z4039,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1724,(R Z2619 u59 59)⟩,⟨⟨Z618,Z3735,Z618,Z618⟩,⟨(R Z1320 u122 122),(R (R Z4103 u100 100) u107 107),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1988 71),(R u54 Z2758 54)⟩,⟨⟨(R u1 Z802 1),Z3901,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1459,Z4167,Z1459,Z1459⟩,(R u44 Z2231 44),(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z188,Z3305,Z188,Z188⟩,⟨Z999,Z3986,Z999,Z999⟩,Z1579,Z2437⟩,⟨⟨Z454,Z3545,Z454,Z454⟩,⟨Z1178,(R Z4055 u112 112),Z1178,Z1178⟩,Z1760,Z2649⟩,⟨⟨(R u6 Z651 6),Z3778,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1372,Z4119,Z1372,Z1372⟩,Z2034,Z2812⟩,⟨⟨Z850,Z3917,Z850,Z850⟩,Z1487,Z2299,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3339,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1041,Z4003,Z1041,Z1041⟩,Z1615,Z2511⟩,⟨⟨Z495,Z3591,Z495,Z495⟩,⟨Z1214,Z4071,Z1214,Z1214⟩,(R Z1875 u5 5),Z2667⟩,⟨⟨(R u7 Z695 7),Z3835,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1388,Z4135,Z1388,Z1388⟩,(R u121 Z2098 121),Z2839⟩,⟨⟨Z889,Z3933,Z889,Z889⟩,Z1513,Z2330,(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3231,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,Z3957,Z933,Z933⟩,Z1537,Z2372⟩,⟨⟨(R u1 Z373 1),Z3415,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1097 70),Z4027,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1673 65),(R Z2591 u122 122)⟩,⟨⟨(R Z579 u108 108),Z3683,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R Z1292 u58 58),Z4091,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1940 70),Z2739⟩,⟨⟨Z755,Z3879,Z755,Z755⟩,⟨Z1418,Z4155,Z1418,Z1418⟩,(R u44 Z2175 44),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3259 u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z973,Z3973,Z973,Z973⟩,Z1563,Z2396⟩,⟨⟨Z421,Z3498,Z421,Z421⟩,⟨(R u71 Z1148 71),Z4043,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1741 u100 100),Z2626⟩,⟨⟨(R Z627 u69 69),Z3746,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1345 u59 59),(R Z4107 u100 100),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1997 71),(R u54 Z2765 54)⟩,⟨⟨(R u65 Z821 65),Z3905,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1466,(R u44 Z2235 44),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3316 u112 112),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1003,(R Z3991 u100 100),Z1003,Z1003⟩,Z1584,(R u44 Z2446 44)⟩,⟨⟨Z463,Z3563,Z463,Z463⟩,⟨Z1187,Z4059,Z1187,Z1187⟩,(R (R Z1794 u100 100) u107 107),Z2653⟩,⟨⟨(R u70 Z668 70),Z3787,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1376,(R Z4123 u107 107),Z1376,Z1376⟩,Z2064,Z2817⟩,⟨⟨Z863,Z3921,Z863,Z863⟩,Z1493,Z2304,Z3052⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3372,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1051 u69 69),Z4010,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1624,(R u121 Z2523 121)⟩,⟨⟨Z512,Z3610,Z512,Z512⟩,⟨(R u57 Z1225 57),Z4075,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1884,Z2678⟩,⟨⟨(R u7 Z703 7),Z3841,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1393,Z4139,Z1393,Z1393⟩,(R Z2112 u107 107),Z2844⟩,⟨⟨Z896,Z3938,Z896,Z896⟩,Z1518,Z2335,(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3235 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z3961,Z942,Z942⟩,Z1541,(R Z2381 u112 112)⟩,⟨⟨(R u1 Z386 1),Z3427,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1113 7),Z4031,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1681 65),Z2595⟩,⟨⟨Z599,Z3701,Z599,Z599⟩,⟨Z1297,Z4095,Z1297,Z1297⟩,Z1958,(R (R Z2748 u118 118) u125 125)⟩,⟨⟨Z771,Z3883,Z771,Z771⟩,⟨Z1422,Z4159,Z1422,Z1422⟩,(R Z2196 u59 59),Z2903⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3291,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,Z3977,Z977,Z977⟩,Z1569,Z2404⟩,⟨⟨Z433,Z3509,Z433,Z433⟩,⟨(R u71 Z1155 71),Z4047,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1745 u100 100),Z2641⟩,⟨⟨(R u6 Z635 6),Z3758,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1349,(R Z4111 u100 100),Z1349,Z1349⟩,(R u71 Z2003 71),(R u54 Z2770 54)⟩,⟨⟨(R u65 Z830 65),Z3909,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1477 u125 125),(R u44 Z2242 44),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3320,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1013,(R Z3995 u107 107),Z1013,Z1013⟩,Z1588,(R u57 Z2490 57)⟩,⟨⟨Z472,Z3569,Z472,Z472⟩,⟨Z1196,Z4063,Z1196,Z1196⟩,Z1803,Z2658⟩,⟨⟨(R u70 Z676 70),Z3817,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1380,(R Z4127 u107 107),Z1380,Z1380⟩,(R u57 Z2074 57),Z2823⟩,⟨⟨Z873,Z3925,Z873,Z873⟩,Z1499,Z2315,Z3087⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3378,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1060 6),Z4015,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1629,(R u121 Z2531 121)⟩,⟨⟨(R Z526 u107 107),Z3616,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u121 Z1246 121),Z4079,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1892,Z2686⟩,⟨⟨(R u71 Z721 71),Z3860,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1404,(R Z4143 u112 112),Z1404,Z1404⟩,Z2124,Z2849⟩,⟨⟨Z903,Z3944,Z903,Z903⟩,Z1523,Z2341,(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3243,Z35,Z35⟩,⟨Z950,Z3965,Z950,Z950⟩,Z1549,Z2385⟩,⟨⟨(R u65 Z402 65),Z3446,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1126 7),Z4035,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1693,Z2613⟩,⟨⟨Z610,Z3719,Z610,Z610⟩,⟨Z1312,Z4099,Z1312,Z1312⟩,(R u7 Z1974 7),(R u54 Z2754 54)⟩,⟨⟨(R Z791 u112 112),Z3895,(R Z791 u112 112),(R Z791 u112 112)⟩,⟨Z1453,Z4163,Z1453,Z1453⟩,(R u44 Z2227 44),(R Z2908 u118 118)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3297,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z987,Z3981,Z987,Z987⟩,Z1573,(R (R Z2430 u107 107) u112 112)⟩,⟨⟨Z443,Z3517,Z443,Z443⟩,⟨Z1168,(R Z4051 u100 100),Z1168,Z1168⟩,Z1751,Z2645⟩,⟨⟨(R u6 Z644 6),Z3769,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1366,(R Z4115 u112 112),Z1366,Z1366⟩,Z2017,Z2806⟩,⟨⟨(R u65 Z837 65),Z3913,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1481,Z2283,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3328,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,(R Z3999 u112 112),Z1034,Z1034⟩,(R Z1611 u64 64),(R u57 Z2499 57)⟩,⟨⟨Z480,Z3575,Z480,Z480⟩,⟨Z1204,(R Z4067 u107 107),Z1204,Z1204⟩,Z1860,Z2663⟩,⟨⟨Z686,Z3828,Z686,Z686⟩,⟨Z1384,(R Z4131 u107 107),Z1384,Z1384⟩,(R u57 Z2081 57),Z2835⟩,⟨⟨Z880,Z3929,Z880,Z880⟩,Z1509,(R Z2326 u125 125),(R (R Z3101 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3385,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1071 6),Z4019,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1637,(R u54 Z2548 54)⟩,⟨⟨(R u44 Z534 44),Z3633,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u121 Z1255 121),Z4083,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1903 u69 69),(R Z2698 u100 100)⟩,⟨⟨(R u71 Z729 71),Z3866,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1410,Z4147,Z1410,Z1410⟩,Z2152,Z2855⟩,⟨⟨Z916,Z3949,Z916,Z916⟩,Z1529,Z2346,(R (R Z3181 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3209 u118 118) u122 122) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z928,Z3954,Z928,Z928⟩,Z1534,Z2362⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3408,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),(R Z4024 u112 112),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1659 1),Z2583⟩,⟨⟨(R Z576 u108 108),Z3661,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1263,Z4088,Z1263,Z1263⟩,(R u54 (R u6 Z1925 6) 54),Z2712⟩,⟨⟨Z745,Z3876,Z745,Z745⟩,⟨Z1415,Z4152,Z1415,Z1415⟩,(R Z2168 u122 122),Z2865⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3256,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z962,Z3970,Z962,Z962⟩,Z1560,Z2393⟩,⟨⟨(R u65 Z411 65),Z3489,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1142 71),(R Z4040 u112 112),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1725,(R Z2620 u59 59)⟩,⟨⟨Z619,Z3737,Z619,Z619⟩,⟨(R Z1321 u122 122),(R Z4104 u100 100),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1991 71),(R u54 Z2761 54)⟩,⟨⟨(R u1 Z806 1),Z3902,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1460,(R u44 Z2232 44),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3308,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1000,Z3987,Z1000,Z1000⟩,Z1581,(R u44 Z2440 44)⟩,⟨⟨Z457,Z3546,Z457,Z457⟩,⟨Z1181,Z4056,Z1181,Z1181⟩,Z1763,Z2650⟩,⟨⟨(R u70 Z661 70),Z3783,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1373,Z4120,Z1373,Z1373⟩,Z2040,Z2813⟩,⟨⟨Z854,Z3918,Z854,Z854⟩,Z1488,Z2300,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3341,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1043,Z4005,Z1043,Z1043⟩,Z1616,(R u121 Z2516 121)⟩,⟨⟨Z496,Z3593,Z496,Z496⟩,⟨Z1216,Z4072,Z1216,Z1216⟩,Z1880,Z2674⟩,⟨⟨(R u7 Z697 7),Z3837,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1389,Z4136,Z1389,Z1389⟩,(R u121 Z2100 121),Z2840⟩,⟨⟨Z892,Z3934,Z892,Z892⟩,Z1514,Z2331,(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3232 u59 59) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z3958,Z935,Z935⟩,Z1538,Z2374⟩,⟨⟨(R u1 Z376 1),Z3417,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1100 70),Z4028,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1675 65),(R (R Z2592 u118 118) u122 122)⟩,⟨⟨Z580,Z3684,Z580,Z580⟩,⟨(R Z1293 u58 58),(R Z4092 u107 107),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1944 70),Z2742⟩,⟨⟨Z758,Z3880,Z758,Z758⟩,⟨Z1419,Z4156,Z1419,Z1419⟩,(R u44 Z2179 44),Z2890⟩⟩,⟨⟨⟨Z88,(R Z3260 u125 125),Z88,Z88⟩,⟨Z974,Z3974,Z974,Z974⟩,Z1564,Z2398⟩,⟨⟨Z424,Z3500,Z424,Z424⟩,⟨(R u71 Z1150 71),Z4044,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1742 u100 100),Z2627⟩,⟨⟨(R Z628 u69 69),Z3749,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1346 u59 59),(R Z4108 u100 100),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1999 71),(R u54 Z2766 54)⟩,⟨⟨(R u65 Z824 65),Z3906,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1468,(R u44 Z2236 44),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3317,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1004,(R Z3992 u100 100),Z1004,Z1004⟩,Z1585,(R u44 Z2448 44)⟩,⟨⟨Z466,Z3564,Z466,Z466⟩,⟨Z1190,Z4060,Z1190,Z1190⟩,(R Z1795 u100 100),Z2654⟩,⟨⟨(R u70 Z670 70),Z3789,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1377,(R (R Z4124 u107 107) u112 112),Z1377,Z1377⟩,(R u57 Z2067 57),Z2819⟩,⟨⟨Z868,Z3922,Z868,Z868⟩,Z1494,Z2306,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3373,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),Z4011,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1625,(R u121 Z2525 121)⟩,⟨⟨(R Z522 u107 107),Z3613,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u57 Z1226 57),Z4076,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1886,Z2680⟩,⟨⟨(R u71 Z714 71),Z3854,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1394,(R Z4140 u112 112),Z1394,Z1394⟩,Z2117,Z2845⟩,⟨⟨Z897,Z3939,Z897,Z897⟩,Z1519,Z2337,(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3236 u59 59) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z945,Z3962,Z945,Z945⟩,Z1543,Z2382⟩,⟨⟨Z391,Z3441,Z391,Z391⟩,⟨(R u7 Z1116 7),Z4032,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1682 65),Z2606⟩,⟨⟨(R Z601 u5 5),Z3710,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1298,Z4096,Z1298,Z1298⟩,(R u7 Z1962 7),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R Z787 u112 112),Z3884,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1428,Z4160,Z1428,Z1428⟩,(R u44 Z2224 44),Z2904⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3292,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z979,Z3978,Z979,Z979⟩,Z1570,Z2422⟩,⟨⟨Z437,Z3510,Z437,Z437⟩,⟨(R u71 Z1156 71),Z4048,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1746,Z2642⟩,⟨⟨(R u6 Z638 6),Z3762,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1350,(R Z4112 u100 100),Z1350,Z1350⟩,(R u71 Z2004 71),(R u54 Z2771 54)⟩,⟨⟨(R u65 Z832 65),Z3910,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1478 u125 125),(R u44 Z2247 44),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3321,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1022,(R Z3996 u107 107),Z1022,Z1022⟩,Z1589,(R u57 Z2493 57)⟩,⟨⟨Z474,Z3570,Z474,Z474⟩,⟨Z1198,Z4064,Z1198,Z1198⟩,Z1822,Z2659⟩,⟨⟨(R u70 Z677 70),Z3823,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1381,(R Z4128 u107 107),Z1381,Z1381⟩,(R u57 Z2076 57),Z2824⟩,⟨⟨Z875,Z3926,Z875,Z875⟩,Z1500,Z2317,Z3096⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3380,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1063 6),Z4016,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1634,(R u121 Z2532 121)⟩,⟨⟨Z527,Z3619,Z527,Z527⟩,⟨(R u121 Z1249 121),(R Z4080 u107 107),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1895,Z2688⟩,⟨⟨(R u71 Z723 71),Z3861,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1405,(R Z4144 u112 112),Z1405,Z1405⟩,(R Z2142 u58 58),Z2850⟩,⟨⟨Z905,Z3945,Z905,Z905⟩,Z1525,Z2342,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3245,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z951,Z3966,Z951,Z951⟩,Z1550,Z2386⟩,⟨⟨(R u65 Z403 65),Z3469,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1127 7),(R Z4036 u100 100),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1696,(R Z2615 u59 59)⟩,⟨⟨Z612,Z3725,Z612,Z612⟩,⟨(R Z1317 u122 122),Z4100,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1977 7),(R u54 Z2755 54)⟩,⟨⟨Z792,Z3896,Z792,Z792⟩,⟨Z1455,Z4164,Z1455,Z1455⟩,(R u44 Z2228 44),(R Z2909 u118 118)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3299,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z988,Z3982,Z988,Z988⟩,Z1575,(R (R Z2431 u107 107) u112 112)⟩,⟨⟨Z450,Z3519,Z450,Z450⟩,⟨Z1172,Z4052,Z1172,Z1172⟩,Z1752,Z2646⟩,⟨⟨(R u6 Z647 6),Z3771,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1369,Z4116,Z1369,Z1369⟩,Z2019,Z2807⟩,⟨⟨Z840,Z3914,Z840,Z840⟩,Z1482,Z2285,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3331,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,(R Z4000 u112 112),Z1035,Z1035⟩,(R Z1612 u64 64),(R u57 Z2502 57)⟩,⟨⟨Z484,Z3577,Z484,Z484⟩,⟨Z1207,Z4068,Z1207,Z1207⟩,Z1863,Z2664⟩,⟨⟨(R u7 Z688 7),Z3829,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1385,(R Z4132 u112 112),Z1385,Z1385⟩,(R u57 Z2083 57),Z2836⟩,⟨⟨Z882,Z3930,Z882,Z882⟩,Z1510,(R Z2327 u125 125),(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3386,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u54 (R u6 Z1073 6) 54),(R Z4020 u100 100),(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1638,(R Z2565 u58 58)⟩,⟨⟨(R u44 Z540 44),Z3635,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u121 Z1257 121),Z4084,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1905,(R Z2699 u100 100)⟩,⟨⟨(R u71 Z730 71),Z3868,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1411,Z4148,Z1411,Z1411⟩,Z2161,Z2857⟩,⟨⟨Z921,Z3950,Z921,Z921⟩,Z1530,Z2348,Z3200⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1847690 ok1847690)
