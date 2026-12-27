import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 25233924200) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 3375481) (lf 6644129827) (lf 6644129827)) (lf 68723839311925) (lf 15101272217)) (node (node (lf 1302663) (lf 141304358969537) (lf 1302663) (lf 1302663)) (node (lf 10920940892388331929636) (lf 12080021511) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1441187619047702560) (lf 140202833862875)) (node (node (lf 2080563219) (lf 3326235) (lf 2080563219) (lf 2080563219)) (node (lf 4228243499) (lf 119858042454056) (lf 4228243499) (lf 4228243499)) (lf 6912794691) (lf 13134568226422339960868)) (node (node (lf 10805813403) (lf 3162439) (lf 10805813403) (lf 10805813403)) (lf 846777897163571348) (lf 6375989319) (lf 13429788191944442740780))) (node (node (node (lf 172037) (lf 2072701) (lf 172037) (lf 172037)) (node (lf 55528894275619) (lf 3359103) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021021) (lf 121510733373595)) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 792726454291169416) (lf 16643981319) (lf 792726454291169416) (lf 792726454291169416)) (lf 106115557105825) (lf 1585320401457250336)) (node (node (lf 119307280507029) (lf 3309863) (lf 119307280507029) (lf 119307280507029)) (node (lf 8781505959783715651750) (lf 139650057355316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14564237449) (lf 61029808365607)) (node (node (lf 2080595991) (lf 3490133) (lf 2080595991) (lf 2080595991)) (lf 101716973658265) (lf 1513254010252525584) (lf 69826438291503))) (node (node (node (lf 1122313) (lf 1139548160517701820) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 11274616837) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956091) (lf 123709890928845)) (node (node (lf 14161240211) (lf 3211529) (lf 14161240211) (lf 14161240211)) (node (lf 837765199746654370) (lf 14227767313) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644359235) (lf 9445746397716005191840)) (node (node (lf 1269787) (lf 3375413) (lf 1269787) (lf 1269787)) (node (lf 12953460905) (lf 138551351017536) (lf 12953460905) (lf 12953460905)) (lf 120410282221763) (lf 1108016365720846502)) (node (node (lf 14966841503) (lf 3440993) (lf 14966841503) (lf 14966841503)) (lf 33539064487963) (lf 22817710148) (lf 17248919729))) (node (node (node (lf 1417349) (lf 140204310388959) (lf 1417349) (lf 1417349)) (node (lf 96218610196643) (lf 15435874309) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117051) (lf 69825498701915)) (node (node (lf 117108525670547) (lf 3490067) (lf 117108525670547) (lf 117108525670547)) (node (lf 11611234469) (lf 92369177608216) (lf 11611234469) (lf 11611234469)) (lf 55531042086981) (lf 15369789603)) (node (node (lf 120407194820755) (lf 3522875) (lf 120407194820755) (lf 120407194820755)) (node (lf 12550824083) (lf 126458870415456) (lf 12550824083) (lf 12550824083)) (lf 15906480331) (lf 7315677227)) (node (node (lf 106113677893785) (lf 3211625) (lf 106113677893785) (lf 106113677893785)) (lf 9224227824150620029082) (lf 972894631594852500) (lf 2056403)))) (node (node (node (node (lf 1204357) (lf 140754200477912) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 3473785) (lf 12013838499) (lf 12013838499)) (lf 68723570810909) (lf 1794139)) (node (node (lf 1695903) (lf 17249050873) (lf 1695903) (lf 1695903)) (node (lf 97318121824421) (lf 12885426183) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421873) (lf 140202699612367)) (node (node (lf 83573018345606) (lf 3178785) (lf 83573018345606) (lf 83573018345606)) (node (lf 7449600047) (lf 136350717116456) (lf 7449600047) (lf 7449600047)) (lf 15503777987) (lf 130307497435301)) (node (node (lf 10805813397) (lf 3195211) (lf 10805813397) (lf 10805813397)) (lf 4228276263) (lf 14027448519) (lf 16980484301))) (node (node (node (lf 1220741) (lf 208915598770236) (lf 1220741) (lf 1220741)) (node (lf 55528894341157) (lf 3473791) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472877) (lf 9224371956933029609626)) (node (node (lf 1812127763) (lf 3252619) (lf 1812127763) (lf 1812127763)) (node (lf 1400875) (lf 17046683655) (lf 1400875) (lf 1400875)) (lf 141300197695665) (lf 141302345490653)) (node (node (lf 101715631349909) (lf 3522857) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737416622121) (lf 123157785346106) (lf 35737416622121) (lf 35737416622121)) (lf 114362498449544) (lf 13208364209916567371814)) (node (node (lf 6375596055) (lf 3424599) (lf 6375596055) (lf 6375596055)) (lf 136902151184553) (lf 15101206735) (lf 17114718415))) (node (node (node (lf 6198790635083801870468) (lf 210015244632158) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412526040113556504708) (lf 12482723845) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956079) (lf 139103322218653)) (node (node (lf 46730922074131) (lf 3244301) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703019) (lf 15033171985) (lf 3288703019) (lf 3288703019)) (lf 13624713411) (lf 1859683)) (node (node (lf 50031738707987) (lf 3506485) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959857203) (lf 125358553464916) (lf 3959857203) (lf 3959857203)) (lf 119860459299010) (lf 9076870067985174806694)) (node (node (lf 53328528793625) (lf 3375461) (lf 53328528793625) (lf 53328528793625)) (lf 32439015923739) (lf 186922681532436) (lf 140753462198448))) (node (node (node (lf 1679533) (lf 9445881521099734106334) (lf 1679533) (lf 1679533)) (node (lf 783718705347707014) (lf 16912449541) (lf 783718705347707014) (lf 783718705347707014)) (lf 140200551866527) (lf 6510338079)) (node (node (lf 117110136316053) (lf 3227925) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685025453) (lf 116558433779736) (lf 12685025453) (lf 12685025453)) (lf 15369543875) (lf 1876069)) (node (node (lf 981871590655615122) (lf 3350935) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1387141674136125476) (lf 126459138850916) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 14832738501) (lf 1630363545496207434)) (node (node (lf 7084274890716363292816) (lf 3441003) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1548349) (lf 22952001606) (lf 1728691)))) (node (node (node (node (lf 1335431) (lf 140754200232120) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 3219847) (lf 15235080355) (lf 15235080355)) (lf 106115557187765) (lf 1558297154224209946)) (node (node (lf 139273) (lf 17249050817) (lf 139273) (lf 139273)) (node (lf 97318121824393) (lf 14630469639) (lf 97318121824393) (lf 97318121824393)) (lf 106115691389089) (lf 1144037465621479582)) (node (node (lf 18143619768341) (lf 3522851) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819243183) (lf 105565196386356) (lf 12819243183) (lf 12819243183)) (lf 14027382981) (lf 1062975421309026468)) (node (node (lf 14832345237) (lf 3211601) (lf 14832345237) (lf 14832345237)) (lf 170428463464486) (lf 14966972619) (lf 1135037413527748780))) (node (node (node (lf 73735) (lf 139105067180253) (lf 73735) (lf 73735)) (node (lf 99517145063587) (lf 1089543) (lf 99517145063587) (lf 99517145063587)) (lf 7084401006900703232156) (lf 123709890977997)) (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (node (lf 3154468899) (lf 11274616849) (lf 3154468899) (lf 3154468899)) (lf 9445602264933595480224) (lf 123710025113761)) (node (node (lf 101715631349897) (lf 3309867) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751783085) (lf 138550948364346) (lf 106114751783085) (lf 106114751783085)) (lf 1663051) (lf 13208364209366475784230)) (node (node (lf 10805829783) (lf 3359067) (lf 10805829783) (lf 10805829783)) (lf 1116998273120764072) (lf 1843409) (lf 1144045712428351662))) (node (node (node (lf 368669) (lf 1720444884026638398) (lf 368669) (lf 368669)) (node (lf 56627600613411) (lf 14227767301) (lf 56627600613411) (lf 56627600613411)) (lf 8523341883) (lf 8265136760400524181660)) (node (node (lf 46732801155093) (lf 3162383) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703013) (lf 15435874321) (lf 3288703013) (lf 3288703013)) (lf 14161600707) (lf 6778806307)) (node (node (lf 10404369013426501148690) (lf 3424567) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 417827) (lf 139652204838996) (lf 417827) (lf 417827)) (lf 5167996997) (lf 66527500738601)) (node (node (lf 53330676293661) (lf 3539301) (lf 53330676293661) (lf 53330676293661)) (lf 11584834534455803985946) (lf 117112149942421) (lf 140753327751344))) (node (node (node (lf 647185) (lf 9445881518900173848766) (lf 647185) (lf 647185)) (node (lf 26940786663461) (lf 139271) (lf 26940786663461) (lf 26940786663461)) (lf 1144019871287591070) (lf 8523604059)) (node (node (lf 7822230220957683957892) (lf 3408153) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15906349229) (lf 126454038577176) (lf 15906349229) (lf 15906349229)) (lf 14295867589) (lf 59930430971973)) (node (node (lf 1286173) (lf 3506497) (lf 1286173) (lf 1286173)) (node (lf 103916265447603) (lf 136354877866086) (lf 103916265447603) (lf 103916265447603)) (lf 1695823) (lf 1941613)) (node (node (lf 8265006124671490523280) (lf 3482023) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 68723839311931) (lf 188022797156374) (lf 17114783975)))) (node (node (node (node (lf 1597603) (lf 17114816731) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 3441021) (lf 1351717) (lf 1351717)) (lf 103916399665325) (lf 122610379350219)) (node (node (lf 1187977) (lf 141303956119745) (lf 1187977) (lf 1187977)) (node (lf 101716168319113) (lf 15301640199) (lf 101716168319113) (lf 101716168319113)) (lf 141300197744801) (lf 53332689952801)) (node (node (lf 1261021641035644936) (lf 3309861) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16040452267) (lf 125356405981236) (lf 16040452267) (lf 16040452267)) (lf 14027382921) (lf 61029942616135)) (node (node (lf 2214846491) (lf 3375445) (lf 2214846491) (lf 2214846491)) (lf 1396149972701069334) (lf 16040845519) (lf 7449927727))) (node (node (node (lf 1122439) (lf 139104127525053) (lf 1122439) (lf 1122439)) (node (lf 125906229436579) (lf 1089553) (lf 125906229436579) (lf 125906229436579)) (lf 1564735) (lf 139103053766869)) (node (node (lf 10403111059) (lf 3514795) (lf 10403111059) (lf 10403111059)) (node (lf 96218878664867) (lf 12482723857) (lf 96218878664867) (lf 96218878664867)) (lf 4765294659) (lf 123709890961569)) (node (node (lf 7969822190145161576596) (lf 3178801) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953460911) (lf 123158187999296) (lf 12953460911) (lf 12953460911)) (lf 6107553867) (lf 135805726941351)) (node (node (lf 12819095707) (lf 3244383) (lf 12819095707) (lf 12819095707)) (lf 1531963) (lf 14698569923) (lf 17248936145))) (node (node (node (lf 1286289) (lf 141304358953183) (lf 1286289) (lf 1286289)) (node (lf 3154436131) (lf 15033171973) (lf 3154436131) (lf 3154436131)) (lf 8523341855) (lf 9298167940976408625308)) (node (node (lf 86321931657363) (lf 3293455) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234853) (lf 16912449553) (lf 7315234853) (lf 7315234853)) (lf 8338874188302428700867) (lf 811075)) (node (node (lf 102814874558611) (lf 3359035) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550840499) (lf 136354072559706) (lf 12550840499) (lf 12550840499)) (lf 7315497029) (lf 7449976931)) (node (node (lf 87046201075363972919820304) (lf 3457383) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 105016045559963) (lf 121510330671253) (lf 2023651))) (node (node (node (lf 9961593105864873607174) (lf 141304359002337) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 57727112241161) (lf 10200743943) (lf 57727112241161) (lf 57727112241161)) (lf 35738356260897) (lf 8523604047)) (node (node (lf 1677910035) (lf 3162395) (lf 1677910035) (lf 1677910035)) (node (lf 3288719399) (lf 98967321215016) (lf 3288719399) (lf 3288719399)) (lf 8412670172895966150788) (lf 13134568226422340206660)) (node (node (lf 2214830101) (lf 3178821) (lf 2214830101) (lf 2214830101)) (node (lf 103916265447573) (lf 139654620758136) (lf 103916265447573) (lf 103916265447573)) (lf 7449747535) (lf 8389501005)) (node (node (lf 6644080675) (lf 3473779) (lf 6644080675) (lf 6644080675)) (lf 68723570860077) (lf 16711885013) (lf 25233924200))))) (node (node (node (node (node (lf 548883) (lf 141303956299961) (lf 548883) (lf 548883)) (node (lf 87650737709102135901454371) (lf 3408249) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311917) (lf 136904298930329)) (node (node (lf 1433735) (lf 17249067233) (lf 1433735) (lf 1433735)) (node (lf 10920940888539839889416) (lf 12080701492) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1441187619047604256) (lf 123710025195679)) (node (node (lf 188435) (lf 3391773) (lf 188435) (lf 188435)) (node (lf 7449468971) (lf 123156577386536) (lf 7449468971) (lf 7449468971)) (lf 6912860231) (lf 130307497681093)) (node (node (lf 10537361557) (lf 3227975) (lf 10537361557) (lf 10537361557)) (lf 828761849185206420) (lf 7449731143) (lf 16980484325))) (node (node (node (lf 303109) (lf 25502392428) (lf 303109) (lf 303109)) (node (lf 29140078370853) (lf 3383707) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138605) (lf 9224371956933029675210)) (node (node (lf 1543675923) (lf 3195139) (lf 1543675923) (lf 1543675923)) (node (lf 828755251310133384) (lf 16644104312) (lf 828755251310133384) (lf 828755251310133384)) (lf 141300197728433) (lf 1585320401457250336)) (node (node (lf 101715631349911) (lf 3408169) (lf 101715631349911) (lf 101715631349911)) (node (lf 1450033) (lf 105565599039546) (lf 1450033) (lf 1450033)) (lf 14564335753) (lf 56631493189671)) (node (node (lf 4228112411) (lf 3539285) (lf 4228112411) (lf 4228112411)) (lf 136901614280873) (lf 14027448525) (lf 17114718439))) (node (node (node (lf 9739988966106397196292) (lf 1153060608667254972) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6641602578041397330052) (lf 11275378728) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4362592303) (lf 139103322218709)) (node (node (lf 7748434236364146507923) (lf 3227913) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 95669055742114) (lf 14228267092) (lf 95669055742114) (lf 95669055742114)) (lf 6644392003) (lf 9445746397716005126304)) (node (node (lf 50029859676187) (lf 3391797) (lf 50029859676187) (lf 50029859676187)) (node (lf 7084346957107568115856) (lf 139650862661696) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410416439491) (lf 1071983720075411622)) (node (node (lf 8191210140627843104918) (lf 3490145) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638576115755) (lf 22817710100) (lf 15906513073))) (node (node (node (lf 1679493) (lf 140204310388927) (lf 1679493) (lf 1679493)) (node (lf 127004935774371) (lf 15436128358) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117039) (lf 53332690034719)) (node (node (lf 117110136283283) (lf 3522835) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992683) (lf 98966247473176) (lf 12684992683) (lf 12684992683)) (lf 11953940561512599404548) (lf 15504007363)) (node (node (lf 120409073901723) (lf 3178813) (lf 120409073901723) (lf 120409073901723)) (node (lf 837768498751226002) (lf 136354475212896) (lf 837768498751226002) (lf 837768498751226002)) (lf 14027432133) (lf 7315480619)) (node (node (lf 123705863938201) (lf 3228009) (lf 123705863938201) (lf 123705863938201)) (lf 9224227824150619963546) (lf 990909030104334484) (lf 2056371)))) (node (node (node (node (lf 1335429) (lf 140754200477880) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 3506553) (lf 15235063971) (lf 15235063971)) (lf 95507501207548606221221916) (lf 52232909840411)) (node (node (lf 1695919) (lf 141304224751841) (lf 1695919) (lf 1695919)) (node (lf 101716168335525) (lf 12886007872) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421857) (lf 140202699612319)) (node (node (lf 86871620378758) (lf 3211553) (lf 86871620378758) (lf 86871620378758)) (node (lf 91277957943850287122169894) (lf 138549740404776) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15503843527) (lf 129757741859012)) (node (node (lf 12684894365) (lf 3244363) (lf 12684894365) (lf 12684894365)) (lf 4228276247) (lf 14966989007) (lf 16980484269))) (node (node (node (lf 1351813) (lf 208915598770236) (lf 1351813) (lf 1351813)) (node (lf 88253503491431971867082756) (lf 3506559) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472861) (lf 9224362949183415074970)) (node (node (lf 3422740499) (lf 3260675) (lf 3422740499) (lf 3422740499)) (node (lf 3154485291) (lf 17046757502) (lf 3154485291) (lf 3154485291)) (lf 7121298999747529801888) (lf 123710025179345)) (node (node (lf 119307817394325) (lf 3162411) (lf 119307817394325) (lf 119307817394325)) (node (lf 35737416605737) (lf 125356808634426) (lf 35737416605737) (lf 35737416605737)) (lf 118760544960648) (lf 108202919607636519910162470)) (node (node (lf 6375858207) (lf 3473751) (lf 6375858207) (lf 6375858207)) (lf 136902151184537) (lf 15101206733) (lf 17114718383))) (node (node (node (lf 237585) (lf 210015244632126) (lf 237585) (lf 237585)) (node (lf 1368103) (lf 12483338298) (lf 1368103) (lf 1368103)) (lf 69823350956063) (lf 139103053717709)) (node (node (lf 46732801122323) (lf 3260685) (lf 46732801122323) (lf 46732801122323)) (node (lf 3020251173) (lf 15033573472) (lf 3020251173) (lf 3020251173)) (lf 14161584323) (lf 6913040483)) (node (node (lf 10404224882845128286226) (lf 3522869) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3557187619) (lf 126458065109076) (lf 3557187619) (lf 3557187619)) (lf 119860593516738) (lf 66527500755045)) (node (node (lf 53330676293663) (lf 3391845) (lf 53330676293663) (lf 53330676293663)) (lf 94902964506261946789871642) (lf 121510599237843) (lf 130857723101360))) (node (node (node (lf 918828892453732484) (lf 9445881521099734106302) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1035923583082487942) (lf 16912523388) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 864796144299262110) (lf 69825498701903)) (node (node (lf 117110136348821) (lf 3277077) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906250925) (lf 119856968712216) (lf 15906250925) (lf 15906250925)) (lf 117111747289283) (lf 57731139264549)) (node (node (lf 981886983952629915) (lf 3375425) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1387141674136125460) (lf 136354743648356) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 15906480325) (lf 1630363545496207402)) (node (node (lf 8264866511433774596240) (lf 3457387) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738222026805) (lf 22952001558) (lf 1126035161941164210)))) (node (node (node (node (lf 1597575) (lf 17114833147) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 3375485) (lf 12013887651) (lf 12013887651)) (lf 106115557187757) (lf 190221619118106)) (node (node (lf 270353) (lf 141304224555201) (lf 270353) (lf 270353)) (node (lf 101716168335497) (lf 14630838362) (lf 101716168335497) (lf 101716168335497)) (lf 141300197744825) (lf 1144037465621381278)) (node (node (lf 13745439023113) (lf 3178789) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040468655) (lf 116560312827956) (lf 16040468655) (lf 16040468655)) (lf 14564253893) (lf 129757741613220)) (node (node (lf 14832607389) (lf 3244369) (lf 14832607389) (lf 14832607389)) (lf 170428463464470) (lf 16040714443) (lf 1957999))) (node (node (node (lf 188423) (lf 141304224653533) (lf 188423) (lf 188423)) (node (lf 125905424130211) (lf 1106053) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808194401632412) (lf 139103322218715)) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 3959808043) (lf 11275477032) (lf 3959808043) (lf 3959808043)) (lf 9445602264933327044768) (lf 141302345490593)) (node (node (lf 119309428072601) (lf 3440941) (lf 119309428072601) (lf 119309428072601)) (node (lf 11879702701) (lf 139650460008506) (lf 11879702701) (lf 11879702701)) (lf 50032947060803) (lf 131407143526599)) (node (node (lf 12819112095) (lf 3391835) (lf 12819112095) (lf 12819112095)) (lf 1116998273120764056) (lf 14698586323) (lf 17248936173))) (node (node (node (lf 630813) (lf 141304358985967) (lf 630813) (lf 630813)) (node (lf 3154452519) (lf 14228168788) (lf 3154452519) (lf 3154452519)) (lf 69823216705583) (lf 9298167940976811344028)) (node (node (lf 46732801187861) (lf 3211535) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094042157) (lf 15436226662) (lf 4094042157) (lf 4094042157)) (lf 15235342531) (lf 843875)) (node (node (lf 87421711769747) (lf 3473719) (lf 87421711769747) (lf 87421711769747)) (node (lf 417811) (lf 123159932829786) (lf 417811) (lf 417811)) (lf 7315497035) (lf 1621361843598311524)) (node (node (lf 53330676293657) (lf 3359079) (lf 53330676293657) (lf 53330676293657)) (lf 11584834533905444192282) (lf 121510599237829) (lf 811059))) (node (node (node (lf 253959) (lf 9408965512754617893054) (lf 253959) (lf 253959)) (node (lf 22542605918217) (lf 1187847) (lf 22542605918217) (lf 22542605918217)) (lf 1144019321196232862) (lf 6376087583)) (node (node (lf 7822230220957885309060) (lf 3424537) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8707709976289488486564) (lf 136349643374616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15369609413) (lf 59930430971941)) (node (node (lf 2214830107) (lf 3522881) (lf 2214830107) (lf 2214830107)) (node (lf 101716973740197) (lf 138553901154406) (lf 101716973740197) (lf 101716973740197)) (lf 5436465227) (lf 8389501029)) (node (node (lf 1335331) (lf 3359091) (lf 1335331) (lf 1335331)) (lf 33539064504365) (lf 15101272277) (lf 139654621749478)))) (node (node (node (node (lf 873787397950718084) (lf 17114816699) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29139809902627) (lf 3473789) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665309) (lf 138003676373211)) (node (node (lf 1319057) (lf 17248821441) (lf 1319057) (lf 1319057)) (node (lf 101716705222793) (lf 15301927012) (lf 101716705222793) (lf 101716705222793)) (lf 106115557171377) (lf 193520556818512)) (node (node (lf 1261025489527685128) (lf 3162407) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12819226791) (lf 126455917625396) (lf 12819226791) (lf 12819226791)) (lf 14564253833) (lf 61029942616103)) (node (node (lf 2214846487) (lf 3391829) (lf 2214846487) (lf 2214846487)) (lf 106115288703145) (lf 8781650092566125297862) (lf 8523735119))) (node (node (node (lf 1237127) (lf 1153060609606910172) (lf 1237127) (lf 1237127)) (node (lf 99517413531813) (lf 1187973) (lf 99517413531813) (lf 99517413531813)) (lf 4362592315) (lf 121510733455517)) (node (node (lf 12013723795) (lf 3547567) (lf 12013723795) (lf 12013723795)) (node (lf 102816082665643) (lf 12483436602) (lf 102816082665643) (lf 102816082665643)) (lf 5033730115) (lf 123709890896033)) (node (node (lf 7969822186296669536392) (lf 3244337) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106114751766697) (lf 125357211287616) (lf 106114751766697) (lf 106114751766697)) (lf 6107521091) (lf 131407143297191)) (node (node (lf 14966579355) (lf 3318163) (lf 14966579355) (lf 14966579355)) (lf 34638710399019) (lf 14698569875) (lf 17248936113))) (node (node (node (lf 1417361) (lf 141304358756543) (lf 1417361) (lf 1417361)) (node (lf 6912532515) (lf 15033475168) (lf 6912532515) (lf 6912532515)) (lf 96114251527134608856825886) (lf 1826911)) (node (node (lf 99516071190675) (lf 3326223) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315365933) (lf 16912621692) (lf 7315365933) (lf 7315365933)) (lf 1613893) (lf 811043)) (node (node (lf 120407060603027) (lf 3391803) (lf 120407060603027) (lf 120407060603027)) (node (lf 12148170915) (lf 138553095848026) (lf 12148170915) (lf 12148170915)) (lf 14027432139) (lf 7449976907)) (node (node (lf 106113677910169) (lf 3506535) (lf 106113677910169) (lf 106113677910169)) (lf 103916399648923) (lf 990910679573217476) (lf 2023635))) (node (node (node (lf 1302673) (lf 141304359002305) (lf 1302673) (lf 1302673)) (node (lf 57727649128485) (lf 10201653272) (lf 57727649128485) (lf 57727649128485)) (lf 35738221944865) (lf 8523603999)) (node (node (lf 2080579607) (lf 3195163) (lf 2080579607) (lf 2080579607)) (node (lf 4228259887) (lf 102265856147496) (lf 4228259887) (lf 4228259887)) (lf 1630279) (lf 13134568226422340206628)) (node (node (lf 4093911069) (lf 3195205) (lf 4093911069) (lf 4093911069)) (node (lf 101716973625493) (lf 139654889193596) (lf 101716973625493) (lf 101716973625493)) (lf 5302214727) (lf 8389500973)) (node (node (lf 2886000675) (lf 3506547) (lf 2886000675) (lf 2886000675)) (lf 68723570860061) (lf 14564368537) (lf 3080313))))) (node (node (node (node (node (lf 548899) (lf 136905775325369) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 3424633) (lf 11208532131) (lf 11208532131)) (lf 68723839311901) (lf 16711884953)) (node (node (lf 1695879) (lf 17249067201) (lf 1695879) (lf 1695879)) (node (lf 10920940892388331929608) (lf 12482723847) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1441187618913386528) (lf 140202833862863)) (node (node (lf 253975) (lf 3522845) (lf 253975) (lf 253975)) (node (lf 4228243495) (lf 125355600674856) (lf 4228243495) (lf 4228243495)) (lf 12027736546106338197510) (lf 130307497681061)) (node (node (lf 12684861595) (lf 3342663) (lf 12684861595) (lf 12684861595)) (lf 846776247694688404) (lf 7449862223) (lf 15906676941))) (node (node (node (lf 565253) (lf 208915598770236) (lf 565253) (lf 565253)) (node (lf 55528357437477) (lf 3408255) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138589) (lf 8191345281055680184474)) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (node (lf 828759099802173576) (lf 16912449543) (lf 828759099802173576) (lf 828759099802173576)) (lf 141300197728417) (lf 193520556703776)) (node (node (lf 119307817394327) (lf 3424553) (lf 119307817394327) (lf 119307817394327)) (node (lf 26941189365801) (lf 116560715481146) (lf 26941189365801) (lf 26941189365801)) (lf 118761216065732) (lf 61029808136231)) (node (node (lf 6375596059) (lf 3359063) (lf 6375596059) (lf 6375596059)) (lf 136901614280857) (lf 14027448525) (lf 16040911055))) (node (node (node (lf 9740061023700435124228) (lf 2089087) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8412490009117514285188) (lf 12080021509) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4362592287) (lf 123709890928797)) (node (node (lf 1220629) (lf 3178765) (lf 1220629) (lf 1220629)) (node (lf 102266259734699) (lf 14630469649) (lf 102266259734699) (lf 102266259734699)) (lf 11880144576919061954627) (lf 9445746397715736690848)) (node (node (lf 50031738724379) (lf 3424565) (lf 50031738724379) (lf 50031738724379)) (node (lf 1466419) (lf 119860995244116) (lf 1466419) (lf 1466419)) (lf 113263389532354) (lf 1108012517094375590)) (node (node (lf 1318945) (lf 3514795) (lf 1318945) (lf 1318945)) (lf 34638576115739) (lf 186922681532436) (lf 17248690353))) (node (node (node (lf 1417373) (lf 140204310257855) (lf 1417373) (lf 1417373)) (node (lf 127005338443943) (lf 16643981317) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117023) (lf 6510338127)) (node (node (lf 99516339658901) (lf 3178773) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218155) (lf 102264782405656) (lf 15906218155) (lf 15906218155)) (lf 13758931139) (lf 15504007331)) (node (node (lf 120409073868947) (lf 3277117) (lf 120409073868947) (lf 120409073868947)) (node (lf 1482805) (lf 138553498501216) (lf 1482805) (lf 1482805)) (lf 14832771277) (lf 7449894987)) (node (node (lf 123708011454621) (lf 3359083) (lf 123708011454621) (lf 123708011454621)) (lf 9224218816401005428890) (lf 990910679573102740) (lf 1859795)))) (node (node (node (node (lf 1597573) (lf 1153058410315055288) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 3539321) (lf 11476983971) (lf 11476983971)) (lf 95509714830349899919622172) (lf 190221820584010)) (node (node (lf 927837191354318982) (lf 141304224751809) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 92919941079177) (lf 14227767303) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744829) (lf 1144037465621479630)) (node (node (lf 86871553228934) (lf 3277089) (lf 86871553228934) (lf 86871553228934)) (node (lf 11879702699) (lf 139649252048936) (lf 11879702699) (lf 11879702699)) (lf 127007486173379) (lf 129757741858980)) (node (node (lf 14832378013) (lf 3342667) (lf 14832378013) (lf 14832378013)) (lf 3422871575) (lf 16040730831) (lf 139104127590605))) (node (node (node (lf 1613957) (lf 208915598770236) (lf 1613957) (lf 1613957)) (node (lf 88255274378863047984037892) (lf 3539327) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971885) (lf 9224371956382669815962)) (node (node (lf 3422773267) (lf 3293443) (lf 3422773267) (lf 3422773267)) (node (lf 3020251171) (lf 10200743953) (lf 3020251171) (lf 3020251171)) (lf 9445602264933595545776) (lf 123710025179297)) (node (node (lf 101715094446217) (lf 3195179) (lf 101715094446217) (lf 101715094446217)) (node (lf 11215841098488869093392) (lf 126456320278586) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 118761216065672) (lf 13208337187768711561254)) (node (node (lf 86441664369572614550798358) (lf 3490135) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136901614182553) (lf 1712333) (lf 140203773452495))) (node (node (node (lf 368657) (lf 210015244501054) (lf 368657) (lf 368657)) (node (lf 25841275035683) (lf 12885426181) (lf 25841275035683) (lf 25841275035683)) (lf 4228341807) (lf 139103053717661)) (node (node (lf 29139004497941) (lf 3293453) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009387) (lf 15301640209) (lf 4094009387) (lf 4094009387)) (lf 15235326147) (lf 827491)) (node (node (lf 10404368998033204142098) (lf 3359031) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3557187603) (lf 136353669906516) (lf 3557187603) (lf 3557187603)) (lf 1679437) (lf 57731273498665)) (node (node (lf 35736342732825) (lf 3424613) (lf 35736342732825) (lf 35736342732825)) (lf 11584834534455804051498) (lf 119311307530389) (lf 1153052362329948336))) (node (node (node (lf 253969) (lf 9445881521099733975230) (lf 253969) (lf 253969)) (node (lf 1035923583015338118) (lf 17046683653) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1144019871287689390) (lf 69825498701855)) (node (node (lf 6641530511650192507012) (lf 3326229) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12684992677) (lf 123155503644696) (lf 12684992677) (lf 12684992677)) (lf 125907840311491) (lf 59930162520133)) (node (node (lf 981886983818403986) (lf 3408193) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1387137825643986964) (lf 138553766936676) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15906611405) (lf 1630362445313294378)) (node (node (lf 8265006124671624773776) (lf 3342701) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738222026797) (lf 22951804950) (lf 17114800375)))) (node (node (node (node (lf 1335443) (lf 16980599003) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 3391869) (lf 15235113123) (lf 15235113123)) (lf 106115557187741) (lf 1558297154224209946)) (node (node (lf 401425) (lf 17249018081) (lf 401425) (lf 401425)) (node (lf 101716705222821) (lf 15033171975) (lf 101716705222821) (lf 101716705222821)) (lf 106115691323553) (lf 1144036915530023070)) (node (node (lf 10330320810210796666888) (lf 3195173) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11745452199) (lf 119858847760436) (lf 11745452199) (lf 11745452199)) (lf 13356277897) (lf 1892455)) (node (node (lf 8117414157133615939732) (lf 3260753) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 170427658059798) (lf 14966972615) (lf 8523735143))) (node (node (node (lf 319495) (lf 141304224653501) (lf 319495) (lf 319495)) (node (lf 99517413499043) (lf 139269) (lf 99517413499043) (lf 99517413499043)) (lf 9298010295745849426076) (lf 123709890977949)) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 3959775267) (lf 12080021521) (lf 3959775267) (lf 3959775267)) (lf 9445602263833815416992) (lf 123709890961617)) (node (node (lf 6789122479188201341064) (lf 3457325) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783081) (lf 116561118134336) (lf 106114751783081) (lf 106114751783081)) (lf 6107537483) (lf 131407143526567)) (node (node (lf 14966595743) (lf 3440987) (lf 14966595743) (lf 14966595743)) (lf 1116994424494424216) (lf 14295916739) (lf 16040960209))) (node (node (node (lf 630829) (lf 141304358985951) (lf 630829) (lf 630829)) (node (lf 56628003282983) (lf 14630469637) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705567) (lf 9298167940976811278492)) (node (node (lf 83417800140907063963435012) (lf 3244303) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7315267629) (lf 16643981329) (lf 7315267629) (lf 7315267629)) (lf 14161633475) (lf 6913024067)) (node (node (lf 102815008792731) (lf 3506487) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959840803) (lf 125358956118106) (lf 3959840803) (lf 3959840803)) (lf 5436448837) (lf 1621353597059760168)) (node (node (lf 87045020344130017658339344) (lf 3408231) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105016045559987) (lf 121510599237781) (lf 24831082546))) (node (node (node (lf 647199) (lf 141304359002361) (lf 647199) (lf 647199)) (node (lf 57727112241189) (lf 1105937) (lf 57727112241189) (lf 57727112241189)) (lf 1581121) (lf 69825364451407)) (node (node (lf 1237015) (lf 3490073) (lf 1237015) (lf 1237015)) (node (lf 1433647) (lf 138548666662936) (lf 1433647) (lf 1433647)) (lf 15369674949) (lf 57731139018789)) (node (node (lf 1946378261) (lf 3547567) (lf 1946378261) (lf 1946378261)) (node (lf 103915996995733) (lf 139653412798566) (lf 103915996995733) (lf 103915996995733)) (lf 5436465223) (lf 7315693645)) (node (node (lf 2617548835) (lf 3391859) (lf 2617548835) (lf 2617548835)) (lf 33539064504349) (lf 136904298930389) (lf 2039929)))) (node (node (node (node (lf 1089541) (lf 16846119099) (lf 1089541) (lf 1089541)) (node (lf 55528088969251) (lf 3506557) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021045) (lf 122610379350171)) (node (node (lf 1450129) (lf 9482770506747171569856) (lf 1450129) (lf 1450129)) (node (lf 6789194545579406164104) (lf 15435874311) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557171361) (lf 1585320401457250336)) (node (node (lf 1261025489527668744) (lf 3211559) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 16040452263) (lf 136351522422836) (lf 16040452263) (lf 16040452263)) (lf 14564335813) (lf 57731273252903)) (node (node (lf 4228128799) (lf 3424597) (lf 4228128799) (lf 4228128799)) (lf 106115288703129) (lf 1712209) (lf 8523735087))) (node (node (node (lf 1368199) (lf 1153060609606910140) (lf 1368199) (lf 1368199)) (node (lf 125905692598437) (lf 10200743941) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244527) (lf 139103053766861)) (node (node (lf 14161207443) (lf 3383707) (lf 14161207443) (lf 14161207443)) (node (lf 102815948431523) (lf 12885426193) (lf 102815948431523) (lf 102815948431523)) (lf 6644342851) (lf 9445746397716005191888)) (node (node (lf 7969822190145161576584) (lf 3260721) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11879686313) (lf 126456722931776) (lf 11879686313) (lf 11879686313)) (lf 12175256455500821782594) (lf 135805189808295)) (node (node (lf 12819095703) (lf 3375457) (lf 12819095703) (lf 12819095703)) (lf 34638710399003) (lf 981901281160872082) (lf 16040730801))) (node (node (node (lf 1679505) (lf 140204578824415) (lf 1679505) (lf 1679505)) (node (lf 6912598055) (lf 15301640197) (lf 6912598055) (lf 6912598055)) (lf 106115691405487) (lf 6510338139)) (node (node (lf 117108257235091) (lf 3358995) (lf 117108257235091) (lf 117108257235091)) (node (lf 90673421238059478307651620) (lf 17046683665) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 46734412128323) (lf 15504023779)) (node (node (lf 120409073885339) (lf 3440955) (lf 120409073885339) (lf 120409073885339)) (node (lf 12148170899) (lf 139652607492186) (lf 12148170899) (lf 12148170899)) (lf 13758980293) (lf 7449976875)) (node (node (lf 123705863954585) (lf 3539303) (lf 123705863954585) (lf 123705863954585)) (lf 7010609527555859234970) (lf 8117540287063797563540) (lf 2023603))) (node (node (node (lf 1433745) (lf 17249067257) (lf 1433745) (lf 1433745)) (node (lf 57727112224777) (lf 11274616839) (lf 57727112224777) (lf 57727112224777)) (lf 11806208975238779502624) (lf 105785658228184424664121374)) (node (node (lf 2080579607) (lf 3244315) (lf 2080579607) (lf 2080579607)) (node (lf 7449485359) (lf 105564391079976) (lf 7449485359) (lf 7449485359)) (lf 5302181955) (lf 13134550210374361710628)) (node (node (lf 4093878293) (lf 3227973) (lf 4093878293) (lf 4093878293)) (lf 103915996881045) (lf 6375989323) (lf 68726792429645)) (node (node (lf 3422871587) (lf 3539315) (lf 3422871587) (lf 3422871587)) (lf 35738221977645) (lf 136903762026649) (lf 25233924200))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141303956054201) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 3449251) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 1117015867454554264)) (node (node (lf 1433759) (lf 141304358772929) (lf 1433759) (lf 1433759)) (node (lf 10920940892388331913224) (lf 12483354682) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 106115691421881) (lf 140202833862815)) (node (node (lf 87421443301523) (lf 3522847) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468967) (lf 126455112319016) (lf 7449468967) (lf 7449468967)) (lf 13893165251) (lf 125909316706469)) (node (node (lf 14832345243) (lf 3162443) (lf 14832345243) (lf 14832345243)) (lf 846777897163456660) (lf 14027448523) (lf 15906676909))) (node (node (node (lf 1122437) (lf 25502392380) (lf 1122437) (lf 1122437)) (node (lf 55528894308389) (lf 3441023) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472885) (lf 9224371956933029675162)) (node (node (lf 3422724115) (lf 3227907) (lf 3422724115) (lf 3422724115)) (node (lf 828759099802157192) (lf 16912539772) (lf 828759099802157192) (lf 828759099802157192)) (lf 106115288670369) (lf 123710025212121)) (node (node (lf 119309428007063) (lf 3457321) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737416622125) (lf 119859250413626) (lf 35737416622125) (lf 35737416622125)) (lf 972891882010476680) (lf 13208364209916567371846)) (node (node (lf 4228112407) (lf 3408215) (lf 4228112407) (lf 4228112407)) (lf 106115288604825) (lf 1712335) (lf 16040911023))) (node (node (node (lf 11342651529) (lf 69826438225983) (lf 11342651529) (lf 11342651529)) (node (lf 8412526037914533249156) (lf 12080685108) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8523358271) (lf 139103322218701)) (node (node (lf 29138736029715) (lf 3195149) (lf 29138736029715) (lf 29138736029715)) (node (lf 1417261) (lf 14630920282) (lf 1417261) (lf 1417261)) (lf 13356277955) (lf 9445746396616225063072)) (node (node (lf 50031738740763) (lf 3473717) (lf 50031738740763) (lf 50031738740763)) (node (lf 434227) (lf 123159530176596) (lf 434227) (lf 434227)) (lf 119860593524939) (lf 1108016365720617126)) (node (node (lf 35736342749209) (lf 3539297) (lf 35736342749209) (lf 35736342749209)) (lf 34638576050203) (lf 186922681532436) (lf 140753462198480))) (node (node (node (lf 1679517) (lf 140203773386943) (lf 1679517) (lf 1679517)) (node (lf 127005338427555) (lf 16644087928) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866543) (lf 8523620447)) (node (node (lf 117108525703317) (lf 3195157) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686309) (lf 105563317338136) (lf 11879686309) (lf 11879686309)) (lf 14295802051) (lf 1035953273856082082)) (node (node (lf 837756402579759250) (lf 3277119) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538661834773) (lf 139653010145376) (lf 33538661834773) (lf 33538661834773)) (lf 15906513101) (lf 6644391979)) (node (node (lf 123708011454617) (lf 3391851) (lf 123708011454617) (lf 123708011454617)) (lf 9224227823600260169882) (lf 6375923735) (lf 1859763)))) (node (node (node (node (lf 1204359) (lf 136905708208312) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 3187075) (lf 12013854883) (lf 12013854883)) (lf 95509714816837451367415836) (lf 190221820583962)) (node (node (lf 1187857) (lf 17249050849) (lf 1187857) (lf 1187857)) (node (lf 101716705222823) (lf 14228185172) (lf 101716705222823) (lf 101716705222823)) (lf 106115691389105) (lf 1008928926708908190)) (node (node (lf 1253401) (lf 3457315) (lf 1253401) (lf 1253401)) (node (lf 11879702695) (lf 102266661453876) (lf 11879702695) (lf 11879702695)) (lf 1035941177349128326) (lf 125909249589412)) (node (node (lf 12684861589) (lf 3178833) (lf 12684861589) (lf 12684861589)) (lf 4228177943) (lf 13893198023) (lf 139104127590573))) (node (node (node (lf 1105927) (lf 141304224768221) (lf 1105927) (lf 1105927)) (node (lf 95119098552483) (lf 1105925) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971869) (lf 123709890978005)) (node (node (lf 10109040946669330530323) (lf 3326211) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 3959791659) (lf 10201735192) (lf 3959791659) (lf 3959791659)) (lf 9445602264933595545760) (lf 141302345490641)) (node (node (lf 119309428007061) (lf 3244331) (lf 119309428007061) (lf 119309428007061)) (node (lf 11215908654132681342992) (lf 136351925076026) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 118761216049288) (lf 13208364209916567142438)) (node (node (lf 10805829787) (lf 3539287) (lf 10805829787) (lf 10805829787)) (lf 864792845361676440) (lf 15101206733) (lf 140203773452463))) (node (node (node (lf 630801) (lf 1720444884026638398) (lf 630801) (lf 630801)) (node (lf 2751782947) (lf 12885991488) (lf 2751782947) (lf 2751782947)) (lf 4228341791) (lf 9298167940976811344076)) (node (node (lf 46731190542357) (lf 3326221) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315234859) (lf 15302008932) (lf 7315234859) (lf 7315234859)) (lf 13624729795) (lf 6778806339)) (node (node (lf 10404369013426501156891) (lf 3408183) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 483379) (lf 138552693194836) (lf 483379) (lf 483379)) (lf 5436448843) (lf 66527500754985)) (node (node (lf 53328528777241) (lf 3457381) (lf 53328528777241) (lf 53328528777241)) (lf 11584834534455804051482) (lf 121510330785941) (lf 140753461969072))) (node (node (node (lf 385041) (lf 9445881521099197104318) (lf 385041) (lf 385041)) (node (lf 1384489) (lf 17046741118) (lf 1384489) (lf 1384489)) (lf 1144019871287689374) (lf 6376087631)) (node (node (lf 7822122132367603810436) (lf 3375385) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906218149) (lf 125354526933016) (lf 15906218149) (lf 15906218149)) (lf 125908377182403) (lf 55531981545509)) (node (node (lf 981886983952621714) (lf 3440961) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1387141674136010772) (lf 139653278580836) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 8707854109071898132676) (lf 1630363544824922154)) (node (node (lf 8265006124671624741008) (lf 3285391) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738222026781) (lf 188022797156374) (lf 16712130791)))) (node (node (node (node (lf 1597587) (lf 16980598971) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 3416479) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472891) (lf 122610379350227)) (node (node (lf 663569) (lf 17249018049) (lf 663569) (lf 663569)) (node (lf 97318121808009) (lf 15033491552) (lf 97318121808009) (lf 97318121808009)) (lf 141300197744817) (lf 1843297)) (node (node (lf 1261025489527685140) (lf 3227941) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12819226795) (lf 123157382692916) (lf 12819226795) (lf 12819226795)) (lf 14564335815) (lf 57731273482279)) (node (node (lf 1302559) (lf 3342673) (lf 1302559) (lf 1302559)) (lf 170428463366166) (lf 16040714439) (lf 7449927759))) (node (node (node (lf 581639) (lf 141304224522429) (lf 581639) (lf 581639)) (node (lf 125905692565667) (lf 1187845) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808193998979228) (lf 121510733455565)) (node (node (lf 14161191059) (lf 3482023) (lf 14161191059) (lf 14161191059)) (node (lf 10994520702001000833058) (lf 12080783412) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1597507) (lf 141302345474265)) (node (node (lf 7969714099905612644488) (lf 3440943) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11879702697) (lf 119859653066816) (lf 11879702697) (lf 11879702697)) (lf 5302214723) (lf 135805726941383)) (node (node (lf 10671579287) (lf 3490139) (lf 10671579287) (lf 10671579287)) (lf 1116998273120665752) (lf 14295916691) (lf 16040960177))) (node (node (node (lf 9887797121271134814212) (lf 141304358985919) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6912548903) (lf 14630821978) (lf 6912548903) (lf 6912548903)) (lf 8523341871) (lf 9298154428528259072156)) (node (node (lf 83418980732527781374738436) (lf 3260687) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094009381) (lf 16644186232) (lf 4094009381) (lf 4094009381)) (lf 15235375299) (lf 6913024035)) (node (node (lf 120407194837147) (lf 3522871) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959840787) (lf 126458467762266) (lf 3959840787) (lf 3959840787)) (lf 7315529805) (lf 1621361843598295080)) (node (node (lf 87046200935750735069642768) (lf 3424615) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 105016045559979) (lf 119311307415701) (lf 2056439))) (node (node (node (lf 647215) (lf 17249067261) (lf 647215) (lf 647215)) (node (lf 57727649128487) (lf 1187975) (lf 57727649128487) (lf 57727649128487)) (lf 35738356260913) (lf 69825364451359)) (node (node (lf 1677910035) (lf 3522841) (lf 1677910035) (lf 1677910035)) (node (lf 3288719403) (lf 139648178307096) (lf 3288719403) (lf 3288719403)) (lf 125908377247941) (lf 59930162274341)) (node (node (lf 4093878299) (lf 3457347) (lf 4093878299) (lf 4093878299)) (node (lf 103916265447589) (lf 138555109113976) (lf 103916265447589) (lf 103916265447589)) (lf 6376005711) (lf 7315693613)) (node (node (lf 2885984291) (lf 3424627) (lf 2885984291) (lf 2885984291)) (lf 68723570860085) (lf 123709622493337) (lf 25233924200)))) (node (node (node (node (lf 73733) (lf 1144052860663316666) (lf 73733) (lf 73733)) (node (lf 55528357404707) (lf 3539325) (lf 55528357404707) (lf 55528357404707)) (lf 139100906021037) (lf 121510733439131)) (node (node (lf 1712273) (lf 3162371) (lf 1712273) (lf 1712273)) (node (lf 828759099802173604) (lf 15436144742) (lf 828759099802173604) (lf 828759099802173604)) (lf 141300197728441) (lf 193520556818464)) (node (node (lf 101715094462613) (lf 3227943) (lf 101715094462613) (lf 101715094462613)) (node (lf 16040583343) (lf 138550545711156) (lf 16040583343) (lf 16040583343)) (lf 14027366537) (lf 61029808365639)) (node (node (lf 6375612447) (lf 3473749) (lf 6375612447) (lf 6375612447)) (lf 136902151184565) (lf 53331750412365) (lf 69826438291535))) (node (node (node (lf 1630343) (lf 1153060609606779068) (lf 1630343) (lf 1630343)) (node (lf 125906229469349) (lf 10201636888) (lf 125906229469349) (lf 125906229469349)) (lf 35738356244511) (lf 139103053766813)) (node (node (lf 12013756563) (lf 3178761) (lf 12013756563) (lf 12013756563)) (node (lf 102816082649251) (lf 12886089792) (lf 102816082649251) (lf 102816082649251)) (lf 5033746499) (lf 8302034753247350751392)) (node (node (lf 7969822190145161560200) (lf 3309873) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953460909) (lf 136352327729216) (lf 12953460909) (lf 12953460909)) (lf 120410416455883) (lf 1108016365720846534)) (node (node (lf 14966579351) (lf 3408225) (lf 14966579351) (lf 14966579351)) (lf 33539064487979) (lf 1744981) (lf 17248919761))) (node (node (node (lf 1286277) (lf 140204578824383) (lf 1286277) (lf 1286277)) (node (lf 88859811084653856798556166) (lf 15301910628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691405471) (lf 53332690034767)) (node (node (lf 99516339626131) (lf 3391763) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686315) (lf 17046839422) (lf 11879686315) (lf 11879686315)) (lf 55531042021443) (lf 15369789635)) (node (node (lf 102815008776339) (lf 3506491) (lf 102815008776339) (lf 102815008776339)) (node (lf 12550824099) (lf 125359358771296) (lf 12550824099) (lf 12550824099)) (lf 14832738507) (lf 7315677259)) (node (node (lf 123708011454623) (lf 3178857) (lf 123708011454623) (lf 123708011454623)) (lf 9224227824150620029098) (lf 990910679573217428) (lf 2056419))) (node (node (node (lf 1695889) (lf 141304358969569) (lf 1695889) (lf 1695889)) (node (lf 10920688686960707141640) (lf 11275395112) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1441187619047702576) (lf 123710025195727)) (node (node (lf 204823) (lf 3277083) (lf 204823) (lf 204823)) (node (lf 3154468903) (lf 116559507521576) (lf 3154468903) (lf 3154468903)) (lf 56630151012419) (lf 13134568224772871192612)) (node (node (lf 10478020867438799962132) (lf 3342661) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 846777897163571364) (lf 7449731147) (lf 68726792429613)) (node (node (lf 6644097059) (lf 3252619) (lf 6644097059) (lf 6644097059)) (lf 35738221977629) (lf 16711950553) (lf 25233924200))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d443a78a5d14c21b7427a870f0bc208e42db85b5003535c61d2880c9adf0e944054d6b917a26942f44d559046328e62e8a12981b29946aa8c0d148a03fc51e80230042328c1a3836d129222e44d08d6b1021328e011802107560eb45268a41068e0db44a488b9134235ac40487ef0fda29845368257088e328a6b5c5fd1a2d35565328d55112a29626aacd6b1aa935b645e8a211a2935ae6068a45004600841a3836d128222f45108d6910fa29b26b4c6671ac9359e51189c89acb111c4264d63986a17a26b0ca071351303607f8a3d074a30346afc605102135765e085e89ab7288c4d24c0d981a355644b8a4c981b30346aa4d598c0a20326aac0ff147a0e9440588110fda29b42238d54981b03fc51e83a5181a29b46abc7ed1a3718144074c0d81fe28f41d284471aaa203c6068a51194e266445e8a211a3535562fe860314a229646538bb71a2930363ee8a37003a03a460683811aa70bb41c14c5194c2314452e4d518dfe29724b3c8d713de259a6a7c7d91a9b08fc3864d43885e10b46a14d4b8be6177a6a4c165018532060118021068e32022bcc5770af1351e1cd8ccc9a8b0e6c6494d438f1201aa6a0c8011176283269fc35908220dfa64bc257192d236e1cd8341095522c603c88b111b534f632e860e9a1334242e44d3b9336285c4df4d3982ca0f9a69bc78500d534d6213883e925322ec4944d338f3e2122492ca07124934c65c488269a5f340c1b74d2d92820db2628c02500463142695c7831a5313d43854d278f121f42692c7850fa1348e3c48cf497132e244a24d219712267268fc6cb0e4d3476365872c9a37213444a866714b1346636987289a2f329c5284d158cce2132689ccf7124534463d688689a1f2124686cc5d1379342e18d808c9a1326743528d07916a27025dbcbb71441341633a879b10a1340e67c896c9a03171c52845798af2212267fc963081933f647a88b919f7282c3fd4cf9942e250a67bca17139533d63c5806a99e7282c678c9c511e933be619884a99db1e543984ceb8c8233a627885da99cf2534511896a99cb22d450248f9941e23e2671ca05140e25ba670c81b07c1337e3cd884a99bb01e40a688d311f7284447d4cdb999e250266cc66719a5335e3338cd58f2a2122669c7fb18be2132668c5e90b062122667c8bd14422132666c3410965332e20e83e099930df43884cc78bfe1b12662c5a90f99330e2ed87e11075330627b806a997f0fc44134cbd916e249a65dc7d51282288c4f944eb89d6176a65cc78f00d532de1d4880a996b1e8c4354cb38c9620ea658c801104e32be5018cad942e2852655c8b3142a209a654c8991011329e01280210b8932961cf880a9947008c010834706da0e44650cba31281327e40d84611731327645989d4993719844264c998b621b1264bc74f187b008c00f8c3d0505313e6278926992b312c4a64c93868212d2648c7930e81323e45e8a211095323646987a100f1322e45d894a99130ea4643c341054932162e28c8398fa266a640c36d18ff250c63ec8b318f7280c3fd4c79885201aa63bc8b9134131d64e789f1133d31ce1b68c71934231be4e2894898db285c4cd4c6b8746203a634cbc9128d319e5008c65917a28846144c63873608fc14f4c619002212c62fca0118bb288c5104c578d96315a62dc8010e4e31666078a0098af00940118c558dfa314e5f187fc98a31b2c37e4c4f93e22822626ca21189722f4624ca010ff5247e4ff891e988f22f44ac4c45868a1f52621c87b107531061a48c3f804600841b64c3d924e22dc61dca090ff930e62fc8808986f140c2f485850e4d30d64d48c33940e289a618c39f185f225c4054c2d91aa260e4ff898298571b4c3ea4c298f2a212a613c66f184b140c2f44c238f461f3a5f0cbe11285308621384b4983f22544044c1d902621ec60dc4271079306628186d30f2e1c9a60bc34907ee0da260ac6d50fa9304e1a3825706da1cb4608c941181f288c4e94c0d8fba1f6c2ef85e10702064c605c56900d5302636586fa980f0e043f4835d06b61784273801a980b1fb443f860310192fae2af8bea98070bdc15b4c018976154429e84e3130e283c4bc4bff8e1e1c342b5878700d52fc62cb8bf097fb098c3a24bfb8f4a02325fcc7ef0fd52fde36687730ed12fd65098bf3944627925f8c31f01192fbe3f6887d10d12fb6372801a97d7158441d4be985760f8a5f3c5c109f6136c26c4be58f5221dc4344be393962f8650b8a0297bf04140818bd497bb2bb40688b1697b70e443948bd992a62f5e4f889d897ab096c12e8b8f971e001a5e9c0c50b852f462218078979f0f840e08626979b05943134bcb88be0f825e4c8b7139d2f1e07f8392978b095c1c84bc38b862f065db89a4977f0f845dec7dd10d52eee459894306d52ee64518006976f22f44cc4ba9800e08a45d44bb58c7a01aa5d9c35f06c2006a5d8c8d3175f015c45288c6975b227c0034bab800e2ea602b889f141e23125d3c391174b28045d1ca2312992e6e5cd88d0974326945cfc8bd173b28043fb4b9b941e263a5ccc35908220f825cbc45110952e5620088249727141c5c8c54309b12e3e03c88a31422234a5c6c8d300f12e2e4118b89916a28625c3c9f3144628025c2c4f50e1d2e0e07485e0970308fc3874b7f89ea176a5bec0290166060c0b3807b00d5) (ReplayFast.packedGroup 6 0x39344e58ad70ea22b0c73186cd188a08647248adb1c8a2abc7298e4b0b8139265658ac31ca61b343b986f909be18047248aae9cc71b345618c4504321a5c30385c10b861bdc0628383070a39141f4882915b539160978e45070939863b888409cbf095c3964e5d86b60d7400d4e538d9a1dd427086f89c9b1cac5598227156e28544fa899b043239347294e5b9112202a72cc11b1caf253451188ee9ca717e47298ac29cab027c04e8e1e9ca71b342e28c45018a0e141f48e4115761074728cadb1c9f1dcc4124e4d8e562acc10e8225133617e43028ac3155e1384725c4df1c93170c723ca73146e023c06480cf1755391620e8abb1c830d3c3ea472b8432027404c872b15ae0a84153824b07460eb455b8aaf068e390426d8aaf013e026407f839512aa22e44d685ed1c8713ec2944e41933617e470d8ac29c2f0e4467789508e571cac5698219013a026403e805b0542092c13182c3054e1ba47198adf013e027403e807b00ba016c3fd8a01117a25345108e171c822afc23884470722212c1a2834f0f262aec3e587cf0f2220d440b83de9c830e9c71fc0ff155d385e1cb8395088e0d1c70b491d800e247471eca11114538ee0e984849773229426f8bb897632ec403c4e3989f617b271bc0ff0bd938d66b48abe9c67027c04e805d00b61e8c7038e318f221f2a717c2d705a21212716c0ff072938ae2fc8ac29c4f111470ec1051c2b0d1c1c9472b942a266c10c86cd1c3a3854711880715ae1fdc50088bd13a61cac55b8e2715be1e5404e80990e52092c1504e298ede1dac2a9853c9c4f21dc4428adb157e38963b98b948e57388c4038ad70fee280445e8a2113a6272c36686e9013e027404c805d00b60e6c55f8e0915be21dc56d87910ee61be426d852905421f2c27d824b0f261caa711c09d01320a9a710c3a3054d38564cd809f013a387470a8e1f8ee21f4270ec219013a02643a586f5054e2b5c1d185f90c0a2adc5618aaf1c3703442e24e159396086436686f909b6385270cc3eb0901385e55b839b157d385638a809f013a026403f807d14ee0a84294826d0032143a709c7931c23095c3944e0f86920fac1b44e0d9402382e45e8a211c131e546ba4e07813e027443b8c22918b231402b4e05813e02743e84df18cb619846f84e03880237f2700c3e91bf937fe4d385ec9bfb209c6fdccaf0ff537e604e809b110a12c26fbcb8b140937d63028aaf1be703442e14df18c462b1a6f7c5ff15ad37b627d8dda975b22845d64deb88720fa42584de98c022aba6f3ca151bcb1dcc4114de38fee03446f0ca0b18ee170a6efc401104d3776068836a9bb7136c2944dd9855e0ad4307860d028a052429d85351755261e50789869baf13242ae84f89bab16cc3134cb39122374c63c87891965374e41f883d0c9a348a6e8c8271426373e45e8a21172d34962d78d2498f310ac63c4dcd8ace158c3854dcb8f4e372613387409b8b37146e3c6470f1a20ea6e2ccb9107620f43248c789b8715b403586490f2137060ab86249b7f15a427c4dbd8f4e1f3a6ddc05b00ba027c3c887d09b6b36c43c6878f1b6936e636e870e9b6f36c43c587891b6b2ed40358db3885620fa6d8c83b107a10a45da4daf902620545bc866116b136b60d881bd09612ed631f8bb49b57164c2c387ce9b4320ac6cfca131b2b22f44f987d49af71ea46b9c5a70f9d35061d381e7027930f630086c4980f109c1c049278a161cfa3ffcc0d1b2a03fc51e8c07149a30346a08c9714a217ec1ce80f501d204e40f38a5903b636845208d7b14c2008c00f87ff1402280c50488bd116622dc51089cb124e0a0c61e8a6d071e345261ecd73187935f63f285e09ae728dc51787af0f5a02326a0cda1148230346a08d9e9aa31e8c39f4c07981a301c6b98a45004a008c01087fb140622cc4a189cb06de31041b683e9080229243e98a69102e20f43b887831aa1350660680ff147a17ec0748d409af7303407f8a3d145e00743a78c57192e297452884f50bf603a42f087e90b6e16d41c1823900352fee3d38bfa9ae730346d08a4101fe28f4011801f1afa29442fd80e91a8220045008a03141222f445988b71442272c493828304ae35ec5304d41945e00746b9494b9a82252a67ac18d0ada33d26d4c3410959369e274870e9b4336845228c811819369619b87ce9b471f4418987c69b4303fc51e8da10bf629446be8c0c9b43303407f8a3d01ea011c1d0813b01d2367e6be8a509b3b22cc4df869e9b37280c3fc4d99944e365e67287f6980f30346038d95990229126c9c50b0f4a1cfa6c8c7710e15363e023813c992f325c6534d8d8cba1a7a6c5c4fb0e9135fe27a85e4980f301c60680ff1afe28f26c4c43b1b0f092c1c84d8588a234526c1c77314b935f63fd8ca71af331b45014c9793421fe445c8a0a980f35f407f8a3d01ea30343fd8a031166266c50088bd1442329c52880e9027204ec4e58a2f003a011c5208c9714c230f46bc8a4d094a301a6c0c2ed00d535f660680ff147a35f46bfc7fb140622cc4cd8ca70bf629426becc0d01fe28f41ce8a4d0742290464b87fb14c2280450188bd116628844cd89cb194e29440748d7b987a35e63c987a314da35d6223884a987b00940118d7514ba1d4437e8c3d1aef1b2412587409aeb28bc00e86dd09ea1cfc38785e10a1208e42db801a9ae7)) (q (ReplayFast.packedGroup 6 0x1f3c6dd8ad30f26204c39384fb0bf214a427c84cb099a31143f54b8b9ce62b7c13986cd0dd2027c04e8667190a1bec4e488bd14422e2c3e787931cc92e2e04f809d00ba016c44488490f22273e3c987ca916f3abc71588b710ea2b6c3b98b8a916f38ac75785f9158609cc36686e9013e027404c8e550df627244e788bd116e274c4cf85c509b614a427d8e330f9e2b4c3c987269d5f181455785ff159609cc3748e2b0fda3abc32d865d158e206443e8e33101621b456984390e9a2acc1d18ab701fe0d1c1b68ca107253abe71587ed0c0a2abc13986e910fa38cc4058ad30e9a2acc1d18ab701fe0d1c1b685eb1d5b356c4a04e2b8bfe2b2c56f866704e61b3404f8099190a38ac4cc899f117a22dc4d289cf0bd237b437f4eab8f262122754c5bb02cd3a9631c86229cff03fc2f54c858ee639544448ada87870f0c557860515ae0f0c55785fb1586031409786e9013e027404c8a7700b628ec75287510e9639fc5598ad3054a081412480db0036142429484db19093a965618e979bc21fda746c8b31336170a1e1c0c51d1a0f0c56d8e971d4a2b5a753c3a310153a964118a19116a2674715c5c31c552e2e366827315b61bec5c589cc9d4728644114e9d83921a8a74bcadb1c9b37dc3fd49cb9166285441143c3878621dc374810f1c9a0f0c74b8ad710261b3403e805b00b228ec41f85d501e603bc00a8017016e0d7405982c307ca2aec4e587eb0fe22b4c74cc34f0e962e1e3ea8b870ff93a5e409805914761fb443a883f0baa03cc0778015002e02dc1ae87eb139738cc37343c3818a3a344e5810f1c9a3a5c74e8ac71d320f0a74fc8bd13e639024f2c09f013214a21e1c08f013a027c51b8a7315be2b2c330883f102e2aec74f8ac30d9a1f3c3c98ea3117a27944f98a210ed61f541e188509d4728043fd8ea18bf22b5a74fc6cd0b86266445e89b113ca37643b587930f9d3a6602e80591d313a760878e4d13963a5c03f807b00ba016451d8815107e17540778017016e02cc2a286930c593a5e74b8ac71d372054319883e9d2f027c04d807f00f6182474b85d50d2a1b0a74bcadf018a1ba404f809900ba016451d8ac301de005c27c86710b86266445e89a51c87390c2f449cb95be272c40a8e9693972b7c4e58e97958e223c56586611d2d3a662ea86509d2f22244488ad7157e3a563fd8e93940222f45108d649397223c4e5888915ad272e7498c7d13953a4e3fa8e8d021e09cc366809f013201fc03d805d0df61bfc3a584db15a614a430386930a1217542e68e918a8a188a746ce4d021e1dc43b98adb1d062b7c72a88891122223c56b8abf15961fec50088bd14423a3442085d50c0d3a3e2a2862c9d1b205c40a8abb158e3a1e2208c9a9d07204c43b883c9c9b03141f48e4d15ae3a0c3b8877315b63a1c1be8379083a109c73f8abb157e1ff45008a03140a22f445988b51442266c4b78e8d15be3a2c2ea85c315853a3604f809d0882212c240879303a61f344478aca9d17204c43b883a9d0f393456b83e9018a09cc7434e89902620ea741ce4d15ae0fa406282731d063a1e55b8e8598fe0dba741c6cd06fa0de473f8e8198a61bea73fc09d01321d441538ab29ceb1b9c3f54973945a120445dc8bb12e539be2a2862a9c9b0fa4726810f111239ba738c7b10f9d39be374809f013201fc53b805d00b228ec2fc80f301de0de400b880b09f21fbc28785289cd71e543934e4d818a2b6c3b98e2b1c4739fc2e14273843209cc45988f1129e393456b8e6b157e39bc7118ab3044e2adc7388359070603143028e75155d39fe690882a9ce308647118ab3044e2adc7388e7d8c0a2aba738cabf157639c40628e7581fe39d2738c219013602641c1834508760e4c07a81351cd22aba737ce6b157e393456b82731166253c7378ab7074a2abc7388abb1cf710ec73cc34f178d39c67268ad704e622cc4a78e6b157e39bc55b83a5155e201c478821906b203fc73a80c51ce20e1273bc81b10d539d608b81d31ce717fc5654e718dd2027420e8dba9cdf086404e8099044e2acc1d682a1155e092c736c3471c5939ae7268ad71cd60ea41cf8ab3044e2ada735c2191c9a2b5c7118ab3044e2adc69f88971cc5399633388489cc7027404d807d00f6202c25987ed08e539461a783929c9b31f41394e4b8e961fda724c43908a212c420b8aba9c8b1e54394472b8ea21fda139ca150e562acc1138ab704e60fa47228abf084e3942722c9f5142a1cac5598e4d1c9609cc7228475076d39161f48227156e1b347288371043239126fcc39104e211fa139ce4904e617ec55742738e562acc1138ab713ea08643668273188a0e12139ce4d15ae1cac55987510ffa282c45c88f5140222f44d2894d1c92031407f8119022e09cc2f98acb03a62afc1cb84390bd6199c6fc8ade9c9739247268ad70e562acc3a88227156e08647318aaf0ffa280450588bd1172253447a8e4b06fe0e1c1a280c501fe0e5413981189c9739247268ad70e562acc50a83e91ca21d4410c8227156e398c55787fd140a22d44b78e651c9539a61a280ff1ccf10ec1c94e65883a2aec2138abf07d2074c21d84809cc7026c04c807b14ee03a41c1813506ba0432725c5f3159539263958ab3044e2adc4fa899b04321b345618c451c922f4c1c14e49933627d450a872b1566089410e8227156e) (ReplayFast.packedGroup 6 0x22ce3b8870c90ab027404d84ab10b612d2354c3f7104d185e78c8adb1e2e185c03f807d00f6016c78e86a910b2216c43e888510aa1a3c56b8abf0b6618743fd8a03116628547908cbf15760d641f38eef0fd53c8656d8f21157d3c8e4598a151bbd3c866ef8ab69e3b185c78b8f191e3a2b5c56d809f013a1f4478fc7711c993c763f68c389e37356c4de49f3936227cc30787d502820d1c1a78ab7193e2aea78cc61700fe01ec31c86430d1d3c5e30b807f00f61a4c31786949cbf1b2c72f4f15872a1f4c3944f13904e089c788ca1f19160da2787c35907c13c361af82c29e1703a409f4f099946209a783c8231e0b328c4244f03813e02642974f01995a26fa77fcd070fed3bf61a383689df705043074ef9887221aa776c0c51dd93bde07183849deb0edc1c14ef388f21a7a778c3b101d20eda777c21505853bb626d85e09dc33b843f54ee7844e30226b3cd6712993b5604f809d0f9e20cc3e54ed1813e027444487ce9c0b0f8455d4c2d985a01e264ec0d106d92f9e3658e1097a3095c3ea8729193a27d24acc4471aca25461c888bd944e22d650389509153289c452ca0713ad228e5158c770b8122860688eba8d4f26c44f98a210c1a1f543b288488c2f01fc03d86170d4e1a4a30bc05d00b2185c32c86810cad185e76886171586196c03f807b14ee28ec3538acb0d1e381430486190c3a25643ec87dd0fda1fc44328ad70c0e2b4c45187fb1402280c5f388bd116626944cd85eb0b8603d406288a1018607cc00d48a186ca043c5398a371402280c50288bd116622d44d2899b138217ac2f485c10b86028c25c8007113e228447280d502f21a7a451c10f15ae196c5398a37011e29dc51d8ab7068e1fec5008a0317ce22f4459894d134a266c2f585e90b82170c07a80a3020a12e428180c517aa030c1c8801b03e622a40038abb11460f84452841711a62f4455f495980f601fc353868f0c3218245618acb1c0a185c32d8a7714763b543f38ee715ae181c4ac8eed06ba006c5f387fa9ddb043c56b87e7068a196c53b8a3b0ff62f9c5d98eec97cf280450188bd116626944cd8be70bd13bb656b865b15761fec50088a9117a27cc36d8e4092b31a9c7028607021e2b0c56b834500f601fc34786091596196c0f9835f06b62aec3fd88a9956e29cc51b808f1402280c50288bd116622d44ac89a5133627042f585e90b82170c05181050972034c003889f114e2284454890911fa0534776847503aa1a7a776cab7157e10ec775c3eb079d3b9e6fa8875101537d63028df49cd3016c51d8209048537d65618aaf1bea2adc1ac839f15762afc73f8edf1cd137d672a8df49dbf26b44e289549dab185c76887eb0d9201ec03f86a70d1e1874702865b013a026c53b8a3b1daa21ec76f8ed70dbe1b8400d8ee715ae181c77484b308c22aec63ece4118fa27d2774c12f024e030a773c07b14ee016451d8ee707560e7c08580f301853b9e43d880a9dcb39041c889f5142e253a771ca01068e3652770c015002e1b9a76fc7eb1dbb1b747194edb934e285c4fa4ed58fd601ec53b8abf1daa2b5c43a8edb0dba2fb456783c30186202c093810a9db72b0c565807f14ee3b5c36f850f013e02643028aaf0a52074c26d8ed98b8236766ce899a9daf027c04c8ed709a613342944ed7813e026403f8a7700ba28ec28784f90a5122de43a874d10162acc1d683a3116e2abc0688ab69dab2b0c3fd809f0132280450188bd116626944cd8ded8bd237b42e04bed94ee28ec3718bec8d4f1a9c7024ed180fe01ec02e80590c36195c40986949d5b1f3c3e887a30f062b4c3a58ace9c0b2b0c7568ad71c0a196c7688ed3955e38ae3fd8e2b14013b4604f809b013204dc06285c3133222f44d28ebe9d9f074c75cc7fb0d3e341e6838a049d5b01fc03d805d00b23ab4354869310ea1962756cac30132381404d8ead027a2abc406865b00fe01ec3ee87ed0d261a5473f8633134a2b6c45e89991426170c75c8ecd87d2209a765c41108e53ab67028ac30cb6027c04d809900fe29dc02c8a3b1d961aa47668ead155e04dc078801710121fbc287852c9abb35742e14ead9d5a3b361d283a3073e2abc5598abf01fe17ac4d688b912aa20243f787ed15a62b7c12b8447072d3b2e03f807b00ba016434986591d931fb443a88089d6b03fc0e985eb134a3ac645e89bd0d3d3abe0e9869e989717ac62589a49c0b2b0c32d80f5013e02642f589a5117a26642e08b8b89b614ba30bc09f013201fc03d8a7700ba016451d86170cae1a543288b8b10f21a9c75a8e051d623aba760cd5b14013abe04f809b013229dc51d8ec1155e04dc05b8eae9d831fa43f0865b013a026c76084b107c22afc7618aba9d8f17a4762c4fb0a4d3b0e73f89ad01fe10ec1a788b912aa0e4a760c7e10fd2196c03e805b08723b044d688b912aa03fc1c9834f05860f9455d4ec1813e026475fc5e91d7b13ec2964ebb9906170a75cc0c501a20e0455b4e058c2e017402c86510cae01ec03f869510f220e47024eb78e162b3a75ac07b00b203040b44eb385860f9a758c0bd1d5f006c26884cb0a4d3ab655b8e7381a2170c72ac9991c5703fc45e89a50bd5321607f834701a217ac622cead06d52e2e00c80150c2e16f24e9c6cd04e6321437d89c9117a27cc4e98b8b0fda1ba404f809d0132017451d887d1c66))) (q (q (ReplayFast.packedGroup 6 0x3b860608ee09303283c4c04fd9869e11441e74fd78b6618e441f8dd51fab188c178818517d601aa7e9c6dd08df142c3a2446d88de021c2364fd1943227044138fcf82f61a7a7e6c45919df19ec42649d799de275a7e5c3dd1f930c641614fc797c20da27e2c64d0c9601aa7e1c6470c9201aa7e0c6611d9d0a6614c852e9f7f199435185750bd13ef6033806908613eee3f6887d101131663a587f918b21cb27dcc38306fe063c0774fb7903220745994fb596ba206c5934fb3869e3ec621d839093eb27d43ea4bdb8da62f6a7d7c2330e19342e01e8d0a9f5b1eac233886a9f570cdc3d587ce9f5300a401685e09f4f20ec3e881931f4b0ba42184c69844e31a47734fa39546023276dc6270c5213542a24e419c823b6c73f4fa1941e2342634cc6906d13e7e26485449f3b17e45ac4f9b8052063c6914f998faa3b6c2f44d4394be350c58c4f97805200b42f14f95933a27945678f8d95b63b5656b8ded8ee639324d4ca07140a1fea4cec6a70c2e027c04c86330c722b2c5618f8d15a6381c76a8adf0f26199c4248a27140e26744d48dec9f27381c56f4e43813e02647214f8d8d4e18e456189e515ae2b3c539808f146e1d2c3658f931c963d2c5048a0109be27c45118f8c9f2713ec353863913ca2b5c567874b1586027c04c8ddb1e953e461a483689f1f170463a86fc9f1b27644d28c370e5a2f7c2f64bd997b20e427c4c0f5026a2aba7b2c1110b85331e43a87ed1e9d27963538cc70c722b0c4f28ad31e862b3c7b287ed1f1222dc4e94f65998e27947b24f899d92331e66385f91f113e2e1a38bc69f1327944f98cc69f0b1dc44114ec5813e02647624f758fda2b7a663c617013e026c02c805d0cb222546634e5d947629dc72e4f0b8bf23d3271ac8231c6734842e04df5940e26724f2c9e50fde016402e8df515b6202444a887d112e2b2c32c8adf157e199c7198a251442285c5118a15137a377c7858ab69c672254565887d15be225c71a4df5911220224f2c6a7013e026451d805d13ca1b8c36e8df50c7213e47ba85289beb016402e8df4939b281c4e649e580ba279402c8df58bfe17e432c49e58fde1a9c51d805d0c66205431c8acb1e862224719880b15be199c6fa87eb0b7213e44f286a70c662b2c3338ed50f263e127c3c9ad138a28ac4244f85909213ec6b149a1934227144a48efc91e7281c4794f83888e3df27c0c48119ce0e4a7bec3471efa377a7bfc6d30f2a38427beca19116a0e4a7bdc0e307013de670687fa9eef289c425495792ea255a7bac7331da93dce07a8e149eb701ec02c8f45817e059a75fc3a709551ade00b80b91d1d1a9e30b809f0136016402e86b70d4e19447a286569c0f21dc3d187f11e9d1a9e7ad864315962b1c32e86a70d6e027c04c8ed51c0e1e4c56f8849144e281c4d48ebe9ed717a43938f5f97ae26aa4f9c09f013229dc03f852d0a5e139c28746a79ebe2b5c56986a7159e1b2c3a58f5b0c862b2c35b8ac70136026432e8f6b15be27cc3fe8abf140628047678a1714462abc4fa89a50faa17ac1a380f5156e03a409b4f6b8cba3daa7b8c7f71edf317c4244f6d9b3221325cfc3630fd527ce32e8b9f13e53dae3fc8f67940a281c5138cd49ebf1adc7af8f6715be3da63f688089ecf3d6c4228f5f0d6e3d8c7b2c07d00fe1ec476a4f638fde20227b0c7931da1392604e809b1c9130ce3ea8849186627da7afc8891eb53d7645488489eb7185c04f86b70136016402e86550d8a2b1c56d86a7159e0264296888309f62b7c33887731eb3208c50c8a07135217a27abc2630e813d563fc8f539406379e50b8de69e8f111c70a4e058f26212a417ccbf1b2e2862353c6b70d4e017402c8f4d0cad1a9e7aa882f106e3d0c56b8ac71c0a2b7c3fd8671140628145008a17140e288c4d98a270d4d381635b8617013e026c02c805d1e8e3d4a353c6a70c1e21341a2814108720f147024f558d6e185c04f809b00b201743628f539e9a19427a8c4fb0bd13d3e40988689e9b13d47814f4b8fee3d266bc85c09e8f21e43624f45911e1b127a1c783013e027444487d09e831b745c04c6f934231bc1b54ea189b617026f7c44110951ade75086b71bdd3cee07f8e7f088e3b7c1c94c21813a026c1cf8c209e73005400c85bc93372e8c4cc46b79d421adc30b805900ba3ce479d8ac31336195a6f4c6cd0df5266e563867115be204c339866f0ff6280c5048a01142e27c4511899b13b225344d285c31bd22b4c79fc7f11e2b1e8c4344de99d5a37a421c886f0f263c542f3838f0e5d3c56539808f146e17b42808601155e03245ea8f149bd329cc0478a371bd217b41cb83930a020d4c5ea4de981fe37a260ac7fd1406280450b8a2313ea253460a8f3d87262f7c1c848d591aa01e279dc5f31d4121c66fb87f690df21bc3eb88709e733a843fd86011402288c4d28f359cfe2aba750cac700b2017432885fb1e6a3a8279bc7831d053ab604f809d1d593cd65578acb1e671fec798ca0114462694797c65d1cfd3bfe0e98eff0d3d270e4e289c29e5b1fec56b4f2b89ce17825facbf50ed53ca61c08385047e0eda793ccaf10593c9616183e29e43142426c4f1d802e059474748b9917223d478cc0ff022d3c5e16183de9ddf026c04c8eee9e17026c04c869f03a62abc777c5f9074a3c2a42ac39f10a938fe1d58e3f0725) (ReplayFast.packedGroup 6 0xd0451084131586294c20a806b0eaa410a758cb4713be2d32510c34114412ece3f78cb694431d54468845b151e2b0c52984ad07520e9c5a68a2120264182510c4b116961d2c3e48b490da641a23aac3410ea92856385870d09d208cc5d98fdd00351d5644b8755093e129450a4945940e251250acfe11699231e5618a5316961d2c2d68b491a6e1f2a3aac88516a2225c5a688c71122226c5a78b470e2a234422d87fb140a281c513884b1092115c335875493bf1fec5028a07144e39924a1c6711689234e11e870c918f22145a88897169a23445608a51151a224444d8b4f168e250c1cd8b130ff6280c5028a17140e285451390511096212482684570cd601e44698a11118e208c413840713bd250e5a38b4b095607144a1881d200e2d1451086611d61250e22d8b4b0e962d2425588d1151e2b0c52986d320d21f2c2d69067128608f43f3806b03c23ff2834cac314a61dc469b818107c60aa43fd876b1406279e50b89e6928712ac3e59067047a01ac0f089430a3e1c2a833c2a70a3e1c4a468c34111a13fa60c084ae91a323443c98fe9082a2b0c5298413208601aa832c7f11ced418e3f7880aa0bf1fb473b4fe991a212b41cd8b13074e2ba43c9905f16a23fa483187df0fae20743a0873f168a40f612584fb0ce240f2831ca53151e1e4c46884ad074e417c5a88fe920262b0c830cfe52011404e3f387dd2025417e2588ac310362efc7f28fee9fc337ec7f0505da0a21e6c03c88d31422231c411877b13bf1de402b48d191362d1c4488b4f112e2d344428b5108b61e543ce879b0eab09bc5608a8d0ff6280c5028a17140e2854513904d00f2234450789df10461dcc3aa505b89e61c4a82ccf270ff5415e0dd83e0a0ab16bc3614cf5907a33d441f4fa19f4201e2829c2e5058541462048826a09f0c241838390a09b1164825c66d10994126066840906d5233602b89bb1199411e33885e8a08b188c2b087d0a0871f242b387cea08306d4259503d868e03fc81bc3951dbe17ba7f6ccad134d250e7fe84ab054a0d7c7f7826d062a0f8a22dc94307522d341d38ae907362c4c1a38fed04de11d422d8b5101fe1ff45008a23134a25341c98a8d14a22b0450589c511ea115c22c8e7f204b199c33c807911ae23444f78a0f121a22fc0228119023603340ec5021871e212a4ecc1e509611c963658b4888b70d1c1dc8ac114a22a34422881b0e4a03fc3fe8a091402282c4f88a23138a27644a689a511ea0e541c9830520421fc45a5900b0bda140c2809025033a116a812c11b022e011406388c11c7b38f40035009a01212c2810c86d203b196c73f47258f2639dc43787f10cb62d2c07f87fd1402288c4a689a5072a1c942f7500d8e1613cc32c4ff596963fce3ca8b509fdb250c1d48b4d07362c4c3fc8a01144626944a68347074e2ba47f680ff072a0e4c7f9824b0fb222145a890370fe53fb64a183a9169a0e6c58987f91402288c4d2894d068e0e9c57480ff072a0e4c7f68ff3910a2d4444d900c9fdb092c07f8793110a2d4442385ef09f61c94810497d93fe25f2679c2fb05f20e424a1c34112863fe45898fed15d203fc7fa8ac314a612b425983e9082a104c0e2806b09e640946798b4d101620443ec87dd0fae17fc3878fef03d608cc7f8c3e7010e0b0a679c7fd19e640724a1cff51fda2ba407f8ff3169a1ff45018a1712862804511894d1416271447a83411fe140ee4c8897b942225ea7f8c4ad09660fa420881c5162640741a383691fe20e527f9cfed207a1f5c3ee8ff5151e2b0c52987ef102217fc1a084ad0966104420a84131fde07ac1f38087206a3fcc14f4fed868240ea7f5c0471fd63fb281fc417107940ee7fa8d5f169a011c25683e908222c4c1a3903aa07b0d0481e8ae901fe3fd425684b307d210440e28b13068e202c5a687fd140628045058a17144627144a1894d11ea0da41ca901d1fe308647f8503d868240f27f5c60103ce04fc7f584aea07b011c7fa84ad07d2104458983471a362d3481dc7f71406285c4a1903986d2086415350378f26211c2f784fb0e8540d61038248a067011c09a503185c20b0a7fac3411fe93af62ce8ebca05f083c10683dea05b1f7c3f386e11e2d40ae3c9902989f61cfa813c0470c0a04f2812c347054e0a9410c824b06d232841ca50218e8e2d2a7fad02107d210445898347112e2d343fb8a031402285c5118943129a0da47fa821904960a9c1ca8047204703fc57450218956071444b8b4d0fee281450389c1110a2d4444d8b470cce1a7a80fcc351cfd4076020804715d2406e07f811aa0333c444125017940e25141b4501599462092809cbb30a121cfa808c01506c202e416183dca01f285c50a88249fd702c47f5500d969a2d1c3338f70a017096c36b872892cf16ac35f445b80f2259c22d50099fde0f82803c81d168a40163308cd4a00716845cdcb9b00f140063308f709fff196c7b84ffd87c23fbc2554ffb89d21c2a7fac3e909463fd27fcc23f1a7d3fde2d887d09feb0da410c829e9fe708341364ff184960a727efc5b103ca3f7a7f7c1af030207aa7f6c04703ce180409e4feb882210540784fe98f2a2d2a7f3c7931a313f9644d8fe38b621f3a7f0cac314a612cc255889107d210542098b4f104a01ac3b885ad0f953f7e69b87d09fbb05641f04fdb89e61c2a69bc7871a6d)) (q (ReplayFast.packedGroup 6 0x27de553801a93eb2a5c00d49f19546006a4f7caab0035278e541801a938b29ec00d49bb953e006a4dbca9b003526ce53f801a93632a1c00d49ad9526006a4caca770035262653a801a8107020c00d40818102006a01fc03f003500f601e801a807300e400d402f805e006a4b4ca2f00350216042801a807700ec00d405792d2015a003c969000d23b64b488ec920325a44804079937601e2456c9bb1159232e4f788ca915f27bc45748ab93de22aa4bbc9ef132924f64f7893c914f27fc453497593fe278a48bc9ff122d23a64ff88e8918727fc461496194222622496ca1112592456508891491cf2844473492b941e24aa48dca0f1235240e503890292b7285c4fa417f942e05fa057ca17015d24de50b89b2926b285c4ad48cf9446233a499ca231361237e4ba88de835b25d40d648dd92ea237246cc97511b124464ba896091ef25d447b48d7938a235a487c9c5136d241e4e289ac898b27c426242dd93e20b72101c9f104051f564fe87d4920b27ec3ea490393ee1f52471c9f90fa913164bb84c4861724dc18542dd926a0b72470c93305b9080e487820291bf244410141ad920e06b20bfc90302fd2376482817e815f237c05748d991c602ba46bc8e1015d233e46e80ae80f3236403c48cb91ae01e202bc8cf00ad23264648056915f232c02b4007915e001a456c8ad000d22ae4558006914f229c0034bdf80662f7a5eac03517a941b63fd8b6299eb026c67a4ee1817e3b8235bc5bb0d6d3c762dd8f1c9b6f22446db489f8046227a62cc6cb18b1350e3c18d42a0d717e44f94dbb813a36ea676c6d319d92efe40d8bbea0d3205c41f5067875a357a830c3ad1ab123463f888d0a04f0eb48134ccb86b2332a773c74d1dcd3ab643b8eac9b971b946e5432f812a0cba196c0950659075604981d483b3024c0ec41d78126075a06bc02101ad08ae011822a845b008c116425f806a097a282c0370a09138e01284e2980300946004be590262f925fec6e517f9010e00f80428b43025c2d04045803e011206ac02101a940d61709034a07b223450a4ff9873e34fa7f7c39b1ff130864468c209b7f00b46df450f807e143a076c02901d903be01480ee81e300a40784343813a0d0a0f4c09b03d107be04d81ee809300e402441f1813607c2601c2c9180507ae04d81ea97e300fc5f8410b8076042a084c03b021109ae01e826a84d300f4134410d80760432079c02901e507b604d81ec84db00f413644f9805a13e2124c02b049109160158244848f00ac12342438056090a7dac09b1fdd3e7e2ae8f9e9baf3edc7da49a5805a375a4a6c0ff0ff62804511894d134a404e1cb824b1c721d1a7fec23104760b0a44fc6cb0daa1b5c003822d113e283c4894eb18fa60d4411586fa9cef197473f8d738c0a2ba25fdc1d3090128160c98659091b01a421b445b891a1f5c22d846116a210e45618a531d622d345fd8493090e28145a7883f1b6e20f45a28d230c9239dc5a34bfb868212343eb8ac314a628145a78891202528161a0845b08c22d445478ac308ba117c0468439140a2d2c5fd8ffd0f921f3c3b885a91ae62d1a7fec45b08c22d447588b4d0872226c66c8b46940b116c2308b511d6210e45024eb1891a1f5c22d846116a22a3c561845d08be023421c8a5307520d0444b8fdf10221dc48098b4f1ae617fc5a34d739aaa3452246c45b151e2b0c22e845f011a1234758834117f635ca758c45b08c22d4421c8ffd07523ac2812c8172027105c67a84b49ffb116c2308b5108723ff4758cb4d1d624026626884aa00f078425a4ffd891a202a7f5c5990b161f3a7efc7c90b1a1f42758c45b169611847f94a15902e40fa246c45b11362d1c50a8ac3151e117c5fd8897169a123424b845d011a249c22d8ac3151e117c5fd8a530fbe1f9c37286e30036116c2308b51151e2b0c22e845f011a10e42d387cb20a60f940b28b451cef19846694da99cfe2ba250ac45b08c22d4421c8b4b112e28165a689eb989a30a247ac0470a5923463d18e768eab27c44f5445b942a116c5d9875516a223d42088b1311a23f7c50a845b17661d545a888d11d6223d43aa8b5108222c4c5298a1511a228123aac45b0f461d5247ac34115862a3c3aa845b142a12c47f58bb311a223d46d44feb8f5e3ff26d4ca151b5128167f58a049ffb206c3d687f1011a06d4436428d851a14a247ac8f516a13f7e1d38a0491eb0e9c1cd8ae911ea2c4a502cae911eb2d3423a826f1582294454680ff0ff628145058f6f140e271433d8a2711ea40947eec457109530ae023813e9443092c27d874488b72b0c5298b4b142a116c1f48411082e10542098b13169e01ac1a383410b5a1f443c28b491c9e231e50c8a0713ee30aa22dca1516961d5422d8a8f1586294c5108b4d0e960d045a484b11fbe2d1c46387fb103628145a88a07144e401a463c4ad074e40243f384ad074e12c47f7900907c60d7c18c9053118d28861d48da8942b234444b889b110a3ac45a848c78e161c3450a84f3047a01aa3aac75511a2116c5618a5314421f7c3eb881d10362d145a88fe1169a3f7420a841300d6231c39f84fb0ce2358c42448c78682231a7eec3411fb93f863eb8cb69fbb288440d8b51103a2d143eb87df0eaa12b41d483a707362d345748b131fba1d0481e873e9fbb206c5a88b4b1fca2d1c62690069443) (q (ReplayFast.packedGroup 6 0x2ad44268a27144a28ac6fa8d61126e270c2e085c30bd217ac306869f09c2137c0bc80a321c143a63fa90e7109a2d9c85a8b0ca1cf432c51250af8c1a15ec8624be797ce1fd485787ed10da204c5a78b3116b62d9458f8b0b16da197485a50afa14a42bc5948b25166629245428ab916562c3c59390e318da24dc2e085c30c1e183426f80d3019643944838d5b145626f442688490d3e06742bf83092152052a872c5e90bd643740d0895b02960d2c45388fca1c72c945948b2715722a144d389bf144a17a42f5869b0d3e2134424857503360c2445888cb132e23fc860860f136a37d42e084e10b4143060cd80a902e6052a16ec77705b942be85290af16422c4c57c8b19148a2a0455a8b15218231b449b85c10c1e183427084df028e05140a490e10bd2241c515884d1092114c1e2857f171a256c3688e3ca1c333dc86e895b06aa229c86388c921bf1d343bb8a56a1bb1b2c36890c6a15f0d2485290af16a22d24861d0c9218142be1a490a52186297454c8acd16be2dbc5aa90c118da24dc4ad85c10b86183c30684bd01a2032c0a38551215e17a486dc57b21ab138c4bc8981175a1b5c28250af920e356c51589bd109a114c22090aea1870d2485290c321aa2c345588a4114fa4304636895b0b821bbc85e50d99e3a435e4ad8a24a1ab42943fa90b516ce434e86590c0a1a32fac26c856b0ad220ea855c34906da42ac7c850b5a196269c4df85e90bd61a6c34f8c0d0336025c2ba8037044e434436786d1218a26644d189331916183c3068f91028a05242a790b4a18b1b4436786cb006e170c06590c4a1a3025c1138349120624143ea89b518ee322c307860d0b8629dc7c881450a9e03441f990cf83aa4336457890ca1970d24864c6cd12b5431e01b857b218b14140038984a18742945ae8b01044e2b145488a55217a43065128f1ca17b0d246368cf912b60db47c886cf0da242ae06980cb07e62eb4462908589c217025f3d08510de1e4c5f38b0916d62cbc5bb8b1d10260d2443687f116e21b2c3a68bd097cf42144378793215642f457d8b2b16621d4440987fb10da28243f88bd717ce2cb285ed0bd16922c4c5a7834910261fec4368a030fe2256c3658b4aa17b42f457c8b19163e1d4440987f710da280c3f88b1b069e2a1a85ec349217a2d945af881310da1fec3f88a03150e2d8285ec349217a2db4409886d0ff61fc45018b69217f1b4c4ad50bd8692325c585881310da1fc43fd8b07150e280a64bc3490ea2089c3fd8c971e96280c5008a0b09c2137c6368cf912b6356c4e185c306d21b442f4869b01a6032c1f98037012e2eaa855d08521562ca432e8b26a15742ac85dcb172173197458a50ab869242ac63d50b3968e19745a250aba156256c366865d16bd42ae5aa8b5b102621b44ad87f10d962d5a842d0a5216e42ac5a68a6516c62c245508b6b16b22cbc58e834919b642145138a25145637d44818937138642cc2e150aba16e429485c8b29164a2a1455c8afb16562c3c59387510fee40045018a01141631b449b8d5b18ba270c2e1860f0c1a17ac426869b01a6032c85550b9a16e429485350b7a14a2de45b78a6d15522b745868b33211e2d445ae8b21044e1fdc1a48a031e9631b467c893712b6138426f85c306d2183c36880a502ea42d61f98baaa1671b3c368860f0d3e02940ba80d1175a051c858c90903a942be34d869f0af2232c48681d502e605e430785c31bea26d2856c9410d9a365266dc44119b629da855c1a1029615cc18490a991f62e32853cc4d1e3929de1f58a76a14b4294333867116a542965b3865d16b936be6d78b62a1470d3c1c850a18b161654296509f88760fc423f509d8a3a1f2a84dc9f1136e42663fd9097995e393a84ac0eb084a0e02849c0ff0bdd42460dd8168a11f2dbc3a88b0ca11b06d40f5508b9a6e01ac844c4f70e21421e1338748a10b2cbc78e8b78a107018c02f86551f2d42060df810aa0ff3c74572507d83a61a8283dc5950a1d39163698e44a06b3c7481a50798ee62dba83bc1bb02cd41d603f807b0d2541ce36690718ee61be2837cb6f16860fc472750359aca2c8a812c6cd0df13c76228884c9d6311441e64e5f96de2c3472f8b749b8b021c3494691805600a41c1468d8d2202243464db7810a02043494ccb9dbe0e52634c4f10a4d315e0df810c97fb1b8c39f4aab87020e1c1ad8244954f00240058362954703fc5754a9f8bc206442ed4a9b86ba16dc3f54a9781d204e253fc01506ba29fa549cb8910492a3e0158029070d2a2e01f803d0e912a1e365895a94d7081c5354a83844e305a53fc0e314f70e0c1c082ed048929de1a4822706d129d62fc880e94d70b841214a57844a302245bc7ed116d28ce1a38eb0945f22448124a238e9a31a250bc8931b89284640e8f1c941f20546db4a078e96315a00dca53003527e652789f893ef29ac4fb49f594b627d24f8ca6713e127be53789ee93c7291c4f149c5947e27124ddca63137526de52f89b69367290c4d949b1949626c24d6ca57135927fe40b8cca93fb1fbc5fe408d947602324caca3b1329262651c89888073009c01c402f946200ba4b4c01d12d127ee01590348093009c02440438122010a022c0910089010e0188042808b00c4022408d94660232009c01301190046008808c801f003c046401b951e006a4fcca8b0035) (ReplayFast.packedGroup 6 0x445e6198b070fde43b457090f9a03e3c72619c6d30f2a30ca878c3490b7e43c422083eb1a2a289c5128a2d128a3584481893511763e441b585e90bd60f3c5fd80230436028c01b84c1028a43e2878d0f1222b1fbc61c50f1a1e21b4c3648a6315a62cf43c18cb30e161f5c27b880918f2174c42150f389ea204429583ab009143c61a4895b1b2a24145128941121e213442490f304321e5487851138dba1fbc39f50f18f063d0c389870d005a1f7c36e8cb31679436612690a521e22d6c5b28b1f16ee2c2c5bd83490ff6280c5008cf9126e256c62e90d8a1e343c45908b17163a444c588844119b1444e5238ab70f0632cc887c7df1a5143c68788b7906921fec501910f12b544464c28504a1e34294878910f8d9234aa886c7830e154366620884d08a6115442487fb1402282c6ad89c30bd217ac85b80370982160c86c50f18692256c878510b9402442662e8f1ca1e3280c51287fb21e1441636e870aa1e321243ca8b710f060c9636e8d28849b429434683b9064a09345828b1916de2d541a490f116d63c745138a2d128a22d46b089031176441459d910788820fac6fc8f90a20b1b4c5b487ef21da440e73f8aeea1e30d245668a99160a29743fd8a03140233e449b895b1ab631742f485eb109a21242c184c1034e114c86cc8d521e6086c453876521e1093634683b9064a093485290d916422be458b8a4515022ad458e8b150ea21b343fb90011406280449b895b1ab631741aa83570bd217ac4268583034e114c1e288d50c2a12fc45350d9a14a1b341a48d9514024364880c7fb16f143661a490d8849b429412650d382221a7a126c24d16ba434c58a50f981ae2f9e45588ea861743ec78e424d97ce0c2c21c824d163e2dec1a490f8849b10e41268b211a2a1b3487d42dd844a0fb419582af05b9093621c87f506921b346ca890512b6238c7cc89c9137a2504483890f144a00dc85b85eb109a30345378adf161a089c8808fc50c1a1a7c3078dd9058e14e425f8535033605140a48baf1192229c5c6824d0405440688087d70fde20ec5ba87711dcd440653b8b4321da43fe73f8af686170c2c59086cd21fb114468a90fb944e0d3c48150f782922eaa185c3490616430c586430ba1ee0c2a87cd0eb1a290c2e1a487f50d9a3654482895b12063e644de8941120e243c4a78a2512ba00dc85b869b0d3e29dc2f5860f0c1a21342ba854f038a066c5a18c0d028a052425f8dd9079a0fa41f984b1118a0c8c7d08bad209e093418550ed8bfa43b287bc3490d9a36544828941121e089c87950f591d22322879c60f077a3e42878c0a90c2942ee21d8b42985b00dc22988490b0630b428250b7812e024c3514be796ce434c58b432597ce10e485b832516562c3c36690bb21b70d1c4ad50bb8d9a2c9c594865d134e26fc2f485eb0d361a7c1a38575164a2c9c6ca89051332243c2e0860f09c243044bbc8ff12ee1682192c325216642ec865cb5f0cba2d5285dd0bb069210e486d865d14aa2a4456290cb1601436e1a48439152a29645648b032197432c113894f0d9a36544cc89410b82137c86d4c97958e004c007801113590c961928c9716922dac52e8a9916be2c64877c3490ff6280c5008a0b18da256c6ad90dd938617a486ac99f0d35325e64b8b1321aa2d3264bd0ef192e2be458e8b150ea21fdc5018a01141631b46ad89c30bd243742f54c97992e29545488ac516022d6411387fb217a280a64bc349192e39dc58450b59b2a312264bcc97216943be5b18b1721ab0d2473bc7fb098743245014325864a2d245828b5f16322d541a48e7718da24dc4ad85c30b82183426180cb0aa24352870c6d316d1435654c8a5d0db642ae271800712fd39de1a48acd153229744d389bf0bd217ac34d869f0aea066c73b8d9511c626642e185c1019612e42aa84e312f23e845d6825304360ac41014e778d362a6452e899f133224cc307860d02921b4c2608a5d0db6431a4cfc4c10aea170c2e080cb0aaa4352192c7ed064a2bfc5a38b4516260d243668d95120a25044838a77166a39fc57483ab1cee2032192c439064a29545488ac516022c5411383490d9a36543ea89991282170426f90ab049e255c1c843258fda43848778af90d9a0c941e4c34f12b50c9655a8a81148a269c4df85e90bd61a6c34f8575033643c44cc899f18ee24cc307860d028a052425f854f120a0d541e083c91c7a229c5c688c9064a089416e50f18b8604448718ae2a1df1fb43fa8349216a1b344828c770b86034457090e38c0a2022870c439152a29645648b03162e089c1a490cb129e269c2f486cd120a1f5463b890f1916183425f90db8722093c85550b7a14a438c86d90b7109a289c5128a2b1bea358467289c320da439487085e90bd643743fd8b4ca1bb24dc65385c30c1a170434d869f02f2028c25f8551012e4372870c7fb16d5437601b90e121ba2be4873c34912b543963fd8b58a15f329c85750e3a14a2c945998a49150a2cac5878b27109a438c5138c6d126e35842e085c30c1e183426f80d30196439286dd0a521b62d445a490e71625436e85290daa1db0eac40650dba1b62d745aa8b1521cf439c42650eb944e43a63668902a1b743a452e8a9916322dbc1a4884d144e28946fa8d61120624dc2e085c30bd2130430685510196436a874d0e916422be458b8a451502))))) (q (q (q (ReplayFast.packedGroup 6 0x20546918bb5107546061a48a8921b145e68b28849144e28b445d9107128a45841a48c3f102a20fc41e89e50c7e45dc8bd836d01a245e48bf9181005600b452f8db9222e298a8c0c8151b6a2bbc6afc3ab1abd45fe3a68a0f147e298c8bec6051ec545e606887711456270c51389cd22f21c0427090b7219e1a7a8bdca27128a0d2461f822722f3348c51890d8a2ef18fc8baca4f1a4545ce36c8902a2cb199c8b2517181a22fec8b7cd0306d545b62c784cf0a8945968548afd0882213483aca2d1176289449a8a27128a0fac2208a7d156218247c8916922ca41d28b5c44120ea21328b4c3eb22cf072c240516587e6290c5598815069208a41658b05079a36d42208afca2c703fc5705075944e25148b08a2d1176289449a834908820fac83a847f079e0dac03b893d814a053447f893d065945861a483f52253034c1b550a994862acc5075075945a22ec5128935144e25141a4844107d60f3c1e6836b08fe02940a682f721512df6100907516fa44a45bd515b836a12c28abc013001e00f2894c667225145368ab86d92299455e3b585530edd44a68538b76a1e71c3c3858205225143c627a85e29faf1b743864b7d877220545be8a6f15be2c345a88b790b6618e441f883b1faa0fa4178894b16de36d48ab843096fb43cc8ad88150c7220fc41d82f10b663e5c1dc90f122be196c7eb8dd50c46017403f8b7d1f3e178a8afd15b102a18e441f83e910760ee4426844122be45844a587830b6618e47cb8acf141d252e113875112963e428b0c5b30c723e5c56b8a0ea2bf205431c883f10760bc42d98f97157e10c48ab8fd4a2bb089c38050f1902a18e441f83e90b663e5c3048a2721e225144d48b3f1f222b5c6da822716d5456e5848c4d22b545562158c7917d615ac31591550bc5456e31c85b31f2e2acc7ea865b109a11045078afca0eb0804304907516f6199c5858f1d169e0d2451388b521e22d04228911707262dcc3f790ed01fe2bd2878ca2d1176289449a8a27128a0d2422083eb21e141d61dc907515be454c5a85075a0ea43ce57f866721e545661818cdc9fab205441f883b1faa189a879ca53158620541a4860922b22d246da8b3508820fac879884ca2b3294c5618cdb141e2cd283ac349077241d48a95157830a063c31585e3229716447cf5075902a18e441f883b05e20fa41dc805920ea10c46ea8e49028234548a583cea2a7205431c883f10760bc42d98f971fae454c0c7806b17d618ac8aac0b320ed454e2d9863922a317e42ef514f84ae2562861c34f0cc2430a8a6c6db1c7a45145c6514b922228b28a4c227217943561a490d4a28f0814134514588a6450e3ce884a9943328453b514198e21722639c0d118e637ca89fca2d1176289c883c8b5128a0d24883513d88823db289dc455109944e65688a9d17613bb61138cf719f21bf4776836ca25f1c348978b389b9f1d3c3ca87f91b9e280289bc6d912b544d612a8251171d44ce2ce869aa26316743e6512f8432383a896c1c5096144ae387870b22530bbc12150ef8f061f1a86ac3f3049b088c1b44201a14a0934374820121aa2d3c5b28b1f154a29a45bd834921bb3c7486cca27145637d46b090dd1205435637490a521b243545bc8b6714da2aa45a890ef1641435686c90a521aa442e8538b1ca1ab429486c90d5221641b286ac3490dd23c745138a2b1bea35846728903138617a43fd8037169a299486a4d6b9ad62802890c7fb0b3a282c4e1869aa1b3429486c8b6716a22d74590834922421b4c7cc895b1b2a13ec4d389bf133217ac34d869f0b8617042ce811109b614943028af6a2430d245a88a6d16ea1fbc405912115ee03442e189991ab624cc6ca85e90bd6183436c86db01f2431a890c34915ba2aa453683ab168610ec1f591271bea25142e091211f21449e4ae89b51bb20f3286cc6e9214a43645898b17162a3c745138a25145637d46b089371386170c2e085e90bd61834307869f014612e429a81450222138c06a88ed12fd43661a490a521b230cc5b086dd0fde3c7451388b51ac217a427d87450496449622890a2a24717141b6912189b608646dc50d98692429461990d8a227064c32850d9a14a43644838a2b1e39436637490d90fde1b742f484fb22261d1418e82690dba081488c50d994c23c746b1803706922d2c78e8a27145637d448189c321a9080612690a521b208045858b7b1e3a445c5138b731ac21fbc73f88090bfa2bd288fcd1517f6446e45d8a2ca22f3c74228825722350806852820116420d2488b8b4307d644545ba86d31b2a25041b585f909ea031488ec8090fb6178288bd11516ea1b4c7208af70bfa2b1a100d0a504022be488b8b16a23722f48515117a22e2c442208d15144e22d461c87ef1636095c85151179e3a0d3c5138c331ac22c6c73f87ef21da2b8a100d0a50692080488b51198f061c3288bcc33222a2d82563c3ab1021080685283490b7e08045638b3708820fac68a90f3944e28945168945126a22ec878c36b079e2fec2408173014a06640a680d711d223f2563cf1d144e22d44528ac716ae1fbc8768aa31f3b11441c94ac796022b1c12b8cec958f2b1c3fa84fb1f3a43ca100c3490b7e43c45208a7d222e2bf422083eb1a2a289c5128a2d128a35844818935117617a41e683cf17f61304100814502922eb447280d706d5) (ReplayFast.packedGroup 6 0x18e441d883f0b6645547ea4fa7963e2c5c57c918b163a11448ca8b192332199c4268a27139a466c51688bb1456270c51289e7077246743c98fa7043a089440a8ab7148e457c41e883b176a1a6c1749130a2bf273455a8a81156e291452387711a4605c43668e530df2240c46284df22bd46766b085e9162237d44e68815156a2a0452283b91f4e0874112919d107a0fa4240847f0d3617040e581d1065215d42708bb0a33b273455a8a81156e291452387711a4605c43668e530ed2231437c89030976457e1ab8bac9f4f20547d3915f10753e9e40a8ab7148e18fc34d8d230b3a3e9c41e519b956e291c5075199956e291c3a68b1b141e3d8c58886050cce34545718a2b03a6465e4e1869ea32b0ee455b8a47102a36d48c98b170cce213451589c30f0644cc7d35193902a20fc41e878f1769462e228918aa31f074c571518d81460e4a8c5ccd9162d45de36886cf1c79457e3b88de896fb199c2f5407384020ee40398b6716ca296c5658b7d168e16cc31c91531faa2d8c32d8c4d22bd2df65b38b0315922a541a48b7d167211041f5917714ee3e445af82192316212c51389030d9244628c5d1190dba1e545b0517787d611041a48941129233e46238c5d18ee25b41e783cd1096213424081a5060616140b98fa1121237cc0eb4b7d9596296c507407396fa01cc8bb8b7aa313407c68a51819f42235445384dd118944fe5a08441227e34528bbcb0b14d22b6455283490cce11444268a252292436285dc923050101ce5be8073040142b606980cb118a23245d688c304a242a6021828280e701cc5868349217642a457b80d1215a2d0c883c3eb22e142a685d8b0d21522de456e8aa914da0d24304917716860fac8c0916121aa3e441b5821b0196441c87186d30fde2dd2883c3eb0692240c6ca895d12de26641e79169220d46061f583491282252467c8ba3188e31dc4b6839307220f3c8b4848108fe040c12781730656441e883814ca2ef043c8bb50bb961a0d2485d8af701a242b45a183eb22fd42b656f8a6f102a36d45b78227215a0db285dcb0d21522de41a4810f22ee42ea8bfcc6f0b8545de5868adf14de20546da8db116de1dc4113917f0d9a45366ca89c90df542a656f8add155229b45378815069218243fd8a03141a31b467c8935229222ec8b090d516de36d45a183eb1c1e0dac10d80cb220e42a48b4814d079d441e47e88ff114e137445750a98ff6280c56f8a6f102a2b745548a6d22922dbc6da90ba83ef1e545b8407380e60d2430481f708ea42a48bb91810ff6280c5048a01141633e44f38cbd18ba270c61f916121aa3e441b680cb01a246348c4918b231e115422983bb220e19ac4238fa1229a2312883d1072323075434f518f86921fec5018cf906da034406590d522c230fc5008c5d141232f449a884b109a19b4335918f1ec23e845c688bf127223ec0a683d303f6010c197827ea31f0bf4181830704fe0f4c0a688fd1186010a8c6c34919f230fc3a88287229200c401a8282850f024404a8286a30311448c08d14a3070bf41838280a303460c56a8aa114ca452451251778c12008c113821b0446460c3fd8a0319f245848c4918b22ee460422a84530f363d863fd8a0318da3d828c5c815146229cc6da8a98a3031fec5008c5d109a19ac336884b140633e48b0893518da086c01183492301462640a8a39011e36d45665181a2ea46042e084bd12b5460645588a711fe23540a69180a30720545338ad71b6a2daa8c0c30307a545de3fd8a0319f245845008c5d18da2124425866d0cd6114c7b0cfa111aa231426e9175114d07de0398f610cce07da8bac0cb1d75137626e85c0a2cb33944ae4df9940228345d188bb1bf144262e086c909b61c420fbc60903ee20541a4884d08aa114c2208b3f157e2af454487fb1406282c67c89c322c21a7c88381d501a246241b5917707d220fa883c9091f4241d62bc869a83ef289c67281f70ff62cfa0fbca27128a45841a48c3f145a22ec512893519ca11041f5916908fe0f3c1e68f9106d609ec0fb80cb0fee0534550918311f93d861a48609156229f45848afd08820fac83a87fb10962134501866d0cd633e449a916106d60f3c1e680cb22b136c640a8db0985b18145774073a2ca01cc8c08c2d0cce20548848f61220e2794724883f109a0fa451389451f21441e8b291091e3a1dc41a48a27139a25148835109902a20f41f48f9122122502616c667077220548c59165230246348c78a27109a11048ba863f185a1e0c59d4c2d902a20fc1f48f911282356c8b2918f144e21342208abd08aa1dc41a48a230bd236543678c2ca31f20544a28f9107d20fac8bb883ea31b20541dc883d07d23e444a08c5d206946068c08d84a317016402d89e5086220fa8c4c83d07d2461e068836b1292461663b8df2a303089c01183490cce45e27b0d17b1ec2283a8bdc78314bd45e65138d610bd200dc86c40738cce01ca883c36d01a245fc6f450bd902a18fc6d94073a2ca0d244248a27144a251461f90d5220e01b40399179217a43628bcc073044e0d244248a27128a30fc86c510788a218248b28849144e289449a8a2d1176441c4a29161069230fc8bc83e91f220dac1e782270436032c0a688fd230210a4215917b14e6460e8b988a6a2f7460c1138219144e0d240168a5f120645ec3648710a307)) (q (ReplayFast.packedGroup 6 0xe640398b7b11120e645868add155229b45bc894b16a21fec5018df922922dba6fcc39916f62de44a587fb140633e46368b5114020d2403988910f062d0c7078219221236524a5c399161a2de45bd834900e622445a183eb12962dbc3c19211140633e4707843b1bf148463fc874f064a2dd2907c1d10d3d467608188a699bb0bec1424a7d889e2e321ccc073073229f44448b65112e2ce4220919d19ba1824852519d88824672906c3f7069247846ee5195995a253a53ed19514f92e265c4836aa40716cc852516b88a2467289fc6a91e021a6a53ec39900e644fc585920315fe199c4468afd07d6110453e8a4115620d244268a25126a24dc1e6916b1bb22c028b5cafd14fa2ac4304834907d611044268a25126a0f3451688bb144e25147c89169059645aa901c6670b7e44fc03983991616223457e844114fa29044268a27144a28b44a288bb23be4834580834907d6110449a83cf029205141e6895906d607ec901520d945a22ec8ef8ae10bfa0d241f58441144a24d41e781410b66205431c862b0c4e452c2ed513f873201cc4448897227d482e1d592098fde346a260c4c10a09481e2208be0a40b24cc4de520381ae239489b8baca3f31104426512f8fde29d288bd14b0c5541d68fc862287330e6483a919516c541d61cc8cdb20ea41b2883c795160d336e6268d84873301cc1cc8a27128a339466d8b6516062d8c3fc87510e9e2d7c5b086dd0f0622448974cdb8cce0e648838b0916ee445c5848a27128a01cc4488b3f07d6336c7c88b6b0432446636e9118a4031b345b55117a22e2dc28efc44122bb0fac5fd5107989a0e62730c7fb16ed0e661cc8d8516ca2c0c8838e61214a2bb41dc865b23be2d92730c65b214a043c5b185b3102a18e431391f30bc6136c3fd8a0319ee398427a8b5e9cc3252c3a8915d07d23982883d10700e547fe0a2860e9b17092c6c551fd8f2a2dca8fdc1bb018547e60dd862aa3ef0754465890ca3eb3e7c31551f3830602cc0764d079a0e1fea8efc5fb23bd47ae3a782570ff22e9485151df8b66205431c85db0bbe37543119159830602cc0b384c90aba02242a2439980e636145b28b630732441e4268441220d0e6603990a5168e2b2454a860907321fec5018cf9126a11444258cdf21a60fac883c8911671434e1a4836b079e0f3406581a522b1341e50589c3216d2f861a491068a67341c3fd43998ff62f848b040738a6601cc59090d316262c5c57c91eb23be289c5128a2b116a270c1cc51f188aa114c5c64399995a209c4118cbf07f20fec33383991cf3114473c439996222ad45228ae321da1fbc1a784511636095c1cc8105219b1a7c34d81d50aae43328f7c77f14ad3e761a78f9ca3db11048d151eb8a662c7462691df8a66477c59051e9909a114c22a882710461a6c10083f923cf155c5d843d1879a0f441ab814ca3cb1dec41251df9b0a2c5a5d3c74f04ae2e9c3fc50d3962e11446b690d2a3470fc45fd50d3962e11448d190d3109a289c5158df5116a270c34f834f1eca0e4a8eacab7001e004c00889e2a1a72c5c57c91a3104e0fec1fc882308a22ad45408a450cda19ac1a790d31096289c6fa88b50726428c07b824f04a64602869cb170cd619b455a8a81148a434a8d1c82707f60fe465f882308a22ad452286671a2a289c5158df51ac2270c2e085eb0d3e1564457890d03360752869c79d21a5462e3b98b18a1a72e343bc8bae8a6701cc8c591df161a0fdc3548a13188e0d248ea8b5d079e05140a491a3143a270c4998a19116a25145b38f9121aa0dac10d90a50a66434c1c9453395ba2aa453680d711ca23ac5d688af0a6618328eacb0d23462d443548a1919ca35844a2834907ee0dac54180c516de1fec5bc90a521fe47543ed843b21da2d0a8f1c45123b1477e8c591df00e547866458a1f0d51477e22886a914263174852884ca3bb13d46dc50b19f4205e485851db831a04fa8ecc6612339475e651884ca3970684054814ca317462c8e58b510b662c341a4807307ee47345bc86a9143225141b58a8316de03145a885f9236547562fe91b2a3a706ac3328b8ca3a31b2c3a686fca397182403991cb08a233765648a9506920fdc3548a19142625146238c5d06d60f3c425884d19be05d4052879d034a33728e7c94512b947366fd86a898ff31fc1b551cb80e646562289194a39300444d951c7802227c28e2c5a10d45470e3fd8aa0a383465c50e51bf814617aa8dec33f0fa146ee3cd8fa0a373008400f91b781fe04628dac4f50e2546ce27a85e0a36325246788118a35f3e4486a91ad84362eaa8d5c0a90bd546a627785daa34f23fc0a6518b80e6462c8d18b0ca34b067434f51a38d5228644a28df506920fdc7c88a8304322dbc8d0c5c11206136c364870ea31701cc2289195231619ec8ced19d1099462e8c5879d233a212a8c5cac9152a18248c5519f8ec20f328c5d18b19be46767d38a24a33723e4462518b87ee232c47f86a9069228645098945188e462c1e75199879a1d7442551958d5235b66b68a12a3170d248b0836b019605328afc0cb0b8545565eb88e299a319e4668513d8b0617a2898c6791ac634ca83aca031f4f32b435442018cd641d2039c3b9040201cc5908af9148e2adc58f88151f4e2c4c2d9863922a63f5441f883b163a196c8988b11227a1d446a15131902a) (q (ReplayFast.packedGroup 6 0x33685684db068e1fbc5ba8b7b019a2dbc4a38af701fe31bc1d48b0d04ae13d41ca8b51129e034463685c498df2bdc26d834718dd251e3ec80cd16de251c3b8870d04322dec1a383650fde2dd43eb87dd075a0eac5868a6b1686095c200836912822e8c1c8843908762ccc1f383df05da4a0a637cb43080204544cdc4f516a1251e0668b6f215a136c1a387ef16ea13d45a8894716860eac1d48af7161a03fc0688257072a266c2e2494796f60d1c3f78b75080224ee3698da0898b2864412411581a231bc2e240cd96f642b426d83470fde2dd44028add15521b2c72f83a9075a2d0c57b840101fe0454066836b128e25045e48ba31ab60e5449d86f90e3a13148d88041117e49fc2b8928713b62d9c913c5b10a5924ee5bd87ef215a136c72f83a916860eb457b80ff068e10045ba8115019a0dac4a08ba324ce33e44b6822904de2b74536877d127646c63f790ad09b6397c13780450989276e263850e898b1fbc85684db1cbe0ea45a183ad15ee03fc1a3840123620daa066c229044203fc20086cb068e2b745548a6d019a031c9138a1d12aa276c414926707261df4379844511922ebc4538b8d0a021c9c2bf8585098a26ac2f8522781fe1b2c3b988291432273445a86f9072a1c7491352878cca424a913c9071c6d25264ad894e822b03fc5bd8b43080209bc5ba86cb09b60d1c56e8aa914da0da44a38941129233e45e48ba31ab633c44b686ff0dfa0e5493383930efe1df438e825b088a24ec0228115175e23145c68119018e2eb4262857d0be1045606681cd022924ee20088c111862ebc49d81cd065a121272fcb750d961ba41a38add15522c3412b82270e9a47444e489d1181e2e8c4948e5f0e520e541418503209e041407f9226a15b0d1c1b287ef16ea200c3eb87dd0fb242b45bd928b075a0eac5868b4304ae4a242008369128e250465e8bd717460e4421c843b16664a1c5b786cb14461d343b882810e520c8c94ac7930f914a1e387912b046e29ac1ef83e72507061421b50ad868e1fbc5ba8803100a1f5c3ec9283161a095c8568b33250e1dc43c18b6f14463b9c1f589c916862e8c1d5839501fe2bda943cb0d25122dd412b8347107a1c2c1f48b6f06d21d344a38cbd17ae4a1a856c7d925062c3494487ef16ea095c1a3836510061f5c56f8add155229bc5369295107a20ec81e870b07d2107c2108b43075e2dbc1b48fc500d6043c3a6894712922d442a68cbd18ee170414085c309be0cac8565295a5062c341a387ef16ea2b7c5378771252a0fa42108a2319722dba94ad2830fb220143f788030fae1f7494a883ea507200c40287d70fba1f6c1d483ad25062d0a94ac77106ca2dd456f8a6f161a095c944929516de1d3477389c913a2303c49492879cbe4a1c14152958e1e32e45359291830e0f92944c219044e4a42941c34715ee03fc941929516664a5c478894f07264a2408b847906d54a5e57b928306ca2b7c5378c6d19f20dac1f4883d107e4a5c94ccdf316a14a5e2f08fc523e60b941f25295868e10ec1f5929387262eee5dd894ea5231c3c5b7528b8fb6201457b928301fe2dec944928aa51f2d0c21d8b32a51b1f5c3ee83e107ce0b8c21b528b868e1f641b6836b043210043878b4316de0ea41138b0ca51325044a48d5b19e217b408c928789f60104295528587c20b8c1f35283818a03442f08b5083f70bfc0fd82b6a5033c3c1f2831720a549f6200822724f949fe1c99267088a3e8293ec9cd128a1bec93dc7d306d149e60da81e8a07f1f8c81f522da45a1be293bcacb0022003c4fa52758da20d2c4814ba984422ea2939c4070efe2092938c6d10696256a935c037175e49aa937c3f722fd49b61ce8d3ea4d71604934c1ab1719499e1c9830507294996063834d06d533062ef85e103263302931c0470a55498600880130075497e0f3813ea4bb19d4699525b805200b42f2525989ee1c2a92bc675109134b66ca8d2ca4ab16c436352538b5e1b1a928c5b10f8d493e19f84b0a49b0cfc3e6524b83ce12ba924c7e1111e20fa923c0d118fd22ce10c88b2a48b034408c519992ba289c8cc4c3f8042007c6068c3f236228f2921c8f7135d49063008af2a47f284c499860ca47b244450f523b98ee2412647cc8f12d548de91b8b8ca47316cc31785dea46f45dc6ca52358c9220fa919c6db114d48c626d80c50b8948b65e488e299731e3465c522ba45a48aa917c029005a294c32185e4a45b026c04f86170d8d48ae04d809f0d8948a601b80330bd9489e7d09223917e010a885c057132d41be0ef84b0929717cc31785b316fd01ce039894b16422c5c837910b0cce225c588844124462132912c7ef101d488e44b8b11144a32b465f522187f6209a90fc0ff15c53d966b08df51eca17aa90ecea10e15486e34d92199e02208a885c94b16422c5c333910aa42f0b64412521587f22092909c28505060b44197506f929601cc58f888920dd48461ab83cea383074c241506f929641bc58f42518dae094439451a18f2a2c6a837c94b164201cc58e8b17189a41ba8a4c44117f541be68a844111222c424a5c0730732252c58691cd16f245245b78a831916225c50f906ea29347848a48b510d52286460b82191bea0d248d0514987ee0d241b580c5182e08648e68d7d16f1442678086a49bf347043544d7d8bf213d46be870e9297) (ReplayFast.packedGroup 6 0x214c40987e1256a119403181df03860424972d2e50cae17dc7d45305910a21b2981c3e920b14c061b8802900564bfe2138384a5fb291c97dc39f07054be652183a905454bde20883dea2d310fc8b452f58052009c0f38601026d4bce07f89c4a5e317ec51f52ef890605ec23f52ed8aaa1702975d2e9090205e42e152e982fa170a973c65d0d354b9630086c0a5c71a0443652e18f5e023296fc3f720b14b76065836aa5b719742f552d984520ff41b452d788ae413c42552d58c72178a969c44707214b465008c5d1ae94b26656882318da256c37685c086e30dc45018cad25a24b2452f52d18fce00b4006800b001200ac38887710f06208c4fb52cf8d9a3a0295bc02700564ada1b8c00d001600241b892cd8ff627c2965c5b10a5d4b2636692c7868a256c50152c58ea2089c74052c3838206ec1f152c18d0a2f92950d29f254207b295fc439072506c60048029004e04fc09d81b102194af607a81c502694ae66fe89f6a56f0d0415352b58f564ad2959c73f25631d143d3826886e31f741b892a9912a4a62549ca9306d54a9e44c92998bfe2022857c5f51f5131160688c451cfd2a3e3388d64901b0e9451f43d5827e04ec0d881ec86e30dc4004800b001a4aa44fb87dd1cb50dc61b88a6f0012002c00692a913ee0f543f492a71112296c529806300be1944959800d0016002440689c5151e0d8c1a2839f1e76293a553c9a71cfd2a3e006800b00120d6473989e2901b294c1a28061001a002c00483ab2532293c95889e286e3296c004800b001a4acc1ea805f0052009c857837106b2278c62b880d151e294c7398a3f07564a7c7c04a8f8fd24a9a406c37107aa0024005800d255227dc8578c5710ea296c95987dd101a17e40058009001a0d644f187e30fba017c014802700c6294c3288e730d121a2c30e8a3f011a04d423381ed10d6105c18c83e286e30f5485787e900be018c1b8868b256d0dc6006800900160f5495489f7215e21d43ee87e3257221ac2cc8a5b25661a3c5258875068a0184006800b00122a9c1b89299151e2714527843b25494ae61ea80090016003495489f7215e21d452d92b3068a018421c81c125721a3c553929925774a944e252b98fd2017c0318689256d42be3f4805f00c642bc95bd2a70ca14ad63d4808ca567003400580090cb6199c32e8a6f215e26b2954c3d50fd2017c03188210cb24a9e2fc8fa8a15f21f4857529d88c2220443650af8fc61f743f4800d00c62fbc43687ab0f52151404681b90c5939be06983db89c2137c5d543d58012002c00690af13ee0f54527834507b628644818e6f0d9a297a737c7e7005a00ac38743db801a002c0048cbf13620d646ef89e287ab225c3ee83d5194a291a1eaca5b0fd23e5c52980090016003495387e30fba0d941b183db07aa4a74537886d1cde196c1d58e73138939be3f48f9714a61f8c3ee8029004e0034031800910da21ac32d8c570b3239cc51f813503b639bc34752a78fc61f740148027001a002c0048a8f13c60d8c94e8a6f08c221b4435865b18ae16647398a3f075604d425681db06260232547c39f151d4a763338e73147e1f746acc3ab1ab142be3f190af111a4a9c41f50afa55229bc006800b00124a7485789e2a53b296c3338345149e3cec51f8029004e0d641d29035144e28ac6b089c30bd603d49578134a15f4aa45378a5b0fd23e5c5298667068a293c79d8a3f00be00340058009215e26b4959929d0fc61fa462b810d036e189a959c7e30fd207b40d7929f0c4d4ac63338a31003a35a45138a2b21b237d46b08903138617a434d90c58aea4312857c667146200746b490d9144e28946fa8d61120624dc85785e8a55f071434f52ad8b2218aa954c7e310ea20fc52d87e91f2e294c3ee805f001a002c00492a7149e4ab41b883d510da315c94f929d138a03fc0e98e7f255226ba94ec029004e3e06302813686e34a9c3ee805f001a002c0048aa706e24a747c089c4a55b1f8c43a883f254e1f743f4800d0016002432d865d198e21b44d683d5063e189c955c1b908d54aa61a2800d0016002447b8957022e0e4c068843b148e0d644d852a780160024213841706c54a9607f8393254725544838e7e9f032a9c5478427149e292c21d83e90fba21d440683450bfe296c0e980ff1f011ab60f881e90d5a4a860d9886ca53b21d44098029004e0024602929d18ae04d494fc1b503d94a661d29299085e18f44f2806b0d221f746ac529d998e21b418f846b037a06cc09a529b8cce40d294cc815151e20fc4f28bb4a52f1dfc201882ca51708a46f4528984ae1b548ce8394a15b0e9472fc0e90701360603380650f2131be2f68f5f0e59302e26885890a1d266e2808503171d200e216842f00d5045641e883b085a10bc60540cd8fde200c3eb87d915be29bc85684db019a045457b83ad1cbe2dbc2798783128f20f441d870d0326360208ac0cd215a1fbc5ba88030fae1f744a38b4301fe136c1a3899b18de2d4406881150b8a4a1e4cc89a3174623dc1c98479022d31be5b786cb15be29bc9418b331ba6107c2108c6ea50710ec8d8c949072531be7e2806b0ad620ea4cdc4db133603fc1a38adf14de034408a85c507d20fac4cc883d107e2ccc5d18cb9030e0e4c21c83e0928f03fc85684db068e1fbc5ba83a9161a095c1ca894f18da397c5b784f52531)))) (q (q (ReplayFast.packedGroup 6 0x4bec1c28e0113e1121e1b88029001a002c004802b0d22127c2e589f710a610e4230846308ca21940468c05148e0e0c2438384980b0024006800b0d1226b42ca8a4b0cb60fdc1a78a391462007489388b512060e4436486d304961d2453148d7897614f2429c8850012002c00685cb0d22127c42989f10cb6301443587db2016315c3fe8a031402282c6ad89c311ae296c985869b13c60d1c622868b0d12023417a800b001200343f889bb20161ff4500930b13c6280c32d8c14988b0024005800d13ee31b4518801d2106294c4ad92c9133e17a246bc65b1cfe235a602c00d00160024348849f0b96214c4f8881b14960024005800d25fa27da46bd2f5147d214e004800b001a27dc32d806100be1fb444092fb20be21ac4f18a4b086a1f8440c834707ee214c60289c5188a42bc00d48538012003400592fb13c627dc52d908314a64c2451f83ab095e07146fc45cb8d22127c0048c5710f6204c32d800d00164c044f1834710a627c446b87db10d610e42318465011a1a242de92bb0052009c988883f0b9604ec2488136a62300a4013848b090e04d2429c00b0012003498089e3068e21ec409865b00be018c3f6886b0872118c232808d0d121a149528a3f21da214c328848b107d235e0058009001a4c044f1834710f6204c24f869111ae10e4435930f8fe2402c4dd930d8ffa4b9685f8a02a5ab4b544d64c159ab60d1c51c8a31003a17ac2f481050206266c36b895a91af002c004800d2602278c1a3887b1026196c1b888d70fd621ac364846308ca02342ca87d512b63e644ab8a0307221ff4125871d0e8e298a46bc65b147228c4006800b003a00243f8900b13761ff45008ba31ab60e441c9825d04b60414081899b0bd1127e3488029004e003400580090056127c4f18347110a21bc21c846308ca235c4fb8cc71e9e27c43f8810d201626ec13687fd14022e8c1c8839304ae03fc5218a3f074e0a7424a813491af2214437800b0012003424f89e308c61194046857108720d1c51c8a31003a235c3f687f113e226ec8058c1491af235c52d8821110a469443784611496002c004800d093e278c02f806310d220649868a3f03ce4b92986c347261e4c245294c058756301246bc88511ae46963ed87e110d138ae3f6880a91af1a5c410888510de1184525800b0012003424f89e3068e473453387ed10d220648418a5324de03446ac8a3e90c319a48d2485d820a17aa24fc371005200ac1c18385093e121c4374691a56a1a444308a47001a002c004885d13e2119446b930b10da196c1b88029001a002c004802b07060e7471589c4a6170dc4014800d0016002401587f107060e144dd839b073a10444d989c514961fec12b80ff069e28045d1839491af127c523440b915e2594205449f86e200a40158383093e0e12430c00d0016002495a869110ba27c404380270056235c43087a3137609b43a7930594860d0415050cd9b72298a805c00d001600243ec87f1261626ea430c00b001a002442e89f1068e11940cb8793147228c402f801d00c61ff45018a09140231b45eb8ba31ab64c445299305110a21843288de322be1a2c51f886d03b61fc44dd900b219a4c340e150cda016076c0cb8a39146200a4013800d0016007400481b702c604d452583a71366095c39790a3089a266a430c00b001a00243fe8a011ab6280c67c8a5b08ca022423a837100be43344fb883f07d2105c1b580d1147e076c98b9319135a05b432e85eb1b2a03d436481c310c21faa98cc68b0c454c5e00680630a8943360cb800d001600248e68de31362433434581630c4d4336005800d0012296c4d6865d21994c16232800d00121f6c2de868b26094c46006800b001221744f887fd1402356c52d81970052009c98885b3135a197473f85eb147e03d40ed93158bf604da988c00d001600244f887fd14060d1c3c983711f524c4453187f10fd64c4e364895aa6230034005800913e21ff45048bd720164bc45058cf11402356c5d18a5b068e28e4518801d01fe39fc93383950bda199412b899b1f42031c45f80450231235e95a8691001a002c004885d13e211943c988870d0e21b43ec87db0fe226ec98588d700364c3e2f98fa891af1ff45048bd7201628046ad8ba31416077c1a38197147228c4006800b003a00249878601138a042407f80d10386499c2f6814111ae266a987c7fd1402356c5d18a0318da0d1c51c8a310052009c00e8de322be28fc09b930d81ea499c4cd85eca61700b4015874b260f1c3c52f52f98d0e21b2866ca5b147200743fd8a031416339465689c31fa2209c41182db21992176232800d001600243f6888110da196c0df81b510a6271473f89af12ae03fc013800d0016002401592fb13c60d1c1ca824b25f2095c3d18a6290a700a401383ab02691a4695a846500be003400580090fc2204c40d8853103221740b689ad260e420c348530981a249ba97dc371005200ac97d52fd86e200a401587fb239a280c5238cad259b3b341c246918012002c0068a5314b600a4013865d0d224bf40e180f5021217ac09f89070756282c96652fd86e200a4006800b001200ac0ed89c51ce6291c1c1849d07091a46004800b001a294c1b8802900561a440ed89c50c0e39cc97e469186e2018402f8009038604240938691086a12ba983c81900be002440d816d10ba) (ReplayFast.packedGroup 6 0x103452790cd088e29bc004800d001610ec4d88439105a296c34889f1021e0d9404686ad8d5a380c4fb408d903618244168a5b001a002c004834706ca10341b8806100be1a143439091011a0f841f38437063239fc43c9065120e26ec3698904a19b0d1c952865b219a19c453750cd905a296c006800b0012043c1b2840d149e1ab44fb8f9781fe3df2356c5bf00c2017c321922f10f2204c7cb883f0fb6469421886ad10da1b0c23384690b1a0232416c0090016003441689f70d2227c42068a4f1d9e433400d8ff1a5ea19744d6482d801a002c004869113e2103452787fb141a22ec50589c3140633e465681d3068e1004824836917f638bc221844503a628e4518801d1d9e20b4352857723cd1a461a3840d149e003400580091fe227dc24f86910035127e20080d1093d1a467f8869123314476848808d06320f9a7f8c40d149e1a4452d834706e2018402f800d0016002407f90cd00364bd44d6865d1e7617ac53789af0fda21d44098957072610e421d886d10d626c42cc90911fe21a3a866c0ff081a293c0e980d1022e23c4602cc6d1be51a461a38c050d22461c602869101a203fc1a3840d149e4a1c2e14c058bfe10345278009001600344fb840100c2017c1b2843701fe0d1c1b8802d0052461c00d85e124721f6c3f08f7d087210ec22389b114de0f8443f909110d9172e006800b00120fa420083eb13ee26c44459068893f0dac4a284879432377a206c00d00160024015848714de127c2068a671ff2278c86689f7082e223460286911d36172c4d689c51bf337cc3388e54980b127c004800b001a43344fb8417081a299c0158ff913c6121c5378a5b223a37e460289c4a23b296c20b800b001200340158ff913c63054602c667102e0d1c1b8800d0016002407f91d900364bd44d685eb134e26bc4ab8393126e3012866c00b001200342068a67219a447400d5329934e35846568937144e209c1f48cdaa23b208488e91998bf2017c016802900c6178492d85b30ca9447601680290bea226488e50cd881a299c8668a5f2332296c44c9328a657046472b8394a65300b401585ff0e1e4c9e3ec8808a333002c004800d0056127c2068a671ff2278c8cc89c5090e29bc8ecc6671ce54666206919914cd43362068a67219a47622e5c6030b954c7e1d586052637225c40850cd80160024006802b093e10345338ff913c643344d98773068e0344113836d128a3a8a982c899256f17fc40850cd87524ada206c49f06e200a4015840d148e10441c2440d893e121c537800d0016002498289b3081a297c016802b219a1b3c4b1c7f914122f5c7bf46cf805a00ac3a790cc881b0ee4006800b00124c7c4fb8817082e1b3c4b182270ea20d1c23a87f9140633dc67c836d06d205f420682db25151b3e004800b001a27dc1138751068e28e4518801d0ff2280c5008cf9126e31745d1836d26464c6c51f9327258a1b443678bad014a032c051801b24be499c97a8a5b1f4226b433088490afe1852993c009001600344fb8771264b224441e531b868e089c3a887f9140633e41b6836902fa280462e8ba32646283447c80c702964c6a991c459072606a442653218efa208a98fc7511ea94c76052814aa6370d1c518801d12b649c43678bad01ee031c46c531988b203ec1c953118ff64c2e76085eca60b0d1c013800d001600240158341256e0a841d3824b138a1fec5008ba31c594c06016802b0e254bf62d086a48deb24143ea895b18ee322c50185c506da1bd43fe52f5805a00a431c90838b66178a66dc661109a3016307843902820f82525c40d12cb22bc4b2449f890e292c24f8c05210628fc537800d001600244f88cdb14b6325497a52fb805a009c96552f588a20d3c1c980f525e9497e004800d0016006c2fb922ea1070034005800913e227dc5378451069e497c00d908314b6190c7cb85b301fe26b41c992d58ce24a8a92fca6f0012002c00689f713e24c044f18451069e00b401580d1192a0e4492f8a5f25771e0c389525f804e00ac125925f06da33e450187fd0ea24c1292fc24b004e00ac1139304a10729bc34b802d0052003400580090ff6280462e8f1d0cc2480c96a4c058012002c006849f13ee121c5378c0514b6420c8ecca3f233318146fc50af8d963e62841ca4b08a20d3c33392a49bf300a40138009075604fc09d81db021930563028a3e980b002c004800d2602278c4468a4b08a20d3c3488c150c0630144e289ad01fe034474d839307d22eea60ac00b001200342e589c5182a37464ad8c45929e2f1a60ac88d0da63d8c5314c05949611441a7800d0016002430189c50ce24a922e5c3ab0b951a46006800b0012006c2fa922e893f292c243849f0d22291c60292fb14cd30162438691148e29bc3fd8a0319ca32b41a7845106e200a4015838507d246644124691801a002c0048691239a27c2348c3f714de11441a7800d0016002434885f50c06294c4e2885381fe03449494691913229bc2288811001a002c00483a907562714006800b001226cc44c8365069e00b440487d901fe44ac1c98a5f129e33e454145cb8052009c92f449f890e29bc5258451069e28e4518800d0016002452d849f13c647641fb86a91ba228645098945116a3174623904d19be0f3c1e68303171a23ec1b5839302ea472a24fc3710052003400580090056)) (q (ReplayFast.packedGroup 6 0x3b245298e2f14022e8c7138a0d1176282c4e18d5b20160e4c1c88103235a24740fa825b06d200b6531840113ee00b432d8e06923b1fec5008d5b147228c400e8f610cca17a44cd84fd123a097a8d6c3fd06d24336168847ea017018c7648a5b001a002c00489f10ff6294c5008a0b1386356c0d889b1029e040c1c78f69005b17a427d8a5b005a009c7f8d1330a513da621c87fb14122f5c5018c6d10360dc451c8a3100c2003400580090cb619742f391d3135a17047b48a630fe221cc86687af02c63aca7b4ca31003a3da436b84bd1c793da6398872d0f26402c439414f881a293c1a3806314b61fec5018cf91c5e28045d18e27141a356c6368a39146200741ca85eb0bda19748e9866511f623540a7898311b2170425c8bd50a09236606588d89d9302349784a439fe210da2e5c1c503da06cc0d78f6883631034527843b011a28fc1a38029004e00340058009148606c48d68a67075a26cc76489f71efa172c07a8e19113d3b2652191ad1d92299a8d6c40d06ca018402f83b90862293c1f5843b011a28fc01480270ff620b450081c51746338409b4a43811a28fc52187fb0c0a299a521c40d149e0fac5018cf91f2210ec5008ba32146092c50688bb004e00ac23f832304e2290a8ccc37100c2002c7594f69881a293c1b8800d00160024240889f07d23da28bdc3e110ea10da894c6c9120544762c08726a19b1eb497050919e4625b27b4c3e113613a4648f825e8b7b0c7c2384063811a28fc2de80631d2229ba763c40d149e0dc402f800d0016002421c843b10da21ac4d886850d0e1a0488e4e918c0621fc7b445cb880200ac4b7896d128a240c65683690d922e5411387710e1a297a031c063001a002c004808d147e16f430181b1075a26cc1a3840d149e0d94030805f088e172c4fb843712b2212c7638e9107213b1e4a78cad12b61d645ca4e91801a002c004808d147e06c41d689b3049e28e4518840d149e111c4ac8cdf1f9a2e3420083470052009c00e839319c2040c09b8e3d038a12048b9896e92b310042238347144e28b44a288b511760da41c8847d84e211f2356c67123ae377a2e5c40d149e111c006800b0012023451f85bd0c0606c41d689b3068e00ac4458f631376095c1c8894f12b61b243658a5f22f61c32031c00d001600240468a3f0b7a180c0d883ad13660d1c2068a4f08860ca41298391116a25bc0318a6f08fa27dc35689ad0c66172c23f46ad8012002c006840d149e023451f81b1075a26cc1a382530ce2256223ec40108fd018e2068a4f08860d1c006800b0012023451f85bd0c0606c41d689b304a60e4445a896f06520bd4356805f0052009c03187ed10fe11f409b810d18ae06f4360886d1026206432b447d90fe0dc4030805f001a002c00481c503ba11f41f4840107d627dc4d888131d3605a416183e48b7b023451f86010b79088e11191ac9c5f0ffc89442778646092c013802b04ee290e1508a42905b1fec67184808d67205c42045bd8d5a0034005800913e2023451f8347081a293c01480270d661f6c3f085bd105a29bc22387fb140228345d188bb072603d409b81c509020fa42008e2f13ed20b61b2840d149e0dc4030805f001a002c0048681105a10e421d886d10e626c443c84371f920f7a416c08d147e1034527836500c2017c0148027001a002c004882d10f21fec4fb8437140228342008ba3117612046708e19838a04da416c08d147e0d1c2068a4f0052009c006800b00121fec5008a0d174622ec1c980f5026e071424083e908023a6c4fb46b386ca10340468a3f03620ec4006800b001227c413786ad14a6023451f8347147228c40148027003a00243fd8a031402283467c8ba31ab622ec41686b3026e03d40868ce124ce0e542f585ed032e0fa42c0836b06d2235406581f5123e266c12f46b3881a293c006800b0012071444f89b1102e1aca44fc43b1c311ace0468a3f03ba07142068a4f06e2018402f800b00121acc1f484810872111c5378879113e05a41f38e911f9221ba748c02d004e196c3588ec6913f21e431986810c461af4437858d262d1ace0468a3f03ba0dc402f8009113e1acc1f081691c5f223c74d46b3881a0dc402f800d00c60024238808b062e0f940b48e9b0c661acc748489f86e2018402f800b001221e474d816907c20f9423382c2905b103452786ad14a61fec50688bb1402356c5d18a0917ae280c67c808d147e0d1c1b28a391462018402f8029004e0034005800913ee10dc200836b06d2032c6708137038a12042428e2f0876111c2218445136229bc40d882d0fe2402c4dd889f186e3e8449c832c99c30d1c2068a4f06e20034005800901ea04340db8393037a10ec22389b119c229ba416c08d147e1034527837100c2017c006800b001207140ee8481087210ec22389b114de0f841ef81690d023f2443946eb9dc61fea356c08d147e003400580090b7e17dc92f89f71f52023451f81b1081a293c200834700520034005800900561ab45338d3106d20eb44d982271afa297a356c7e5080200b40158ddf14322514672890306d21fe437593068d23137c453408d8012002c006869113e202344508a52811b20b452d800d001600240168029011a26b42d9862f0be61772046c82d14b6003400580090d2227c40878365081a293c866844714de023432d86ac811b) (q (ReplayFast.packedGroup 6 0x120413b847f05aa3b1c4d983291d66294c6f48ec90ea2282465e80011462007446188e9008603542e286f709be0a0c12788a69d9309342068a4f147228c400e80ff038e39fc1cb85ed0b02093c8c04ec7849a0d4c08183929bd30034005800900be27c43fd8a0d1176280c636824d081a4bac5274a6f86a6256a13bc00d0012002c2068a4f049a017c4f887fb141a22ec016847f0646280c67b8a6f049609dc60a89b304e237a2759c05f011a0004523840d06e200a401585fb1de93056013802b054129be006800b0012017c4f887fb14022e8c1268001148e428c4d89059182a27da016c001148e0dc4014802b0059299e35285770b4109360008a4706e200a4015802d001a002c004805f13e210345278001148e10ec4d88c152571017e02f8a6f049a02343338eb2849b1034527800d0012002c0008a4706e200a40158383074a2714030d01f1ac9017e0468371005200ac0008a470706201c402840d149e0184006800b0012093421c843b1362206c82f8fad10da017c95a424d811a3acc0068009001609344dd8001148e0dc4014802b07060e8c4d98257074a271407f8397116a299a126c08d049a3ace2ff8a5a849b02341b88029005600045238383100a1e8c006800900160e944e280ff100e09344068a6792de0e141f4840d17f6293a406c8b51ac2404a126c40d149e00340058009087210ec46889b0811b0024005800d0002291c126834f136230544fb840d149e0dc4014802b011a29bc22392fb14b60e0c1c283e9104e286450f8ce511761fec2408a6703a62032046c009001600340008a47049a0d3c4d88c15011a27da60ac371005200ac367c41d070902360008a4706e200a40158c15259a296c0008a47001a002c0048a19116a33943fd8a670fda21fc3678d71011a38664e28ce181fe0e5a60ac009001a002c126834f1362206c0008a47081a293c1b880290056338450c8a1d143e33944e188bb0ff6299c3f68383070a0e941f489c503a6120434f8439182933860008a4706e200a401592cc94c7137c2e0424d8002291c2068a4f06e200a4006800b001200ac126843b13620e141f4841d13ee209c5318001148e0024006800b081a293c126843b13620dc4014802b14b60e0c2238a6f103610e450c8a1d19ca270c3fd8a670fda0e944e281d30d3e305632d887d10d9298e2068a4f049a111c5378883001a002c004824d0d9e27c42068a4f087626c42238a6f10364c3c76346cf80120034005840d149e10ec4d8844714de206c3f6887f1d8d09360008a47081a293c1b88029001a002c004802b049a22d44ab896f141a1fec5338383070a0e941f489c50902074c97d8a5a849b00340058009072609344b78ce514c627c40008a4706e200a4006800b001200ac1c180ff147e0e844d987f90ea21b3c52f4a6387260004523837100520034005800900560e0c1d292f2948722247b1438fa1ea0352126c39301ea0004523840d149e0dc40148027001a002c004802b070a0fa424081c5026e4bca046c001148e0dc4014800d001600240158383074626cc12b8a6300c722547b1402d87d20e12000c40d149e00a4013800d001600241a3808d147e00045378447071e290c1c980f5026e07140318a2d1176093444f802d1361018e2068a4f000229bc0318d6914b5290e0318a5b000229bc2068a4f123b22d42e5ca271ad10e3e0318a5b000229bc2068a4f001a002c004838f011a30521c7c9f103631fec500814f98ba35a2016c00d0016002440b881d13ee1ab44d6400180c6023451f8365081a00a4013800d001600240d889b1000200b40a78469071d053e2e5840d06ca018c004800d001606c44d88001005a023451f8029004e247409b814f026924762e580870012003400581b11362206c0db9198829f1fb440d8807029e21b22e5c40d06ca018c004800d001606c44d88001005a023451f8029004e0e3e0868f80829f206c1b880610016021c02fc1bb1d6500b63f6881b06e2018402f81ed036606bc8bd92a080030024006800b036226c440d806314b6023451f840d06ca0dc4030805f0052009c4f887fb1402282c5068ba3138622ec000824d087200b400d814f026e07140f681af0d3e290c1f0414f80020024006800b005a006c92d81b11362206c20689f10ff628045d18a0d1176093421c836500c2017c62b8ce1086e20dc43687db1f5100b6004800d001606c44d8881b13e21fec5008ba3141a22ec000824d005a053c004800d001606c44d8881b00c6296c4f887fb14022e8c50688bb000209340168a0b1386023451f8029004e03d4081838f026e3da4957424d80c6023451f8347081a017c0148027072603d42e58136805b023451f8347081a293c0148027088633cc933848301ea3862000c06314b60034005800913e2103452787fb1416270c5008d5b1746023451f834706ca3b24529802d04de0ec448e80010886094c1c84001881a293c1a3806314b61fec5018cf9049a38bc5008ba31c4e282c4e18c6d0012003400581b1136228e4518801d171a3d845d78001049e4bb41c883951ed21a6a48ec029004e19947df92bd0bd509361fe824c805b018c006800b001227c42068a4f0ff6283445d8a0b138628046ad8ba3068e24742218cf3072211fc12e802c923b1034527834700c6296c006800b001227c43fd8a0319f2) (ReplayFast.packedGroup 6 0x16c03f879127231ec43e5538f95b62afc03e807b00fe03740718aaf23aa074c2008b95088e4e360068480a717027c04c805d0b7e4e2c29784cd899a13e26f8c7e50fbe37c29c5c6dd264e027c04e809900fa01fc43e87b10f961c0c297538982ca18aa9c3c26d054122de9c38ad31e862b3c45b89d2a70f1e8c76853858966118421a5383813a0264125825715660ea41525381a1ae02329bfd02f04d102f605e80bb0fd54df67a68adf110648aa9bdc0c51d754de605e810ca6ef16cc3f553718136026403d936e8e8f1f643a34f4d9e9a3e549b8809f013214b49bac4fb26e735ac3fd5371813e026c32d86670d7e2b2a9b7c13d027e02c40864f4d813e02647a6852f15864db626d936b990617029b4c1a711a9471601591c49d8b2b0c2f48ea11d894d9e07485dea6cb14b44ed852ea6c7111c427536186821f229afc41d26bb0d641ef535587060dfc0c79354a6b70d641bf93598832106c035535786b61b841c1837f0e1a1c3c0c7856b26ab0bc403553538cce21242f485830a094d463eb87dd07c20f9c0c982e300d54d3e1d183a500914d360248528a697183c9a4c90f14554d1e3708710a68b15b40c9806aa68706040b453418c46189440e81af0302059a8bbc9370c1a183c426857f034602940ba8309119623545c688ff114e45dc0a5933f86aa256a99ed339102e19247e18d232677107c41e5339902e20fc41d84211a454cde4e6894524f61bf299ac5b10be61af2999c2650e814cc6134932f8a121d12996c46510d94c5e43d88130f5e118c435530f91022eca983c89126030d043e852fb9096337c01582fd17194bd65a08fb116614bce2d8889b0d8d4bc601280230e014b865378351114d4b3607180eb02d14ab62d992ad1ba94b1e069920f1a76170a95ecaaf0022004c00789c4a15f0d1c85752b9868e0e42605c52f181614aa95ac18f01d94a961c8839304ae03fc57852a1870602dc7dc52878bc60f0c2ed4115897217a2000c0010229200e0008802a4c300049304cb9800232e24a3c001128d33060008cc09fab00047ea51938002464a6d8c0011b61455e0009156a117000484540838002020a6dbc0011b6d020600080808077000401d40858002021201ec001007900fe000803e951700045454cf5800233d27e2c0011f8934de0008d369f8700047e14fb980023ee26e9c0011ba5370e0008dc29a4700046914cb3800232ca6dac0011b69285e0008a1698f3000463c4a0f8002283a5dac00117692ffe0008bfe80d7000403552698326061c1f1525f8ce2212292dc6cd170d48be2fd80eca3cf074c41651e1935225ba8ecc18502cd475e3219199911e20ea8c1c427092206340c4883f1edf1f8c1c04a2f8ce23dba0b7c001084e02040418891145e05bc1ce919900ca1e2c4219183096207ac35d87d0a3330004517839b02de22442138081010626548cc8843107e348c3c187e31026205c1228473070a474e0c484b0a3330004517839f13e20e741cd89b3132a05bc44884270102020c7e18bbd0962460c6918783032226dc12286cd0ea20e1496387fca3073a0c41e881708e52ef60c681ea82df0004517839f13e20e6c4ca8a0f1122109c040848f067e129c0b7881713fe34d41e2c18702d105be00089ad010200fc01c8995136205bc8c18d230f061e243e187b7048a0f140ca80eb09f214a21e2c831078a06444f78bbd0709460e00089951d06210c4f78fc313ea404e33090a6945f00044ca8891084e02040418a2f06820cfc8098843107a1f7c3f1837f070209140c8806b22f715a438550138002348c3c1824515560dfc0c887e3107d28be0008891084e28bc25684b5202633d469187e303120e02809ce8308e53f1e1a38fc70ff1402e2bb9268878b000401e803f078a1f9c1a287dd2016192431f89f5135a198461987451375402e00089951a450f1600089951a4620c441c86490c7e061c4fa89ad250219844d887fb1406280449b8c5d0c1e183442688490eca0f146ca4fa98fe21d227b4c381070a0e8c1224f618cce1a6a744c8791d112ea627084df17513b263658eb31c323b1c7644ef58b6214a276fc5ed0b0217aa70ccc0914ae3862764d135171a0a0416a8bae9d8f09548c187289d67089470cc21d175537a6110834b06d9350e2ff8f62982b35e42e24a5fa3c2305a52dc87710d5294e3da86c2949f19742f44a4781fa291a0d6c147087e06b2523c6730bd528fe1958225050128ee1a48a22947319dc4264a318cf234ca206c4fb06e3167429442f98ce217aa13bc5a90f8d09360e98116833b112c5d8408d8ce2213202fc81310ee21b2016c88d101500ae0ce819f109900a62c98544803b2094006ccad12d900261828008801707f40fa836880130be423f400186e228ec014800d001600240158001148e017c4f8801d14be0e141f493010ee2350c82c89f6804f3b7c2f6401d801a002c004805f13e209340008a47081a293c013802b0ff628045068ba3117600b423f8323003a3054153824b0742386200ec40d149e0934006800b0012017c4f8808d0ff6283445d802d090228045d18ec708fe09dc16a8a0b1386356c5018c6d147228c400e89b31d660ca45298de91d9228fc3008a5b03963bd446a88c90cca155c34d4ef5801a002c004805f13e21fec5018c6d14022e8c6ad840d149e093450688bb005a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x212c5128cad13ce20943b583e907e20aa455d881d26b94eae04f809d139d4ea6374805b00ba1e429d3c2271e230d1c777c4011e222e5273ec6e9013e027402d805d1cfa1e4c7778ad70f9e1f2c4448790a74b16ec2dc8994a7433554762539f813a0264153820505493bbe29381b115953b163308d649cfb39f430b8ad69cfb111c4258447144e358473e93a1273e2adc7778ec515854e7e45a939ea743149c3338acaa73f027404c834725722f1c1258aaf075a0a92777ceef1e693b166b0809b01323b1473f85eb156e2abc07a8c6b07460f0c09a4ec5916a251404e8099068e4ae412582a1054a08641d68c9d155d39f66b08df50a4e2b2c3f7866720d639fc73e8ec4a6fb149c6b48aca8d4f35842e545278d4e4e7c2938ac30be64df2915c34706d51a9e2938ac30be648aa293c6a70c02149a9b8c84d034e17aa293c527157e4e8456f922b11324dc2293c6a70c02149a9d1c405104d149e9d08adf0a4e4dc67a68ad68a4f4e8456f86a70a4e2b6c2df809f0136279430186bf0cb64e8c1d29370a74701f403d807f23aa04fc1d68ab312b2359209fc09b0132016409f813d016203c29d0c8830d4e18049154e4798da279c2e087690afa3002611c09f013a308a353ce470d4e3cb2723c52715b6280c6568c6d155e17045008d5b01fe17b425c85c3019e023c51b88271046156416d80571c8e25fc1a88eb7a592138a353ceb70d4d4e7e44a8ad697770344200834717761c0a9cec4030ef641629cdc0fd0cf617aa89ec585227933466ad8c5d19a14e662dd8165103a189a9cac23907093ade2938adb071e225456b87fb140631b465685c11046136c3b887731d6d4e4622487a110954cfe26d870a9f2b289c5128df51f2732b42e08f5b9046364626d8d909da70e3c31387eb06b23d6a721c3f1104937c6077838497db100c23f4527911e149a381c447178d149e3538527013e026c361922b0c022b5c32d8ed28d4f17fc9154617888e4022293c6330d4d0e3e02e807f0a4e2b4c3718545071e2b6c30b899d17da2b2c381865b1be23e4a5f6c52715a6185c02e8bed099a0e3c56d809f013a02642948733111e1f3a381c70315ae185c3fd8a011ab601745f684cd1c8507260e4869e8a4f01fc38a90710c2e2fb402e84cd013e02647ca8526a0e3134c2874f958c2e2b3c3818ad70e961b247ca9071156e4cfc1398c54a67f3e543ef838f15b6185c4ce87711082109c55f83e9159e1c0c56b874b17da2b0c3fb8a0d1176107455d843b08fe0b545018c6d25d61b2499f835712b54cfe5f68ac30c2e2b3c26f84e10fbe0e3c56d899d0ee2210420e8abb0e062b5c3a587f714061b24539808f146e232499f88a6a0e31f7c1c78adb0c2e26743b8884107d22b3c3818ad70e9641c47e3528785aa11fa838c61704e62b3a7cac617159e1c0c56b874b0fee280c67b8273181130ee5eb8c3a97db41c47ca84db0e062b5c30b8acf071e2b6c4ce86c91e9a2b7c7568e8b0ee22fb2838c6171f2a136c3818ad7159e0e3c56d86c90be62b2c1398c550ff6280c5008cf718ba1bfc3b890711d5a2b7a838c09f013a199c4e788489f2b0e3c56d8617133a2b3c3f292869dab18e435346178dba1b7c03f850f0c2e1c0c56b809f01321fdc5018c6d0a52136c27a85c11585185e36e838f15b61c0c56b809f013a01f403f8ead0f064e421c7c09f013201fc1c78f9520e22b0c76a86df0a1e185c50c8df51bb7376c2e046179daa1b8436f8995071e185c353805d00fe284455d805910423e548388659013e02744118cbf0ee22afc9c7c89b0fa13e5636e8f94a0e301fc5699071159e1b7c287809f013213d429450718e063d4e56b8c539ea6392a39ac16507c90e3e1c7870315ae208439a8ac327322b3c629874b15a64e3c9ca4c538e062b5c62987e5071e1cd456185db27322b3c26d86c920e14e663f28b7e9e071dcc37d47358e062b5c3fd8a0318da17041c784db1e050e3e3f287350dbe1b844ca9399155e0e3c56180dd21e10e3e36f86e1132a02843818ad70dba2b4c0478a370ff63aec5018c6d195a42fc2e088271046156497483670ef60e3a9ccc07b00fa01fc3f287350dbe1c0c56b86dd15a61b844ca87fb2732280c56190bf09ea178c071834723a94e663818ad70dba2b4c3f386c9013e02743fd8ebb1406282406280d118da32b45eb8ab70b82209c411855907d20b6c3b88385047e1f2c55987930e9e094439384b91c8d4e5e7328ade9dbb32b4828473590421cd4567870315ae1b2413987731d011cd6567870315ae027c04e809900b601743a5875115a62acc3728edd271e36ec3e587350e660a941508529049213341cd85f311394e563818ad7013e027404c874b0f9614b43998ad2a72741ec294538f80b6017436e8790a21710041b54ed5959e1c0c76a4ed7a2161682718c9910b412fb662986f88e07027c04c807f17da2b3c36e86df0a1e14a4381809f013a01f403f87cb0fa221f43d84bed97da17e471886e91dad38c63748bed013e026402e8e310bf21ccc9c74e31813e027402d805d1da238c29c7c4cd0a514e2e30285f901e52fb63f289e527162b0c2ed9327013e027403e807f10fa2fb456786dd0e064e425f6d327112a2b2c43e8adf11122b6c44b87e513ca4e2c56185df27262fb43b9938ea7270174374932710fa222404f809d00fa) (ReplayFast.packedGroup 6 0x39a46ee8aae9cd3026c04c8f809c5738ac2938acb06b2208c5098c5d0fba30c455f93b5155e35bc43e929b15bd38ae71584c3158604fc567838f00fa01ec03f91d51cd24edc55780d10e1e136c8a0838f1c5639a409f8acf276e2abc2618ac300fe01f403d91d50e1e0d146ee83f715760d7c2748994a76f01fc03e807b23aa130c9dc8abf172a28646fa93b6a7730eac80c53b7898638ac7348ac3207304fc567838f1d421c3a80cc05901e24062715c4c31586027404c807d00f601fc71091d520722afc1d482a70432208c50c8945276e38ac55753b7868a327281cc07f00fa01ec71091d5068a130c5618401172a28644a29039075a127c5575039868a027404c90389c57016471080f10136026403d83ad1c55388609f8acf013a0264710538581d20e841c14e21847e38829bcc3f710494da63f8881b0fd5130e261927d9c9a2b5a6ddc7f10fd535c622392b898470b5c169828093a7280462e8cd690ab083c13444c3827e3c2c56743c38496324209fc4c315be215443e813e84e70eb4407413f9b7621542618adf18462b4c09f87ed071e204c3f58273155e026c04c807b078635c4559874d13a64de409b43c390aa130c56f87ed078620226b8c4c315be21543f6827320c22aba09fc13f09862b7c42a87ed04e62abc93e887d1ae149f61398aaf0c0a215280cc09b013201ec715c10d026904fe2618adf10aa1fb41398aaf1c5621d480c8abf21da0eac302813ea0331f8c715885513ca130c56f8875107e0fa441d877100fe01f403d91d5068a1ba402d805908ea10c41af824924fa2acc5118c2315a538ae42a84c315be21f456d885504e62abc2618adf0ee6406455f83ab1c55406603f807d00f647541a286e900b610049b48abb06be092493e8ab3044e406293ec85504e62abc04e809924f94da6200834510aa09cc557809d0132390c50c894514ee0da4559821924fb0eb41534f8d840e09124b2c41d108121562618adf10aa21dc7c6440f92ca103a756c5fb0bbd17762fd85dc90ab2b5c2618adf10aa3ab46dd485595ae21547aa8ada9ea703a41c24f279e4e1fe2728c40124fa1312715c09d0136016c02c93850969215642a8ad6971710ec728499d874217ec0748c2a90ab130c56f86cd10261ba44ce809f01321fdc5018cf710761dc437c8b8b0df509ce1398f5285f720643f6838f0fd627949da8ed310aa2afa139c4c315be204c374899d276e09cc5e48a0913a222ec9b48ad30a4e2b2c7258ad7107e0fa47158abf03a6120417d841d08762aea17dd3b709862b7c2938acb26d22b4c1398bc91412392c56b87ed1026274445d8e2b157e074c374899d107e0fa4240843910da196c24282fb191601f403d807f23aa3bf413989d1191649944e48d5b26d22b4c539808f146e0884222899b212538ae2618adf276e204c374899d107620fc1f4877126d22b4c03e807b00fe109c8ea834714462acc1d48e2aa76f09cc5e48a0926d22b4c2618adf1c9621f456b53b58a4e2b2c0e9835915760fc421d938d10494ece240848505f60cb24f9c46110d509ce1398dbb04e62b6c3b9936915a6130c56f887d15ae22de3a5887084e722dc9b484c315be21dc40986e9133a20ec3b88ad313e609cc2fc8ad70e96302245bc6e91ea626745618f5326d22b4c36588b715ae1d2c04f80992766302437c8b8b84e62e2a9d9c4c315be1dc474548b789862b7c45b8fba9ea7130c56f8adb1ea621f46ddc6e91b753d4e9b48f5315a54ec62878528a707204c43d8d34a6d34e0c9b484c315be1fc408786e90f46149c1c7809f0132017439f85090c0e4ebe27c852ea6d3149c565938315ae4da42618adf0fe20e3c03e807b00fe03fc3fd8a011746356c1ca8345069e2aec40d87eb0b664b6c64b53ab868e0e529c1c4c315be308e43e8c22a6d30e3c2618adf049641aa858c95b134d41ae3f887a30e813b2e20b86b290c31e8442583051da1130e4308a011ab631742938acb0cce17ac68a838b09862182724c5271596199c6ad8c5d14e6023c51b834d069634544248cd10bd6229c184936890c321847964e3f813a026c03e807b09663b2c25a4c1192820da255bc01701d921864308ac3156e41aa5ecc8a9109d2ade4308ac30bf22adc55f8bb3912e3d8a430cab70a4e2b2c539808f17662b6c3b988231432284c50e8df518ba270c3338d151cca170c34f820110c20c247b290b097672f645698ab7157e22345d98ab300fe01f403d8c2123aa39243f7802d044e0eac5578347193a25045d18e3e97b301fc03e807b156e2afc6088adb184247544468e492756027404d8bd91cc712d420b8e6297b30ea45599383068e1d345ec8ed098234eac55b8abf00fa01ec03f8897275e0e7c1d483ab23aa2acc5578347044e4e0c3a68c9d18223b429d7c09d013612cc25a843907d24eb6784884aa7572adc55f809f013a1e4c44b87cea75317f49124f598cce3d6216ac2d505b612129d3c5570d494b46169832c9da31b2c3944e7d840a091255bce7d15663b444eb8ad3156e2b5c968872a93af111c365874d04ae275c3944ab7956e3b4422385271596290c3028667155e4df680f884ea6bb289c6b085ea9da32adc73e8ab30f264df45138ce50e563b4456b4ab795b61dcc9d48adb1cfa2acc223807d108a01ec23a84710a4e2b2c03f93a1274e325c55b86cd2756)) (q (ReplayFast.packedGroup 6 0x498665191f8a4b31e544eb51f780b216c42ff931b0d7a0eac1d480490a5e14b42638dbea3df17fc2925157869e44e28a0c34f161d44e66cf8822a26b2cac1138afaa18f18b4311818702cd421e0328658a03302e40b3500b96222b8c5878fad8876468a7c0c059001e49827bacb4b163637cc57845198a2a14642b74f4d8abe15124d2c9a50c5a188c0c38f498ad219626cec1d31b3a37ca126c0d104993d0e0c784369e6b3e643ea85030a02255c79e4f0b88ca11a45a083eb16613b561a380ff01a2074c5e38e57022d3b4e585906115e93ace1a380d1178e3a344a74e6b80b20044009800f13ed398e2878e5d8a5614b42b184f89cab089c6394e2189b614aa6bcc047054d342e02382a499070c7403dc05900f50e661b283988e8f1ddc945474380b2060c03546538e8e1d0a327c64f00ce194a610c7d325c12ea60118eb295bf008c5d4499b806e266a56dc34924dd0e66422839895af00d489a4ad3812647da567ca6122712b2e3c2925894af1d3452b4ac3897e431a55fc6d31cd52aee3a691ee955f1e9c9994a37812e402a493c6e5210d0e3e40d8fac827f205c9af40cd8fda033204fc4db0a49027602c8011001e004c4dd409b80b20044007801313f1023e493807f80b2003c0098011151501f602c8d0a80f700448ab405d96fa2dea02cc0591daa2b5a02cc0591e85016e47b89a280b3016c03f807d00f601648ea813f159e0e3c04784010ee21c3410c8d311df9016e03f807d00f601648ea813f159e017456b8f0b15862afc1c7805b07562abc1a380d1013e2b6c04787710e1a1c2c10c84db2282327204cc41720d1016e04c805d15ae2afc04e809b00b62b6c4468e6280b701fc03e807b00b247541a3813f159e3c2c561838f00b6023c72a877113461c3464582190486327400a9019155d026609f8acf00ba2b5c7858ac3157e0ea404e8099054e086403f807d00f601648ea8a37068e1fbc68d8c73155d29ce26d8712946f027404c807d054a4e7c136405d80ba027e04f8abe93cb1b648d7409f813e027453988910fa1149e33285e880b3149c565838f146e2afc02c8c21073e2b6c72a899918ba356c4f285e9157613ec3f7873f10161e4c4409396957704fc5678059146e2afc6108adb1caa26646ad89e5071e023c3b8870b013e026403f89db0a5a181479a49e5827e2b3c02c838f146e2afc6108adb011e1dc4386823913ca149c56586671eea2aea4cac34f0729016656b8a37157e04fc567852700b22b7c7a68ed309ea13a45618ad30c0e39744ca839d0ff608e46bc8f4880b32b5c09f8acf071e3e0451b8abf00b24e0c02ecadb1906395202cc13f159e13d426d852700b20174710865895a72b5c51b8abf0a4e2b2c04d80991e9a1fec3038a01073a036c6ad8ad3026949f63a78f7e9f130d3c85f4f2d8da61cb251bcf2d15ae28dc5138df51caa3d0e7a18ada9e5b313451b4ed5a4fa2b0c3fd8a0318da3a84769c13f1f122b3a51bca3724fa2b0a51bc13f159e0e3c7c08a3726da2b5a72ac08f0ee204fc567838f0e163cb427a8ac2946f04fc56789e51e162b0c7698a371a362abc76a8f4304722b6c55d8e551e594a6e3ca884e9da7027c04c807f1da61fbc40293649da7149c56583a5155e074c09f8acf1e162b0c4f2838f1e862b6c0478f2d0ee231b438689bf04723b4a7a1c13f1e862b3a93ec13f159e13d47c4c38f1f0329cc3854f49827e2b3c1c7870f24620e0a796c13f159e0e3c047877124393b5609f8acf071e29cc3864ed38a4e2b2c34f8abb8a4e2b2c3338abb15bd3a8e2008efc9c93111c12b92b89c7f0d7c3f54e3b9a1a3d82715c6610d35388676a87fb1e922b0a621cc6d0b812aee2938acb00fa01ec03f865b0cba325c40c93a51da52ace00a80ec94e704fc56787710f06023c56d44c39026310a047d27d011e2aec1cf889718621fb471f42fb9f2a3992047c82314323394796813f159e2aec41084c30a4e2b2c5618e2b157e208c50c8df51ac2284c62e8a1d1386287c45d8a37011e08e403e807b00fe170c0628d6915be29cc1c083a5155e03fc96d8c97274a0bea539c13f159e08e42938acb071e026c04c807d00f6016c02c807f08660ddc40d87eb274a325c32e92db1cfe3e2251bc52715961fb46b48ade811f38845598abf1586149c565838f14e6023c02d8059146e39241f484331d461fac7c08383074a2abc0e98e3b0b861704352869f09020ca419580cf0aaa2ebc8054f8180b20de405b8d1b01dd3a8e2938acb00fa01ec03f881b103a2b7c7628c969c932b0c5e9838495a703d45be4abb957637d47514abb9d463e0455d8e4d15ae01fc03e807b23aa38ac2618ac30a4e2b2c09f838f14e628dc4a28d611be6170c2e08aaf018a136c724929b276a1fac3f787ed15a62b7c1a386671eb2240c86c871f1cc94ed603f807d00f647542dd9019027e2b3c1c783ab157e10041a3836904321c3a94dc13f159e149c565838f0136026403e807b00fe325c96d80f5026a04dc1d68805225640e679c87ea9c93130c56185271596170409f8a73146e206c56f866710463d6408a8a13143a39246ca89c3133e3d827c0c07f00fa01ec8ea84c315860fdc4158a191bea251460b8219207138ae715927c9cd30fdc5494e2b868a130c561807d00f601fc71580b506c202ec1ae8abb23aa0fdc4158a19128a) (q (ReplayFast.packedGroup 6 0x1f5c3ef8d50a7b3226c9ec4c3b8e9630ec7684bcd8b762f3253ec44d14f948d611f839b070d285e4499235142d530e12a87990e51523e008948ea4a7226c92954c18ac615a436354bf885a1e2c41e46cf86b21b3a956c5b3255a47d2a5ecf0d070931fe2f180c518fd156e27285290ab61362a5dc06b28d651caa5cc231272d30f62d88c3ca96f16c436154b58be65282a59c7eb06b60d7401f54b18fce0e0aa57c6dd0e7d52b611d8386a9571b743a050f7828a43daa54ca191bc9529e18d8268a94b204c43b9464a9471b7404754a18dba4fa2a4fc3f726f2527691e83cea93723e40a544c3898620fc2158cb894b7204c3d58a5aa933139c2ed5497927e4ecaa4ac5e1153e03b214ec33505392b6e0688b2315b62d02a48c40109015236a469490a9270c443e654918382166418f948f801e004c4f7548d8b32070418f8010a9171e943d38f80a9131f3c3e382eb0685521e3d1888510dd4e969d283dea90b22fc0225483832203baa40c06b09ee176aa3fc6e50dc600eaa3ecfb901de0194122547b8bee4fe42ef547984720e0aa3bc3370f95244e0fa82ff0596244a687cd0f0d4151d6107820905413c361ae835b13dd20c62b68831111a3c3425884ad031a0eac03582e507c60f7c7da81af06c218cc0b44f0d8ada20c4175806b030e49a41f0830d1e1946ee3ce91baa6174c2c3fb546f907251baa39c0e5070151c620e896528df0e040728d22a8db199c6fd88270ff628045058c5d13863bce7798d14a8d71094211806aa8c71004004847f06d246b4138891384be244c1164721888e1c84a315469916a240c36a8f3c9a07340c1b452798d8e49e435e54659ba6514ca3254678bf23eeaa32c83d1076192c4015463909651867918a24a8bf205c3f5545d85c60b12a2dc7ef00595166119870e9ebb1e547ae8e44a8af08c41bf5455907e20eca29c7891005514611c8710a89b1d7c30652f9910a1f843ed944d0f561ea4008846525f1513e3218e88a89b1f843ed91a510d6070434284630021512e3f48235085a0e12a24c7af10d54226a24842d085e4222a24c7e90fc20e14a2385cf19722102a23c7e901d60e12a22c415082601aaa21c3e91df95106210841f00d550fe41f883b084232e2a1ec535176142263f2806b19724222a1dc877287350d46e99437883e3f12a1ac87726713bc61bf8ef1070950ce9668384a67b223c99e4bf58d9a393c3b98bf498233654608528785b64a1a866c2d7219950c61a8824f25a550be51289351fb150b60b4806b0372107c15e83dea85703747565429a84e2c143a78b68a84f1d2c3a88b06a68b2db43a88b0a80b301649a2534f80b24d3a9a8c05926a14d5602c9354a6b701649ad534d80b24d3299ec05926794ce602c9338a6af01649ab400180b20002401c059100532e602c8cb8928f01644a34cc180b233027eac0591fa9464e02c9192a2a701648a94db180b236c2845c0592115004602c8010801f0164007401380b2004a7e2c0591f8934de02c8d369f8701647e14f9b80b23e6a6e9c0591ba5370e02c8dc29a4701646914cb380b232ca6dac0591b69285e02c8a1698f3016463c4a0f80b2283a5dac05917692ffe02c8bfe809301640244bf180b22fc2035c05900d5509616d840a878b0f941ef81b90789508e3a5822918120b6c1b454218f4a142c329541f96b602345bd541d80b201ec0078013002200fc329541b8f461fc4835873f0a1601f2a0cc6cb0e961be2a0bc0590c7618dc03554158fd216d42db8383046200eaa09c813102a2d72781c6cd1e05504636f86e113e1503e02c8803107a50361778384a38f016400991c69f470164344868b1f45502e02c823f1a9a1c3c2b59354a813095c5b054078fb21f6c9f45405989a02329acc05926b110ce0c98432801b0034721540381ca0e7455554018d36483c76b53ff80b214a429286050091294e3d98a52a393016400991c8a783061c80c5057a782468a67fc1c120ad160e223845116823fe4598447784ae1d3436582270dfa27244e88c0f174624a46458ed10e5a0e441ca8ec705020da41b68583034e0b4c23b817d1f4233fa9fec7dd0fce1d145fe831d04d14fee00b801509f201a412453f980b21904322806aa7ef308446453f58212070a9f9c0590022003c00989b0a7e310ec79e42c1862e0b029f7c19107014fb651389c10cce39948268a310f421a6c7e8882710462e3497682db175d4fae02c87831fb6251a9f4c05909ea2dfc385870f153e15b4177806aa7cf0ea498d51fb8fce1f940df91faa7cb006416153e38fde1d029f0c36106be278a9efc7af10e540660db9018a7bb05741f24be79aaa30a248dcbe701a9244e48d8912a7b7095c12d822aa7b3079c36253d78ebe4f56610895aa63b184c30681a526394f4e3d48868a7a3119423191d4a79f0cfc25a4ba18ea22e829e6c0590f921f1c19f85af1f8631e442153cb9bea17029e4c667144e28945158df51ac232b44e185c10b8617a441188271ec213840be85030efe3b5a90dc7cf0f9216743b8921aa78f4d949e2c059053601229e1c3ad18554f060068cbea77f28945cb53bd820e02029ddc8232773328c6b253b78a9e16829dac0ad02954e96154876aa73f37bc6518e42a72f098c15153838f263c129afc4512667256c970ca2510a13c167828de4a5170bb41ef526f9c86) (ReplayFast.packedGroup 6 0x1cd61b08734acab25941208bb4aca74d641f056519aaa212ab27d4170bc558f61ac81652c7a2f32b26c5b90c4e188c0ae854100d5592e0b28bcd250a0f8431694172abe064c2af865897272e4c04254bb873a52ea8e3c00f238d59263f483e6aabf18c4aaf528ba516090ab23c45d2c1d59169429416865f3e8449c832eac870bb4a0b4f6b8f2a3daab20c543010958fe2a18012a10f01a4843563d8c5a157c9ac963b9e1e0f9418b82c2a99b2dcc5858b77299a2c7ab1cc2ed086d27c64f189bb13e253344d956379bbe2d0ab1ac39f14f558ce2dc801302c618b2b18c9591ad158bea6795feac5b2cfc2008b1cac57377c58c562988a24a3a927d24f00d51aee35d84b0ac4f095c57f5625928a3a8ab01d54306b20b84b01562388762cc2b10c62d2c364a141b09516ac3f0cfca2282f2ac3b51141f1560d90fa58325f4c41f17d1586e1af82bd07cd58662fe9366ac2f19fc3418012ac2b0d643f5561386b210441cf961187be0c34256560f867212c2b06c8190fda1a24345886b0f56004ab05c3471445561e8ec9586a8931fc4a2456099cfe2bb2b03ce2d15d155c6ab88b2aab93572442456059626089c57f5603a6b20f7ab00c447167d57fe6b28b3aabfb162c2cc87ccabf71fb443655f7866a57daafcc7ed10fa0e3aafbc261064155de3d588852aed57d640e86230c4e1574af9c15d00d557c60b183e6abdf16542cc8748abdb0af410b55eba3423992abcd579161557a62238b3cabcf279c3b555e586b21044a7155e38ee62ceaaf0c4f72a85577e3ca93c91cc957765a58aff24b22cd26f8c359082249b46f84dc5811637124a8c45112a22e5a8acc5b32b12456495655db811253b2aecc22714bd575e5b48b07167a29dc58d55d5870a0dfc1d280eea5c71fb440c887f25c5574eae88afeaa6b54d4a98835b13e149869308cbeaba3095c7d955cf904e55445878ddf16455736aa895b3161d572e2fb9366ab9321343ca95c7965a110459e54d1a9a22de2ae1c6832b861892ae2c6b10961562eac58def1cca2ca2ae1c1af0d855706073947aab7f199c59455bd81364fcc8fc948eab770ba421a55b98b822cd2adbce7f15e156d65a38b171c362bb2ad9c4011645469e45791a69fd306147f455b1869e3e62ad7c0ff15d9474e0c791d2ab5b42dc56455ab895a12c41d38fb4a48f3e7cac9868910dd2a2e9238b0e924f22d44ae407f80fe249c54555a98206266aad3c34f1e7502c6058803aab4b10ec59a55a3876e29eaad0cb971655567e78e8b2cab3b0dac58c559b845e085aaccd31502760e9c0f6559790e6564c311559584760dfa9bcd379162d564e2c98f9eab23111c591558f83be4bcaac6c35b046a535aac5cb431cca2ce2ac4c6232b0618aaac3d4ed070945061a39140ab0b199c7ae5583837653b2ac0c1e725e53aae62e8eaaaaff1144598557d9656110459d557b966211045a05579844e2c7aabbc3390f9955d60078166aae718bc6df51eb96622d0421d91eaaae310ec59d554f9bca553a805d00b162d55be1cf8380aadb0c5c18882f2aad730a4a6d556988e255260e09548aacf2c7c7c58af49f2f3e5c579554386b2550aab2c1bd1f0136d64468db4aac701cc599556196ce2d445908b431b3a2bdaaafc63500d5556eaad8b50aabb2d345978b71163a170436983492475556e6148b4aaab306440c98384aaaf03fc5725235a8d648d2aaac31f10d1124624884930d89554e1f88b34aaa30fdc1f88b10a3d72cc45b98b7723d62c2aaa7cb2b197e2ceaaa6d46b0701524e18f9492aa17004c008800f2a15552e364874921c1552604481b91f3e18b2a81c33f2a05551e4018b9eaa8b061c0dc8166aa874d641c25541837202042dd8626aa7f13cc03548a9915230a2a9ec81d179a545c311553b801e16449c4c81d0b764e22a9cc00b28c554de3eb92acaa6b51ac77bc35d1ded54ce5b98f7f161554c6a358384aa5f1b4ca96d23b0b8154ae5978b1d06920f3aa94c0df0185549e8dc8a3caa4b39fc5724eeb86923baaa91c6d32a43435c614551f96662dd45908b790692547636990b498833104524551b98522cf2a8cc08b08d5545e7cf84c9010944d689a8b0eaa2316cca888624aa2b2c7c5b98af50f2a3e2ca89c8bd10a15446a7685deaa1f2cac59d8b6f16be2bbc8f6d1ed23f154361d08380aa1726dc3fb8be320e5542645a8e14aa0f1a2431195058b7216ec042550391221f32a7fc49329fd53b605994eca93f0d1ca4f55018b7216ec04154ff89221b1aa7ecb31163e2d0453b8b0aa9f72cec2008b18a9e31f7ca7851eda23647b2a7ccf9f0c4953de23384690021491e5978b25248e2b92a7ac89b0f9953ce0e081b90c4b18943f08628a9e31f8c10b54ef8112022c23954ed8306059a162c065058953ae3f88749041e1faa60acc150fed53a65b08b2d167a2c6c8ae8af0a9cf1b4c5a55409a8122c0aa72c8190d1218a2a71c39d1cbd5386045808908e1537e3ca8b68a8af0e8ca2b447796da2a9456c8b7316162c7c1a38476a9bb2dec3338b64a9b7199c5b054d98dca2fe2870c6cd21c1535e1358216a9ab2dec7ae8b72a9a717045a854d18cce2d8aa67c66716bd31563668c54a99b0d1c5d34d118fe23442a65c2571c5938de71b80d4a9932f541c854c785b62ec29eed35927b9531618d8470836f06dc05c810c9aa3)))) (q (q (ReplayFast.packedGroup 6 0x2dd4a6d926116795ec6bd896f8af6f2ccc59897b596565e1e59193c91ad1543ebc3950f14d22a9456c8b6d16f65374365957f2e6d543ea8797b396862dbc65f97b18d965ebe1a78d9eaa1f114468a866724c2543c5268abd27915e1e5a78b5115d25e1c59a5635ac6a0e7cbd2c3a907565e92bd6cb5f16ce2c5c58191558e9a4552b1ad63506825eaebd497ab0cb15ea62b697a8ac6b5e9c40587d70fba1f6cbd186590ada157c2b2862d0f8e1f4418987b1011253b40b380152c695eae0c9818d09695ea62b287d0af4f204430297a5a2825e940398b0f226a31cc57257a580e62c92bd1c42503225c02ae1cee1217b005c2dd80290c5918a60c2818b1db618a42c386c29d5320548c997751005159e74d8633102a42f463c8beb0ace570c754520796762cac58c8b6f16922d7c9038aeeaf4301cc596514f869e453abcfc815111252fc5da9454a8a7514c41f579d80e62c3abcdc00f136d5e6618d826caf2f2cc45a78b7b16ca2bd45a08b1f2af62f82ba9d75315e95e565a8918715ed5e4e040808501063a3aad0d5a116dd5e462d9862f0bea176abc7d6e1095d5e3608580c2af170b9c1748384ae47003cb91578999ce5742bc3c66723d95e1645e8396ad9f5b3c4d75783840a00f2bc0cb3b299e4982bbfc7952b154e7e5a78b35164a2d245a88ff30ee64e7abbec45116495dee2c793c0aef346845905777a9be2dbabbac78d0c7a20ea9e0c623278218b2716ce2d15e55bde06996f6a527040c0659292aee725741e7577188c611948e3549d869e0fc4721843b29395dbe3c782370e215db65da883304821c42bb5cb29164a2c3c591824d15c95da600c86df173d5d9e5948b232e222b92a8cc0892a315d963198879234a3f52bb1d19b23955d8658c86cb16355d7e21d809aa65b0d2485f46b7910e4cb205cc0b90d6e18b42af8626ae635cc43fb575d863e11949f9809d0026004400789b7069e1b2c6ca53f1869e4fc2badc1b3037a04f2bacd141217d55361cd954caeaf118c2328e6aaeab0cec2555753969e37cc58f5751aba22dc2ba7c7ab08c621baba6c81908d20204b25c5bb2c955d2e3c38d3702ba598aba4c6270d865d1e0d781812ae95d1629f806aae87157c31657419696589cb03573fa3aa0fdc9f94caf995e573ab9ecdd5210606e4a76573b9baa53b48415739976a1e2c99d5737869e3cd2b9ac34f2e67240ca544a23869e0fdc511572b91065caab98d72d16613a7e74f8b30ae5f1fdcb96c3c914054fde28093f6a5fb0b6c97e572b8d0259dab94c35106a65c9e082899aae4b0bbcaa157238022004c4db5721a86a2ed43c5841f1d05591630e9644a5fb1de497e4bcd979a421cb1e562bac562ceab8fc72d071a3652b8ecb3b16be5c44577571b96822d94b888af4ae330d2485a57178112022c3d4846b10dd3a3eaba80131d1d5c56656954eae272c1459d95d116555c460e98f18ae1f2d045988b1f18ff0fac1a48c7eae1b1a0431a970b83ca1b0ab84c3a709655c1eaa88824ae0b16cc40c862729da178ab81cc1720155ab634d96acac9f0194b2757018fba0e02b7fc69f2df15bf6232868b10dd5bee23494f70026003c00d56f9967232fc59456f781962b7ab7ac19b03ad5bceac49082ade322d438156ef8712256a4b9c97318515bb618a820d04d95bae0b28084add317ec2ed4ead8b663ab2b73c66726c55b9629f85410a1d5b8e11d806a853b098414e56e18312062c1c056df95ca2b9c65f8af4adbb18c42d586bcadb7105c22e95ab07c15b664488843096a078469156d78bf64d9a97ec8c5175e3e844c881cb25f957b61af95ecadab0d7c1f2515b8382456ab4fd69f07c145561a386cb22aa3dfab69c31707c15b461a48d949d53188c754862898eb31d477356cf92ae0e5ab66c2bb07bd5b2e40a86391ba620ec6918f9b030a4ab484156c98f1610a44215277802649dab63d44508ba12c2b62c01501dd5b0e2d985da9c5307ec71456c183a60352b5fc1411dd55af61f5847ead772ca41a48b16ad73025c04986a4ad6f2c3c8fc8b10ad6b0e8457956b3883208ec1ac837ea42b1dfc90a56b1810a1512b57c89b1a895ab659486a9162d5aae1d381e709695aa65968cbf16794f761ac93dd00d55a9e4c8969cad4b033c08b56a3a38e058c9429662ac970d84b25419d8892067274ec057175e265c74e56a18f3e140c3934e9d971a168474e569f88ba117c8e3569d971a16840e586a0ad37024c04a8482ad33003c8e4569790062102b4ac98f0b415a4e335866d171a4e8c5d7425584aa1e847685691940632b49d1568f995a4c82b46c037006a1cb25f6c32b17d95a2e2ac8822a2cf2ebc207916717193e361708f8c833b4e8c0ce5657903a595ab44d2e9104d5a1e270877d0df15a162be88d6ad07226cb40c1e7187959fe1ff8480acfb223c421567b835e06040f4567984ae30eab3bc62f266959d61138f029c4b2c6c59e8e2516d159ce3ca8b2cace3038c841566f81121a0c76d566d8f0618cc8cc4b838bf62e0ab35c6d50e4d2e0e2d98b82ac9f16cc075964eacd30fdc1a483cc99bb095466e56678cf62142b32c41305ca0f7ab00d60116f1598ea0b8dd4acc3095c1cb565f8a8a4e22b20c15d086d3fb67f68ddeaa0f5904a83565d916a4ae29e9c68927a5596e3d487ccacb3107c5da565786be0f9c19081630021) (ReplayFast.packedGroup 6 0x4f0e30293c2a1bb45041628c990dd25f8cbf38b2d14c22a745a58b6116362dd433390dcafcf0b148a097e32fce2ca459997e98cce30cabf3cc99058a4504bf1931f00e65f9644b8cb706820ea47f087d90fb65eac31186271b563ed47cf84b50e16061469b57e3912e1fb440c95fb2e9e202c9e9846507565cfc00993d10022003c95e918700355f8630197daafbf180c1d28810afbb086477e42c5858a3264be18432afb70eb44084433912a17fc2d8880910221b1435e87d9278e078caaf8bff1a6e0dce17387d0858b0dcc5988b7316820b145bd94dd2af647e451388b51ac217a4280850315b22a94534834f1e790b162198373193220645f787ab0f520b14735443386e62d3c5a08b65154a29a45988c990dd22c7c1a4843316f6537486c91f888670dcc5a08b6510322c7c5a78fbb10fa57ec21c8ed50c0a2bd21b9c43306e65ee2becd0bf1449574e4638ddea8d30d24ae7913f14321994a34443399320dccbea95d308662ca4493cb330cce2c8c55c8a49206a289c5128a2b1bea358465689c30b8217a44138f610aaa140c2019400886732641b997d52ba65f6430283a5101e1f643ed87dd0fae502c21981412fb62ce45b38b0307e23f6449395d0afb75f6cbebd7d7197d10ce2198626afb72d0c7ca8d84afb30dccbe997d916722d9c3699634afb35f4cbeb8cbf16861b4c3338e40afaf0d3c46355d3964a2d1c59a8b510882345451388b52fae18141d2880f0fb21f74a0595d2afaf5f2c59257d5a282231cae757d395da2b9cbdf8af6a3bf2d1c59a8b5116262ba422091df22363452be8c3a51a3538ce71995ceaf9f10ec57357cd875a346abe5d5a52f910dce40c8c9917de3eec43e87ab0f521814afd843906e62c945948b2327e62b941628ed5161d0dce40c887d2bf610e43f68c9910162fbc3d487ab08d606e4be497cb058b206443e95fb0fda202c5f787a90f563a9c13583730fca1fa42dd85b9010208e45ff82c5042d0dce0dc95490c4e18b42af85450dbe1fac1b9870eaf9755441d797690fca16ec2dc808104661c34387877109b638cc41557698c4e18b42af8545217a5da2be4cb47166a415c57457c799ce39ea8fbc89923ed55ce44a85ff102255cc9e357c38fda21fe43f9298958f22643018ac6af770fc441297a5943222d473d4d6d89f616742924c999ada22548fb8c98a19343244a7575da1c2256a64ccd6d2eba5e9464c9573912a16c461e86bd026214bc29684c72ae5326664c93c7912a16c436286bd031a07a40448087278e39c264cc89510324b8c5f787ab08d606cc64c57a58bfe35b2baecd6d112a4adab9ac6cb12914fbe5988b1f16ca2d3c21d8be0886718b4843855f08664fbc32c51c9893e2b92769c60515e135b66b688190fda21f45f795fb27a61eac4058ed3073e0ea4bab846527a25d74007801327e600444a091c9150626da769cd6d103221f4afd87ed08724384b9a8b3116e62d041a787d512ae2f1cae88ed2ae6b35b440c887d0fda2fbc40587932f4a0e8cb9a57b5869e2524ae85735a1c25ed4596973516d15ed6870954f1432284c4528d95069e2bec708874d16555e96870954f2eff45046cf4e69869239a2a87c349227135b66b697a52f72543c5b28b5f16522d9c59c86cb2efe2c5cb5d97a79206121abbfc3a52c6a2bb2a87d77f2a1e01ccbdd979caa1f0eb4a87577f874a543a6b6cd6d16ce2d945b097a52efe328caa75635869e256c4a78702a73f2d0cb1a8b209f7f47e48738a249adb5e947df8b7316ea571c6b696a8a47b0bb40354fbfaf4a3efc5988b6d16f653745a086cb232b43ec8fc4fbfaf4a46549cf923d101e1814870954f1432284c50e8df51ac231744e18ca72efe41e4a698aa916662d0c5b78af72272138426f81d306aa0d5c4538fbf0d4a5e064c985a0a47b4e7c3ed87d70c4e050491e97b3166548f691e8a4915725ed291ed7812f860fc465f923d1fb15e968ca812b2f4a5e9abdbcddd15d95e9e8ca812b185e1f6c3eb86270c46225c40897a70c0a0d047da8dab096a12cc0c281b9086a01f4176829e8257225c618839f0fb61f5c40886270c465f1cbdb812aaf8f5ec4b8097b7a8d615842d6853f0f8e1f4418987b0af6302cc0c180ee82575c0409594ed037212ba8cad195112e5ee4bdb8b6516be5ec45944f038e9a3c0abe2c34517a60e02bddd39f14922ae45998b3116562c8c33393c92b9e212468a8a190f42112c6fa8d6124ea457c4cd85e8af6f465444b97bb2a1f4e7ca8797b6af77465444b97bb273e5edcbe283a5075a01cabe2d195112e421c40787db0fae2694be28073008e14bc29585a70f8a143c153801904915f163eb87dd0fb6421c219970106fe064432c856d0abe15949e0862d29da022404381af027a1ec43e5829706855eeebdd939eaf830d2424f5787963e5efc5885635893e2bda9cfd7c116494656b1a939f2f725e1cbdc97c52f8e2d945818b392df24654ae857c780e60e94a87539f90225ee49cf97c52f0f292455c8b2516662cc4595978716515f16bdc97c516ca5ec45af57c5af725eccbe090672f895ecebd98b7aaf8b5f14a6e95a795ea569c5a057c5af025efcbe1ca4d157a4f246c257c1969e2d4459a97bf8cce49829cfd7b9273e5ef4bddd7bb2f6f292455c97b6af7b2d7c5b38b0324b22ce2bddd7b90c0a543abdccb2d16e6)) (q (ReplayFast.packedGroup 6 0x490456f812b165e5b6c44985669b631d5447145678ace36c2b6dc34916ee0fdc5a68d951282226cb408ddd15e549060958b710da62b7cb6d812b165e2cfc5a6863307d60d244478d95128216c46ee92410d795b6e0958b710da65b6a47ac6010b6223d296ec8c525ba2eb2b6dc12b167e04acb6d8b76887f10fc77556db82562cbc1a48d95142632fa56fc12b16e21b4c0958b2f2fee2b7a693c5ad1a4d2b7e1b28adea7db00849f64e198e9a386282ec79d20b94a2636b9288ab33011cacc5621902e58820b6c01502d9214e1a38852a8071a5c1cc4839902e20e2418c831207910962129402ac9b2074b2654c9903a592a46cc34d11b1371e44794bf1f86515250bc893142e371c63c54018726041408194c89d931d3476451e9a16e47a28b3d69b22cd45de0109176a1a716148694e9da16e3a729f6d0b728014bc665393ec9c334bc470c55998bf65662ac6c7d92b19562e422958aac771d4472852fb812a4bea4cfc037133d588619a96daa85b2074b10416da85a05b2898c503226128ce9788a32865f0254197561188ba5842a75c3592c7551c637294ea90730d64a384831907220c2a07c069281d500e032940290c31d2c430528186b24a02b86d76d1d51591630d9644ac271174b094b93aa0a2e4a12ac74d04a9587e034961eac672074b19560380d2580a8acc5d922b155060e09540a9871b4ca6153fd80324ff29e6c89b2799399e1a38e66aa77221cb8646b78d0e1ada9eec81d27b94f4e40c93d2aa0f2064a834be9902e2fa2a81c78b2a05515ea9d9398a8570d6ca2b53df8b6e50aa8f7c7f127bd460e2d891ee893312648c15629877258a2b64c8912d915d3e442974eaedf1b84bb757658d025d92b61c6392d855dd640a9774acdb2054b3656858aa25a1239ac81d0e6936d640a8db4a8f30d6ca3c57fd81164f924b2c81712c9235e2a888d6a62f1fc498b4acb8dba2b2aa46c86729194f861ac93e0a68706bc9a1405985e20162bfbd7f5141e2ddabfac3492fe3367c3544d79874e35e2ab5c0d30b85557604980950909547e334942383961a7a56fd7f7102a04ac56f8a4915722cb45978b25150a2ca45918b0f0ff6280c5048a0119ee31b467c8bd718ba2e8c6ad8cd7166621dc8a08e2f1c4e508c5958783232620ec5da85c105da29caa11c6d30e964214a118c37118a3e8495dc79904ba346256fd7f72fea04ac56f8b3d16220d2436997f295bf04ac56f8b1b0da64504bf84adf95be1fec5008c5d25761104ab591f8a57704ac1a490b52a3e1b248708877243d2b7e0958b710da62c741a496d112820fac1b58f911c5e032caae821915aa2a8426d8adf25762daabfac12b2fe95fde09597f7165e2cc45918e03161d5fde09597f6aff7367cae757f7afee2c6cbead7d5163d5dfebbf95ceaff3450448157f786925fdc8e6951d16e55fde1a48b7116ee231c3544caf963e32bc3fd57f5969a2c4ca739718afe742d459f57f1a16a2c72bf7cb1715c603fc5be57ed966a39ec57457eb96662bdc5a1834f2fcf252473d57e3965a5fa45944cc797a65c025f0ca271bea5f12314caf716422f845a1412b8256283cbcf8889102a331c3198e9b10763ef43148d22af2b222440a91930f0620ecbf18bb49e7714743e84cc78256283cbcf8889198e3cec30288090fb2487c833979521c24504bd68a4915722cb45428b231666199c2238f34af5b419c0395795af5a2d8279dc12b2f3e45046638a0f1112205479d96292f2a464c3c1921f10761f645da88092fc70ba417687d10a3a1c4abcad79f11125f8cbca8072afc7222440a883b1faa20fc69187890fb616e40c2880b09f2189476d8dab0b1e161c9e28528af2b438450788150c7e2ed4691833d107a1f241f487932f2a2c5c5718b11223e2c82bcad79521ae212a79dcb2916462ccc57286671e75570e5a38b3516262ba48d8d15d19ce3e2a663c12b198e21d440a95fb063e283c23591b1036618cc5298e8aaa8f0dacb688940a36304ac507979f0fda21d44048cc7102a57ec18f84390fea182423581970372551c3f286052361487e40a97750f06251a8d8d14127d643848d38b2516522c8c5878ed515c9469e8d38ae7162225247c551a7a3623034811921f07d6570c5778aad25265b44481899912d625044ae908525d646b48d38eeaaed323e40a655c387d6214aaa3c81527a63f5431697690c7a18fcae185451a46006426b95471d055f0645e8f9c858b0b145a857a39e1a08fc15382a3066a09b29abd5d116153116ae88b02858b2d0c5908b7b16665f0457b412b858a31141cf9305025540362b0870a9e1b08e49ab409f89f6027a64cc23f28161c3c2748f0c825732641628c45073e5214618812b0fb25e8c69b900ca90b1fb4440880aa633483457850ddafd22bb2622c2c521ba2b1c6228b31169e2c7c57a80ff2fc62dec7ce8c05129d3116be18ac722824c246228ab9165a2c945428b0f15ca42fc06880ff11e2253c4d381192632499c9d58edf1f42095ca424c45958e5f0c98491412fce311458d8af107ee11444294c45958e5f0c98497e722825fac5718451217e3112bf5c3f7158e114442990bf129e17fc9f392a515c15f9e8a08b4b16265df45748f8b217e253a984d14116662d44590930915ed437686e82c52fc62deca6e957f263e5452bf1c8970fda2064afd93d32ead) (q (ReplayFast.packedGroup 6 0x3e6472085eb09f62bcc07a8047206614a40e2859d0d3936462398b2f1b222cfc5bc94d116e244c48fc8a27116a35842f4850108822dc456a8a652801514e11f8f0d27a936462398b710da611cc2b38b1d1b2243ec5bb53d5854e0a8c187826ca32b074c73d8e571e3143ee40c8877297e2ed4a298e8a9b2311cc5978b3f2f5e32fa493c1d303a20352239c5670256196c49384730d921f4cbd69195073e43ec5a58b73290a2dd49ea8c6d195a4b242e088231b222da29eaca252b3d43ee49385670da611ca637c6d3163511ce095865b08e631bc5ba8b2d21f6567a637c8190d121a2cbca809c88e74654ad3979f025611cc5948b31166631bc5928c310fb23e5466b507f8a3a1c2a637cb33164a2ca4598913115722924542865b16564f2498f8e651f9a5f8c57287a111aa2bec07f8e7f04ae1d3463789a70a024f52239d79f0256196cbd9960d2e6e04acad38dc508e61a4c2cc858b0b2a225c1cf865b18625f8c7f587c70fba0cfc98f934d20fe15ac1f4978f00d55cdeb0688972b4e5e7c1cf812b038206d425783e90256196cb9b97b39c825e1e98f8af4ae6f04ac32d931f20ff41fc7208aeca0ff209c50c8a13143a37d46b08c5d1386170c2f590ff0d3e044483f560dab4e2d44095865b2efa21345138d61263e36a2ad3c39f290946560958b0f232a5f8c039519590321a24345979523a9249e2b3892716362d2c5b08b3d165a04ac32d979f16e65ee465f87ed10fa286450e8a1f1d4e37d46b089c311762c1c21d85c30bd21a6c5f692ed0aea4fb2493c6d3124d3efe36b86d50d960fc44138a19143a37d46b089c30b82329c2e192290bd61a6c05192ed2155249e095865b0ace249c5968b3d1f7e46545ba4fbf96962d8459e8b2d0256196c3f68b1b1d86469c5788b7310ea35ba493c5671f7e2c3c5928b29164604ac32d979f16623ad4572976d124d52365138d6116f950061a794009f7f159c7df533f934e4a8e6368cad12b63b34be251a7997e286450e8df51ac2240c4e18ca70b82170c914811506ae0d54907869f175a074c8a7c8e501a9409ea8f899a9f7f04ac32d8fbf204e5e7c59097f92d6d409e8d3865b25460e948138605101e1f6499f8b7b1682453c585533fac5252341a789031b2a2864513899910462134a698771267e2dbaa46c6e906165eca951d2a32b4e2dea951ce412fa5469e5909787162d3efe095865b0fda2064344868b1f7e5e7c5228ab515024754b6d843922823cd27dfcfbf025621f43f68ea70cb65db48d38b4116162bd495195d0a34f2064344868b10fa1fb4422865b234e5b6cb06800f00225d7c4c4802f12d25cda8d3d48d08d60c448ab87710f913efebbf8b1e8acf231c5b886d30acd38ce5b18b2f1c662dda2b3c8c7165e5fdc4638b2f0ace2dc459f834915422b54532865b08763cd2463c567118e469c7df86d316593efe33f98011f7d60261d48810acd317fcade4fbf9f7e1a0432d86d316ea2cf45b995c724de213451289350ec259a2ae4c5ff112a20442d88da30fa21c3400882e7052a090a390c72125a5469e2b388c70d0219fc341865b234e4fccc0095c8b00f289cc01c3471205572659983652b922054319888b107620fc17884310316222c92a57f9aff2289aae4cb231662368c3b88b9514263174ae451a7918e469c5079802ab7b56f44045805875e2042c01c88b102a18cc41f836510760bc4218818b24ab17fc92a51a78ace231c341867f0d02196c8d39801a63e5ffe2ff85b127ce5e860249364ab7b033440851a786920d948d38d9512b6284c51297072b7a1dc46d1c8950b62368a862cddd15dd231e2b388c71f7e1b4c5a58b2d0cb60d945b990c52ffe5e848139318afff2dcc5a587ed1102356498c50c596e62d845968a61167a377c50c913f1c6637d46b090c50bd15f8e44b83a906823fac34981c120815eb66da90e09c670d94ae78e33227e28640128df51ac2267c2f44fbfa64e438276ac09b257a127c73548c78ace196c4638a9d16c22d2c5308b2d06923b547df8b7521ce240c48289bf144a286463b956b141e47a45b94fbf8d121a2c04e88192f2a3b56596865b167a3b547df8b749dab1a2c344809d167a2d8440c87ed16965b6c21c8ed52eda2bc2463c567118e196cbd68b251ce64c7c57257ada63e283c32d97ad2fc55fd66f98af6afd7328c78e57e386925fd45348ad9154a2decabf8f34af5b196c40c86890d165e5472092bcaf2b1fb423196da9df3003c0098ef8adb721f48b8c7ab10d5409e302804721421a4c0df81b5204d3be6008801a918f159c4638ef9164a2ca4591917116660d948a097e2a2e32cc43f686890d164fcc52d84391daa5db45724ef98ace231c32d83651df201cc8b891a72b87222483351a796823efc5bd517186925fac86b90349df3159cae188c70fda2064344868b10fa45c49938fbb0c0a3be28b8c5672b865db432d91711c822b9a8b8c3eb069218248b896d12db545c61f5834906ca5b444b5894122d23774be791a69df30d245b28b4115ea39ac1f591710f563be2ae1c8c7169e5ffcbd695c2a64f2224bca9327243d5eb644483652f595ffebb695c2af6f2224830576d8c0a3eeaae1c3652b4a570a463c8c71646574e1a395d2adb72504bdb48c78692231c1b295cea48314047cc456782562dc4369856695bf4eac39185ec8acf) (ReplayFast.packedGroup 6 0x5d324d9c6e10dbe1b2443e86e913ea26ec4d980ff1d6a095c32d8bef2bf61e4c21c8397129e31b472385c10ee229caab6c6e104821c141a196fb0b5a1f429eec359103a1facbba85b92caa5bec035854504720044aac815d0d16189282dc0c32fa2042a4e2c7f508e603e43c68359103a577c82d93dd0fca1b7c37089c502ca5e6c94287870482421c20c95412ada515a4e2c6e10dbe27bc4e289f513f25eae3338eb4af370d6440e963d02ca4204a75837901854f761ac881d2eea5e6c00c823917fe019caac841b02ba4f7478782bf08e202242a294f2af375dd4b2a96faaeeb01941208bfeadf74d6440e806b02ba53aa82dd5df01f21fd4239881d1e1a5bec03496550fca1b7c82d84f30b5a08fc9a6907b2c7a00fab7dc35926b24d6c1c082412f6253aab2ac7851fb5577e3fa847301f235243c28fdb0fb25f42ae9d2a314494c9e2d68528a0b74d6c754c78520b535261d289e297730e8ca0549e386b24d649ad838104820394035478d86b22074754841d2eea1e34419863f176a5954aea85bb02ca1cd44ff82bb2ad21c4a3c6c41d103a259465c878d0f1e05749ee89ff25020afc23881c101123b6a07cc0f90fea11cc5dc979b1636278cbba8b731a922cf24f1cb61167a2dd4993946116e503e63fa8473103a03e43c989e30f2a2d9c3f695f910fa2fbc9e9868b24ed278e3fa847301f2278c4d087951685278e3fa8473177203e499389e32bbe574cbe955df8fda1e4c40e95f910fa2fbc9e9868b1cd5278ebcd8bb901f2278caef8b211a9310041a38ddf143237d44a285c11dfa136c6a455dfa8c246824f1cbb901f24c9c8fe8b7a81f31fd423989e3144e03e459c8e65168626863f6881d2bf221f49e995df01361a2c43640f993c6289c07c87f508e620746ba8b670fda603a126d285058503e612680f90fda6032126c9e3144e09344d053639bbe2dea07cc0f90fea11ccbe980f913c6289c4d0ccd7164122ce200870d0e16136c10c89a10b8103e607c979b0fea11cc126966b3016074c06880ff1e325ce44778ba31ab622cc2f6424d93c6289c50c93631bbe09329b1d327177122ce38e85e7275503e6bcd8bb913c6289c50c87f508e603e4b3593631346322cbe687d9264e09342008b9511663bf29b1c7f508e62ee4bcd89e31432289cbfc80f8849b2deca6e936281f309bcbd597ad01a2074cb7d89991346303c6ad88f7191644a491491b9049a047407c8045117e2eb436b834b0e5207d464e57ad99ae2bdab7dd6fb264e335c5bd57abaeea5eac4d188f71bbe5eb2bd5cdf3301559ae3f697cca2531404b354d49843244a438749e39ac237d4bcd8bb90fea11ccbfb97ab162e2c849938b7d163e03d473285c31f2a03143f287e70dbe1b846a489e2b01f57e443e93d32f7249dac06c87d10165db41d7580b8fda2074afc887d27a65ee495e57d38fda2074be958018886266a390c3470e425002bfcc5c109b65f343029067008e1f6429787bf0e155bee6f996fb15ed5fde3fa8473103a1fb4bd597d3abf221f49e991d52f731a2cbd9c46910d95ebe1a38ddcaf5b2bd4068971aaf571b4cc01579b8fea11cc5dc979b169544268848b94aeeb21d48c9d1932eea5102bcdcb13166a5e3c7f98b47264e2d3cbc796fb16a15e3e40e87ed2bf221f49e995a91df21a2cafd41cf839e1a7ab9cc24d248617aab2cc81d1076596441e56fb9bbe328c73255eb88ce53dc23480132f35577e2338469013556a623396fa97731fd4239881d17722224b9c93389dab0d8467f92851e86030a5dcced517722ad45228b1b16262c5c58c8b1f16424f24af54bb99daa2ee45b68b730d9656a45bd4bb9af1e3b54bd58bb916762d7ca678d9d1bbe2bbc50c8a1d1bea35844e185c10bd21a6c26d86051ad92ee6aef8b61167a377c50c8a131bea49d462e8cd122be34542248bb8abbf1b2caef94011671577e33395deaf1f3b54bd58b4b2f1e2d22bd5cb7516862dbc3659400ae6f5bdc1b454019bbe600c50c4ed58fea11cc40e87ed2bf221f49e994010d16475477c83472eda3b52a00c87d2bf257ec23491d5280239aaaefd5df08025cdc66a578f968e2cd47f984011cca5cde6518e4eabbf577c59c573396f641e4b06c3472271577e5268abd2bbd2ee63338ddf143228746fa8d61138642142e08ca7245242dc5dc96a6ab532dcc5a08a69154a2b64a6e8447068e3cd29f2c81d010e058c313862d0abe281484383e527ca1512a30d4611ad1500643e95f92bf653dc23490e1001e004c1a39733136d364608295a8825704ac6c8867f300136466c89401161d36466c89401825619fc822c8950bfe16c4408934f26c938b62ff880e9b232c6c3698b1102561a0459084410cb65de4bfc885088e711cc5b886d308e636445bc8b2f29a20c2a6c8cd9108e6159c58e8b710da638b27c9cc6d1f2538b65a68b2f208a0d3ca9684db165e0d3c4ad894f16e245c43ec87dd0e1e1c2c11f82410f0a2c24a5d82571c5941165b88a0f069e2dac3658819169a2ddc4ad8d95129e27244cc85c3018a22148b887db0fba411458482571c5a2c243ee8b6b073a0e0c10c8f02a08b2d345b1834f1b2a26642e180c507360d04aa694012f5616b432d9044a2e3221440c960d27a63e8cbb89170ac1b2064442886d27a65dc2a00c34f1b2a26642e180c52a5a136c4ad89bf134e))))) (q (q (q (ReplayFast.packedGroup 6 0x2dbca6785e8a3ef1d14641873ea01b164c2c7873e9a73189476d855d2019231e09597c301f1124644a97e08867163c292429b86be2074b2b83df07ce0ba4b20412b81f21fd414d88c702550a6e07c85ff05364c6c98f85b1073e5ffc33f91f7092210ca5ddc8990bfe602456397a08b7b207469c44338bfe226440487dd0fb2602440e96dd288a607c1ef815d14d601acb32870c853703e42ff88950b622044219829b208a5f7c33f93c6886716f434181b30d890a6e07c85ff112a20243ee87d910224cf42d8881d086655cc33f868326ca60e4833829b17761f3c3e883191b023fe41ef4433912a2074219867f0d0657243c38d372abe057492a818b07c116f62de981908e160e6c02813124aa18c430e9350b06f0b9439a58358e1a1c2c11c824109e65beac19c6d30ed560c636f86e1010560be73f8ae6b05b1b7c370808497273ebc5c984e9010934e61b08d38b05716a433f87cf067e1254aaf86c2b0530aa41905827a6b20f6402c85610c49405680a884cb04b111caf1582386860b7c17483deb0430bbc1245649903a5934b248626b03f1f6c40e93510c4d60761728ff907c9606e0668b20b0330c443e7581796a22c846428af6ac9b4e6415f82bb2c9a020a5ddc09b1cd63be4a4792bd17764752198c3312d8d6056c08870b0ac201aac09c02b0901604638782ef0e15603e1a38c24b01b09041c2580b88c221b2bfcc07327e553565b98b0b04ae5352bfbca5d15322b345d857ef875230babf4c26d0549157e40e8089010e058c04096330586157cb0e4831911a20c29abcb7b26ae5f9645e9034afa75aa45b94c459652311459c56ffadbe074cb7f535796624d5c5a057b98dc238fab69d6d307c939265b98b1f1682392458557ad8fa21f1c1898342af371b7c370801aacb32224b2c93392f2b18fc691562b9bca58aabc7caef2ba62c629cfd39f1641589e66a95e91099584e18a831b07bd574e1a3849eab6b03d4ac2c3931f3a5642314cb33251e2d443148b669bbb2ca45a38b3915da2c5c1f58ddc81e706440794f4d8c5a3d34313539f868e4e7a454c8a9157d55b63518d0d19a949ae31f8bb51972234a7fcc2f1086d30965c48826934348ec6f940f9984a03e41cf87f508e60d642088381103a225cb098ff9134241241f2931f2f6141267fe8f8c984b03e444b87f508e6207461289a101f2283c870904916362da45b987732c19412607c8a0f13421fd4239904908b62d1c5a48aff16a2589c3a69584a0934384ab68b1714b22b245af8b6716ca1e541a390bf11c61f546ca894f134e1d546458999263e2fdcada8aed0aa203fc73f8ddd178e412493385ed080e49aaab6d0e12ada574c59083471b2a266498f97f4aba74c7cbc787952ba55e3e55a8a8116425fbc4d38d6118da32b497855d3b00e3992ab6cb1f29ba4d7698f8e7315e920c641880989c8f2c3472a8af6934303e43fa8473103a26847fc8411073e08e41208c31112e52143ec961329d65bec0b287851b9a1c2c3e384ed010a1ec26dac667109a2edc2e149a181f21fd4239881d112e2684612c7ed08c25e3cbca97d3290a4f4c4368e190756196c73992bc934303e46da8e4713422d2c5a38b1316a20d1cbf449a193422d8458b9409068e42fc4a793ab01fe4c7c57649a18dd230944d08a61153a2b4458d8b7529b60d1c86c8e651f9a1e6c3ce905d11aa28646fa890322e6457c91949a1984a4c7c9ae8b2115c6199c07f89a0a6bb0d1c9ae86c91b2a26646f990dd15ed4d761a38f931f2a253c4d3935d0cce2c34a658af6a6bb335c87f4e4781f236d4bf1931f2fc930965b98b1f29ba0d1c3698905120e39fcbc349a1a6ba33523c6c3ab1a351a46316815d0cb114f66fa89030b820d4c1a8869081f31fd4239878d184a03e45a4978f2bba2d4207ccc2501f25e7c3c690e10fea11cc29e87ed2bf221f44d093d31c32003c0088e6b013a004cb91969924ee26244b487730e9a095cab68de49c332074bdc453d984a1e3407c979f0fea11cc1ac86091c8e14f459e8b692ba62dd229ece4721c25ef429e83a51fe61dcc89c88231432284c4e68df51ac231742e090850b8648a426f80a719ae2b745868af7019e3862723cb7b23fa391a7f9cb3b16de533c75a8aee984b1e3407c979f2bbe30945a58b4716922d447f98b4f0cce3c12aefc7ed10fa3a9a612c78d01f25e7c6128b3d16d22dd45b995d3a9b64fde3b993ba984b03e4bcf83a30f1a1fd423983590c1214f459c8b5f16ce2d9422387950e331dccb28453da1c2574c9fb95df22724a8c41189a7137e289450c8a1b245227346fa8755194e42142e085c309be0314053838304321bec38c8b4315ba547c1a888a7131614f45fb87970f32235229ec53d2d0a3092aefcb4114d22deca6e8aa51ad247f48988c33144e28946fa8d6113ce42142f487690a0214f4610898aa7ef574c3b98b4114d22deca6e8ad9154a35a461987770eea289c5128a2b1ac2270c2f4920f27ed1c667ac87191cc9574e8708b5f16de2db4bbb95d31cc955b650c8a1d227222944e1835306a2530c813872ca7bb0d4c4534e4796e62d045b68b7b13ae2c2a539c0db020e030a4e2cb4303a62bda4d9cf8d048a0bb439a478d8fea11cc07c881d0c121e344e287ed2f1e57e443e89a127a635bc753980b27ba1b7c370956d1376003c4d949bb8d16) (ReplayFast.packedGroup 6 0xe28d1c1ed031206342ef510baebe4fca34cc3f11c86287c88588bb004255748d18481201653a453c869928d160e62d99838b07f03742f0583d8bfa60ee1d2880eb07356242ef5827995a2a9abddcb292f762bb2c0cc0ff19cd5ffe2fc8c6aaf8f5f1c7d65743a282286450f894511765d0c80551b196622d045b28af523622c7a885d1411432287c4a288bb2216402abfac3a32d65339e1c98ce729215f8e5e38ce723455f865af8aef232a2caaaebd5d716595d0e2008368ae674ad41f1547d88c65122076d1d301d94f961ae8bf8a5c7403426791f6a53b51f453d4f25918e1fbc40e832b2e660224345846902c6386494e92e310ea592c4dd835f07c24f9420d96dd2fbd26ee0b184690d16021c044881d137609342dc83590c4e4f948438f24ae670cac46387ef10fa57e49e996eb8f46507229fc53f16315b761d29208acbf1ebc04196598a122ff2ab9d6e103d9321623391ee93f31eb4286873e86572074463832b190a1b8c37289f902c60704b0b49f9918e3214372832b0fde55cc4fc97ef0d263714134942093f355ccb2c88c7190a1b943f3832b0cb620744fc81651b8a38fa502c48d140a597a4fcc6dd0dca1b8c4f789b713f24fdc4fb5573918e4cc63f792a89e132ed45024e3f88e20932642c32b0cb6207446387ef17ea596444b938318623c2434181c11c7e1fa49fa880b19fe55cc1d583e90f26605c76a8c849c7f231c40e8bf51e12021c195868302c60704bf193310fde38fcb0b4c85990a2d3ab0bc08701020d8412653318fde0064998523b9b960042784cbf5118e225c3f7832b27061a4c9c18f09002248ea784c7a7067236f482186b12d8d3b5678488489ac73e341f24bf58656196c40e88c70fde59649c18ed506be372c008868302c6070467f83e72ae60fa4154820d0f261d1427d96dd26b25954b0b8d6317ea2deab6ed61716a22dec8758f932c67269c2f456179092289465688270d4d4ff62238b409dab231c40e87ef27ea5904b2c832b27fa021c34181631daa5e84b0b84cf20ea421c50282c32585585e40e88c706564ff40438163038259643f793f52c823b5434193830cb61cfc3a296dd0f26092c134862b22965f848758849144e289445a8cad2c562c7c6b88b40a7fb1fbc9c18bf127fa5e840078fb90b794ff63f7938300261a4c3d390c5112a1aac3e753838b2a166439f4ed5837e070476a424d849a0f9a91dc6832c2e436600797a0a18b0c4c18787408d571aac35788089f730c5418c87408657231c3f792a906553b6e58c8a119f162bba497cb211f162bda2afd7f516a114fe5a495f1218913f61a3923a893b22646a1432b903a231cb2c832b0fca1b942af816527320f5c3169087011614fcba143d7903a059450893988657231c3f790d91b960cac04493828657231c3f790d91b960d7cb2c849d087220741dc8bf108be058c9fe84fd09f624bc6018edb07ae4d6420c98270a9a16b41a1832b1bff1cec3e5432b87d20d940f987ef0e821e4c10b8377065648245a88b7b16de2bdc36680ff254637fa76dc35f002a20741f282072baa019caac8eda98072074b2a8d39047219640c89542925f00541d182311f7113f61b2835f03e60ee43f7873f13fa1d143c98205041a0f941f49359083615345ff832b16a229b45548b4316f62dbc83c88250d9a2fd450c8a1f0a7a22ec4978c0308fd0cae4258a27144a28ac5168d61195a270c45d882729ba2d945348ad9154a2c2c5a0805d241e17a423f810306520cac8b388c509fa2eb29fed0d9093a59641af88c70fde2fc422f81631b9610e440e93e507ca0aa415e8207041a1d143a084fb0f264ff41a1963321d6212c5128cad21d658ac35356338e1a1eccb1953fd8fde1d043c9874509f64ff48758d6310961a9c51287730d9a579a9fec7ef0e821d146dc870d0a2a1edc15053e5940a3b6c246c0670919358e59d8d6316bd4366463881d0fde4fd486c87a5201a1cfc316850d2dd54366b2c849d118e1fbc5f8845f02c610e440e964127ca5524316834506c20204267873f27fa1d143c997e121b243ae5908b6f0d9a5cca86cc84b21d64362bf0c7ef1b721c2c14587b310155d0e32c82c303261cd2b73c2bd07c92846ba18a10ac671fbc405880921c60ebc4fe82630466146c15053e5903a231cb2093e4a7eb16e42dd97a097e347dc03e8bf10e811276b2c94c9118e1fbc2af8d9309394e0e3d2808e8d4f53745b28b410d4e17a22afc6e30dca1b744f789f5007a00fc4fb89b70cce4e0c329449dacb25324463881d0fde58cc44b855f06be372c008816307c2202c1d5849d27e9157eb2c94c9118e1fbcbd085b92dce421c2af850923ed58ceb2c94c9118e20743f7963306be372c0088163250a0f841f382072fc2019c0c98edaafc310dc7dc83a52fbf04240f881c29f73346c7dc5633acb25324463881d0fde5e842dc96e72dba133cb19862d0f4e05743a08659061e15b42b287caaf4300f401f8744adcf2074311862702c647dc267803eadbb596484388c7103a1fbc3a2873f007a1e9c64185b90586058cb208a0507c5595e1af94d8972314345c8564186b22fe2642d4dd15ea321458f562f911a026286ccb4916be533c52e8a9916324364b174ff39fe62d7aaf8c3471631572628493fcaae720743a08267041a57c4a0e4d6396de199c6b196e6a78f)) (q (ReplayFast.packedGroup 6 0x1f3c43587c90a3a1f743c89665307104a60768819255a050427380830f5613d426d946730ca04a45cf8dc91b37366c8d8cb2f16ee6164a4e4d9ba2ca1fec5018a0119ee32b45d18e25316e2efe3a59072973f206495691f30f561a2c34498650b6661dc0ae8ff9086e0ccc15fd09d0bbd04a60768819255a139c04194670252456483b8181053717ec62b8139262a011c1d841298bf61eac345868930ca519c40c846730ee057415f8ff9086e4a7c14d833304c21f2c1d8851f26dd03b634586890cb6519c0768fa32ebe49dc008803f28d2448429440ed8d1216cc40c812930624fa4694870f2caa60442fd87711a6e505c84191f3256a18ac2a2801904860cdc5cf888508c603b25cfd4170b66420c062946730ca2e7c8a098572e1e1fec82c8a0b2aa233c4bb34b9f866e47cc062946730ca16cc40c846730f60f8c1d98345062a46dcc2b41298f5616cc5cf863b282e0ccc5df888508c61f2402c84ad0962423409981290bc12efe2d98b9f0c322efc8709467282e61943448819311e366c58e8b2f16ee0d24bfd4d9b977e0ccc3d594fb1b360ecc3fd959d1406092c656954b2a9e10e48d854fba8521fe4a7e8a02a0f756641d881389b3745042fd85e1018a53ec6cd80470a5613ec83d9071312a0064125836305421fac4fd8865064153ee5b694fb30f9625663f8c5930e52efec468bbeb11f2e7ca0b83330c3218743d5986528ce16cc40c846705765914c4b83e306421f9c1a2989509b20fa402c824b09f61f2c28b85e1018a61f463f8b1d16ee6164549587d963230945b64c7f98b22dcc3b98c7eae6739ec579559d8ff6280c5008ba3195a553c736554b853e27ec1904d9bb0fa50a46cd4fc7a8521fe45018cf923a6379c7e3522f963a2ddcc2c962d068e2a4a8e9d5f12b3931fe82c8b72977f3c84835826701052e7e344865b30ca519c2d988190bb648bcc4790830bf6031495a81830c56151400c84d7099e2efc5cf8c7f110a0ce423191d298ff31fc58e8b2f16ee61647344c7fb13e31fc3a597e0977f20642d9862b0a62420c06285db0bf61eaca33986508ce5b4cb998bbf068a1f741548315110a552cc5d985930ad62ee3fd8a03141633e44f38cf12b3a5c6c3b9876c9def0bc41778ef6b173011c9b258b794222c62c34d8691661503602c940cb16b17ecc1f4e6d95ea39b458f588b87660a7a96fcb7316364b7c5964c7f98fe46565b18b2f167e46545794c7f8fee282c6788a011ab65d9cc458c7f305d62ce0238268b1631fc440c86232b2e564c7cf954908d621a4a83946b09260d741c057e1afc22ceac57c23d053d62b636e9810b157163c2678f4cb1532064b744d8f874e363ac44c0670a8202040b356e98b665ba4c44534784724d1ab66c4672d995d362fd80152e99629e40c846902c64a12c52cecf1681628e369972cb1431b749b443bb87762f1ac39d8731659627e58d8b3d18fe2cb245cc7fb03a622e450551b78ff6282c6788a0319f20a7c152821900820db48db8ae2ae6716f4b99589d93ce60cac4dd35930ed62661ac9644b12f1874a0b88192c366132b99c5b30bb6420c2fd91f32e6537263f8988d1b916256c468f20b127155434d58918d9a2db2ab8c69b16c936ee3648dbb21c12846ab88a10ac7732b4b1d4b9f8fe22e7ac47c06709e248bac46c6e30dca020a2eec0dd0bb948be2d985db245e420ac45cb1715c65c4458858898b66189c8f99082a4831b54920588784821e1c38956a3a8ce45c43ee88852e9e2064230886f0f525a8ab5ad7511cf65ad45845885867a08ec15358838c6e505c31d85b32a9e209cbba82410dc21b7c1f48ef72f25273e2ce89cea17b05941eb90bd0c5a161c3e582df05d21cd2c30cde516d156ee44298650b662064313886f0f525d1cb9d90830bb6055c8f9812f2b7545965a08b1f166210ecc3091650ff561f667c8cad228247acc3e963ab1031b8411b870ca137004484d809ab0ff2804725541981d20e1a5f1ce4b17c65062c3ec7732b3961ee344881902ba063c31596d32ebe1512c3cc33d054e0bbc3e5587786be004415f94f707bd61d61d0940ab0e72c6c1fb8b72ab7712bcadd84b2b0e32db458f92c5161561be0b08f4ca93b527459f58498fe20224c24586d867612ac14582f2b0d71b8c3728080b0d339ec5a05867910a51f2a7eccf9195a553ca7e8b6cac775c1c5918b2b15f658ec587586590ee5b2ac31cfb316714de69bc8b28b0c32cc47758b40b0bf3794a7d585d904e2db47e3cb1f2af23f1a5c8c6e31722004ac26c467309a020ac2dc6dd09de5ee4c2d87eab06f02140b2862d0b0e163c3298269067a1f2c178983693f31fc437189f8aa0f1fc4a83585b86c25e82a83d00d0dca541a75fc1db1d7d61665b5877316ed56765b694fb2b39615e5bb8b1d2c5a2a4ac2ac2652955426e73591d50802426ac29c3fd115d5c0e50f89452e8622ecb818b22b0a314242925019a78215147a680672031613e132865297132e2458b584d86c25912c25c3592a86106417083e4b093206443981b91e9a18b42678bfcb08f1fb4c22c87d1015610e5918b4115ce609cb8358418f462fbaba6c5b3002e0d840b2974d02164e642ea80c2b01f11a40b197dead87468c9b754c98b665b0c2ed94952c8a5322bafc6890d16004aa74c401301d2e262008b95068e2e22a34c00f0026) (q (ReplayFast.packedGroup 6 0x617c1ef8439299937262d3833d30f21f2c28d8ff905de0b942cd829f0c4258fcb6a803c98ff2ddc59f8af303a60d1cc0c4bfd96ee3e5c59f4433817202ec2d988190bf610cc31b8c6917fa058c2348c130c5a4d4443698ab0f721492634c3d702ca03b43164bfd81762064a3380b90bf610cc31d986517f9304e40c816308d24d444394bfd8bf607b434c85a70a5e149402384fb0a162ff41d880c5021a04e25fed0e1245e1fec5018cad19f2474ca148de5163e2dccabc8c1316151a66009909a886716cc31186272732058cb1f80ed0022151401f94690b5a31a2076c5a7086502e6a339865017616cc40c808b010e5d3c05f863b282e03b434c801701723d340a094ed10b22ff469b98ad0e26086411e91eb2b9e5c0c50c4bfd8dce46c242cc1ed0bf641ea34cc0ed017e18dc31d8087011602ec2d98819218e151426b981528ce1eac04580bf0c6e021c05d88190b6603b486385450c76059cc55848d2e9e619451185230dce393c5b18b2f16ee616459f843b0d311b9e3fd8a03140232b45d196df2a9e61a2291c5fb24c512363f88bfc81db02fca0b83330c7602ecba787ab28ce61942d98819190a119c15d887306421f643ee824b30225b341f480592c721f2c2ce80ed0766532429182a702462d8c58e8b7730b22cfc57981d32211048e3fd9429140632b4c2e40ed8bf61784062922f0ff63f1c501804719f214ac8e984fb18fd02fec5480bb90321a2434580ed001e1eac246914b01760d740718123282e02fc199940d110a1f2205fd46701da1a24345800f091a20643d5914b0176048c6e484f50cb6619405f8e4e824713c495693893072056c03583331dee427205fc0ed0176038c1ae946730ca123427a86890d16003c3d5865b0b665b5ca0b8dc9066650343e5859d1e0102ee24686890d1603b400787ab0b66206405f863b282e18742ec83330176221423187c910d601643ee84b1095a030c091908c8177519c07686890d16003c24680bf002a005cc2684f50cb6619405d8e4e86f30b943e540bb817e18ec94f986501da0054344868b001e005cc269417066612342ec85d309ea1eac32d94670b6620641bc86e720f603d405d87eb10b21f3c2ce913f163a2cbc5bb8b3f08763df21bccee106f22c2458e8b2f16d657645bb4ee186660994770865305de41de28887ca9dc309942eec04705410de619987fb140646dca7e859d04ca011c3e582ef054102fe246914b09e21a2434580ed001e1eac40c92ad06f2056c0358333017e22143e7851d307102fe344868b01da003c24684f110324ab40ad806b066602fc0a0837928ce619427a914b0f56196c2d993df307236ec28e909d0f9e1dc4172885b10b20c8477082653086177458e8b2f16ee10eca4f45dd8ff661c4b1d8a02891b03b424685dd06ba59c40719417281a55422eed46701da1234344868b001e1eac00b80150cb661942ee863b282e613469b83330f961f242ce9077110a44fe3fd8a03141632b44e195cf2ae117763d58017002a16cc40c837921060384ac48d370a8a1c4c03485ad28ee090a246c0ed0b6612341ae967101c62e0c30e908101851236344868b01da003c3d585b3091a18eca0b83330bba221423187c900b212c4c5a908ca0ef2d8c58e8b2f227e2dda62bc94f2755288ea7e94fb129e2cbc59f975116111776344868b01da003c2468015002e613432d986528ce16ccc5a8e4e891b1a2434580ed001e1eac00b85b310320de424688850672410c2a296f2891b1a24076868b001e0de4a3385b301da1774c328819210603145114379802e619440c816527120d8423383e10a8a16b42b09577091903b6345868930ca519c1bc84db09ea139c0768fa300f639ac008950b2e4600fc3a5949d013903b61bc84f109ce13d4076868b0d12196cc32946710321eac041835b3136456483b863b282e0ccc11a940d2a621f2c94f8c570a3e4c54727507790321a2434584f109ce020cc4d915906b6452c27a986528ce16cc95696d720ee4764c1c95871b020e0428e82312aee0eda1bcc0ed0d161a24b2783792ebe01ec008803f28d2527429485ad00d6621caa5555184821c4aaa5c6890d160274c328e6b28ce3e8c6299722a93b1e8c329437981da593c1bc983126df34dc694437981da593c3458b8303d6519c32d986506f2505c1998dc91c9e2214231842309613c068db87fb16c62ddc34d8f012a9d46de5018a0b195a270caa795709c9f393c8cacb2f16ee2cfc57997a52a9d393e3fd8a03195a5b7caa798a516c93726233989886f303b4b27868b170607ac8418dc9110a0ce423184b306f212c26e4c0ed173f420c5c1946730ca04a2511d589077f14c41ddd7e1232a1fec5018a01141632b44f38ba319e25c6cbb387730d9a393c721876d15ce0efc1dd4129818a04a414dcb6316d62ddc59f8af32e22379c47841298ff6280c5058cf12e3a379cb8d40ed8d161a24c32946701da136c27a81291f4639aca8597230e965bac04e412981da139c27a946730ca20643d58083025218eca0b861d0bb20ccc15c8b9f0536619c44284632bee43843e487711b922c745978b6b16ee2c245118b709b9350a43fc8df730e10a6e94f829b07660984a7e894f14061fec5979733167d09861998261045e0a7a5cfc4672c3504a63d580ed229613c427a9865103204a4442833908c6) (ReplayFast.packedGroup 6 0x2ca20b3c42306b21184c538129977a12c2076c0bb017e221440c80b91706593cba785b30c46189c7da812901da5cf43d1816728d6493a0b3c5ad0ac25b943e8852906820122094cb83110a5d3c230841102c6236ca43886f096258fc02487a90f7a4ec205fc0b9017e18eca0b86370252139c2ec82b928ce619427a8167017602e405f863b282e18dc09484e70bb20ae4a33986509ea174c2d98819057e1e8cac987ab0f5218b49e09747152e26748f59883143222d467283b3077750a43fc43b3965e5ad459f42bf817602e405f863b282e18dc09484e70bb20ae440c82bf0b4e546443987dd281a5e2c3e542bf817602e405f863b282e18dc09484e70bb20ae42d988191e9a0afc0439549309205840d7808110e626741ad82352b1a51741c242bf8b66139c80c8f4d0bb218dca0b863b03da3d147479315281a0ccc28f87ca8573519c40c835926b2550cc2598a7070208ec11a816503da0edc01c803b262904a605f94170c7602e40948d372aa104a6a339865025202e45c181678dce4652094c0b9170602fc31b94170176519cc32881906b24d64c5396cd057204a43d4816685735d2caa8416786b24d64b6681290b4e059caa1940d05370b9c3e54167818a17542978049067a1f2c3b881670ff60a6a0b3ca03141632b467888232e3504a68e38e6b1bda5c8a05fc0b9017616cc40c86230c4e5b5c05f8f9f0112022c09491590bbe148415c816708d6565a0b3c81922b23e7c04484f109ea519c3ee8167076e5c0453f91d882cf3e7c045808902ce056ca8b82312b0d059e035816704760cf400a9386857320648ac85b30c463e7c04584f1316104a6a3385b301725b5c05d80bf30ca13d427883592a7a57d49ac823502520e1205fc5b301725b5c40c80bb0c4e188ca3398652ce2593c84180c5017e1eac3d482b9077e605437086df31125ac215cd46702c64af404d91c7117249da05fc0b9210603142d9964f103202ec31185312dae519cc3280bf2e7a21cc3ec9815077502fe05c964f2ce216cc40c80bb0c4e188c1ac8163017e6054c1698a10dc21b7cc18907128d24c9cb5840bf973e02e605d946730ca16cc40c80b909ea139c27880bf2e9e221409182610c4618b431d9417067e35ecaba974713e2552404084b3290e21b425890e10fb21f74a2e82ed29ae085c1d3824b1c9e2c745b58b7715e6379c07f8c5684c32214ac98f9f0b4e35ec3e3833f0f21048e442974f09e213d426d98650b662064a2296a308c2521c43792470f52188c316941702c60cfcb918e6b2a1656aca1340bf817213d405d986528ce16cc40c80bf22b2048c3d195930f561ea431693c12e8e288c29181b7808e4c52091c0bf017213d429180b9024618ec40c80bf22b2139c05d94670b6606dc43995490b66546480c8858836f02e42e9863b103202fc8ac84e709ea02eca3398650b661fc45118047036e02242d388592ef614b20dbc5b31e9a406442c81af2629048e0919467017616cc05c88190c463e7c3138141017e13d426d98652a32565c3f88d9a824702e440c80bf22b23ab205fc0b909ce13d405d986528ce16cc40c80bf2b261eac3d4862d07ae058c84d40bf817213c427384f509b6519cc3280bb017e18eca0b85d9182606dc42c81230872119c13082bf17fa2c72130c5b310321fc4047941d0dca60da091d467076613c4609941709ce13d4c3285b31032592ca1688730c421f743f882610d32169c042859b057a1454c3c812284c30ecc04182610572048a0dbd8650b6620640db810d06c2607485e41339032592c08640bf81760ee405c84f509b6519cc3285b31032188c31393991f3e163ca83816302ba169c0db80bf23e604cc21c82bf16c631fc58e42bf8ff6280c5008cf7195a2e8c76d9567177e3892099c5b32bea54f415e835f10320f7c17882e9057d02fe2fd88590a5a03140238477245e50a43fc8a0319ee33e483991d2817302eca3398650b66206405c8133017e221407687a30f52372431d94170c6e3a3c232886d0fb260448a090e11c9e2ddcc2c91389c9f450485a4dc98b66206431395bb03725cea076c8850b662064b7e97050c76505c31b833f1af63a3a05fc133017202ec2d98819017e18eca0b863701da34dcc4098110e261b7c173979313e21ea42d387ca93e361bc74740ed81da04cc291d86528ce45043738b6b16ee1b34bfd40ed817e18dca0b863b026602ec2d9881901da34dcc409811316a1b7cbc940ed8bf604cca33986501da1e8c3d4852281db17ec05f86370c7604cc05c80bb28ce61942d980ed01126124291ca2313e2148a634d8ab0c5927c6a339865026602ec2d988190a1e133c2f0862d018a05049179165086737ecaa740ed8bf616cc40c8e8f01da62d48634133817202ec40c89f1086622142308c6910de21b43d487dd2dd218eca0b833f0826629c2589877095a004ca3481eb007e04cc29549f1a8ce16cc40c974b2dd20c943898d29282e18dc170823d05da08dc3f386df217a0f7c21c89f0886702e405d946730ca10cc05f863b18d237243d4980f0d313726a3380bb017e31a421986370172619440c8c131b9131a6c3285b310325d346344dc98766505c31d85b30d32169c7278dc92929393e02485290a16141c01f835f057a048e0918b1d16d62ddcc2c962d16e2582c58441238ff6280c656812307d2)))) (q (q (ReplayFast.packedGroup 6 0x1fdc5018cf716da394c56c8c6d194e282c4e185c3018a168435281c503a2074c4628af521be2c2c1d090329b0f394c3a3956b175d35ae3fb8a0318da329c97488c505b60b5c7404c7f8ef25092609d86116e52ff640c8a7f01da119cb258b9b01720bd45a38b4b29ce16f4c1887ab10e62efc3a78aff2caa607c0ae8be997fe08f40354bbf8ff628046ad8a0917ae280c5608a5112b60d441a98b9f13364c441c6872c973f19a442e4b9b94fe03b440c87f123de32143d78463063652ac54b87fb165e2dac5bb98590d9a455a54bca03140232b4aa798911d3d29fe07687ab10ee29fc8d283110f925e547ea4a7f8f5621dc4374a2381da381a1e5c3ed08fe0b241e5468b919623ac3fd8a0319f231b402a8ebb230203540fa8e0e8d130fb45d743b38d9a3e62076c0b90d121a2c07683b32dd6231a45cc6dd23ed0ece345868901da5d7c93b865b1f460ecc04e80b91df20044007803f007222e43fd8969005e280c5008c6d0b82170c6ad8115237e280c5058c6d217e270c2e08a0586a2624c85548b98e96392c7a58a0b09b6270c7f843b381da0eca34cc07b293914867678e030ff63aec5018a01141633946368cad1ab6270c7e885c1104e46fc34d80d50aaa100c87a43b38d161a24baf807b0022003c01f949c8223280c5008a0b19ca31b46ad89c31fa2170c2f485eb24521a6c34f85750221099e5018a0112b6356c36b85e91b2217aa10fcdfb2fa503b605c881901da087c463888128f9087e07684630d1202e440c821f04ce11cc3d58885067245c482187c90fba5114b3295f32d3d099e10f80b901da118c17a865b141e1eac44283390f921f3c3b8859d0766099c3fd4435895a12cca22946b05e2062c21a4267940628045058c6d1ab6270c65385eb0bd256b4ab8826716c25ca485f43b3968e2d3c3fd82679406282c65689c3104a1a8c1f4912c843f03b440c986681db02e440c87ab01da231c3f696db10fa0c6c1888f630ca6145c6de40ed84ce02e407684730cb6087c1d987fb140628045058ce51ad632b46ad89c32fa617acad6850318da329c01b8cad05ea1b4c2908e9f0b821a7c41398930d323f442e18111833604445694699a41e1876a8f8fa108062312290d6f916c90ece5288ac1151a2d1ca738b3516962c945a787fb140628046728cad1ab63f44721877b0ef223144ad85e906ae0d541d9421f84ce02e407684730ff602e432d87ab04ce03b4239887721f614845018a011416270cad685230da61a6445c821f0c3922e659196d1162118766ad85e90a02140c9148c6d194e2e8c67b82f50c3a4fc4587461da41e1b4cb68861d16551a6658b96d11651148e5008a0316362cb41a496d12eba1b2490f4521a9ce2c94b8c8b12843f44cc87740ed84ce02e417a865b01da087c5508ad516c62cfc5b88b4d16ee1b4c2908b1d0a462dac6f28a19143a37d46b089c3210a17a434d951f0a06400a290cb7115aa29946ef8a19143a358448189c30d3217a210fc0b901da099c32d85210a461fec2de82f5140628045058cf718da32b46ad89c3194e17a42f592292b5a087cc30850310b332b46368de716762d7c9d185c1104e547cc4984032fed087e87082f516822dcc5b28b6d241e1d2c729874b0a06040c0828b8d13362ebc3bb821e8b7b2d2c5a78c531691148e2de868b0d122064c1896552eea626cb7d45218ff602e432d826701da148417a8a031402282c6368d5b1386329c2f485eb245256b429185c10d361a7cc4985750b42066c5cd4699869a0d2c813461d8e96394c3a38057175e265cb4e4523995a2d8458b8b3916ca14045ca90bf20a21dec3bc834d06962eaa290ca5115822a345a394e7166a2d2c5898b4f08021fec82c8a0119ca1dec3bc8d5b1fa223146ca85e9069a0d2c1d9c501175903b623380ed2869099e05c87ab0d161a2432d88190fe2187437486dd1b962fc48fb874114b613ec12582672cbe148429191410d3235ac3fd8b3f163a38cc1d94699969a2c4cad287fb174a4ae2310cb252f962d3a30ec7f10172196c30e90fb1b96597c2de862116d610cc5b646218c420d9434c8b63167e2ddc59786cd234d1a661b287f10f561a649b984fb0e7e1b2442c954f143233943fb875116062bf48d38afa90b34d14b984699a6ea613a310cb35164a2d3c1f886208b7b1eac40c846702ca16f4787830d26b216b43e580590ac24e22310cb4d169242645a7461d8fe21a2c344865b1b96597c29087f10f56450430e862116d62c6459d91cd16da0ecc52d86c9283518863108e77167d188636683b28c3b45045978e771655148e9b98b2e8a43005c05c881908ce05941b08a5b140a5b4a23bd7bb16c90efe45a8d6112060e442f486c91b150ece21d8f990faa13ec4ab82bf9b0e194a10fc21f1d010ae6c318b2884cf1b74a55826723ee540428494b284c30c8cc1441678d9a5b42091c4fb0ca503b65da861d17d102fe2e18b4681735cac05c40bb802e27c205cd8650b66206405d80b9017e5d3c44280ed09ea139c278812328d60984311862d0c76505c19f8d7b13e25d1caa284b081db02ec05f888510325d3c05c946730ca16ccb278b8301da505c31b833f084635ec0b38e8f08ca21b425884ad0fb21f740e281af0736604431680491b7662ac294859d05722d8c5b58b770d4a379c4df42b98ff6282c4e186a52e5a) (ReplayFast.packedGroup 6 0x58f4c1648e7879603b405c92771376058c3708c0285a31fec5008d5b24521ba40768ad916ca2dcc1688a230e9e2c2c5c984390da61fec5018c6d194e282c4e18a01174628245eb8ebb0b82239c12e87990e620e5c1c885010bce040c50248e78ff6280c6368a0d11764bac5008d5b173e149c5c688e718252e4e3d488192c9621ccc168b9294471fec5008d5b16ca2b649148a0318da03b451184390b861fec5018c6d141a22ec9758a011ab6149c5cf8a0917ae4aec5c688e70da6304e3fd8a0318da329c5008d5b216a29bc1a88347133638da511c7a91032592c439982d1b361c2c30ec4db1e950b461e580ed0172206473589bb02c611a41af86e107ce0f8469c820703262ffa099cc1302662d046298b3a8267304c87087fb140628245008c6d195a2f5c5d18d5b194e48a409982d10e962d7c56688270c3a4e8c411840314450b463fd8a0318da329c5008d5b14122f5c61b8f45173e0b4254bd2eb1f450b466568c6d217e4aec6f2882714de4e8c1a88acd08064602099c7fb1402356c9148a0318da329c50688bb14122f5c67b8c1321c20ee40768ad916ca2db42938b9f0e96394c95d8b8d1f42361c6b58b1f152e04cc21c92eb08fe459c16887771d0104ce044898f16da1d2c0998d8a9b130574ba24a9786b22db43a590e1079603b405c88191cd626ec0b18469002a00641f083e71e9a106c824820d0fb65f7c439886d0f261eec70885dd161516f605c80ed16962d3c59a87fb140632b42de8a970e9e2bfc6c485a70f5202e440c8e0310462c4c3b88d4d0f961f94c1686e1067a58f25c9cd9b172536261e580ed01722064ad48ef92c9626ec0b1979b06be4a141f08c031e1234e254bc0b91696539c54b4bbf904e4bf44114a9781721fec5048bd725762efc5a345bd817216f2511c7791192097422187991ded269605c852301da206430487f1134a1e8c43984391166288c3fd8a03152e2e6e36e8f9294472cc45a0834f0ff6280454b8ba31b1252aa4d2c7f1103203b43d1887308d2148c1e58a231b22528c1e587a30fe22064076887308d250744d283cb0f461fc440c80ed10e611a4a0e843917362cec4a68de50ea22b9c50c8afd008e37d428585a71bb52e6e3d183cb0fe22064076887308d250742b884390ff62534b488a03140228346368cad1746356c45d8ca72d363c046f28b9f104e170c701882308061de445797f711d60354081835324cd26963f8881901da1e8c439843901724d144a68b9b15ea5414023850b0b4e26942944d918a4636447be4fa3995a31b4842929709be22bc46488eb18420e4c5e3810301a93df651187f7140631b46538a01174632b43f8881901da1e8c439843907723df45a08abd1bca209c2e18823167605f43bc94ab284a092c95c4f7d94461fc440c80ed0f4621cc23483cb29461fdc5018c6d194e283445d8a0b138628045d18cad0fe2206407687a310e611a421c83cb0c123d147be85c12746379441385c32a3e208c70195eb159a100c3bc857100ae22bc46497f7131a23ac46b8ee11f2e1f4c36c86db233a499a7cbca0d1176280c4f38a6f0ede035417b91c09dc33b8417e83532d82120a7becf4b1cd610e43d187f109b6506ca10850b0b4e2534372852931662bd27a2ccad16ca3c066f28b5e94471fc440c80ed0f4621cc23483cb0ff6280c6568a231c9f1e8c3f894a2944702e45a78de5169119a62d086688a47288c05c85232e4211ca291ca232e42148c36990fb1c9d148e43b90fb0a461fea552caa516c13bde39883910a023082293c5030a4d38967128b609dc31d6485a4ead96c22c5c74fc6d30dd519a650589c31402356c33485eb03361a8a747cfa1175a040c76f4e33869e39da6c8c03700664c2a0b3d3f32e46059c8ea4b9b8dca098c2374a7fae222ba21e5c0b90796231c3d780ed10322fba459ca5115822d3c5928b3507e21fec1a78a0314025a4482c893517461de43bd83cf2ec60e4a1e5c2f501da02e440c8a7f17360f2c5b18b7108e62d345bb84670f565d3c4398b3f0fb21f6c3488d9b0e1a3644459870b210e2c742b48dc984725bea348cb770da62b545508a6516d661646f2913914320d4c1a88d610a7a2e7c46a899b0a4d0f2e5cd80b914fe03b430486911b925d3c10f83cb154a1a2cba7821f05ea29245428ab916461b4c30e4aa596521a2e1a7951c87970bd456c8a69154a2d945988b41069e10ec3fd8a031402283463689351746356c45d8e7b1f620e4c5cf92eb04b6040c4cd93730cca3e84465868b11fe23148e583ca9c4b3e245944dc9969e2c94ba78b351b770fc46fe4bfd869e4b2242cca970ff51a465cd80b914fe022c076881908ce2ff43d588730fb21f6c42c8d911b361c2c7cf85690d21366e69b878502ba607a6c8c08b2c92188c0ae8f9f30292166076974f05ea438442c8c130e962cec5b68acd16be297454c861d8ff6282c4e18a03195a31b429090b50cca19a41a98351171a38f441393a309ba1872609cdfb182521663fb8a03195a03b4ba788591682379459d48598fee28046ad90e1140632b46098a0917ae30dc50589c301da5d3c17a8d9110b24e8c6cd8de50cd2209c41184030ef25fda6cdcde716bd36463fb8a011ab628245eb8c372d1a280c6368ca719ee119c076808702660bd456c8b6516da2e7c4588b8d1f42265c6c38b1f1b17)) (q (ReplayFast.packedGroup 6 0x1b4c004868110321fec85a8a032282379c2d88b2b2e925dd4aaf4d6b80121a0440c801300222f3263fc8b30d6e4fcc345809c91672c8c3458b3c8dcf0f646f88c631b162fac40c80090d021b9c43687db00121a0440c87fb140632b46f388b3217e208c2d8834f0ee25d243e88b2b18fe0b9caaf48b3997e2cb2373c0b9104211d430488b30dce1e4c21c84750ff6280c5048a01141a31b46568bd71746356c45d8ca724525a6c6e48e370da635ac85f4e37995a5aa2373c0090d0211d4410881910d2469443787d9255611ac0d9862d0c4e552431a9815187a1b9a71ac1dd18792fae6318bea9be3318c71a8c7b18c600243408df11b16316c04d8461103221b43ec83d917d6027465690bf1bce208c1a397230ee260d48ea4df19b160f646318beb18b637c471ac0090d02386640c85a927a61ea43e387cf0fb60bacaaf86c30c46189c0c097449be302e404e8ef90026003c00886d3131225a401787fb216a280c1a3835318da32b49d18dc911d23084280931101fe03542e14dc9a746208c6c4c7790ef623226b5cc211dee14041c6931093cb0d24b68836b01962792473c1d709050f6663183d917d6239c6c58c6307b20024340881918b639ac2d493d30f521f3c3e387db05d6557c3118d890c4d316e0048681103211a40b18e19303e1f6c318862697d7002434088191e7d0f665f58d6b1b1600246e483d9258259b487d809d2e46059cc3f43d99b922fac0048681103235ac43684392eca1e4c3198d8b2326515c87083d9013a004c008972321f626244b4802f0e96392c8ea8c5b14020d1c281850117463cf21ecc0090d0220646b5886d0c665d942c994e507b23a6a6edc6010d792fae0048681103235ac4368633037253cc5f5966e9b9300243408e069b3708e43864d9187d6458496e4d7792b635dc1c84d8b80121a0463187ab10de0c447f14d878fe21ebc4344d6b8fb6002434086331fa934e636e94b298ff1f643864c6391060022622c1db2e1130de8e48b0e982738d43104c03ac4a2862076c9451df9002600487ed0172231c07688191e2a21f40044bf7aab257525e6c00f1e9a431c00798890a892efe1a78b93a1922f1a552cb3915da2d7c1a790c91cf5009e5929023004e5fb253dc9070bd926960b18f4c93171e1c3e5466984c641aa291cc4516c111ce6368cf92e6e17021e5c20d04d10b4612b8284801302e4076881900120b441e5813308e50f2e1688009079603b440c846122e222143ed886f0f52262c8e342d185a2269429180090c12281447386690ff5288e6bc891b840a09b2334c475140628045058c6d195a279c7128d5b1386329c2e096b92452170c41188270ef21dec0be8baf00ae26444c6891b0da642fc2938669068e235c5c6942505661e643b7491b92362cb2473c8e716e5281605c94e718fa2c924ddc3410736318c786826c934b03b4291800905a22064230964b07962694442886d10de1f643ed87a9140a26ec6cd870a93771184442881910da1f7405c89bb08222e641ef815d209237c2502c0b910323e7c316862302ba3d224ddd0e10ff6280c4ad8de72be1269623083cb01da2064442886d10de1f6c3d48e6b1317058cc0f8f4d0a8218b248dc34f0ff642d45018a010db21b6c6568ba31ab6209c4119221173e0fe43bc83be90b3232436c92328b7b1b3437543bf919223144538e8f0206499a168c009103203b4099c7f10f4622144344009817200240998b4d01da0f2c2918b63167e16f44d38b710a4e1b4c23989d5137e253c5bb8ad5154229943049401163a0efc42c8a191bea170426d82d12eea1c2c38787851b910b4605c88190fca0b44a0848598da6209c41193a3177e100c3bc844304ba1e645d787311322168434d85e7072d0efe3698b77154229945b586911bca1e6450c8a1b1bea14f43aa85c11316235c5fb400981da0f2c05c852302662cfc2de894f16ee2d3440c83bf087200241b28859165e0fc465f8a19142637d462385c31542299473d834f079e0f348b98175014a0ad448d4859903203b429183bf087202e40998b63167e2d341e585bd137e547c4b6860908d2471c2b88e4f16ee2b545508a6516d661646f286cd1432286c29e8df50eaa262c46a85c125d6421446b88c905561db21dfc7f10f4621ca004c0b902662d342918b7716c62c7459f8ddf143237d48af956b128a58b43f880ed079616f44df951f12da253c56a8aa114ca20643d1887308720d1c95c83bf235a002c0048665230116f65bb80b9169a20646368cad0b8617046ef8827104632fc06284db163a0fa43b89859165e0d641c285bd047209048e395052c7a5044385452196c2392c5af421f8dca29ea099c0b90a4618244d281331166216410f88e70da61484591834f2fe5148655287fb0a42280c7c48a8491672c94ad288b291cf1a2c59845bd9032058c23483e085a31b845e641338a4626942de83b902662cf45a086d3157a29343fd97f314060d1c6368cad104e208c9748c7e826704cc30487fb1402356c91482d111ce14863fd8a0b13865ae475d8a011ab62e7c5018c6d0b82329c50688bb195a209c9d18e031046100c3bc85211192015c5d7866511d226345c688d708863b847cb86c91f25239e3fd8a03195a31b475688e706b203b405c8819017e17044138823018a136c1f48771070a1c2c11c82410fca) (q (ReplayFast.packedGroup 6 0x2d3a092c04700760d041d38c871af2098c08381db00d6092409297830a1213a429481e1188a12d40de818f026907863df9104824b0e9c06c8f08820f019c03485ad049213cc69b8dff0a5100ee1d38047007607840838fa3297204940358341190e35e4245807b03b604d406d85070a125e0a245c5ad0b461e947a24107820e00f214ec7e70fd21362083c42703c2041c2fd8601074e0d045078d232db24c1c2b28650807b0e9c14e80c5007a0d741a08d0b094a0e02206cd8d16b500f61d3829d018a011c2ad8231190e00f408386050c0200ec1d3829d018a40cc0ed848b0ab60a242528f6f0ace07140f0873d008e5e8c2fd833505ea0c746e285070b5a1f2c26884cf0ee215b49a08691214a10344118a19143a33944e1869f0a41159e0838601066a022c18e831b067621ca252c29d018a156c144803b074e40cc0f0873d094a3d2419a455b80760e9c8198387094235e214ec1070bf6180430283a7008e0a7427d85172f460d04685824b0ab622147d583348ab7156c5a694d11ab9156e2ad8b4918b22d2a2adcde10a4237845e193c70bd2392c3338b74853b07842b3829d0116156a0f0c03b074e03940f090328acf021c2adc341066b0e9c0238a2305490a761d38047053a036c007873d066a0a9464185ad1ef90a7602383a7053a141e1d38047310a01ac1d38047068216b4685852909ca00f2083c3a7008e041c283855b0d1e156c283803b1b1e076c02383a7027603a42b38fa300263972347d3650a56158cc42806a8ab700ec6c78047074e04ec06d81070a0e076c14e803f0a124d949ea823b0b5a01aa283c03b008e0e9c09d80db074e011c1a085a7054a35e429682050a0e00f214ec231053a004219dc68f00121a4a092c23b067635e2090c56d0ca1041e1d380e503c230aa01dc10700760e9c02381210112076cbd1899d024a0064731412580760e9c09081db1856041c02381bd27aa0df446d4121820e0e9c0238121024a043400a826d190d049601d8f15020e0e9c02383351af20a94118855a820f00ec1d380471f46041c7c0850b1e2a048606d810c820f0e9c02394b90076041c0de81db010230ac28480e50a5a14ac2b1946b2eaa01aa01dc3a7008e1ce4a5c812101120494a35803b1e75048602383a70e723e8c09085fb1f023ec47d18f810a163e24086801709f2169c2944fb18e72011c01d85a29f47099419a82a49e77041c0408509264d0496090873909160e9c02394b9024a0e1c79d8f81020e06f4040947f095614247cbc2890e89168e28585a30a5100ee0908739074e011ca5c84e50ad600ec7848341291642727c4d23509e63d027bec5291e8b15ac3e5440d96e62db45bb8b4f16ca2d6c725865d08191ce609283a7008e0d046858d79040a3d14a3583a7008e16b439c82310a5215ac1a087cb054a0c741364f45afd23cee0458087066a0a9403e84aa9e2b0e9c0238c2b0a5a14ac0f085630e7b51aca56806a8e730e9c0238341054a35e4102855b84da022c0438f4489170e9c0238c87074e1f741c182312e0255343ec87db008e0a242458c2b1e76099439c873d0ab63c54784807b0b4614a42b5909c9e770e9c3ee838304623cec043826c89170e9c3ee838304625c040f381db091612948338f7d04da022c18e87f300121a3c4374f7d874e1f74aa6838305125c04252873920853d2618e90429e8b143c79fc01702193cee1d393c3185618043f9826d0012022c347974e8d232d345b8869116c53c561d3804700765e0c81984a105493c2608381db206510365018a01141631b46ad89c30b82293c34d84db08193be62c685990d893b86053817d17553a6e07585f909ea35f454f82390b6a16dc4f74e8f8bf2501a72dc343061a0c441ef4e379c6a1c2c189851d0f8d38d679d870a9c3b109c446883c893f033491288c6819b0e8c59080cd075a0ea44048b21068e2d0c57b8b51093e22245bd4c99874632626f8c35306a217b45cf899a8c5337c434b86289c331fbc72d4df1911a454ca2d88c69ad71a5c6b54dc996861a5c40e8d6a9b172d0c34b8f251ad7429475a4d47818a351c08b924325b5351e5ae8dd7065616cc07196412cae1b8c4f74ca39ba61ecc4204c7f925e2bdc45a896f17f5318e81a8ca32b9d11f620084471bbe121c50f8945116a22ec1b4847d25a531860048b2698b71c0c5f5c8b5090d2efe4479334940b18e43218b270cc22ca24f2c44718c126ee125865291670d4456146e7989a2122340c4591c39159e36e83a128161f748fb40b98d9a0c2a004c0092f8602e21eccb3b177e2b9a05cc0090d0202e46318e1882af0aa4c1940b982ae362c8e38c6318b62cbc1a780b900122fac5b885670da642fc58e89d507b22cfc8b8977103be5bf43ec8d470f262c24708874d16d616c4b2a97752a7601aa1ecc1571b16471c6318c5b165e0d3c5f58b71217e253c00486811cf638d4579415780121a04631815707b21ea4c15886e87b337c4004868118c65c5c0abcdf117d6362c63186e702ae0f6240ccae52f5e2c3a345c23d17fd055e40c800918fe1f6c3ec88b3140a372434588211ad611940048dc9069e1a0440c87fb216a280c50090e1195a33e44dd8b0713ca5dd4aaf86230c4e3e7c0ab981493cb2a745688a6110424b7c58d98730ef241444f249bb868226ec6228b1b30e65ebc5784dc9965a) (ReplayFast.packedGroup 6 0x36dc040953d2a212a5e3718a9688ef07bc23b4a97898e4aca310d33117261884b6e8aec8c431fbc61881ef0c42304c5c98d79152e5b7457b4a9783de0d946b48447144e28945168df5116a22ecb6e8a79155a28f45748aef15ea170454b85c29af35b745734b938c423c940f78c1326621fbc61890a506ca043c5c98eb516822d0c59b8d63b05e333e6b08a271af1304e1ac8889102e4ce420e883d1a4655640c38d6297274cc43108f25214a1fbc6188b3916ce2d4c2238e7f1ac2289c0464621a66207bc3f78c312dba1884bcf90a517262ee459c8ec316512ee65c990a5100e2ee45faceb516452ee61ec90a51d852e4e4038af715ca2bbc575834f0d9a4e02310c7ef186207bc99896dd1726188457b8ae515ce5efc57a4b938fde30c40f793312dba2a965528b288c4318844038ff317262dec5a18b331f5a0d3c964896c9727199c8c44a7f95ce2e4c59d49f588720f7c403480d96a2408c5a282f9186a212a403d28f2c5256422ebd0a32aae0e5a2c1d07916f50ae65aa877316b508362238b3683df1fbc0f782391fae0834a5787b3101217fc3f7820d295e1e8c0f78f0d0dba08e47eb87b310121e0c3c9878517fe1dc41d2835b0e1e30c44fa85d717720ae406285830e33199c78345838b065374b8d8ccf11dd175e2eb8e9b05730e14aa18a2307d228945168cad11761c62106c4fb0572225410642b98dba07bc11c870f0fde144c404420d83de08e47eb87850f061dc478683a50dba2ffc1ad87ef1b9630c443e88070f6652ac125820d2ab220340758e9b0bbe0e14aa1920307d240d45138a25145a22d465688bb05721c664128718901b1b7438784db0fde528c5dc8a7f101a2d9253fcc1317ea550c0aa90a5018a388421c884d144e37d44798d610b9229fcc174c139cc658a4851894f116a32b4513882329ba40d25dcc4db16f62d9c57b8d8b182507be0f787ef14e713a42848f4114e51a9eb1490a283df1b743f797a106ba2ee40f7880914e617e42ff8513221a1fbc36e97a106ba2ee40f78a7309f6202c4048d6f2eea30c4b2a806b0a26142c28b8db90e160ddc3b88a9b001e09a4a44815320d61e4c35393e51bfe03d40de9011103e395cac58a27116a3e747318b288d4f1f842dd94eb214a1a9a54dd0c51b7929ce36e8a7283df1b74bba8e690dba1fbcbd0835d177207bc539d2b1295d1c6657a8b4122922cc20f7c89511121b743f797a114e62a6c1ae87eb0b76193c43e80c1016e30c427d87192dba07bc0ca841b214a1b74353c6210d4e3b665a18b671ad62bda353c6a71f2a40d238cc6dd0fde5e845398a9b06ba1fac2dd80c1016e2ee404382690e31398e7ac8b308e3322543f797d11112193c43e90a50dba5dd461887410f663f5c38584db0a261c649128377032a53ac0e28ed90c4129ce44a887d11121b743f797a106ba2ee4bba8c310fc2398c0438f0102a637fc53980f5037a09a43a087450f261ecc161870b1c42144c40f87191cae5234ac54f018dba5dd47344e638dba5dd47318e699a6e3f6c03548b98fde52bc3d288b89cc71b743f797a101be1f8443e888906ba398c1d2810b018605640ad881e9cc7037c3f0835d0fde0e040c2905a9caf2dec5a18fb716ce2bdc94790569c43106c1ee4dff86ba054ca944bf980b604724fac7ef295e1e8c5b386dd13ea30c459c874504961e9c3c9844704d23c341d28aed01fe5e1442549f59d4e1ecc6a644778e321fbcb2c84768e331fbc404889514862d9440783a515da03fc7dd8b67073e2ce422387931096289c51288b51ac232b41cb824b1e021b7471c874488ef1fbc404889514862d944078fbb16ce0e7c59c844716be11dc3c9871888ef1fbc404889514862d94407839f167231ac7dd934f074a20345fc87e50dca27d407185e108ee37fa406caed01fe2d9c59c84470fde203450c8a271aca429479296f888ef2c0c5b28b67088e2bb407f8b5f09b6395c28884f117f21b94710803f0ee21e44071972508ed2fe657680ff16ce111c3f7874104960e5c45a8a271aca480c8528e6327ca2fe41ad89f49cc72d7c5b2881d0ee611da72bc7931096289c3b986cd139a22d481286ff04ea0e5a710cb5f16ca1f9c3728733007e1f2c3b980e32f1611dc12295429bff2d7c5b28e5d0a5a14ac27887b90ee61cfc32984770fbe1f9c372826926b2584a44fc34707d6227a549ce692b662a4a6f0d2851e860f826bcca19136a3c745268abd0c1e1834643c823104e154c0bb942498b335942239509144d2f0e40e8dd4913f45bc44f4a23972e564442549f1a2825612494cb171e8e2ce23dfc35f2dcd1ce6aca806a8d2717f42db983e8d232dd412b93aa8d1f0904035456784320dba141c9452f5e2d42089c347139227445d1892919164eac141811306d9156e44b88088a43205c41e883b083e3f0a283c34b09a31b6c4ad44cf9f16395cb8844a589f63882245c4cf049340342a241e1940628944279100824b14242748528820f01ac65c8fda81e3011c1d38fa300760d046438d7904c601ec0ed8107024a019417782e105da08f4c3684b52eb606f422f84651122226c2fd8135018a03c405b93fb03c21cec28b987883c3005c32c9141038210e4294859d0f72078439f86c90fbe43ac4f890a521ae21320f0c4390fae550487590a5109a289c5128a2b1bea32b44e196ad0b86))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x246c424504980260044007803900f60a94150839b074e08648ea92bd1f0f0d1c64e4e3b872a0e5c1a9835130012e4e17c86711f0d044e0088013001e00fc01c900324ee044c04d90490bf2519c295948f1c7626b42d991a31726004c008800f00723e042ec93152f564af271dc0130022003c8248039007e17e480192770226026ca33948f0a5a167471d50498022004c007803f0072400c089809b24ee412430292bd2f56523c0049033192d41260088013001e00fc01c900324ee044c04d8e5d0a5a22e42ce88c71f76325ca478e3b9c763b12822d7cd0fde1f1262dc34718b540ce32e8eb4a04f228c7625019868e1f54a968c8b09b61c2c38987df0432510c41e411382261fb461891d50012325c0088013001e00fc01c900328ce4c7c93b801b257a322632e8e72822701ec0098011001e00e4644811323aa30c43ee87d9073e225c408948f02de39ac01f9003263e17e493b92bd00364a7433381679cfe3e4c4d3411382ce523c089832b192e0044009800f00364c7c6fc92bc82275a640088013001e00fc01c8a830fde027412b931f0bf214ac74792bd09b626dc113874d02264742541c5f90ab5059eb4c834706ca523c44b80110026003c4d8845102ce2a0c87692bd1f1603fc4a7895519f2241c17c89ad141e39acb9f836b018a26ccbfc4a838026003c00889b108a20d1c1b287d70fde32cc04e8e6b04ae5cfc1c8894f19f2305c541836b04325c8c808c0c51af9059ea478013001e00444d884512d320d1c4b4802f0036059c3f7809d0256095c64b8671072249044a78c6d126e439c2e0915f0c1a1b2c36b85512155059e0088013001e006c4d89699068e0d9444b803f202222e44db880b044e0eac95e8c9d02ce2502808d48f08a25a641a3809d04ae0e44996894ea00717fc9134ff39d1e29d277fc46107c1392632185de923b01ec66a8849013a246e3c9865291b32b1c44c91f3073e2042467c7831d151a0627a803f00721a042f9852a8d0313d401f8081010a020c01c92771a561e0c29585290e261f7c3f286dd0bf217ec2d68cb3013a471c95e809b119e1a042f148cf8c723f1464b823d0cba5a643a78efe8d032104b4b92b4818f280462e80c70cf22122063ca0117461a0462e8347140644dc50687d70fba003c0088013131225a4017895b0db6246c5c68e3d020638547ce8439136209340a088cf11b20314063801b257a21243388667135a49dc2fb9238923731747ee46939cfe4af22b1c56316c901861d180608ac7158c2fe8b7b0cce1a5c349891d0f8b17f4023827320ce0eb43ed96c30112021c9b287c51a16246c153491d96822dec48e8e488d2703a41d286930bc21f6c68d46938d265b745b983a501d2139c27889f706b642b41c1935904624d5a349c3a501d20d749ef8693215a0e0c2b481932479158e34b8d8a87c7158c2b486c287bb0f8c3f183dc92cf19044b34ff1a5ea0d3c5984fdb819e170a7ead17710910036006909e9f8f01242974fb18fba1f641cd940a9f47109c3c193249f1315a41c295590bb219427bec5d7116a289c68a4f5995ee2d0c7618b329e931f5c3ee96529e8f4d9404490a11e8b1af4362818d03d13d0e3f785ff0b62225482292b701160e7c9a794891e77165c2964f15818a03a42e18b509d7b14e43cb87689d6f22642ff98089b9316d427785e300b21c426bcc39b2d65141e562800915b9000e6568c6d104e208c2e082db02fa156446288af00ae23ac4bf800301aa0d9c89b85068007000c0538eb68a0f31b48af85071759351e40d980a93df15a432a49b38bea48e223bc061074a4cc40f787ef186211dc4d98b3916be2d9c5768de51af2284a4d9c477104201841d283a3266207bc3f78c311d7a196c78a862116862bdc90181d301fe429472b83b906b237246a3964129b21b8c4f789b32c7a01a4aa14e5796660d3c72b4f1580c20e8c3f78c3110fa3eec3d1984110de1f7c6a8881b2a322fc4043851729113af623b8061074a0e8c3f78c311d7a2bdc43e87a31e2a286450e8d61138617a434d84fb0b3a194ca44830f0f9d3c5603083a503de3c066f28aee9d7b11dc0f787ef18623c045a1800910fa1e8c07f8ebd166e4b6c34d89a70b3a3c266568f850f8d3c0623b81ef03a61a7c75ec9bf195a27046b088211e5e208c6dbc58300120ae223bc061074a07bc3f78c3108ee199c75e8b3b1b6e2bba75ec84500c211dc1d186210bf24d3c1d287ef1862379450c8a13143a358462e89c31aca2b9c7b08ebd212511de03083a3108a18842fc84769cd33cbc5774e1985660f32344c3ef0d110186b6e8e19308e4cc403094dd0fde30c47348f010cce2d0c5998cbf195a253c3f78c312662611c70c80611cd23c043338b4315ee39ec5994f0196ca5be450c88b52dba398a734c061225e611c9988d639e4a4292376cb7b0cc22d6a030d6dd03de386489787ef308e4cc46188ff31b160d9403086ed168660bc6b18b371ac23c9451390348ddb1bb475a8af68ddb172c6db93bb1ad237d45748a250b821bb4951406196722d9c0308aec9b17362c57a4d0d9a1a3b126b1cd631681398e59c8aed1cf62ca26c5cd8b1681395e4038b6716862dec57b97e3166537fe372986b311a0214a0e4db7a03e35a26c5cb7b29ba01826bccba31ab639ec73f8b290cb6206cc204c1398ba3b125c9c5b32a2e) (ReplayFast.packedGroup 6 0x44c8e3872b14022e8c1de8113238e067cb4c800f002600440b7809b2ba226c420e83590d9e3bc40628ebb00350ef60088039033e09142168e828073004c008800f007227dc1de844f0afb107479b444f8226471c0cf96990e9e1fdc2278a02877b004c00780111362044c8e3819f2d320a8e3a798a30fed00e608991c7033e5a643a780110026003c01c801b0fee28045d18a03126e32b46368009192e26244b4802f0b86209c4118f4b02fa0b6c2ac8baf054626c412b90a3077a29f4309857d0c1d0a8e0088013001e00e400d8009192e044c8e3819f2d321d3c3fb8a03195a209c63685c302fa208c16d896913123d2c2ac88c511f223244be89370dd20ee498e84bb09c500e601c82a28d031d3c658444fa3aa11361a390be8547004c00780111362044c8e387fb0012325c0cf9699131225a4017825994022e8c12b90a3089a113c1a78d5b184e5cb494488d484a328045d1825714122f5c3a787290fa60e541c881a70daa1cbc1288cbd01fe040c4cd8bad2446337201cc19f2d32206c08991c704b239ac3fd8a0300121d3c36982a30072118486d8f1680730fa40cf81130026004400780391f02026c20091d527c23bc412094eb26864b341c09315076d0a8e0898cb1238d09660098011001e1a020cfc0110026003c01f807b2106523c12c97230546067c04e42a38fe21a4a0cfc113238e1fec5008ba3033e2b7c95c8e151ab6280c841948f0026004400783470012325c4c48969184e44dc5ef419f8022004c007819f00360964b9191d5047e0a8c3ec8b84854701ec0088013001e00fc12c97230d26027408991c70ff6283445d8a0117460964b9191d5047e0044009800f15be247404d8989007225a403d82a305420e8419192bd0906071c07f909304ba0e5a349c6dd0e89096612c8e6b0226471c3fd8a03195a208c12c87731cd50966841948f00260044007819f0036204c43b946523aa0d1c0898e77238d067e009800f0022067c4d8834f2106523c08991c70ff6280c4ad8ef50da602720cfc91d0136044c8e3819f2106523c0048c9704de004c008800f12d200bc1dc8259068e0d4c1a88ebb0ff6280c5058c6d126e33c42e0860f0c1a05d425d8c2111562eb447e88eb117e052c06a8045038e068408d4259802609649f091d50226471c0cf8011001e3aec3fd80c5140628046568d5b19e626dc96489f7083a54343494cf380264f848ea823f0d9e0e147668e6a84b3044c8e39083291e426c841948f0226471c0cf8009192e2b7c0098011001e25a401786d312061f54482952d12b626d44ab8c771406183495c915f1c9614d425d825b2155067e0088013001e420ca478009192e044c8e38adf123a026c4c489691d761fec5018a0118da2e8c2e0819f13622e2c1a790a30352028c4ad8ef5097a02743378bd4833f044c8e3891d01361fec50688bb14022e8c5018cf92106523c75d80c50022004c007909913ee204c56f83b9217a120423f8179033e09648668efd23aa4f8420e8dc72a1a49dc0e992bc84b3420ca478009192e31b42e0893715be004c008800f131225a401790c704b2231446488f91f424c7467984bb1841431e841948f001219bc64b50bd8772044c8e387fb141a22ec75d80c50022004c007909913ee431c841948f0012325c08991c71d7605f43fd8a0314022e8c84c8adf00260044007898912d200bc85e866f04b1431e1f49083291e204c56f891d0136004c16383fd05a647549f084832a1a4af40e9927710f23f0c41f425998da170449b84dd0aa2184c98e80a5034a23f447d88a7171a308412c8390a17b3aec0be87fb140631b42e08a01174626244b4802f081e23141a392b922ea256c0ff84bd17594266841948f0012325c08991c7123a026c0098011001e26244b4802f0ff6280c6368cad126e170c2e093a3197e208c41382db0ab2231446488f9263a12ec9eb4adf8872420ca478009123a004c008800f213227dc4098adf1e2e442a56fc91d0136110c2229083291e0d1c08991c715be426e04e8ef521692b7e841948f0026004400783470226471c0048c97131225a401787fb140628044ad8ba31ab61b5436b8c27171a38f40818adea1332474885891d0136044c8e387fb140632b4841948f001210e440d8ddf1e2f004c008800f23aa4f84126816900ca106c78b50939ab62e8c5e380ff06a60d444cd85eca10742345008c5d123a026c2239083123a026c223908d14023174702c0110026003c01f807b1c0a194a846c1130ff6471a82dc2df05412476846891d24ee416ca47811313be471a846d05b291e0044009800f007e01ec3c987950ca60272841cc29013941ee100907995a61a7a82dc91d24ee044c8e380110026003c01c807b0012325c1a082a5074e3ccc95e5057802600440078347069e475464f89b09dff1fa43f08efea093204c6594ef58fe21b24738c0110026436248ec341123a523c03d88870022004c007803f00720a94150839b0b6214a43e887093041252e1a08fe4923b211408991c70022004c007803f007201ec3fd8a0118ba24744a590570ca626b43c988490cb60d0444d85b11dea59dc3e8856b09f1252e1a0889b0b6239c248ec113238e1fec5008c5d140633e40088013001e00fc48e8671135a252c00d83412091415e3388113238e0044009800f007e01ec3fd8a0118ba)) (q (ReplayFast.packedGroup 6 0x31dc48784e11282170cab5860f2dee052c1b4985311fd47765888e7315cd43068cd90c0a3b32c5c7398aeca3ab11a4233800ea3a7471c64991c9966a2d1c8338eb515d1471e32d8f250c9e205c6b187ed1e9e21b418f846917ca003a8e0c6d3236f0d1c4d04c939e4a193c446903d0ada105c1d48651031a324a8d8d7d910a146965e08b20a3471984783519d8c76231a8cac3e12cca061c03540e181c202028c9c5db0bbe13c48f9944507c1462681a917796ea2d0c58695d1166545d657f8b4916961b2c3a686faa2e3208c69085c2a2df1b746dc870d0ad64d528b3c7a108a6212a8b2cf1d1651455e44d970a805f1194231802ea2a716dc2da80810fca44fe27a9458a0b708bc82d959aa26714242738524a25b4fe4a40510d8e1a1c2c12084f700d5442e07586450bbd44262db85b5010208e48ee5101801e09a4af750fba70647da87ac7e9254143b64118b7aa1d7098c10b50df88be0f7a160c2c1062e34d622f800e81df00ec1cd80ef06ba301c06f8d2281df2244213839b01de3dbc69a856d0e7a06346a240ef9122020ca418427073634d43f18f6f01de5b846a2429f8b7616e404040858dba502a041c0850e7215ac2b690df0736020c131823106820a7a86fc0e30b6e178a041c0850e7215ac2b080810dc616d479040818102020a84acd5b18ba023455185ec8e730e6c84a946b0e7102163f387dd06b60d74bd084e70fba0d741ad87e72f421fa404290eb06821f741ae835b0fce5e843f4839b28d61424790873f25c61ecc86f50eb8fc632ca042c5611e41020e0428083001d437e25a81b30869436e5bc8af316b22cbc86cc67121f1435e5018a01195a3174411941e93f727ec15050c9a88a117c2584bc18abe2f0487f50c78f4e1e9400750bd8ce22d6a84dd1f12cce2e325dcc845214a0d1c1b29035144e25145dc8ddca1332cb459e8e7b15e1424e2d88faaa11b221ca3e45dd8bba622a841c7e120af176c2ef84f1206303ac0354f81967a1d3c57e4f6b9ed62cdc40e8b23069e00244038b4318f61f5ca918b3d0ff6280462e8ba3172e1e4c6bb4f6b98f61f5c55e8a89149a3dac5a1881b16460d3c4ad9137217e1b3436d8b3d16761e8ca5784fb0ff64c4450081031746356c71e8d770bd219bc53e4f6b98f624dc55e8a89149a19c477a8817168226a45138fcd24be2f343cd88d51ed230844ad4f6986a20d4c4538f178a76183277ac6711dc3313481a4e718f063532735c5f71c9130d60468c3505f13816a0b96d69aeb2d0c0048b3699e738f425c85c499bb48fc4114ccd9266284a64bc3a1008e08fcc3a8f0d28a636e43ee835d09d25e82610ccad126e51344114c09851636e25fbc033006a4eaa5e6c849061221325c2c39d084e12ba56fc3a719992b5e40b852119721924210883e949719c47b549f7873e226440849b78ad2251a4d8caad1562419c56a49ad916a240c365971290575464435859910d9173e7e285cf28951b562b585da82d702240b5978c8d330d6420e881707ca53ac032806905ca19444b240c79112031a1e2caf116ea5eac5b0419fb13a28920b7c5db0bbe15ac3a140c7883a205c41f816f018e002431c832a82df107440b883d107e15b40088359002a044c03592810166503a089c06503223da2063c41d102e20f441f856d00220d641e282e51f8a01ac5fb8191040e3da204ec5c3168901fe1f2807bada600fe10390308027011c297401186b2107440b883d107e32e43c781872ab208e4a75400f80f6523c0088013001e00fc0178699013901ee08991c70ff6280462e800f00f60044009802f013a1b5408991c702de39ac3fd8a0319ee067cb4c807f10562624b9180c7005e027436e8e7093131d44b3a497d8ef625a6203882481371de4411407f8226471c3fd8a0118ba01fc0178e05013901fe04d807f23aa104400993e10226471c0b78e6b0ff6280c008800f087225f43ec87d707be0b0cbba896892fb05bc735800f0022004c017809d033e00fc9598113238e1fec501802f013a004c008800f0dba25a66f389b680ff004c008800f13621144009800f0022044c8e387fb14023174017809d007e212c42687930cb619c44d6896900fe1f6c3eb8bcc92d3004c00887df0fca2f32397c36d06d205f416d8a4a82df20ac08991c7001e004c008872f01361fec5008c5d1096212422889b1102e05bcb918a170cce49da0b7c113238e003c009801102de16f48ea491b8d9a436a415c00f00260044017809d007e01ec48d472f801e01ec0088013005e02748468a0118ba1b5601f891b1ae91606c4985c0889f34cc3cf85810e5d0ef63e9834b069a229c56b88d50f421ca201cc5f3244d00be08991c7033e5a643a787f714122f5c00d948f033e5a64089927d238d006e08991c7033e5a643a787fd1406004c008800f007226dc1de8e6b19ee067cb4c8f03002600440078113238e00e44db86cb077a39ac4ad834723aa0d1467b819f2d322aec6568c6d0e9e26244b4802f04320874227801b0daa3b3477846d58026003c008834f13620d1c8ea83450012415c2089432889f170cb4385c109be1bdc770882a877b004c008800f007226dc36583bd21b647521dec81319ee044c8e380130022003c01c89b7033e5a643a783bd0ee2302410c90bf068a21dca2a95591a450ef60098011001e00e44db819f2d32) (ReplayFast.packedGroup 6 0x124402850f0a550d8e3f690a50fde1f7410783e107ca5b4c21c82a9001e117c1b191ef16410d8e3f790e10fda0a5c5138a251206279c1a397790ed50b063f7834716350a5e3f690a50fde21443ca8b3d16c23b145ab420fa1c2450448189050faa289c4838957041e4c7c8c4420faa4a56dc0b591a483db30fc83384cf021a45044818905144e241ca9295b702d7114494d410d87460e0205dcdc30fda42943f790e10fba06440c6818700b2136c6df851d0b4e147c00b80191022044cc0d810d017630fcbed8bb927850436258931f05820f948a093c72a5a4f3a05dd0e1075e04dc08681bd26a2450440386b51b2a289c4a088510f2a575a000c889107620f40c980bb0fda1fbc0b580010ad201ac63c944105da0ba48a088070fa21f247ef8793041e5b2c2e986430bb242941b188113036147c3d888510542021c51383af03da22d4ada9314841f15a409585b10ca105ae05d87ef0fda1f7471b8889107620f410780692f52191c31e864b0aca1f1c18984731c3a5eb41d184cf02d655cc04487b082d71fb43f787dd0fb6031c444883b0c7a191c8528e1d100e1e4c4288a271ac237d41d180c71c3a20ec325863d0c8e429441e81930bd617a407a84fb21a205ac06285c3239105ae189838304620a5c3d88081026a05aa239c8890f8e1e4c3f690a507d231bc4d6903d068211cc98f981688e745043f789fd16362d2c5b48ad1153a2cb48bf845108e64b824fec9fd160a2cac12b84512a26428a4fed1410d96241448385e909f64c7c9a649ad83265eb461f8430841f02ec444883b107a064c1f4806b100631e4a2082e90fa216c410747038ce22d5235ad141128a26b4aeb4363a7321ec2107c8890f921e4c8a087ed100e1fbc3ed8c6f041e194485285f910221784c0d80c510a2289c4a288b506c641141b58ae30e062c421b1d1412bae2f141b58af8841f1fbc44496cb01f102ee71b8889107620f40c9880b101238d4035880318f2510417487d10f923f7c35a87930c0a17e428b911301f21e9c3a280bb041e1fac9fa89fd075d083e10783628177092c00480150b7602ec13488070cb6133c4288a2723f722d42eb4e37911220ec41e81930fb21f944048e3500d6200ca2082e90fa21f247ef86b50bf24e2c88980f9218e1e9cc3591fb017538d6444880b032601a4bd486470c96159424d97ad187e3a9c2184c6f91121e0c71a8c6f0fb21f7c405883b107a064c174849b00d615a42b28713052a5eb2637c78311121c2c4db87d718de20224dbc9b7107531be9d88e350f061c3410c870b09b6222490f87d71026205c958880b052a38dc1d5849b2282210c2e98f97214a4f1c9e7952d18e631ba9e7cb2529ce39029e3cae92a5e2bc29d8ce350f061c34173870b11123f0c41d88430fae202c14a849b0a3a5eb271ac78311121f449d88dcd128e1f5c71a8808a7872c845718b11162a2c3c9e0c6711d854ec63c188890fa21f643ef8809107620f4bd4819300d614741768712a7330c7418787c89c6f38d471b870c93e7206c3f6888113e54e264368465001d4e1e0f3889b09694dd619c846309654d5e4098dc689471f2c25187c6a6931dcc58251958ada01648ca5341a6823f0a9a1c6012b014d0621493cea65b079c448839d084e351425a8425067e348c7e19306a64f079c30086c6a64b190cb3e523987a648e43095307884e4bf64498842824320fc090883ca5eb42e4333800916414b7e07f8b92a3b703948ed52cda6921832960c4ed00d54af60e0833a999703fc79782571995444e41d911310793e5e3f786dd1fae44147b185131c6a1d147cb82e7244e090a95ac6e1048538de71b82e706854ac673887831862222440497751c6a38dc1a152ab86b60d74040529fa53e10b42178cb91d114a7e4098879253d4a864478fc32f5a210c2d788029d133f0c7444f899f12210294fc83d107e1e3c7e140df81be020291fc685247d4a768be83aea51f204c50b52898b320cea93bc39f2635493e3388850911b223465b52478cc255b2921c3a528e548fe343800ea473243c4af436186c2020291ac3ad275148cea7c85daa45f16540df800e94f729ec48250578bf25ffc3ed8fad1e5e2ccc5ae97f5282e415a913c019002a5e0c386522381fe30d28fbcb1516222c8433893baa3df2dbc5ba8b0d1acf0d1c7738d67178947ae1ac83e49dcb0d3c77251d39432284c45a8c5d10a224ba8e3d8071ac94066434886b071e07040074d638bd217b432e8aa28c53039c0c985de899f474c59084cf16a217e444495bc899f474c590901916ce16fc31483ad07522bdc5a180d1099e03fc4038d632e7118a62df91d3164240645b391c7118e0cac9048628a38f16fc8e98b21203242948e38b43111a419c5e051d38746031c599888920c6419c408880b16ea2bdc2fc85ff0fb2231c64c90a516de1b2c72051c788ea2c8480c95c30b7e558280cc88b2cd130fe792864f111230fa649c3e507be06e42384c3f9e4a193c06391c723a630fc83391d8987f474c64991c704de419c792864f018e4774792864f018e30fc5718b1501fe3cbc0e989a7135e358449b88f71382046c34e80451186264c306854f0a72168261fcf250c9e205c1dc87f5068e39cc61f8aeb155a29e480c8aef0d9a241463b890722be2e7c8f55019a7d61e0c3649018a3d71b34482952d1b2a))) (q (q (ReplayFast.packedGroup 6 0x2fd657289a1161d2fbe03088c697cb3d9457a4bbd896a12b40d98bbc97731fbc6354adb8dc61b940404aab831e0bb41be8430954b0eb48314a7fabf634446c38a5388d2003a521c6a31e3639fa4fec3e52da60b0a4ddc60b1f8a1e3c99d426b863609aa479c34708f9222657b8b4326c634846f9483196a21aac57b481995ea37cc5a7480596824fbc57a46b5966a2b9c56d8b108d570d1c639460b902e50fa2cdcb2515ca37cc58745498fe232d229fc5392879147e479811a88e70d2448243d98d724d021aec43b1dc9067e03480650ca25b22095c8f10235044ebbe8b508003000444487d7101217e444480010fae2024302888900021f5c4058817102a204c6379299214a044c753839f0c42201c7ac819f078a2a940958ae5069e4372095cec317e9044e00087d711124a6440b8815102631bc095811316422dbc1b18af7161a39545a8412b8fae4a647f0860a822742948a0812b120a241ca9281132282241467895271b2a25044ad8a25120e31dc9148e4115c62ba45708aad15da43548b08b9f08a2421446291bb10a1044e0898b18825726b43668113969239cc57740bb8112021c3d840018226222405d94550256202c0008d23107e10ac4048605075d0c3e57d834915f10a5e68a8b028257044c0008d23111202ec41f818b1f3610aca2a933918de1f6c8a891410fde43843f688070256240c3ea8a2712ae0a5c8bb41138002348c44480bb107e062c7cd842b28aa4ce4637914102261fb43f7880721c20c3c0958903144e133c14bd255052d0c3e3ed91508583030c04041eda18e3694007411391124a640008d23111202ec41f842b2672044cbdb880928aa45041f48c6f0bf2133c18789411bba07b416090fc861f45045d18d950d9a62da160c6cd0a7d044e44497b70176515499c80011a4620fc0c5842b07d21dc4160946702250c3658b90b916223b0c57142c18582294c5f742c1a47e1aac7d5420f94b648fc02f411380122224415914118de147428787930f4643843ea89051916241c0f6811308725f3c80e805e83db2064592419f87b22c8a089d1410faa322c6ee88f72a4e24144838957120627a44e089b51ac60e4c2f3851e817700043c58c6f1112370c7e280bb0f6e044c3f6886b1e9e143c405848f06220cec1a18c3f1055044e05d80011a4606443c58fc5176a31bc6e18059033e30fc1a081ed02265edc30541ed9112429463787dd0fde43840f6419f98de00043c58dc3176a3f1405d87c30f6e348c0c8818700b21e243b88889061a067c555934f073e044c402834301164d920cfd0a5033e0c3c40482c1041d0c3e870835d061e2c821aed0e112b627541878b1915f22c6c3a68f7e861f0c3c5a489a118590c3e4718bc9061e58148ba430f920a31dc4718bc91be60c3c7738ed2861f181457042c1a1c21a3485287dd26a2396cb6983e508be0b0c00780190a92166c27d8f98833f0d148a08e5b07c20f9421c848f0552202c40882c10c0a067c239430d98de00043c58dc3176a42947e280bb0f6e348c0c8818711121fbc8318a430c420d741a18311061e0c34862865324d21f943f386e31bfe13ec0618ee901ea17a44d788f700e65daa1aec7ef214a123c1d5883122821ad45b7835d16a11ad68a086b51cfe269c4d78c6d12b6255c4d68df32efa35da4d6c6cd16311ad65728aef08a21b341d98ee5099713ec4dd429d8ca61cfc1088268817700043c58fc5176a31bc6e180bb02260a74bdb8c3f2fde132c305d0a527862ee47ac44cb80021e2c5da8fc518de370c14e8c3f0176044c44491412fde5edc3b884cb0a3a143c3c987a321c2256c3ea88e3120623c44a789a7137e322c4888755136a549c6ee851f0cb64bd4afd8439072629fc55195570ed2182c775451fb05e54945c5876b00662a8c85b8dd88a1f21ac0e08f4e853b02ec0898889101631bc000878b1b860a74265976d0a1e1476007833b0f562fba287cd23031a01641d784cd88ca12c2265cfeb17c9084e0c3926907c2084c161429d80020a7405d811318de4384444880910161e2c7e28d23031a2ed46e180590f121dc430290a508e601241d7820f09625b1c8648439001e169c3e787930b2e4ccc2948345099a36fc265945e88e72c845868b6f16ea31d42af436396660d24590435d9c8e2c8214ec0bb0226222440588090002348c0c6878b1f8a2ed46378dc300b245f41d784b1053a1f3c28b873f0ca61b94a53429d88721e4c3d190c7214a117c8a091a510a24ccc51388b50d9a3b6a089c88900021e2c7e28bb518de370c02c8d230f1230c40638ea71ade0d8c41581130a8e1f9c3f4835b06ba020414e8a971e410a7687083450faa24144ab8c77120e148cba085c11ac6136c27d829c86c7188487090a502260d1448187d5144e255c8c44113aab2044c10590388177000469181910f163f1463780590f121f7405d83630226490c1c0810d0032012440293ae86c7222405d87cf00021e2c7e28bb518de370c3f690a50fde1f746918191031a061c02c87890ee211cc1b1820f0116165c1f083e529c20b0c25a8019100a13e42924473a14a31bc870888903d902ee000878b1f8a2ed46378d230f12222405d8472833f1e540cf885088e700043c58fc5176a31bc6e187ed214a1fbc87087dd1a4606440c380590ee222242d381ed06c6044c92183810032) (ReplayFast.packedGroup 6 0x183434d9893097615cc81dc4e32076168285ccb2b16622ca42e084db0b860d945248ab9150a209c41182db02fa1dc42ac8057284a1c2c4bf84750fb21b8436f84e32fa2028400296ff240a2eaa844c001166216fc8448b231bca25de5928a19142628746fa8d611266270c2e185c109b61384849860f0c1a02940ba90b91652508c34d814b0ae625da85ccf512305424e32e8b290bfe3eec3388b32a11311dc463839f263e4c14a4290a52a4924761a085b112961f443c1878b1a46370c8ab81e50b32456c258831f123941e6844823901c5419e0678ebaa0af1fec5018cad2d164daa822d3a3013623140ce91bb109540f6593865b2ced40e6b478861176133be2258ceea03b19b4015869e839319b40e4500b98da000c2e14ff9869a032c1b64f7ba47e21b27b2ce07212648fa70cc7e10fbe13a47904a7d869e229c71e88d514fa38624a8c34f12a13d662fb85df02d203727a7c0e30fd52fe65fc85c28a9f025c2a74bab80422eaa6c8c3491b213c6e8b090d28f8b4c7c3e24ce7868e339a525c6d3149529ce00c8a729d7b12448224a9780322a5a737c347252538863698ebc893f002424f415f82be585a702c29f2a7937061ad8e6e977f16cc6e04b918b663812310c643177d16e61ac8e208b6f018431045b58b722e420b4c5b52351038e2da81688103038c040415982b202020a9c1530101057e0af808081b3036404040dd81ba020206dc0db010105960b28080816b02d404040c18182020205bc0b7010105a62db8080816702cc04040a18142020200bc01702d1042600b8108802b00540b44f13802a04226bfc0e70c8a35fa42ec67310b93bb65ad865d16c93ba65ad956725aa2bd2773d3fd16f53b6eae68828817b02f40844ed396522ce47618aec9cdf08e410b4e55969e5f245924e47887212ba71bd57f2acd056e0ad80809c6b3c3406f83809c3b1764c0694169bff207400496d32ad10d861af83608acf210438983e90acd378627498509bbb205c20b8099107a15b425784ad031a0bac03549818ea2496a0eac5e90b821a7c34d811503aa15d448489810a090446500811118ba2f326e0c0e70c76177a227c3470d961d34776432f8e9a095c491894f13aa2894140932304aa113c1974beb97d64ae26d2c6cb011a4e04513835106a622d445283972e4e34726c3ce6f06dd2eae307860d02ea12ec5d54d77917a2f12698c4470d593486333899918da37d462e8cd1137e3f447e68bcd20f130461a38227182132d61a38227229931d623084ae985b10041a38f128a9f26646fa89331432183430788270a9e052c201919a97df34c41b4456383822fc2242c5b3282e176c2ef92ad09e21d0a1eac0e907a90c8600080090e2a231c4f8856306421e5438a88c70f760024bbb8af71686379450c8a1f1ac222ec82b43218e2a231c4f890450e2a231c4f880092ef25ddc000856304de18244d287990f2e1dcc2838aa9064207c457b8b43088a287c0e98347080201e445d8eef127e1214114832c97732b6c5b04a93858a17d444a8811058a17d41d683a315252b6e3ca8b66952726ccbc8862f112a47cca9b8808934b186c162800123fa1e544d28b610bea26cc44a93e7018a204459e83a329d246824d2c61b0f2a0b144f889a5167927c62fc93e6934b186c3ca82c508ea1a5c3e297ab15e11eee1d185b3307a17f407493670fba5434b2183828f7313c49ac461b858a17e406145bb8fce3dec56d446da18e194a1ebcb11088e2c82190cb4316422dec5b3840118fd030e162832101861e9c3d283d683e32d0c5908583172905862d985bb0c5a545ca4a40c386421fbc40492250f72030c149873b0a59030e16283210fde20240008009244a0ea403187b9226616cc3dd90c70f4a48d46c5879317721d1430d8735134a1f8c549808103e2058428a846d0542176410c95cf01862864ba180f5116a27c45a14a938b660054a4a959309e2145482d94171b8201aa4d2c5b30fd616ec04094950a2a51d239ac81d1349186e16283210fde20240008009244a0ea43dc91330f76431c91a8d8b0f262ee42d9865b038206ec236861b0e6a595cb0b4735900e474cae7446d801216cc2ed85df255a1454062881d0542450410c846d2b162d0c59085831ddd11b68a08a27145a251445d836d20150c86162922507522ee43f792350b660c84549800f07ae1d0439f824b04c60a3c284808102c211b43178683246511b604080090002362c0f885110f961dc46c08ff920a61cd4403846d26f25c1c7be8b3288db201c8fd8a1883e302040b085b30012176c2f08a9f016202d40f887eb103a186c23681c29527142c329829313f7169c29643d78fbe2ee491a800f185a2fba190c2c5244a0ea45dc92350b660004004808b04ca613c9f187df0fce2b6c6168d8b1b8a0cdc1eb846d15260c8428a89fa985b16cc4d997910c5e47cc8fa4a938bc203148f98de12b9e450450c8a1f116a22ecc5b900b0ee62a4a5f7cadb0dca1f9c3ef86c90002002491283a9246a362c5dc81610b760704126977e86570eb491242c5918e0b141d69208858b231c3f797ef00022fbc16288c700120cac9988c2c98df1d0414787ce985b481cbcb954f1432284c3668773185a31bc8ef8b2498df31746fa89032d7637cc33396b6985b2b94a878ae2858b002419582c48b7716ec00b808930dd)) (q (ReplayFast.packedGroup 6 0x57c46ca89990b85389e49285f527ce012444b87710b62400c5dd85970f8d355e9809428991b03445fc4a5d8ef21dec5668a5d153220841a394e91c060344c2c91750c0646a48fa8ddf258e286445a8d6122e6240c71386db077d24963fa810f159a297454c88210c0a355c9f38491075a5f6c59d91a9124a21f48bb88c70b060ae46468ec49aaf2084c2c90e11aae0eac1d28b3b231657c4bd34d579042616477b8d570b053bde4109859263e537c5b4934904ae43845668a5d15322cecc128c29275a289c5128405116a229477b8d88924b17f44928d1b27521fb4bbb88210b0617f48d48e65144e28b445a88a5117648249f38ebca4132da45668a5d15324d2412b931b19da2cecc1285030a024b4ca18839706a638f408288a7171a362419492eea40f002446385b71e4a0b148fdc073039147d633390cb0012160a13bc89b218e09dc8ef51ef88ca521a8efd0c7001e0ce43e444d186a213428e9d0c70f9547261a087caa3531dcc5af51a58ef61dccbfb519b8ee6533a8c4c67b26e145de3b98b48a2eb1dcc5775151913651ac25784ad03ca44be19f806aa23b48fc4375113869e260287ec8850f461fc43e3858b0b1204cc3ef873ea1bb169c3e35065910a1e8c2309064a1a71fc43d18fd7110a4346a559399228d13360ef84cca1274f64808d577247d3e5e19e87d09a671e1c694479f9a661e7c88e4d7d80560762630c34726452ece33b844b109925de3d08fdc8657079c44d8ade839307243f78001166225dc5d98b23065607bc60f8b0f1f7631845998ae504e623cc57d432b80022cc40e4832b08ee2c3a195cbb3039235f45728b2b164625dc0008b31185a0cac57d4d7d83922ecc591933118c12ece4bb8bb3039125de6be89770c0a2b942ff8b2503921fbc6308b2318622c3c6f989a319165fbc8684d7d92ee181457285ff164a07243f78c61164630c45878df31bea286444b800116623e147cb4977a1262c8c6be8ae5202225dc5874ca98bea32a2849c1c9207b1fbc5414d7d839248d457d9011161e45049058b2300022cc461694e92b9a2cac0628bef043235f2808c1c92dba07249989011073e2c8c5728c6196525eac8198c60a02344bc0e44f7d8bea018a542c3a9225d21fe102824280b7171402d8118839307244638b27164a292455c8a850002424c598887f021e5db498f8b33206a32368058a2490ff07245928ae510fe2ca44638b2700022cc48498b2d15722a14a928e731d6a269c6b08b0f164631b46568c3125e21fb4599487f8392231c5938b250bfe225494c8fbb10222ccc6fc8b0f07463d0a0e4d46710fe2bec6468b0f2022225c44a8b29100e2ccc0e48b2d04ae3fcc1d28f7ca02337c40e44c8d80022cc40e48b2d10fe2bec12b8c8d112e37c67478c38991b2c8c4038bea947f2fbca748219202121fe43f83a3161e0eb41d48ae5164625de0008b3118b6519c599487f9fe607220e7c6df010107260e794670391073e0008b31166607240e78b290bea225443f93e7092220445918ae50746316c587487f839e2ca444a81c90bea00045988b2d16662cac57d825710fe25dc4088b23100e289c4ac88b5161e0e942eb4977839e2ca444a81c90bea2ccc5958b2d10fe201c81a808d207921fe12b931f13ee555c58791412e6a4eaa0e7cb2b1666072443f8afb039e0724599887f15f617e4333800116622cb45958a851432289c6b4903515064c6c3ed839f161e450489a844f24e60cba0e7cb2d04ae1d34599866714922ae445a8d61114a09544bb931f1646073ca1881050206266c68e497784ae292455c95571be20e5243fc5f90d2e4f9c3e28b232f562b920e7cb2d04ae2ccc40397852069072659688c7164e21fc5998a3f16562c9457281c90d96292455c8a85039e00045fa8b31164625dc41193a3252e1df44648baf0a7a289c92e9035144619dc64641cf965a1b2c0e750d1a26a3e1a5fac39f2609073e5879141134107265948661165a1b2c5248ab9150a0724826925d179a2354000853d29522cc20e4c661144e2894515853d126e29bc4e188fd0c1e073c0e4814a947f2cb45958b25118e2c9c43f8b330c0a19c498f8b230d9635948e38b0f074a28fc0008b30947f2ccc5958a4915724f245948925912a204243fcb2d16561b2c43f89250c0a1fb45928c3122822fd2492c7ed0ab521fe3f698450fda249443f8b28924b00044638b27164a2cac5968a3f0746249457d4a3f96462cc44638b2712ee573a492cb2b0e9a2c8c59886970d96292455c8a85074a2b9412b89251382286484996fe924b37d4492853d210a170c51f80cf119115ce2b98b30a17317f440747238fa61c8c1ca508980022cbc43c88131b8e16c48a09089247e1eac8778b2b1f56260457d50899026371c5878e071d3e2cb26accc5d209931866308b328b0b161417e8fa08b374aac1c245739492170c413817d0b82208c2ac8ab905b6231447c860f0c1a02940a581a303321d6c34f89c1137a339462e884f166615cc3fd8b2e8ae716fc2b9887d0fda57346ac859a8ae7000459883650b82170c34b8a49157242244d38d61195a24dc4e08fd1104e208c306869b31260b6ca12857327d942260008b311652292455c9089133231b46fa8933137e28647e8860d0d36209c41185530ae60b6c76b508980022ca42e090892172284c50e89331386) (q (ReplayFast.packedGroup 6 0x2b7c299874b2eee277a6abc58d235214cc8708d830ef2208400482b907831fec0cdc65d140628045058cad1ab6270c41382db126e17ac7e7869f2d72256c307819b015623141e0949a8b1b1dc42c685b120221dc4299889b0b62355c41087f9140231742c6865b0b063aac424458d9c4e16348ba889b08ea2b7c29990e11b061de43b885b11aae40f49a487f9140628246568cbd20ce0c8c19f8b9d22ee209c70f8de312b6095c1a7828501225092833d74f113632ec0078ecd099940f644d83411fed389e44d8adf0a6643843b88867269250a43fc8a0917ae16c47138e132499389e43385b10a6650a441087f914122f5c870858315be280462e879f269216348ba889b0ee2387c713903d1d563dc281ec7710356212c755c7930f8d389e56f87792986469270fcb9d20ce45da5ced3f92669219e2d8886695bf14cc91948678682226c70f458d83ce226c29987712d062e74a148d5715be4d842c6831f10ce1ec25ced6830cb61dc44108e27057216c430090930b062e743bc8c5d126621244268bcd0c1e18340d1857f24e64692713c65b11361dc441080090d0619fc2c1800f06721fdc3e48eab140132ee2d48ed4893b1dcc24e4a5d868e32ecbd74533904212a4c2c90c114ba578c44b853322ea2b1c87e92068a67208425498590fde2974af18c3123160d1c2998a27128a430430d9349207a45dc7138227193940f641084a9207a6162299d0c1104214cc3d185830f2612a4c2c8b97109207247928f7d2335430641085330f46160c3c982b914ba578c86091752412289c92f5209904212a4c2c8d6124123df479791a8a41325146fa8821095261643f78c3123160d1c8bb8e2701a2327437b85c6a1832084254985914ba4c7caf14a5d904214cc3d185830f26111c4258a25195a297454ccddf2315297641084a908ee6162299c8210952616452e88952352225caf185330b062a64bd59174982705941604a99904212a4c2c8a9914ba22548d485330b06225caf187ef246a42e49a483a52c62462a54cc8210952616452e88952352225caf185330b0616dc903962b0572304c5094a5d8a662a6486088210952616487e91770fde35bc8c590631ec62a941d593492bc630b452e50fd8bfa3d8a860c8210b0612a4c2c90c108ee462a860d175104212a4c2c911522ee466c7394a998ee24942299c821095261643f7877110fa1f1c29991a914fe072454c918b1ade43048ba4a7f90fa1fbc40d8a7f0b164062860c821095261643f78a99231630c4be395e28a672084254933130b112a625485332352208486085830f461fc48ef90fd2e2a25b287ed5e321fa46a28efc8832393206c1c79121a47e21a287ec8830ee21f243e383230b52427c92e881b2031430625495e32182432eb4887faa1833134254982510961e7425495e3304a337c3bc8cef234914ce25495e310421fec5008c5d0a6635a42c145338a660ee441084a92bc61fec50589c31402356c5018937195a1de400487f10572209cb5c82db080a197496d869f0c1e1ffc8604533886612a687e91a91042432c3d185830f2612a43fd81970ef220845018a010a6632b462e82b9172e2124425925d0cd610e422b9293234a41448c550fd904212a486587a30b061fec0ef889b0f26065c3bc87711042280c5008c6d195a31745cb88491096497432d84570f7a1b0c3e8833f104e4fe4aaf91770572170c33a817d23491ef60ef889b0f7a16bc86450cb8ee2432c8d4889b24a11a1e34391eea19712a43b888212196160c44291ef0f8e196c89050cb9042432c15c88450d2e12a43fd8a0118ba49a422f92932561432e3fd85338cc228045058ce518ba270c7e8820124b512a63b88821218e09dc87e858324124974299800f2536462c2d390dd28421f2c86584a9228e34fa299d0c70ee209dc8d4882121fa160c8e482b906721f2c2ce85331c5543f644290fd23bd48263b88277241149a692e834f08a246a43fd8a03140232b45d192d724d147263b882770012472492e88210b0648268cd90a6a3931dc486391c908ba003c2d3920921b94726004877104ee4724958d18b253720842c191a92336277c64087fb140628045058cad174635644e18bf7216e41728e4c81d0ee209dc863835908222e641ef815d2536022ca1085a723924dfa94dc00f06760ce415d964d0f9615940355293903a058c5cc5273996205dc3ad8610a4b71de4826925aa4d3337c42687790cda4694910925d8ee62caa2c7c5950b1e188a92dcbcd234928be51787faa44b431c03e86529fdb3fb42f44dbf9b7e1af290fcf25103a16cc7a65209892e1f2a865c3410ee21f2a76ac8852cb536463e48fdf0f612a6654c95e3244a1fb490f4a9990423b549a483f706921a5c92d82b9104e2fbc50c8a1300460b64113821b128a24cc54c8acd0ef248248bb8d910a76432c3065209a41217f47dd9224a4130d948ba92092449496e76a83650d2e002403952338ee62da2912ced506ca1a5c0394ed59042489476a8582a44b0fdc1a4882100120ae44138a131266286432e944d12053b5634b919b07ee1dc476a92610f26578c44b9360a43f4c7c5419175241a45da904d18b07ee0d248c3946722ed47d67dd80729def22f46c24e27893a45dc3f78c31231646a4410931f22ea47d4739449d893a438449291751c4e45dc5fa918b01a2) (ReplayFast.packedGroup 6 0x307c7a1981b256d352698f86051f762d0c56e8a6d15522d9c96a8b2103de5f445ba87d91d1e59545a888c71a9242940e488071f7e3cd296acfbb080228fc4138bef143208646fa89030d921c3c963c4db29a528fe2008a3ea5632b0c306529b8d9a600a009d4d325ce136c2ce801292f725ec271527b868e360a919c7ef246652aa642c81b0116021c19d8c84a4e70024934c00116f549762f4925b9886269a919c5f9294213d407182051b7106b658b81ad15d9485e36e8d4ca4130eac85c51d18fce1b943718081043d46a60a082c0a3371b4cbda518b9332356c17c51778dc61b9404041ad868e374207ec0fd035945d640d9614a197197472050c187ee5eba5e7cbcf2da6189c3158591001d2f3e0b18bce9f13101c90b927a9c771d3c9864dff97663e848dd925693fb206c4fe4cc19a3a090466085e1070213bc9554d1d870634741c34d758cba199c6ba466f8cde19cc46a4b83903a3c943f79376821b2e0c0868a2697070024b138b42821b00245a188c71ac20434bc88b390cce2e0cc17410d939a2cf40048b43118e136c6ff85d90c5e18e459c8b410cce13d42738b3b2556589c5128cad104e0fa4086838515fa08648e84dff967a231c2d99619116a16cc0048b4315ce17e427385df010237fc73c8b229bff20741ac85b3001213c49ac8e3b02ba37fc1f04e3b86b24d6403590ad28560af45738afd13ea03fcb304dc9a2561c3c38582050f661d026d2c361314134763f38dc9255520ce7e2842d1065073e37081ce906719347e28cb9048220cc1c287e7255626ee277871090673f14120864d1972176468e465f902e26ec1ac865f1f8a18e441982411f120e1468ec7112ede073a32fc78312c9167e32f859f0d35325640e83e6978f2be44a98b1d0f5e2c6c3a78ae30ff228245eb8bc7162a00247bf8b20978f28046ad8ba316222c7412b8ab5148a03fc9888a471c751ebe4a98b1d15c62c4457c8da5192a1ebc58f87fb1402356c07f8e7b1cfe3cbc5238edf05f22c3c32d8b1716421fc440d8bc70872220c4364bc79cf603fc50688bb1406279c55a8a4515022f1c1cb969117da1f4c1298079171a24c45d7853f03f61de43b647af992a36945718b1101fe39ec58787af16420f5c61a47af902e1fc468e8b1710f247243d687af216f48fcbd9800e9a3b34745884c9592a6325458e4da592a62c7458a8c9515c603fc58e8009164236943c983d7072e092c3fd8a011ab638b609185ec92a70ebc5718b111c5a254a833cf25039138b63f7880f0bfe2c5c68ed2f51d69254e1d78ae316222be458d895304ae231c58a80ff1a3a1fb459083d72d9e0be268ece2d20662c5a4a9caf91636095c02483af15c62c447f98b190e9a17e440787ed16420f5c07f97ab072e2c5c4a98bd715be34726d2c84507ae402212ac74d04ae09546d2504b8e1e1c4c3ef86e10dbe34dc3c3841502b227f2808c74d19693ff63d5923e9f2f10a47444f47863e559276bcb1b26322d2a763caeb01a22d12708ca19144e413482e4d8399ba1d9489c4a538f52294cafd4adf89f6400a492c8950bea20421e0c8210a660a04c2c83c122ea1dcc4924a9990420a04c2c94670b06043c01595e30a662b7a1e0c02b2bc620841e08583050261646c188951531360e01595e310420f042c1828130b214cc0878adf8ee2163454cd7ab235116362d885ff0fa220449e28f4687832084140985910fa1fb401595e3253246a42c68eb4850300acaf185331b061de44108ed70b06002415c9011078250a41dd8a03195a24dc54c828122ee209c65f8f4b1d760b6c462805711f225fc98e84bb0ee6138a140c28110423b5c2c185330056578c1e083bb1402356c5048bd7197a280c65694292692404400482b90fea2b7c87087791962377caa783e923160d646138a47234a3b1c10c8ef08503404454c853321c22b7c1e09429077628245eb968d1406360c8ba900b050245da54cc77900da01bc03891a4850314cc01595e307820eec5018cad153203a44108ed70b063e5c8d488830b6214cc01583c1077628245eb8cbd140632b4a14934915be43843b88cb12a9e0fa41ac83850432384412b879305020c8c3e64f97904214cc1e083bb1dae160c00482b921c2360c3bc819a8783208476b858300120ae47cb91a90a6643846c1877907813e5e4108ed70b0600acaf1853321c21dc42d888831f563e5c3e3923f0f522e7400791771c06462c3fd8ebb216a280c0628345195a209caa783e9103611a41ef8ffd0709404601590cb2bc50f561d083d49f9f112c8254ed78ff6280462e802b2bc6382456f4eab8896604a713d38d104d36de015982501191636333865d1b6d00ae713918b104200acc2c858d093a2b7c299931f28ce2a0c2fc91750b061f6c9f3934901fe095c9d5894f116a113c51397771091389e2c68821005661641cf8e1f8bf24c6a2c6c821005661642c6839f22ee14cc24e90e1263e45d49518aa68b1b20840159859231645dc24e8e73263e45d224ec821005661642c6849d2351355e1a3822712b60cba2c6c8210b1a199c2c1458d9042002415c858d0cba46a22c6c82100561274c2c402b9aae20842c1858d23522b7c29990e11b061de48cd8e1f0fee28245008a0b19ca2f5c62e89c31fa25a845e68e65216e4694a6f802b0efe3b5c3514e1f8b1a20846ab85832352))))) (q (q (q (ReplayFast.packedGroup 6 0xa846f3804102550a9e2738ab70bc108be0048001026217e49f38b4316ce0cf42d98b7b101e1f643e28af701fe5f1c0e98b332fea2c846738439251a47cc2f084e702ca08bcaf682a70496010432cce592755160e09883a33035124e0048c9916ea124c5bd88150c6618e45da863f1b365dbc7029103118e090411e87e70dbe2de45908b0d068e2e9cab1843902ca4a12249cc990012124c098919d118e34dca0b823d2369124e0048b790ff6280c656800910b220843f386c9104e0fa4249955f282e2d9c2c183c91665124e65688210012216441383e91f0a32645ba8b790dc21b7c3f387df00d2019478a86591c3a2c844ed83471bbe059494283e52da62d0c21c979905be36445d384931cad38761208e1d0e253c566568c6d001218bc5a88f1504821c4c91883849e2b002459090672c6d21660048c991e2a2de442c9087164121660048c991e2a21645bc4f15801204c434588c690b33efc1b2800920ce21645a8868b2ac6207478a4859904216fc3fa88589f7f00241b2882119323efc463925516f13a6e3a78b0c9933002436e8c991d362de488190bb24ab2c845bd91179c062d0a881cbb51b36604274dc00902621b749358b7b03de1a2c5a8849f0c0a4e7a64cc6dd00123a6c88190bb193204c2881cd9b2e1942ee0048b790dba2dec843d775282e1fec5018f5b98da32b47c292c70e153a6e00490a11642283c74d8af70dba421c5a880d11eb5428609887ef2fdd3d6e5bd8b790ff6280c6368cad1eb61722843c6dd1f7f34cca0b4e9b9d363efc833d55f11360cfc3c38ff69f7f002450786dd0c1201ccab18dd71e2a0024098885916413c56a0b863b30221e1c2098bff09de6204170816506c20f9274dc6dd1d361a2ea0b863b0d152166004885916f53a6e004920b16f22d4436e926b16f61fec7c98a029c0b366c65c87129b37136c00486330c722d446cd86dd01f24dac5bc4d9b801249ac0988b790ff6280c63680090c724b1a5e7c29f103a445c702458380121a5c74d8b2116f60ee453686090a0e31b46568823104e1dc42c187791e2a509423a8bcf0dc2366a5e7cf250012227440e829f1f7e1b7c0b28bcf210e53aa7dfcd4d2eea5eb46e696fa9e2b00249748b509d3700245bd8f2510b32de43fd8a031dba00245bd8b5118da32b441388591d1b0d9c2e1485980122d445bd8cad10461dec53686090a0e31b48af8aa910b12f2e40e81631795216663685c112b6156442c4e57b15e2c326c3d0750676188a6b6d71115ed332683c84f51066178c0e780eb1972332442146638cc6508a368c6d106aa36526a9c8af119223fc45384bb263935264138b7a9807207431781630d06375251fc0dd0bc1276e4ed8b328e070bb40c7806a8d1f1c0c88142838b82136c34d8d6d0bd107c68ec8b46826307c41418b21026217e427a8ff31d364d3c69b852f0e2616b4347413183e20a0c59081ef118e2d740008b7b02622d443dc8b4316ce28fc30297d1074a35243ec90a5069e3e4c2a74a3f826207c41418b210f7207bc418c8c71db11ee60f78b67073e30c498f8ff30fb21f7457b8b51118e595407f8b5d28d64b6cab789a7018a3a32141c00116f604c41418b4310624c7c2fc82bb95ee2d441a380d11ce645fc85283f720cd0a0e0008b7b03e2100415d8ddf14320a0c57b83471a910aee0008b7b068e28fa0f8cb0d16de0aec59081f116ea1d343dc8b4300022dec5b785831ca11ee63dc85f905762c84418c8972b791ee60f88b6f161a0aec590926916a22dd43a6822715ba29b455487b916864c7c41847b9844e10046ef8e5117de28643bf834d069625146c3933683e30aec59087b9168600045bd8b0d16de089c60181f08f734c7c3f78b0d16de0aec590822715ee2a0c3558b5085770aec3f78c3105765b740988ed908ee49ca2c7d5c925550aee0988fbf05761f741ac97d10002395a15dcfbf16862c345ba825716de1b2c09882bb06f2163c063835d0391163e8528b5d074a18145a18b6f0d962d9c5bd880f0fb65ed40e4858f16a24a8c2a7ca6d134e26fc5cf85eb25ce483c34f80f50206153c0e28f150271163e0748e5f0f7217821bcc3a5118e2e440748d531cbd0aee7df8b43161a2dd412b813116ce012457b81d301fe3b6446385f90002395c1bc859d0b5a169c9ac82bb08720e5c4aa89c30d490aee40e83df07c2121415d8163001d0de640e88c70b6617e429793650a5a13c404594e10b1e165c9ac982319260de4a0b4fbfa63e0e7c5b78b750d9604c457b8e1f073e2d4446390a5154e31b44ad8e412f8a10440e44f43846e01aa660c0e91981368e12b8227089e42ea6a1c1c907ee30924edc6a9164113e60e9811a826317fc7df412d8bfe350c9b24063912a16c44ed806300d215acbd6406393b604b47a185ff112a20442d8806324aa1af409881dd03c64284801800f098e368c69b84f880c704b42ff88951e8616c400097c300c6231c32b81e3256d460e034856d2f59276e8c188950b6217fc4088f430a5e04c43628595025a5f0c03188c70d2a021c3d89488825b3d0c2ff8895102216c494c87db13b61784096852e93b722547be8f430bfe20442d897c313b6400c096813113664ade36292b70116021c34a52b7a9123be43d849db93b6022c2cb94889e8722542ff8c1f1e8660126a4c6051f7635242488fbf912a) (ReplayFast.packedGroup 6 0x280c5c38cf71465219e4e18093012e219c56489890d45219e2238abd020e2ac45e08ad90ff6280c6568c8d07d2219c4124c8d888e2af444d8447157a041c5588c4f074e492a627c0910126406c5564bc18fae1f7444984170a42465441f4a679312341a4f7c7832079262632e86670a0d222644f888884ff09fc3fb449d91360d045018a01195a317442588490872454425683e9104a349424e49719f8607946919306913f4e1411880e2911303a49c2823b28f51eee9a092f28cb3196cb4142878e9e1fe213fca0b13865ae2083c28715aa01b4037804d00e2012c0278107159e1d3c3fc8a09197a01b4037804d00e2012c0278107159e0a1c56a874f04fd0e660488093191a2b02143c28717810bee200955c850f0a1c55e82fb156a01b4037804d00e2012c0278107159e0244049931f155a03fc12b865885f70a1c55e8093012e2fd498f95a715922ab456e866714850a1e1238ab5050e5574b4d83e907e210e455c8359088e2b743f697c310fa206c436886b19fe4a22143c47504de25c44e18063050d0b467048ace850f5ae4564427f812a0244168424788024244aae4107820e0d1413f8ab5050e2af41238ad500022b64200889f2aba22244b78219202d091e13f8ab5050e2af412382fb19d63f5c56c8771113d0bee13f8ab5050e2af4083834504320bec56c84011a06557217dc27f04de041c104824305da091c3f3912b0e121f8c4db8e83111e313c56e424784fe2ad4083804d00e2013c037804b00da09bc123428784fe2ad4083804d00e2013c037804b00da09bc17d8ad50732091ebfb828715b233ac1048246873309fc55a82fb15aa041c3ee87e704de1eec104912b04861c2427482e706c22ae486992b315ba14449c783988f7709fc55a810719d636e456c84e906c2473455c42fb84fe2ad40008ad924162ab408387dd068a2a0c5338ac1043231ca14dc0910126406a13fc10704de163a083c27f05362b540838219009a013c036806f00e2012c3dd97f68537013c036806f00e2012c13f933100022b2456c91a513dd09fe08386dd043209bc04a80910536595417d8ad513121fc456e87fb1412280465e8c5d04fe092c3298793218e21244258b9724be196c21c8ab9158a058cc0f498984de041c14d86dd11731cfc3a287a7228d0bee36e87ef11721d1404391468537142428584fb020e1b74b2a854505361f6c3eb87ef0fe21cdc56a8add26e6196c3388667158a2b2431185b12abe0b9c4c5429b820e1b74137898915aa4cc400081ef15922b641928ac105f61d0487982050e12144414d824285f71b743c987a305f62b72192d11524661ecc1924c4f9592199c683498989f61b740838219012a02443fd8a09140232f462e8d5b04fe17b412594ab20d61e4c8108adc820f041c55a8c4f15aa34fc56c82871b0e2b32143c2270ea2262468982869b0f313c56a8d3f15b23c7c7eb4d3f820e2ad46278ad519d70134038804f00de012c03691192fee089c3ddc7510f75313e5338bc180022b62533c88926622b244f7d2192d71227e200801d803a5572444c07100de01b4027804b0ee23f5c8d24107820e2b5444481071117000456a488988ee2b62083c04d009e01b4037807100962224bfb81070e56280c5058c6d19e203140488093023a2ab407485c31581222608380c50122024c36e87fb141633c45ff811d01ca2ab2083c88915b24bfc1c28abd07d210b4217955d12de33943958acd0dba041a444c38507d241643b88fd70781216684b87f690632b2456e86672b591eee3fc8c4f050d1ee695587388c53299c34f4583873a4e1a2a7c39b1a7d127ea0b8d868423209c41184050efa2332095c5f30fb633aa066c06b27f233a2009c0130bfe033409541319116202a095c0130262225442c40cd802617d444a88090b062042009c21102624f9c095849f1db204ac1088131093e2d7400080cd16a24f9c5a18b7b16ce29b45548add021e18a459090a50026402c65f854e8c530844098800127ce2d0c5bd8ddf002728744e18a191bea0844098812b093e2d740098b66825704c409592350f89133e1d680e91cbe4d9c3dd82bb8bc218a44f7412b826208449f38b4300022dec5b38af702560e8c63582bb0fae5f1c24296b3166504ae5b3813104224f9c5a18af703a62c8415d812b0b66176c2ef80c523e6227c7db92ac857704c410893e71db108462fc813116a21814267821111122c842db88308423181415d8b6f0f722c845e0821121491ee609883a915ee2d445b390a116ea231c3658b5d214a3cbc72089a7166631b44ad84112f890aee09884cf16f60aec3dc8b209c0b1fbc36e985b220a1c3c3b882191ddd0aee2fc86050575366e69b87872b81350e2f992f299cf54fc3894c99a6ea48fa5c7d2f901c52a865508a65171d31fe435886908c648fa5dac68704ed276e3ec87df10d9216606688108ac74e0c2b1480faf823c72259c0091521124e19c889b03ce4e1c259805929250a865a88b7b15ba29b4554900a845f01a4032865682570024098812b118e16dc24f860504230024590800116f63c941b18b5115ee03446a1412b801204c4249861b0b6618ec2fc80090262505c317822f075a0e8c15393e7168600045bd8b2108022d9c57b81d30b060cf42498b6f0c1203fcbe38c7f1666375c21c83610fd64a140b2820b0422)) (q (ReplayFast.packedGroup 6 0x2ac204ac03d0129024608e8ac8807b0074445402d820e2ac400e8ad5005a018455a402d807a21140838ab1003a2b543f78091012604c455e802d246a32a4556883101fe147c4e0402d82622af40168ad9007a007456a8ac1041e2b147928ab91f4e0fdc2288a2510a636145568ac71591083e0988abd068e00f400e8ad50fde024c04b86711bf22ab45638ac925ce343c4e087931ac2240c82386c9205104c601e802d012b2b64049844721225242016c01d15aa02543f7802d157a04c4564803d0126025c4c486a3138e22ec6274095807a041c558801d15aa025404983a3075a0ea455a8aad157a111c1a384832de225ba01ec1071562007456a8093012e2b74be18ac9007a2b6443a8aa5155a04764c48a42807b00f455e8add003a2b54c23801d15aa041c55883a3048e2ad201ecadd003a2b54440801d15aa1fbc0838ab11d4e2ad461c83991361007651a804d009e01b4037807100960074bfb803d0e962b440838ab1041e2b6408e8abd0682226c519894b207a2b743c990c70ee2077c67e87fa823b083c56c804d009e01b4037807100960074bfb803d0b621d2c5688095023a09fc56e888304da1f1c55c8771001909fe8f08c4e84db1fc4675420fa67a0134027806d00de01c4025801d2fee00f444781071562247455e874b15a2083c1258ab91eca3ecc56e88b512de313a08ec04d009e01b4037807100960074bfb803d0e962b443c987a30e2d00f6026804f00da01bc038804b003a5fdc3fc8a03195a0bec01e88171bca2b6201ec20f020e2ac412587f9007a283445d8c4f157a0d045018a0117460bec08e843907220e5c1a38ab50822299c07f8ac90b062ab208ec10715621fe401e8a0d1176313c55e834114060bec08e8ad91122105c67a84b0823b0134027806d00de01c4025801d1eaa5fda01ec04d009e01b4037807100960074bfb87f9140628045d182fb141a22ec6568add103600f455e8867087209b46f287a3023a2b62136c81b041e55741f4902f2dda09b41ef87dd06b2296c168403d95ba206c026804f00da01bc038804b003a5fdc107824b110a41942308acf18761e4c435827f00790bee026804f00da01bc038804b003a5fdc36683c915710b4655a82fb15b10476107824b012a024c3f8811d0872120c8518abd08c22ae208ec86b10f228d200ec1071562025408e8ac10f7a2af416887710f061e1469b8ad9003a00342008ab9156a08fc075954285a31ef455e8a35020e2ac4107824b012a024c1688add19f610e4241896f116a3ecc95c8ab9156a353c67542d18f7a2af40838ab100e201bc036804f009601346718c4f156a25ac90b8c5d05a133ee4419399223a48fc3d189db244e09b23dec107156228d444d8cfb146a047456087bd0f0e34dc9fc8d0383ca350a67eca03140232b462e88251bd6212a4a8c65b0dcd1ef644d810715620d04107824b26c23f7c3e8879319061ef44a88ab8823b04743fd4ce3841e092c62784472cba25ba08eca35020e2ac4107824b0122024c5008a0b174633c46718abd0682226c6928cfd224a2ae47f79445156a5aac55680d1023933f651a81071562338c55e889b19f728cc56e4ce3941a22ec5008ba3041e092c7d9969b189e2ae421c827f19d62b72647c5a9001d19063209252989f025404984470905166e41985e309ee13bc401859a841f083c51aca6715911c5e6478adc841f041c558820f15a21c5c6718add146a1e4c6478c4f1579323e2238c8f2d3528d60838ab10e2e083c5688ce315ba50844a58abd088e28d2671c5b1110641ac3d18fab0fbe4482519c5b11f5648fc4a5903d06821ea400781df099a0164361420f8ff6313c55e8717041e338c2838a0b138628ca107cabd041e2b74671c4472d36382c4b5420f957a338c56c820f26ae33ac21c8ab515725a6c4b586d32da1338e8f08ce299d7206c44191df071e1ea485b4ce3812a024c241909f0872111c55c8add1036220c1c78f7a96ff454c5bf4c4f8ff6282c67881071562313c5e0c34119d52b363ca8c4d172d29c611f837f0fce369c955471780e201bc036804f009601345388bc1159e338c56e8ab90e2e2af41a7930d0fae1f640838ab10e962b347d88885156a4fac8e68ad88e2f0d3c21d969b12de22d46728fb30ff21c5c4814ce397821fd442287f2923b40f448e878918f12f065388ab90fe22b742288bc119c62af25e0ca711572041c55887f115ba26a45138b971b0a2f02646c9a90f263dda538ca710872338c55e846115ba338c55e87fb18be3232675c3a71a1529c613f8a710079338e8f0969a991b041c5588a6710962f06564829b8f26252a01ec7f5020e2ac404a809313521fcc4b789c1108a120c2838abd14662f043fd8a0114162e8c678829b155a011c01e86011a823dcc55a4a7184fe508451ac1071562025404987fb1416283467888bb0536120c55680f1157922b620b87d70fba02648ca883c90cf1fe4671969a84ff33f467d807100de01b4027804b009a31dc483886715ba1fc4567829b155a22b413f4a3395921974ad6427f820e2ac4038806f00da013c025804d14665fdc3a586cb04fe2e1c564838b1c7223d2519c7d91a52487456048ad8fb2041c5588a7100e201bc036804f146a012c02687712a3a1f4c1a3835107160d4c55a85ed0a0222b464b89192fee041c0268e4b0e96) (q (ReplayFast.packedGroup 6 0x2cbc5b88b6b0d960c2a13fc28110e10756442937482f7082c06d86df048901be01d82a100120bec037842704fe204c3dd406f85420bec004803b073a043c1b28475081a1fec5018c6d195a24dc1ba806f03aa10e42318465001e05ec5938b290cba15ca0bdc031003a15c43fd8a0b138628046ad8ba3069e428c1c9824b284250245cf810309663e844c784bd00a605ec31444bd803a00c47d088e50ff6282c4e18ad301aa1a7c75d90b28967094c12e8b0683ab00740188475021e002403783e9110a282c4e18a03126e32b463684af095a07140ed8339001e1ea4437865b0ae6075434f873286eb2214004839d08220d6464f846106ea3fa40ed8017002a036c1c0406f940632b403788271dda075600e80311416270c5008d5b140624dc6368b5b161629a45a781d516c910361ce84b286eb104463a42fb81d20e742fd82fb180e133ca3584f10bc2038ca3c83e90ff6280c6568375069e1ef21baccad12b6209cc4842a185420dd42fd8b910846133a1bac2a106ea0e74087840d0a0e12f239dc6671a2a0e2c2f5451f803a00c41a983510fa6280c4f3825115861dba25ec7fb1416270c5008a03195a339423a851f097a0d3c39d87bd87d21044037473b8ff6280c63697c5097b00c400e87fb14022e8c62e8a03195a31b499192d7097a2d9452c8cd120ae209c4119689298d12f600e80310ff6280462e8ba325ae4c8c50589c304023e844bc8a0318da42d47b08ca70b82199c25e92ed00e2138a28fcc5d168e2d3c6ac86670d45141e50782a0881b043c507801d16a22d9c536847516f61fec9b58a031402282c6368cad1ab6270c41390ed2d122e7c16d8559175e433c4c8862885430dd408790a50a0e147c206873b054231ea39dc03b161a067c3dd87df0fc6205ca5d8b332caa444c5b7440da14a043c23a840d11221cea3ddc8911f461094090473b873a1fec8538a01141631744e1884d087237745c292af1651103601890a50ff6280c5008a0b19ca24dc62e89c3109a2f3422c873b16b62d3c5b2860f19a23aec206817515a51cee00e80310d461cce5a38a5920151a8e0188bcd1fa241ea2b9cb27164a15cc594451f87d2104421387fb140628046568c5d104e3524abf941e8a0f00ec1ce85fb01d2579417d84cf180e0fa4a3584f10bc21f94b2a85070a3e2dec8478cb08a3f3c745938b311b6e416212cc5fb099d07568ff8b9f04b20752283ca27144a339465687f9104e4d121bac89b06e913e600e8ca709f1129674b8b4e86eb0e7428f827f0d4616ac3dd84a50a0e4c9c2b6860103ce530436284a30a4a3be4917869502720dd41be945d01761424399873b042e036a3ddc39d0a0e09fc35185ab03ce180436293270ada1044257845f001e1c5e2cc87c68d471804a3584cf0a3e079c1ce85b125e612941178359297517be6ad8ba31f3a0be4593451fad060e7433f8683001e141e30081e70b62124c97944f9a5d25092267c2fb29c509fe300827e8967221c0f38c992d010b4695587e90bf60b42252c60103ce226c97993d9092612bc91f94ef0733070434a42fba5561fa4168c0e91e5509fe0f3839d11261eea107d15b0d8904769558e34820f224c48e4037867e3f0a01ac6dd0b1e5954bba94ba8067366464d403184fe00c46ad8033006e00d455480091522083c2f8403587322a540188d5b020d00c608e8a9d0fde00c401988ef006a2a241688bf519522b1c5408a8d248a29e2168c0351512266408e8a9d05a2569c4408a81222a2a346f98d5f14f10b4601a8a89023a2a743f782d115020bec65242d1952a2aa433380370bd20b444d742fb806a225c544403591de047454e803500660e6454a84a514f25b745408347072a25544838033006e17bc96d866705f51296018803309f10e6608e933115390bee2598aa885a3255c5fb40df8e1e1c4c3f386e10dbe34dc06f838482630e6c538823f1d5251aa08ec131152200cc01b827f041e17c44d788f7134e31b408e8aa92f862a54018976d28ce29e45468df309f22a04ad38a8884ff48a44838a0b2385091e8da823d1f89083e338865d00265f0c54a413180122aa408ec035006e48a44d58bd719d9041e3338033006e17ba04bc0e9133a222402383a103ba4aac79f813a812b1b8436f8a3e81270d449ee40918fe22a6c6de87df06221522038c01d1ab617ac0818c5d19a221345e6838b246d01be4138b3080db4bd458b404f810e324a026d15f0206462a025c00116b100f601e975308b60d1c964868e807b07245cb8a27144a22d47d38e36805b03fc1cb81ab1cfd007e00e801f00622ec200ec01d15aa00b401e8ac5118e012c2fa8094809700b401e850700da01bc02680710096013c5678093012e2b244c4956c807b00f404980970122007456a85ff0239025600e8ad52f862b7408380951561047600e8ad52f862b740838ab1023a2b0404ad3e7124a2af41d18094823b00f400e8ad52f862b7407f8df9186a2ad422389f7157900f600e8ad5020e2ac4556803d09222b2201ec01d15aa00b4556803d118e2b1408e8add0ce22b040838ab1012e4b9c4e08df51ac2181402385c1094a17a208ec01d15aa041c43e89b0807b007456a8107156200f4b358adc807b007456a85fd020e2ac41d6803d023a4f9c44a90b9157a1f6c3ee84cf012b025455a411d803a2b542fe81072fb6) (ReplayFast.packedGroup 6 0x38ac4cb93b68e4b22ac47f458d8e4a2d2a096c64b1f8a31e43c7883c803b163498f801d04de16343f780490bfe22642d89305200604b45dd8595094e1b1200ec58d003a2ac475b8afe956316340b48ab11d6e2c02558cab10b1a1fb40098eb715f237e498f8ae095632fd42c64953936a2864513860f0c1a3c74558458d803a1fb400989530b1a2cd40008b4f171a2044589458d82d21fd42c6804b0fda004c0b48b3712a62d6c5c6881116292e3624388b50e4116363f680130b1a111c4088b111bf21244573458d8b1a20462ff889500c60e8c408458d8002254c0b487ed00261fbc44a84910b1a3ba43b88be695bf236437c49f78ce24cca4a9c7ed00261fbcaf4895309222bc24a9c1690fde1fb4009922316ad249646586f8803b3a3c00e80930bea27dc03140938746249200ec491003a4fe400087ed0bea004c3f7809316e62c6c5788c5b12a62cf2049c01d27f217d40498953a7ce0cfc024812d912a16c48018fe50b2e04b2049c0010fda004c3f780930d965d845b68b3b18b62bba049c01d27f21fb40b480130fde1f5c3ee895301262c445738671068e37444818439100e26d477d928492a7000444a8adf162a2c7c4a98671067a4eec3b88ff695bf111c1a38adf27022a8a56fc4471f062e4200ec4910fde1fb400981690bea1f6c2ed84db0bbe031400e91f315be2cf45888b3b15ce0d1c36580ff171a1f5256fc7db0bea177c8f987ef018a225448c87d70fba4f9c0248ba916362b8c57c80ff04ae2b7c4ab8395072e450421c9192975301243f78bab15e203fc5d44bab868e01245d480ff15c22bbc11386cb1a592ea65c68adf935e2b7c2f84b8d868e1fb400987d70fba322c4ab836b07263e741f4843907c20722049c5f502d21fbc3ed8b5516ae2cdc58a931f27ce2a8c58082570125246632d9334803b000400e90bd0ce253a458a401d888e00045c68b91109a31645138a2516362914bb08b19139a22d46b08cad252e17c400e8919072e1c749ed86fc97232dcc5b68b1f0d960d1c4a48e14971b03fc2238001109a289c10894e909222b8a108cb7316da2c7c36598028127113c62b40318062024a038c03100e1007600e8210954300745504b85803a433a56ec031003a354a337c031003a19ba56cc031003a402a12ac01d04a92b56018801d1bfd2b4e0188d5695a300c400e8e1094fb00c400e8a7c8a7f0074018853e8b0b00740188584865f00c41974acf803a00c481c4ac9806200745d54ac780623482562c031003a4112560c03119e52af60188f688d1300743444ab9803a00c484d4223803a00c41114251806200741284003803a00c40014ab5806200747ea43bd803a00c41de43db806200741ed4ab1803a321a397c01d0e5d099e00e8266877f00c400e83be955b00746c44aa98062007496e4aa5806242aa29ec0310a792a7600e80312ded102e00e840a952b00c400e8f3c952700c400e96a6952300c474e419d806200740ce4a8d803a00c4b494a898062007487b4a81806200748dd4a79803a00c479a4a67803a4f2252dc01d2849103e00e840e948700c497d4a3f806200745d44a37803a00c47644a35806228da507c01d006249fa4cdc01d1335271e00e8031235d26ce00e80311e3526c6018801d23e126760188ad2932300c400e9180931300c48f440078062001a455c031115525ae0188e3c923b00740189126914f00c445348d980622eb246ac031003a2e32466c031003a2352465c01d00623e82458c031003a22c2464c031003a232a03cc031003a01e2457c01d115d231600e88cc80af007402b4875803a23223e2c01d175d1be600e88c4890b0074018905c86f300c400e8dd884d700745ef41eb803a2f520b7c2ef26a905a63f788c70fda1f5c3ee87db0fb207ac43a89b32f2217d4956915902c60de40b782f105de0b941ef826b02d2236405994c5042d09aebc88a9304d657b4273816486f31fbc46387d703d65e4443a92ad0bea26cc46c83791526018a1bcc1830fb605a48969881016504364aa810c86435eac57142978f26213a0f5c7ef118e17e40f592770fba1fbc0f588c71d1e0de41e085f90fae12143f68013052e0e8cbfa959507d220a45098c5d2c4e288c19094da83d71fbc4638e8f06f21fb400981eb0f8a4c7c14bc3c11046284c62e962729b6199cbde41eb8fde231c2fc87d7090a019403487ed0fba0a5c19f889727ce012403981c9288a2f2c0f58331001e169c79d87ce852f1fbc4638e8f06f20f0487085f90fda004c3ed88231432284c4e68c5d2c4e196ca6d94cf123a178426d86f90e9a2554223884b052e0c861908ada92ab35d459c491d8fae121403287db054e47cc6ea862d1e9a31a42ec85870a490de600087ef118e17e474787ed00261f743ed8b7329ba2db48fe8849144a0de458f844f16161f149f38d8a86f30de493b8d8a8923124498f806291df225c1cf87ed00261f743ec96552eea3e54a35806b109a55bc0c48e469117166434a48758c5e231a23ecb192be22cec582847d16d9219e20890de895308c411c827f285212a472647bd8f7a2daa418d42910e11ef65b886cb09651eee300934c896712cc5b847339ed62cfa2b9d3f92062352a283d3f90be6420a267d05f07ce12f60dd928889672cbc59f97b51611103620e929102410bee1a78b2e8543567c5ba428196f2)))) (q (q (ReplayFast.packedGroup 6 0x8542738160836b002400981692c4e21244d282691921030e40e8163023e00240b4802b180613bc0af8019011216cc3168c691f3e135c7a7834502c217e40048215142631741e080130b66178406280c312aa35a45c440c38012004c0b4962701864aca0b0c01329ba2c7c6c58ee716da21342fe8a270bc22514062836d04e655e208fc0090056300c277811f025e049ea6e8126825f37ec10a41279dce334c5bd411f96f20c5c5bb98592c0258b480a402b82be00642778c0302c62074004845f252600ac5e18639023e07140ed81610bf2049c10a8a19143a33944e187fb16c60c5c34f412796ee537475c8b64823f117c40e816300562f0c31b961d2cc60b7c04485b30c5a3e7c209815f0032021c12687dd0fce070c25580bd024e047c2f0402b88be4a4c0af801902c616cc40e81b5005641d45e785410bc6176c21b94452c3a019416f8ab7025e12aa015c009103a057c00c845f02c6021c12687dd0fce4a4c27785b30c72505c31d86370c320b1c209961d05ca0b7c149802b10aa3afc15342938ba61364790851701761f2a0dfc7750e5d00ae0da84ab037e196c99785b300560eac153402ba1c2002423a85b3054e363c149802b10622de45b58b71163a2b4c584429396ee4d14a6a42158782208a09cc139026e0a4c1d8415f86c2058c04485b3103a1cd40e08c9502be085428c81690fd514c62fd85e48a3316cc40e836101121cd40e0964520ea15140338163192a057c10a92ad19fe196c2f185db0fd6146400483e909de300c0b1929313fe03a43f98d8b0a66209450c8a1319ca31743fd8b792c02213228cc5fb156513be0b180890b66207428c84ef06c214c49428c950fb2505c83a854502be1584103870c89df13bc36f80190a32058c043881d049a0d64c089663086f006404385b3103a505c16190750bc64b0c2a09441031e511421b4531af72057a28cc81d02c60704b3185b30a3220742d995488a330224c0886df0e6913968bc884c889f0bec6ca439f8ef61de437c431796c6534432e800916b10b4e5bb8c2516390aee23295cd1e150a0e007807d062e370212ac1d103965da437c421190f61184456401dae3e17b2001c7ed002605a400e90a500020e7c001825516ca2d046b48a27145637d46b089c30c0a08441418b4e8423000412a87ef003a2d943f68013073e2d046b48a2705763a3c1084255873e00743f680130fde09545b08b3905a60aec5c68b1685a71fb40b4801d214a00041cf801304aa2ce46b28a25126e32b451388b516a61fbc5b080030fae1f743ed87d90c9e4eec39096f9104e183c30686050ee22c5c1f481410a620e9492183e12da60f94b80837f08e20b8410380db2eb601ac272851909b10956001810f003a1fb41cf8169214a004c3f78255149a2cdc59e82d3166a2b1c35185c31622254c06283a51ac25c041f488270c0a2874197c9c305050b4e1cf82550fde2cf400187ed00261f6c2fe82bb16220d1c7478ebd16762bf4113874d1b46113c19782d317dd095600187ed073e004c3f784471ad2289c51288a5195a1e3c15d88af1bbe291458d8e8f1d7a2c6412a8af8915f0aec0b48ddf16290aee00185fd000200740b487dd0fb60aea3c7c7ed002635a45128cad144e37d4001801d02d2429493093bb104e377c1f48403080a1e3c58a8b45074a331a3c7c01d0fda0e7c0b48a25195a209c1f481c9126e289c6fa8003021e42943eb87dd0c1e18340a0855307c25b4c23881970f1e052c47e88ff11d222bc06a80251a011e3e5138d610fda004c0818b7c800700743f68001073e05a485280130fde362c3c78ab115ce2ba45768a3d088e35a46da800314492ac607f8b911cfe30d46b084472bd2293455889528f1f00743f6839f0002362c0b490a500261fbc5d4878f17562c5c62d8b38975735ac59e8ab116212ea600e87ed073e00046c5801315ce2bb46b48a25195a3a3c7804b93832e052a3c7c7ed02d200741cf8b9106ca42940098e8f0f1d2e465a98d6b166d1e3e36b8b3927ee2d7a36bc0ff1ad6333c96d42bba15a03a415d9618873f000436b878f073e5e1c00e800116ca1fbc5b983471e5e269c6368df3169e3a3c5438b6c91df113c4a746d7873e23bc36b4ab1868e30ca36bc39f0f1e1fb40b4801d214a004c3f787d70fba2d848f181c90dae4ca473f46d78fde4c7c57846a3809a44c41a392410d462b1c65386d70d9645e44538fcd179a2332351d38112b6240c22c89a7137e289479786a291df1fb40098169003a0d1c8528c328f1f0e7c1a387ed02d2007485280130fde30cc5ab439f82d21e3c58a839f1c3e00740b4878f168a000458a839f0fda2d6c3f78b57214a4c7c4778aeb16aa39fc365933e8f1f1e3c1cf87ed02d2007485280130fea4c7c98d85f917222ac44248b93144a303407f8ad920452e4600e8001263e1fb400987d70fba2d9457a80ff1e5e30d44d38d612afe24dc513841119b52ac600e81690fda42940098ab107d2104441397eb03912ac6558839f263617e43f687ef0fba55bc062802b22e23fd2558c01d02d200041cf931b0bf24c7c44b87ed214a004c3f787dd0fb25954bba946b00d65b842578439186a47f447790229133040c3d0c8a711991e3e3f68169003a429400987ef162e2c6c98f8ae301fe3cbc4d38d61172630d4898893713821e8422c88b10c1a) (ReplayFast.packedGroup 6 0x23de5e583b0901724b446a43b18762202c43e90a48beb032c0698ade87632554001800900260ec40e48b910bea11dc0368fa7129e28946b88b9704961e4ca5589a48beb00245c883b10392004c4638bbb11ee01b47d3894f0be923de5c888f7118d2e461d881c9069e00244aa801308822fec039847729b6095c3ca8e168763255400480131e4a16cc40e8b9129b611dc03683470762381430d43b180da202c009895500062fec605985b0761302e61694ce972300240098955088e000c79285b3005620746148a251bce533cbdc8b910e6a0d64b0a810b0dbe073c6094b9192aa000c0368c1712b242e41d68bfa90172554001865b17222fec60590a50ba6202c61c8c0308ee4a7261cc1c907e25744655894e8ba7000c2e94c0b8006302c036880908ee17e44634c0b92aa0024009844717222fec001836512b2302c61494db101643f41d74c2591960e7a605c0091e4a47ea5c8c955181600240098c25039211040018ea7172203e490386dd1ec6418c8308c1710961e4ca57851718dd3096605800318723c9260bca27116a17d65fb85f49817000c32d90a51816174c0e44c0b80063a9c1dc880b075a2fdc58b8e631f4e253a603cd9f1c85300e5fb8b6097f72c0c5fbc6670cba004c004804a8ba7206c436886908d21ea42e94bef90da21a43d4802e97cf521cc2087df08ca506a5ead2bb13352f3e2328c4497871d3c12887fc97530e74a0c4a5385c23f124fdc64d1a4505b63258fc50c72205ca20816d0f7d025627a8d290fca02524f9c7e50bbd2746220938087ab011c1d091db07a923ce28589fa9023100c16a90588d571e8c0489488897b012c0378b5888f310ec59342b991025f0c0018c9f1a8e12f44f9404b809611e4580881116aa00045ad86ab162a23cc59b82b91ca123ce3558b1508f22c044088b55044e00045ad88f300961b34b3a89c913a2303c6458c17039241944f98e1316ad1aae47995a7166e1aac5ab800116b623cc43e97c316a611e458080031ade2bac5d48a530cb63ad25d4d7891f591aae000847716b5012e23c8b0110222d543fa874d00962d5c5ad86ab08ee2c52355c81108f223cc5808b552eda2baca338b45044e1aaa479c8f316a62ea458a8bc317ea2cda5e1c8f316a6004c5e18bce975320445aa8ba916b611e458088f316a62f54b3a89c9181e004c9988bdf9efe2d5a5eac479160220445aa874d179f4cc45ab4bcb80062a0a479c8f3168a000c54187f500962d6c5e58b15166e20445aa8479185a2c025e5cb3700261fd40258b5b08ee2d5c5e1c4791602204492c8b5491e71fd40258697214a2d6c009847916022f0c58a88f31ce62cdc98f8aea97871a5c85285bf00262d6c4088b55000629542db8b5714ce35946188b36865f37d46b0832e9723000c61c4479800611e45a28c3917222c5423c8b450002225c43e889516b62cdc0098b530802377c50f88bb17762bac1068bfa9777000c1d690b8972311e45a288f780065ffa23cc47915d617fe00197cc88f311e40008b5a88f311e458a95df08f22c542ff806116ad17fe23c8b15000631ac2ff90a516a60e8c4088b550d964a8c4df97ef1d5e2cda23cc00317222d6c4468b371be626644d18ba311ee322c0688f191f1611e4bd74b919be6000c6fa8a192fde377c59b481190222e4444b8b36972320445c8887d00252e46408847500022d6c5c8889516a6083468a8a25195a000c6ef97d116292ebe2fc852a9723204444a8b9115d52eae535928a972311d44228b9097531fd402548118fea012c5d88aeb1756004c5d48b3716b62ebc58a881117212ebe62d8aea97572ea459b800116b62eac52997c316a62ec45d74a53908a000c0e48dd72bf2294c4344bb18006438a5d7d7c715d52eb63a0851321e52eae32d97c316a62ea459b800321c63ad45754ba99752000c3fa8df121c62bacad38b1500960d1c5a2800316b6461c73983f70cb6351c0e44ba9800630c458a9299000637c48718b4515d642947394b8986b24bda5c2c08b010e0cea569ce4115e52ade0c8842f070100766078d5b003904de0ee93bd026d254e3078937134d24a663c92fc8a0f141c3c59324917b0acc157853e915f0ea4a4248ad96e62d8457891ed16791fbe32d862521491fb612987a08b13260c466452b89ea14ac297858920e2302c9f447358bfa0e9439a42478c9a32e412345cf8b9e038a3c7c0810bbd1cd60748cc128f2038a237c08b0fd6215423746a39cd22d52190c321162118661fc8b848beb2bb407f89288ba7000c19d800f2aaa57ea09dc0e9074217ec02396d7282a04ea2b0c6e31e41153e5b1865b0cc236bc7528b588a6703a41d0823f1a39047e27b811e8a33000c2fa8c1e89df3b1445e92d289b3000c40488951f76362a26bc06513160b9c5ff43b18dba000c6e443ab80b2178a153c7e528a2038a149cfc504e70bb48da41dbad6e2c820dacb15027e2c9a0b4c6df0dc2036a0afd15321e1047e3c28712818708c42a7402b8b662074004808702c6300c277815f003200ac0618359049a07045e196630c5a18e431b84d730961fac07480031b160f040978b79167e0c5c9dd40c382be00640b185b3103a030c31c907517862f3c2a0843728821e2c42040c38056057c00c84ef1806058c04385b3103a002408f81690186196c0e0824d0fce0d140da8a25195a)) (q (ReplayFast.packedGroup 6 0x136c1a391051f261dc44d389bf03e244e226cc061065e00f41d7984680c30cbc47b803d0012012c05f80610dd21b7445781ef23ba059c6ef8a19143a0d1c6fa8d61138607c4481406180c20cbc47b80bf09b24774bc78215143228746fa89451386170c2e08eaf15c62a7475144d9a61e00f2197d76d00790b162df8a19142637d46b08933194e170c2e08f750c1a183c05285510976138c3698175154a25e448188f906960d545718a47029507c62f48ca7133e4b9a0d1c0a502ea052a0a6c14d02e723ec46a403d817e004c2df81f1118e012c33082c5007a05cc78e9261167a29345338b3a82e700f416280bf03e2004c2df88c7009619841978a191426287462e8933138621244268bcd2bfe183430795e90afe068c36588d5120623ec056814b00a605cc2bc86a0865f0b1410a403d858a16fc0f888c7017e00f4009804b000611d4618931f00e60cbc10a8661179a16fc50c8a1d1bea35844e18f75194e1a3c10086cb209a126e29e88cc865f19845138a2509b237d46b08cad194e170c3478823104e4c8424d42c5817e07c400985bf118e012c33088210c9e000c16284750ab630c444b8b91134207241978a27144a13646fa8cad0b82329c2e18823104e156424dca5b0747034456c432f8cc2212442687930872486c19f8339094e126c816965500d60cbc3b8882322e2284c06289331df60652197d07f0f8d0b1605f81f1002616fc463804b0cc20b14b138a27144a28ac6fa8d611386329cc17869f03a62b62162c0130b7e231c02586610c0a0cbcb1341f191ee07c401e80bf002616fc2db807303923c9402583c1042a28645098d6118ba212439d8d8283e307c401e80130b7e000c36e855b0b6e23dc7ca88490f262eb439f41f1802616fc00181f10dba16dc47b8c631f263c947ca89a700962124815904683e300f405f88f70e2a004c41085bf0fea16dc23e8c631e4a012c55a904725b630341e0821519ba47dc8b88a19019649d4561403d80060b1401e97cd03e100f605f80130b7e0e8c792804b0cc20b141b2851710420d0444b931f24361e4c4248a27144a37d46b0803c8daf28941e2ccad04290e8e0e482c500263e9c51288f71e390b1628b85bf058a000cbf7804b00065f3405f8013074619845718b111a1a3aba1d1c0bf0026012c33080032f9a145c2df85b707460f1436b8ae6878b0f147628a27144a358495186cb0d1d145e05f80130b7e000cbe697ef03e2145c4778725009523be46381ef06411c9600197cd0cc23b145128a2b195a270c4138eaf07d22b8c1d18a708a2f000cbf780130b7e2b9c58885b7118e23dc558431b8eb221220f8c365002602fc47b946123b906b65388f4109e651aa0b3c16715c502fe0f88b670b7e06b447b976d06362ce457685bf118e012c52c91d901fe39fc76195df134e26bca048c6d126e255c67080bf0b8218343078395088a032406784bb074b0d44392814a83e321140d68b6115b607c218dc00317c907c60d685bf118e07c457692df009507c647b8003263e346cbe68b3910920e945818959162d06b62df88f717f623bc5b3887d1ec645f40d685170d56577c0f841ad90fa000c3d1917d1aa2527439f886b0d921b9421c831b035a3a9c13448ef97f62ce45df85bf108a16dc4778b1697f716fc47b8003263e2f9661881f0977f16fc47b80091e4a004c2db81c9162e3e9c4d38a25177e47e459c4bbfa63e58224d0c003185d23be698804a90332fcc6ca87690ed60d54376c53b0a6a0abc56f44919332250489143cb80020586376933102c20f2ca6e416190320f2c5bd8b4102c21bb42db8b1f092223ba40cc3cb02c21bb42db8b1f169e4c7c57a933129ba39ca376c003255205841e588c716f6000c5b286ed10322c7c6188bbf1dce345240cc161169e231c1e58b650dda12445b68b730d962dec1b28bfb161655e43a68f8f09be206498f8be490332d3c5348af5103203444d089991aba303c6ad850327360ef25fdc161118e0f2c5b286ed16f6000c5df8d152fde3b9a5f2d1c716812efe51589c3144e05845a7832f0d3e18145f24ab5934e35846368a270b82170c26f8ab4865f289c1978a2a91df62448e344d9944a24dc5138df50b8605d4307416182c2000c2fc8a8309b115e62bc889591965a52404cef71f39058600197cd000642e41d28b1f068e12442fe83cb24123b9c5858b6d16f62efc5ad85b302c22dcc4778bc482c3000c85c83a50bfa0f2c5bd84911012482444a807316622d047738b1f068e2efc5ad881d0b665374b2b816118b22a5c07a836101ba304a5dfd8912701124600192a9092207bc58f8bbf169e1ba41e594dd26ba0f2ca6e8b65163e0d1c5a78b7b14d22d048bc8d68977f0c94248cb7307962dec0018bfb0c0a5f34be8878d16162c7c5a0825709220d1c5b284ef16b603e45df8d3701292fee1e5800315ea2fec60194dd0ab617e45a78e7318622c7a2adc0030ab5300e00192a697f70f2c00192a91b150f2ebe180092eda2bd47dd85f91dda2fec5a74315862a0f2a5fdd7c316ca002402590331ce62d04ad38b1e8a1b14343f894ae97cf206c04384690499132636f84c90e150d6e1ad9394934b1e148bd48f791ee0ec44d28845214a03e4792847703922e4644b8003196e01ca4d2c3b1112e000c32d801317ce174c60181c90da630c403691412fe1) (q (ReplayFast.packedGroup 6 0x7849f485fb0bf252d427a8db91a521dc43c18acb1a6e042c11c8207040a082478983b520d6508425a85cd0fae20740dc923b0d1a05541ee818b038517362e685e300b24a422e6d1f30e060f922adc65b214a2074a0b96e8896b01ccab195bf0a35042e36e8d291a6e1e0c0f093e90bf617e4a5a877109ea44ac2c780eb2c9e178c02c818707020edc538810b0fae4a0486d89a91432208c57a80ff16ca2dec4048b3082171b740f094b527d217e42fd84f52256163c6948d3701d6178c02c8381076e29c40c3964f0f0662b41528a730fd60b0440f810b08be16e2192d0c729550a967dc82c283c30a943ed915309ea62b46dc910910fe52ac3c98fd314d6038c3f487e10dba34a43b88783159634dc192906b247612d42f285f30bf6480c039851b02aa0f941f383e9288a10e46c5900f03c1146e5978b33161e2cc45728b291492156a25ac7e90fc21dc49fc8059030e480c03983e516663c1c59843ab9c9a2c7452f8b2e854b1f6c8a984f5315a36e4884887f29561b7469485cd09ea34dc3da80e71f8d06e67e986dd17e206cc0dc94ab08721e4c3a285091fe613d46dc82191a521dc43f594b527d2217c2fd851b0f062b2c69b87b30f6e122c15283ab175e178c3f7870303c212d465687331b162e543d74baf83262ef43998d8b1e221eba1d5cf0d01020eac7b74bad8ff6280c63686dd047236e438684db0ee2171482c80c507d20d6a5d2c6e1227d08ce11993969723038c2ed85df09e20384035478f81c61e3a5bfc341095a35149b081b3218d2b6ea24923e9577204ca52887728724502558ca03126e32b4411944d03352a763f894aa952301245d74a879a6e02524c4c9c11432289c7e8869b1046209c4c4855714b529c63f887a32956529c1348b85290d02562fd809494cf1b4c90094af16e128f6481891c93f734dc92644b393ee2cbc4fd8fc505d20bb4259854916e21b4ca328549236a2c7459f8b6b146e2c242ee824b06b928de650975089673f1417682e928ca27dc21c89fb2a3228dc00781c11c0e2dc43698b2f1dca12cc12585dc946f1eac3e449f7a86e50d234cc7a321dd103620e835902421034aac8187040e1a624d7d4550012004420e83591d060484a37840d2ab20e847c649a18f2627da4cfc7832232090495049799fae1e8c3f890d092b30974221839091cf283445d8a0118ba280c656819d0df21f1442585851216239a49fc74f04ae1fe45d2839691df2bcc5978b4d241a2c72457caeb1cf22c9a3e0c16929611cee44183390f6e4472244c88308c61194244800f092a1ea42d487ce8c8b43845c3448988c22cb41a7846308ca003c2d487a9247e10e444186c30d8a122439d93f90c8a17dc9268d3715e243846e8448988c61194007848900b23b5239dc00908c6119400785a9110648fc36187a9075e2dcc36288af08c22cb43e0873b0ada2c6c32b81910702123c3e748af8fba1f8c63f47c188c6119400785a911061ea43e3473b86ca180476b4725867e4322354c34724cd1a3e03c893e8c0b16c42f99577247e2e74362833f03be32ec00745678bc603142b345d389ea17cc2d8857f0a5e08f4024457f89ea17cc2d893f916fe3f1a2adc7fb1406282c82c89df195a3b744e184070f3a1e6c04d8a908aa303940b48bfe8a3b14d43064517874e401a26cca0b1386280462e901c899f16c497983afaa063f0a1d4c3412d550e3e25587c1095d0cbe156803d166a519c59e801316722fdc0018a7506ca0d1c19783af19aa00f459a85f9167a28946568a8716763e1404a432f97ee000cbe68ae7203e2fdc66a42c59e5e2b9a156c519007a0ab45a542b1888e2faa156c03d166a5f0c5c6801284471b9437180db043d059e6aa808c807b00f405fc0032551018606a88ab11d500f60b38061007a000c43e95df2eda0124ad380bf10360d642e9838f044633fc0e093590832133c2d697ad058615ac00c9392817f059c01e88f72b4e5db41b28061017e07241568a19197e2b9c72086d316790ab645a8d61213260bc36991a68447000c43e838f0ba6206c28e92890b4e52220f7cae12f8e2bf20b3c32f00c223dc01e8009009602fc0b381ef1636291475a8e7f01fe47744d389af18da24dc4ab85c30b82183406484bb0aa2088c37488af15f2095c55283510729088e01e8009009602fc47b816703de39fc4d389370c1a31b42e085510b86033c0648cf71d6a477452280611636000cbb08b1912b639041a88add2fde2aec57c41ef82ce018447b8df31332356c8e095b682cf018447b803d00062bc4571834702ce07bc57786cb12b6240c4d38a191bbe60bc43e834107523f846bd8bef005e410419d41ef82ce2b8c03088f7007a002402586e9115e47741628dde82cf018457888f7007a02fc369800900962bc451e8ae315c2059c12b83472482256c3ea89031b2a54b44d389b513322e7c306915f2ad61544552822311be0ac4156853e82cf0d1c92086cb215e089c4ad88e30faa3654a9685031246269c4ea8bc9191626642708b9f1ff255ac51b406182ce00f41e08061065e23dc00480bf1046286450e8df51ac2270c2e0869b09b616749ff84fb1ac5059e0f784d9007a1b741978061009223dc004804b017e059c28b899918da37d449989bf1432183c34d88270d5205042ce83e90392049477f8da48a2f1b740b386e90b82) (ReplayFast.packedGroup 6 0x2d543c193cc841308241ec889b08ba0ebc9e686b10f8612c21d7c45d113608240258b5900222c541d788430ee2348c0f286cd09620d049628b0088bb31e42d7878909450f6644d83d918f2191c2d787890d8612843e643d991360f649e68d230f8627621ecc89b075e210c8ab8d22841316c444d82090f9d0c4622e8d34841316c4104831107ab48fc32d843916ba21341d5cc5f0269082624a848f092e012c5ac86c50d860f645ad87fb1e12280a008c89b0022012c5ac820916ba0f54580848b16ae1d3c12b87f9140628245008cad17ae2e8c6ad8491093a196c91f87ab06720eac2c18e7f15d512767f3886e892310e423090a3164d122e44d820916ba1e8c34382a50fbe122c19c941b2239122e1048b5d0d0e10dc3d1889b0f9d10de44d85a90b5e003ca35974f08c60ce4ae243d5913608245198b5c8413012c5ac8c4d04110b4e0258b590e9e1d445ab80bd16a9082644d804b16b20b4c3c9884910962e5c32d8439164e10442058b0104121d3c1ea8b570f6e41bc863420980962d6400887f9140632b4104887088170d041cd84ac87ab10441ac889b002220840258b5916021d3c3a88b5716aa01bc2d890c70dba34a402481df2caa1c34bba81250d86195c11c815901c10826169804b16b200443fc820907aa2c02104c39b04110f560258b5900221fe45048bd7140631b416987931092196c5cb889b06ca11d42d883d503be1b142f98827168a415c27c43d5a18e2f7a1d5c3e928d620942d7877129e90e3e3be87c485a70b4c2d8889b0f8e012c5ac8011061b1dc443842d3913600440258b591fca0d0419c8b010e9e1d445ab8b5500de16c42c786dd017a01243e39655168a1fec55181251a6e51ac50085ef175a38d40ac9053091e16e2152c7f1110e423435b8c7f0f5a003a0d6c39b035900465ad82a500222d542138dc7265a1f8c575837f07362c046e39413267a2c9c02582d316b10c0e17b8a00854b2d6c0088b5500962d646e3932d267a504c5758b27054a2c04169c2d305ef2e8c73c42d394021caa152c4272d5e08ec4b840119126285c3f19413002209047e18783260d0046008842700962d641bf839d054a312215dc13116010a965d188ae851b038c275878e84f7079c2fb864128d60962104c793093907862fd83d5027506f611f87c1192d06e6081899a8333111446a414d82fa102a09ec3eb069225bc4b68945126a0dac1e68eeb060606940528175029904e61f58349144e2894516894519ca24d445d8e0f06d61fe41e68eeb090246b423f827b02f20bdc0cc893c826b012c872410b964e03660258b5907d60d9421d84750ff6280c5008a0d19f22e8c45d8e0f1f6611fc10c824b04e20c8c2ee8b00816f137c37780311b2902d602587f916b1016e3fd8a0119a2232c82b86f8800b02f45a88af701fe2c84068801316f20d1c38a84911746356c49783950d5243fc76f85ed0356233448f89830a0a001425c825f00b609e460a40278f461b743f88439017a52ac39f98552946092c1318509037a06cc2328469016a02dc013810b2f9a011c0dc402789f602f436e8b81192e136c01385c113322e8c2eb40b58fe21b7439f8509016a2e0411f92ab1a7214448b7885718dd02d63f89855294611940d981bd0dba1cfc28494ab04c602f408597cd008e02d427985110a2604e4bad80d9051e262c03540b58fe252ac36e873f30aa528c0de81b308ca02f4234810b016a5f34023914109f604d40628db904320a2c09e860103c22c74036937283c311a415d8e8505a504d66048134816b011c3f897cd0a12098c36e88130fd602d40dcc13502720a2c2898db882171fc439f84fb0ac6381c2328469001210e408597c3004e06e458f8af51e16214a0dcd5cd1bfa23ba085ce550216060e01e816082171ad48a08805186e23bc701830c81c30f741f087d7054902f608584f51e821b740f093e90bf617e4a5a8db9043234a43b887831a6e06e410480bd0fba1fc424580e1214a060c1f0851b0756127a0c1c1870306057a070c48b0dba34a43c180bd0fe20784a5a93e90bf21f74104810b1a6e06e427a8f41174a17ec6dc98ad0ee21a2cb74815f0cb637140708189058614242da84370a36127c14689f5071e0d04258828b0f66194a24fcaf521f22dea245c6dd1a521e0c05e87f10fba082469b8acb02162e9427a8f4103c24fa42fd85f9296a62b46dc87710872122c0af80e10a123c8424f92250a8e0704b74449fa9de5ff42e6448b8c76429486b8e61051b208c50c8a13116a3174426892e817b082436e8d29021634dc0dc81e127d217e427a8f410f062b2c5d285fb296a62b46dc87710fd62abc1468345096a13ec2858509091602f4070815306c2127c0af818d09561e8c34690db03861fec21c90d68957086436e94ab04960a2414584ab0872158c34991ef21b6435c3fd46938d260e42255c1c30956196c81b95570d263fc47d98a5f1621082636e8d29021634dc0dc81e127d217e427a8f410f062b2c5d285fb315a1dc43f187d7054a2abc25a8209051a1424070815302be0b048a0863b01ea42040de881f0f462a74a43824b072a1a4e4a78957195a283476d8e60851b042c27a8db90dba34a4a5786930f6a0a32104c7d70fc620741048f2101c2056416081bd07b912d686394a2841340342a341b9831e01640af410b8dba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21220e2c1c50df1026604c826716ae0044346881310f6084421c85488423012c5ac80b5162a00441338b5701321a343fd8a011746280c1a387f10722092c108846506764c4caf742118022099c5ab80990d1a21ec40985488133099c5ab819f16ba08440258b5900221fec5008c5d214e2c9c40b884d087232cc04c42118022099c5ab865b214a067e409887b262e1fc468893888133067c4488417102e048404c8cf52c8e084a02fc891082e205c230821100be21ac9448cff22b61edc81f412d902621ec09683aa877f32cc3ef8d2a8757204c43d84c284cf02d458a8261868e099a117c5fb092102d605a822f00962d640088b53075622441308b27097a0d3c55187fb101228045ae941317464afc2a443ab80962d645ad87fb140602d411783ab0dba02f47c98b448757012c5ac812f16b50c1e1e28a02816b012c5ac80b50fee280c6568307042a2d6a183c04b16b202d45aa80110d9a0984b978b26816b012c5ac801116a602d45ad8307164e0eac6cc8d848757504c7d14307816a2d6c0088260816b012c5ac801116a6295405a8a03140232b45d18d5b05760eac7f78b27069e44dc268834f060d0eae0258b5900222d4c15d80b51402356c5d18a03195a295426883ab164e0d3c89b83068757012c5ac806f15462bac5808011016a28046ad8ba314062d4c5cf8d631cfe3b7c852881b08c22e241548315075644dc85f92670b1214121d5c4fb009602d45048bd716b229541a9851f0f26194c5ea8b56860f2e7c9108299077d0aee3bc887085331dec1fc9058852b2a045cb42619122205c04c8cb3081908be0258b5916ae1d2c3a782bb16a9071654088488217071459b804b16b2042c5ad87fb140632b43f282151046209c6ef877107d22c541ad82390ba21c420e2c1c50fc21f6c117865b110a04cc5f78b56845f11d40258b590022042c5ad87fb1402356c0f98b5314aa17ac1178b150ff628046ad85eb19ca3f4450589c314062e7c73f8103068e44dc4b5890b232108be0258b590fd22a8c44f80e9073a57945809479164e444c5aa41c580962d64008810b16b61fec5008d5b18ba280c6568ce50fb61f945a98a5516ba480c4ef8cd7231207147e885eb0bd21e4c2428b57150213ec58a839f0e922094551820507d22ea2085c04b16b200443f0810b16ba480c6598c49038b3174106884c82171f840858cb3166d06ae06280e92e222baa0b6c64d02d9042e3f094a510ee2c546e989f70215069e0088b53009633645ac411790ee234207dc1c701f6045a0c6c1a7035617aa04bcac50806479200dc3c11c8500460258b5900222cdc04b8b150ff6280462e8ba3031a006c5ad8dc7267a1f5c5938a23069e3ecc3c98e0904962d5ca5590b50d9a2d5200dc011166e025c58a818d088e012c5ac801b0ff628045d18c5d140632b434b8a552746212c6b28cdf104e100c7e690570756239c1838ce0831b2d749ab8b5b1106012c5ac8011166e006c3fd8a03195a31b42df82610b6232fc593835904da33ac5ab87d9038a08bc9b585c3104e208c26d80c507d21dc4b8083850952063461e83b7052a3fda0c6c5b10d72063414c806b2caa09120e2c04b16b2006c3fd8a0b19e228046ad8ba304c21a5c52a86bd0d8618040e28aeb15463c6473f80c926223b7c08d85010e4642d41a8803112d626e4460867d008a095c0164097812e2d6c00883d5166d025e0088b370096380c5ac401b968a004459b809716ae006c5ae8e0d0269006e130862116b6012c2d885f316b2220c99a8b9d0d8a125c3d587a9003606cc0ee89db15d634cc54c88b716a9125e13088830d8a07140088b3710de10e40d98e271e8a0fc42008b27162a0d64074978b281a1f32248c0e329322e4204bcb4504c216c43108b5b0922025c5ae88830f461f1c5ce82eb0f9d12460088261168a18845ad80bd16aa048c1e0804b16b22c04008872b16ba083486b41238b62220c355409780222cdc2f9820d026a28046728c5d1746121c4258b150f26025c55183970496048c84a43ab80962d6452a93a300b50e6607194990f1d09861308b5d00222cdc32d8e93026909861308b15068e220c91f85b101222d5c133d2e5026909869ab8b5b009600445ac8b37247e0bd41cc83ab0cb629543fd9373189604141308b2704da2d5c13383510371098650688bb14022e8c501893508760982233c7c90d5e1f2a130c34f07e23ecc84f83cd049609821eac0d9267a2c9a1ccc3d50872012c5ac839910b6119c593834f0b623eac0488b01174e2d5a1ccc3d501160e621d5c3ab09210ebe6e387df1ce108262008beb068e54e2008c209002207041d78b5a89233ff45ae41c18f6a1edc44d87891a4631e432481e509621b0c18f81c10b32003a1d7c3af0023226c0088b1500962d6481e8b0109220b4c5a284972d023b1c75d449780962d64104903d160212443a78b570f462d741d5c7930cb60eac4244491892216c444d8011162a127424b849fa37a4fe224ec04b16b216c410487932d061804849865b1ee22d72248c4910b62226c9938209093a18146a1933503be222a24ec011162a125e763804b16b23a5c5a244918b62226c81e8b0104121e4c0258b590e9e2d5c3d190c716ba077c4a886c28917226c82a892888bb0d0469243d9868e4b5a104c89b24a208245ad83af8ee237dc09a42098412) (ReplayFast.packedGroup 6 0xa3c00983d50572031c23a847908f5031e06383c50f5e4a6c23e428fa0ca0a3a23dc00315062ce223cc00102c2208c50e89c31426317433091a3209a2f343c98479112e38ac90d859d067e1f1c3c8854d0af111e6063800102c2468c3308477078a49ec3d74477818e00040b08823142631741ea83c50572000c2fe92091f76004c23e847716722c44330927b234511de7628b17185a2c0a063c0c7082f11dc0b043c58572000cbff82b9150a0f141eacf7d05710f1615c8003078a20742d9802b0c36616c36e8aaf170616d41b043c5857248d4000816100220f441e08823143235841e28b171e5e2b8a1e2c2b9246a00040b083c110460f541258a191ac20ec4001834712061b243a284fb078a17c21eac1610782208c50c83b107aa2c4458b8eb515c50f5645a93ab078b0f14ad743d1817a0ae21e2c3471ac243a435142b985720dbe01e83ca85730f2c15c836f051f206c00187a3308221f4afc901914fe5224c2387cf0b2a0a3c329436f85722cd4792801100260dbc5a38ec5144a32b42db8ddf16250dbe15c8b351e4a0044001836f183d0ae6792801105722c4c1a3800126624c7c0b090b315d2408c73f821b1842269a15cc2b90b6d0dbebe18013088e0f2c01e8603204630d2169d7cd23b90b2618a94a707b909562b686d4843742c42f54213843625aa106c349028e240cbb940238042008c1b741b583922cba0d5c1cf0169069e0098b78826b14ec29a8ade82171fec50688bb1416270c5008c5d140624d401182290442201c64d8b3316860fac7759169029244dc53e859f151102d62f1859b09ee1c24b4b40a98f8a38c2051c99b069a256a04ec8110d3e2a349d3882280eb029c8c6401180ea004410681a680971104521847b11f61f1416483d0802302d458a8011164e0d640854011814602a45ad809d16aa02d458a804b16b200445a98075166e04d4575853316020b4c4174135a3c23eb2085c0a3016a2c5403a8b3700222d4c09a8a0b19e206ac05a8b15013a2d540548b5b0146042c5ae8b27026a280c656821322ea3b34085807500965c041c2823f036a0eda051c0a916b6012c5ac80b5162a02745aa8075166e29545a287fb140628046368cad1746356c9d18cbf104e208c59383e908060d6412a80c507020e1411f83b7021e17042ac86f910ea23a406a80a701463b7c507425580963aec5ac421381522d6c0258b59013a2d5405a8b1500ea2cdc52a87e70dba2d5c09a8a03141232b465e8213168a4e8c413882307d22ab4461937b00962d6458a807507020e1410c823f16020edc3a78257021e42a2109c135140632b43f387e5009601d40e781b5104e0fa4794420b839e1c1caf041b58bf646ca054c0b5162a02745aa81b5164e082c401854d07d2012c5ac801116a601d459b8a550ff60d3c21d8a031402283449a8ba311762e2c1e683cf090211fc16480a904a9082e79b8b5c836b2d7405a8b15013a15f45aa412192f6235204ec3d500962d6403a8b37013a2bac3fd8a01174602d458a812106b239ec593412180962d640088b5300ea2cdc04e8aeb0ff6283445d81d3016a2c5409083e9083a11e42404121a826084c05a8b1516ba01d4008804b16b206d43a5875116ae2c0443b87f10f4609847038549297e5154090850f170a061c4fe846a836b2d740da87711d0506d6a098213016a2c545ae804b16b2004443b94550242556410c92ce813b012c5ac8011042602d458a8b5d013a06d41058f2716b6504c1e28b27081b21dc4d743c5813a084c5a2804b16b200445a9820b00ea2cdc3fb8a0d117628045d18a03126a33dc52a834f08762e2c240847f079e0f3405482c91ca60952105c1b5013a012c5ac8011042602d458a8b5d00ea1d2c5ab87a30fe241645ad941310ee381c2a489af0a1e2e1423541b584262d140258b59036a1bc49b541b58d9a084c0258b5900222d4c03a8b37168a1fdc50688bb1416270c501809d016a2c545ae8a5512b60d3c5378351164e06d4221820b02fa07449078f4b0d4a137c4b58a3484171dc43bf8b5b083a3a0a0dac481250e07440bec3db1e9502761098b4500962d643fd8a0318da027484281b4813b280c636817d013906d603a8b370426012c5ac87fb14022e8c05a83c5021e29540da840f10ea23a410580d501462e2a105c04b16b21fec5018c6d013906d603a8b3704262d140258b590ff6280c6368cf7016a0f145ad83e916ba0fb416d8bd3162a2c9c1ac82c70dd21b3ca868f8d1cfa2c0412281b514ae082ca7b8b570f5a142c7d443f981d25432109c21307ab2d6c1e2c04b1bda2d62130c6e50cd1042e08580e284272d7405a94a5162902d61a380b50d9a084a06cc4db220902d603a8b3704c22d5c5aa8b5d01b22c9c05a8b5b022f1b743f88e070ac6045a133c6df1375084e02590b516b1084639185ec82670d3445340b580962d643fd8075166e3c8c5014099843246d203ac04b16b202d458a826716ae02645ad82130ff6280c7d3807516ba375c0994075816a2c540258b590ff628045d18c5d07b200445a9804b01322d6c5ac87fb140632b405a8b1520a2295404d897d00ae265c3e28a0b1386280462e821100ea19b48e24211842219ac46a421384262d741338b57016a2c5404c8b5b00962d643fd8a031f4e41945934213802221143464211940628046568c5d090a)) (q (ReplayFast.packedGroup 6 0x420b1c1630021187e30f80108c7318e400845418a82004231ec63d00211a0e34180108cff19fc00846358c6a0042319c633002118c631880108c5f18bc008429f853e00422d9c5b300211a8e40a80108d332074008469380422b72011c023138d1a3632e8fec851f0a3c23b468b87362dfa339c8831ec906e608281b881fb19cc07e44a5894a11da01ac1bd006919f63fd83ac819b17cc06640b5906602d22aac555207517d601085f4809f437c027466d8f761492334c5652305197e20e865e8c9b1fec1d843db804a0f6a10fc6dd043d1926034984a8c830094552462d8fee11da02fd33d00bd189643b869885071b84141461b910e31fa303c35910cd180e4428a32899b221c26645ff8f4a43722fec6dd23a117e62fd8d7e8a1f204c28745f18be6259a2f7c39b0e79177640d96cc866301a419845d7903650ea0dec3a1037917363d18a9c86bf3204248416d86be05b22dcd34508ed16de84781a68b6b281c248459f9ed611f2274c4e924c5166e31280108b0718b400841f7812a13d42fd9153153e34da000c00103ed15b60008a368ac7000473044b3800212ca2a7c00114cd0c5e00083168a6700042a7444f8002113a295c0012b450bee00082fa8a3f0004550428180020a0228dc0012401146600098588a170004ba844f980025dc2275c0012c01130e000962c897b0004a9a44ab800254aa254c0011515128e0008ef0894300046d743b780020eda24ec0011611125e0008b6289230004532447d80022cfa23dc0010c0d0ed600083b488f3000444e447780022dda237c00120d9105e0008b4c87ab000458e43d180022bca1e5c0010fe50ec60008b70875b00045b5436fa772209a0d2c60d0c2606949da41eb83d6110c1cb432f8bd602ac8d58905121e183a190c0010f790ab665695ce851f2dcc5b682718d963a620f7c00115a62cba004c0010012004418b860c839316ac29441618012183c008410d869a04d205fc7ab001d024e2e085c3019e0f6a031c00114ca2cbc0a48145026900f65918b0f1662380c0da402b8ff6069a009c34f2505000e5de88428003000c049800111022ec400097c32b4e0f2c01581c9007a23dc5748b1300c639fa001c093000200ac0e480030026300c05f8c3100e502fe01581c90002300c001878d111a058401e88f72046203a049cbcb0001018e7d389a68003024cc23800102c200f4031802b039202fc5898b351f4e297c4a7896d055a3ecc84f83ad04e22bfa05fd467012700ac0e48063017e01cc05f80130002058401e802b0392018c0498b13166a3e9c51283b123f1024e0869235002600040498160821b00040b081ef051e004c0868bbb0127018c04980bf0056072447b916b0641043605f828f00c60432147d46703df00040b0803d012600ac0e487f5118e2cd400881ef034e5db415641ef8cc24982031c0032fa2018a07cc0090021018e031801106de07ba031c28f017e000c07c80012ffe018a0f7c609051e02fc015800303de5ffc57490b3279d07be304828f00020ab4a3381ee80c70584a3380bf11ee018a0f7c02b100e02fc009816103920d3c04980110cc222b481a8d7703dd0b4e6b0898880c7004c01588072fca018a15cc76b117a1da2156c161007a02fc01581c92b4a3952111c7e704450a3e0008416812702fc000816111ee024c087802b1da5043601591fa8127000405f8aed02c204340498b612dba00f45a385fd005647d40e4410d817e17fc5764093817e058438a802b0126253c2914093817e2bb401e8b470bfa00ac0e480031f4e60ec58b4063805607241a792a522c63e72015c10d0002058401e8093000600ac5418afe805704340008161007a00ac001806315062d2a0c1ca2715a23992031c0630002058401e810d068e00ac12b818329ce256c4a7931f2c0d060e5e5810d80c60a3c015832f0795024e049806306ca0a3c001810d030625541698b348307024c0868c3f08b658bc0c1410d8796018c147802b13e20cba049c3cb0056018c60182ac80c7018c08683cb007a0a3c15c8b3501262c42031c10d00c60ae608683cb007a000c5fa8ca9162504360008161007a000c08682b915062c4a15cc00318610436147802b162204341478b11002200040b0803d051e2cd459c802b167a000ca3385f9002629d43ca91a3269e14ac1e0428f86de000414786e902c20f041e8802b05723c9436683d500263fd44a18f0487ab0584aef960d16250ae61e88f2500220f54be182b887ab0f44015828f08ea004c1b795dc87a300040b0851911ee0a3c37483c128ce4eec00943c590160ada147c3c50fea0a3ca3381a6878b1fd414781a700125f0c00882b98002058401e8b471f7640cc6b9428f8796111c23a828f144e28b44a288b511760ae41e283d107aa1c8410443d587821dc423a8519162e025419043d188ea111c1478a27116a0ae41e283c10056000c39a97ff15210f1601e8447108a00ac5a58721162600ac7fa8f2500065f4440642b988ea111c6aa828f807a2114015955b2c4e146447b40c7880a24dc09a860c805700ac1e883c1079500ae15c80bd018e004415c83c507aa00ac2d98003051e1b8c54b92e31e410a3e1e28477057200ac001828f0b662074b2b846f001e05946e2921e88df2074045846f0fce1b8c0b28e3e88ef2f2c15c40c788ee00040b088231432) (q (ReplayFast.packedGroup 6 0x16cc2f185df030a06d42208532830b1a8c8a5855d2b26189cb4b909d030a3e92299c6390b661a8c0088533028250bc42644958d4618e442083e90b66510424a86b707a11ae691583d48d6f17ec674449588fa13ac24a4689849a15965c28626892b125c88f81a6828711f4374851904d6069c3bb8775092e12443b88661092a15940a180770892213c5128a2b145a24dc4e188bb0d6e1a2417a800f034e105c0da88170d9a0f4435c8965083a0d647a98fc505c2013a35bc497034e198423e8449109e289449b8a2d117628ac4e181b50d9a1adc1e88417034e538435c8965083a0d647a98a53027d1ae6330847d238e0f5235bc07708fa125c248868983a641f4054848102ee183a0a1c565092e09ac0d381430a721984312d2cd1091050e2b28142839707440e589248287125c13581a70cc211f43bb87750c4a07440a1844b1162265c24b81a70b42343a0a1c47d092e07440d38661109e2894515893713861a8444a8497034e19840a1860e8c4b198423e84910f8a2354225884f1456270c54945658eb609ac2758497034e1984966884c892b125c13581a708fa12542b245f9879a0f4c34485f8892b09ac0d3847d08820ee424b86610eee1dd43668491126e189424a826b034e125c33089370c19189649b86610c2112563078495266518463cd879d0eb618440a38145124917e60a388d48ba745241e84565944a3a1a135c6e90a321dc4409887704d6105c8248dd309663a2a135c6e90a3209ac07c85bf10ee1dc47458e83032619442b287c684d71ddc3ba86cd062e1eac3d4800f04d603e42488c6d126e256c23185c30b82183c1a281b5014e2b240a081f317cd09ae37487ab0f52003c24b80f90a321ddc36683170922269c4df832f04d61bc42e0952d13320d14499860d0c1e050424a805f17ce11f40f9920f026912560da835500c509ae3d183b101f20c5c4d385e90a0217ac61389d50f261b34248826b0e51118e49b8f17126e256c307835515110bfe41b97c48597220c88e427390f209ca15bc8770a9107f669d8eae816f4dcc23b400d816e1fc40fe8b1719d62c3c44187a308c62c4409185b10ce61f1c3e78b1f0ee20c8c00642738fe22b6c43641fd84e607f41ea87fb0d72280a139c0f9016e0f5405e8b130ff6282c4e192f5140631b42e09893126e3aec37481fd226e134435e41fd88c60f5458880b7148a03e435b8a031402282c49b89c303fa2c4c75d80a70cc609cc703865b1d9e1834307920f0d36035429d859d11ca189447c88d916321b440a5427381f207f4589846316221adc5018cad0fa62c7c4118cbf0ef21dec38441fd8d2e1adc07c8abb092a2c7a05bc3d5163609cc58c874b016e09fc58f40b78ba60f5458d827316321d2c3fc8a0b138628045018cf72ec2291485f81fd0f2e1e6446a88cb119a263c16590250df60adc58785d7016e2c4a165c7750eee450452287c508c62c4499e8b1703a218a20fec3d5163609cc58c874b0ff2280c07c90bf0ba6282c4e18a0917ae279c67b846316225d845228c3b1a3e07f43ba8777056e2c3c99e8b1700da483c973850301510ade1dc914083fb07f481286fb1c421dac25c82ff05962354496896b06ae0ada2e9c3d5163609cc58c874b0ff2282c4e180f908c62c442e9933d0cc62c5a2e9c27316320f5458d874b0ff2280cbac8b1a84e72c6c38182730e0d15fe2bf85f9150d15fe2e9857f0f0e46d2383c4632fa909ce13988830f063cdc74482e91fed0a4e3c18f370526233a139c46301f21c1c3c18f37119e3ef40c9806b04e61942383c3d508c632ba381cb1b08c62c441ea8a4501f20ee43838b1f0e061dec3fd8a03195a209c2028721873e23e4388c93709a242fc1a9813503491c261ea8ebb0ff6280c6368cad126e29bc26885c127461a4a383c6e907aa4cf42eb8b17162601b43fd93730a064dac50585011386155434d470387aa393458f440388061f12377c10312d51b5636d86d918da24dc2e185c10a3a1af630780a50c81118e35b8463162e03e45008d5b25b6040c797806d140624dc6368a45092a134458f904900be2c4c58791410b8647fc89b8060892b2c5c522806d0a9d118e231860315f1118e1ea84630d7a221c3a78b1b0b62024491f948688c71af4231923f27a2119444383d50f5216a43e787c7092a0d0419f86c315f2370c3a78e4f16351af644383d5148a180c57c86bd140628045d18d5b0daa0d148a0881b04da118458d82510f2616c488e886f2aee196c8ca8e7f26862b8a36acaf9110e1b5421c895b217e1b244d68b1b0fe21e8c343948721f644746e58a9b0a2244aa36ac391178a092c58d85cd0d711af63fc83d48d7326b44ad46b78ff60f522a7ca0315621de44e54325836a146c7724297882e19c43eb85c124ba54b44cc84fb18ba0a5c2a7407d80fa0c9235ac3492a8d088e36e82228d5f1a8c6e346ab83c618d435f41f18cba07c234ac671156900763e9801c8223199c08840fd838e03f205ad079016914363d6850c843f1f9c10f46098c121a5232ac6090ca91aa6304881e8caf182432b46518c12194200ac6090029005e30480168c9f1824327462b8c123ce22a3c6090a8d152e304854a802318ac00846238c460042313c627002105960b2801082b7056c00845438a86004231bc637002118ee31d80108c7f18fc008415d82ba) (ReplayFast.packedGroup 6 0x34220a8c2d905b634bc16a401f834e125c23e95d3069a007c0a8417f81720eb4056841702f611f41e8877102fe1b7438584db092e0c5c0fe85c082ff02b420b83d102f611f4169849d05c2069c24b81d3017212441d8817f12e630a416d8a27144a28ac5168df5195a270c45d93a709060ca40ce8fdb04cd06765468eae82ff0b840d38001076202e41d685cb048208e4056841705a605ec23e849707a2074c1a284910ee210e422081b502fe11dc23c819d09b65eb4385859d0b5a1f7c36f924726b2059403d417f92ca27fc0a0818702fe1c1a2e5c0b9075a05ec17087711fae0ec420b81a70ee21c4c26d84eb114630a20cec77b0ef20672169c2e1034e02b41e8817b08fa02e41d6849709221dc4169877b0ef2172c20b95d307aa485c11f83b10e26136c0cec5c1133231b46fa8c5d137e2864100819d1851172e05c83ad0ee20bec0b983e7847e3534105871285a702e41d6847705a60f9c0b944738c7e1c1a1f3c417017211dc170817b075a1dc490b823f07620bec0d386cf018a13ac2e18bb718510e9632f841d05eb0e041bf97b100f50b8607c80ad07a205ec23e9033092d0b4e17d865f02e502b6056841701720eb43b88094857b06f424e41a582ca0f9a0a8c1a7092e12441a4834d02a2099c5138df52ad5053e47c81a4815b05ec23e87d30172125c18b814f034e03e40568df51ac217041978559022a0d4432040ad81f226d44e0860f0c1a483c331853b05f602b424883b90749053e05c817b08fa125c2e5831708fa125c15e8f61029e26f215ecd610bd215d46fa85c1022a1552135c6dd2ca9099e02b89ed0f0105ee17d834707aa02e41d6826724da09041ce8411068a0e047f7817b2caa278a133c34501720eb424b877107a20bec1a383d508220b4c135826705c20af4239807a857b1dc405c83ad05f60d1c1ea82d304d620cc13383452ab20af432a42e18ee2443a15ec77101720eb417d834707aa0b4c135883304ce10441e88475092e01a42b4934705c211cca7542678c6e18ec03582412c3e0af4aa18267010109ae16980b9075a0bec1a383d507a211d43b8896508ee0bd407c81a704d616cc34c865b0c4e188c0ae84c9221a1b840b2426b868e125c248826a85eb0d1c1ea82fb07a2125c17a8c9f08e70c5c238c14112a63cba17ac47505f60d1c1ea877112ca11dc24b83d10922069c330826a85c311dc24b87790ef60d1c1ea835306a20d3c24887710fbe206c0d38661221a05c409a8a5b0c1a333441342d381720d1c1ea82fb08ea0eb424b84910ee2105c170896508ee0b4c3ef881b0d32069c33089891bea4872169c34707aa0bec3b882e112ca10441e88475068a0bd41a383d50ee2259423b82d307a10bd617a8385062e01ec73f814112a50bd620b849708ee0f5423a8491018a5ec42e18c9f1bea069c330898885c30bec17088170c9e1a62170c34707aa11d43b882e108e611da170c3d11042193c169c0f9034e0d1c24b8491062e09ae1698e7e848b12dc46c417f8cc24d2c424414382ca187c36f87ea81731dc43748519017206d440b85d30286224460d8173868e0f520a1c5d3068e050a0a8c36508fa12444258fcf19be213430882450f3a072c33086f911f61ae406983ff02a205fc4b641438ee21dd43bb86e90a3209ac0a180b90ba613ac0da81a707aa259417081730d9e03146da8496848b212c3ce86f682e706d41ea841d068a205c1bd817300f61c240c3814108fa205c0d38497048a01ac31e866126963b12122c47d034e580c11d847105ea0912384c187002a08d4383c63d00d509161a98351030e1ba42df849709220914034865102ca12dc018896b132621d437b81d10e0728ac4e1862885c302e40da86e90a321dc44b2841d04d6050c2e984eb0b7e0d1440b837f07022adc0b9807b2f620b84035863d002e005406d407b80f647aa170c35306a20d141c0837f08fa069c24b849105c208d464980db05ea12dc4b58be10def3f3c66f88d482e7021c01f804e803f112c2248d9d003e1984335817302a1007e06881d3089611246ce8df317f219ac4d1801f07fe2372378c891207e0d04b108d908ba709ac2e981a70d7b0ec418b8c328ba7050c13587150ba6125c0d386610eee1b342488f990436240c4ad8d950faa54b44da8a27134e266437b860d0c1e0cbc2e1875b0ec62b0c0d0817510a2237c182853e8ba71ba413581a70a321ddc3ba86cd092e12443b883171206270451385d308fa33bc90781c48d7311f41ea84911096337c308879d039659fc37c46119f9e2a0442545d39122125205cc31704d602e2250c0c523511256351883d107618f463c40b98172069a110c6cd056a088412d88de88e7224460d43c787720bea0a1c6e90a32105c0a18cb3102e0bec3748143082e1464448877104d60f1c4218fc51966205c0da84a1034e1b342289333067e22443b89294878f105c6598817036a1a8c25081a709220fa421383d506920f1c3ae8eb112be243c3bb87750c210f1e0d3877709220d24366933308e6240c2298455121e27a48ff853f0ede0f1c30a418585f64d7a0a1c6e90a32105c13587710286125435186391082061406281a708fa06d422083e9092e34545138a2d128a22ec2e980e90d71174e1f485d308f915763119583002114ce8a58f9f2bb6189a0c2c1a708fa1a8c31c884107d2)))) (q (q (ReplayFast.packedGroup 6 0x16c4bd6414584da0ec43698ceb0fb2105c6ca8999243903b60bd8417003e12443b881b505f603b40a2851908ee05dc07c8bb507621b4c85f8d95120a27544a0890f045a0a541a0813119760f5427c90c106560f4214ac417093a095c39884fb0b620f14336422d8f2e1e643ad85570c2505de0d3814508ee146407682fb036a05ec00f877104ce09dc11686d90db61d643b086dd08a22e5c20b84910ee2289c5128df5126a0f4c1e681770e160e7c26d88d9014a171a116c19709221f544818911144e08b422883d3079a05dc14a839e84cf06d40d3845105f6548c1d8414581da007c44d82fb036a1dc40a283ad0a3612543b8826708a2069c7cb8e8284cf240c51387d512221ddc3ba84910ee2099c1e983cd02ee051c1f486f91d060a540d342678faa255c3b8822d034e4d5c1ea8f8b07a216c43009092828b2084076801f11360bec0da817b082e12443b886e9251e12540d3845104ce12841e881e7059e0c840a2422d9206289c11642cf8ee20b1c16d82cf1f860f3424589350cb64b82250c1b501da007c94781a708a21dc444d8821092a1ba417d817b082e12442508145058e0b6c1678fc3079a4c1c4ae83d5128a5eba250c771003e03b413381b5251e069c0bd8417064315644518b9684cf1e4c9e6422d8eba2e5a0a2c267028a08b44ae89b507a61d8c30942d98db617d2116d17312061b6c3b0875f151248e2076c32107aa06d423e843b02f6105c076851908ee1ba47d3896d144a09747d3894f0ef61ba41f5843b09224ae412585cd0762142c369825b2da21ad44a080d3045a3a8a12ec47708fa069c2438c29128a0822076c01f0ee2223c07686a30c6620ea076c1b508fa0c841ea83eb08760bec0bd841709221dc425080ed07621b4c85f844f041a1ad448180131dca27544a080c501a6257407a825d04b63bf425583cd04320b640a0875d079e1dd437985f50df21c9c27f88ca879f0eb40b9870d0fca1f9c36f82c081db128413781b508fa0c841ea83eb08760bec00f84910e2a19cc0d380ed21ce5b444818ee5144a25044ae8efd079a0b644898775079d03b60da847d06420f541f5843b05f6146c3b09119079a0864076895c894306d423e832107aa0fac21d82fb093a12848cd83b12232086477e8941188e467cb6844a1893a06d423e83eb075a146c6084321836a11f421d82fb003e12443b884a10a320eb428d888f26ae1abc6e387750eee069c481895b12ba289c4a783cf07d2210c7e185cb06421a9c12587d70fbe26843a045cb867a3fda1e7c3cf079a051c0a2875d05661be44288675119512860da847d08760bec0bd8417003e12443b885cb1fae0ec42e986d3093a35341d78d4f02e61c4c3ef87e50fce1b7c23b84db07e2184407c8883105628f422789030cb626644ae89db10d2171c1e78f470941184623e83b10da610eca9081a68b9708fc24e81b50b96174e23e919b0761172e23e823f048206d421d801f0d2e124436e899f08ee1dec3bc83f1024659540d3806b02e21f1448585cb01fe5bd471345cb9716004c45a8759144e2e5a116c22d122e2ab20c7c47d289e475c992933d034e1f7c3f086a3036a0cdc7248aab031e2ffa2c3c89b067e0ce49fc806b247e079436043378bee4f041e8417b803e1dc42f9817b0a32223c8eb8643264a16c43f085df031e033417487d082f715fc00f412d908202e655585e2803f05ec0d3812d0172007c19b80f9078f0ec436983c6825b0c5c0964557828a051c612412d82f6069c2ab80b9075a04b423b87790ef6007c19b80f9092e11dc1d886d3092236544828a13137a243c41380090c1e05dc29c80a90d35155e19b83b10da605ec0d380f9003e02e41d6877108fa13242728477062e36544828a13121e377c65f88270c1e0f540da83e90282206c1ac807b2369154e1c08385047e0eda272c81310ee233c2598f3689930cdc1d886d302f6069c07c801f01720f1e24b841707620c5c481952d248227047cc92e70a0615521e2c4db2a590cde05c83ad0dba05ec0d387f10ee20cdc7eb85cd0f461c2ca57851109ae1f2c144887e866f02e41d6817b034e09a63b8819da42e1b743f88fd70b9a1e8c385823904d252bc862907682f702e41d6817b0dba1dc438584db033a105c00f85c113320c5c18d41a586c21a64007923b1f72069218dcc5d0636365214bc4db052d0ca624b8491062e1392132c6dd0f4e099419b86530f96144438542e18d321f446c887c9063e0c641ee83df02ba1f9c6e68be8805305cc34c802902ba059436f84c90e162fa42b486228053189c2c1863f0c7a13242a2802900d6161c19e898a85ab1a64305883d0c7a5102169c39d06f65ec438687df173107f624e83b104ae000470b41c59f4e4efa0cec0b9075a02f40bdc01f0d7905ce3708fae82a30c041e240ad8dba234a00fc0b902f602b41e882e1034e007c0b9847d092e074c1d68491033a1104224844b036a197c0a884770ef607f416989bf195a209c546840503890b4e0e981fd0af21a920feca25145632b44e18a8d0d3d067623e849703a60eb424883c7036a197c0a884770ef6389c20286f900ae18444cb870282ff02f41d841518ee215342ab85530ef211dc40b9441108218e433086a1240a183200fc0ad07a205ec23e82d305c2125c0e980b9082e05fc1ea807301a2054400f85570ab2) (ReplayFast.packedGroup 6 0x60cc99e801f0ed214ec24881b508820c6415a867707dd12b61d884ad003e13a42768d230b62455c32d842b111e1b4c83481ee89db041c24e888f260e210c765803707aa0fa40da8a3b075912b62d8888f095913a644793430b6212b67e1833f0f161f42255c4e70ac10fbe0da801f0ed60acc3b48491057214e403183ef2422147a253cb8908220f7400a8698817f0d044428bcf017d12863728f56872717ec66140b183ce180405840f181e202241c9448b863a4d82231cc5d19a23f3446a445d9092273c34d43e38682348c44883e284670414081851e8163011c6158d8f046602c428484e887c710ac28b40bf910a0d049b08fdf017d0f1633f8622866b204c152431d97820d0418e83350f4a03c21c9c3410116169c8e9833486e705740084333a4be2f348c49353227a1622195c69902ca189a190c7e123310c662208851144a24dc28e846286270dcc7eb41779a9a05da032c06900ca195a179cbcd15a90b7e441886e85b318c431a806a84d714b42cb9364840f064c7eb89a52479065e0ef90c6806f285c3ef889b0b6259543e88037125105e62d4871681db226c22e40a186720c643e6401f803e1dc407680a1032e07240bc8411040e05ee318863502f5081e44d869903fa16c492887d10626003c33f81f50b26129c3118f0d053d05e60cb801f01da02843b881790c6218d4a22817b80d60cfc44d8fdf0fa20c4435d417987aa02840cb801f02f6105c3b8817926860f440fe827707621b4c52e41fd91361a0c0ef94b683eb16a433f86c282f3028407c81a702f2116422b843907aa065c00f80ed0d32072450b8477113612443b883e908120e7c465857103ea079cb23800f02c61a0c1f087e90c4d07d644d81f5001e0a540ef83b5095d07d607c8339095a0ed413282e082f31dc400f80ed032e07240508699142e11dc1ea834701f2069c0bc817b082e124413582d907d210244258e17073e289c45a9173072603d40fe83d11f0e03dc0fa88d883fb226c07c81a703ce0ea40fe827702c61a0c10342d9868e1dc413597af05a74d0c1e842cf8db20b62135c0f9034e250462e8ba310a20e4c32d80f51b2a1b4c1d8827702c6077c103c45f038507260cb80a101da007c3b885190c663b2a0cbc197014203e40d380ed02f6105c00f81c9267a11da0e4c3d5068e11f4248877b0ef2130c24382b129d225148b9800b01a62aa20cbc0a101da007c3b88359032e14640e486310c6a4d640358241070a031413541c98ee2007c07680a1032e14641ac8699059e0724062838506b60904103807a859f1dc400f80ed0142065c23b851901f213ac0d383e926b213cc8828001275907263b8801f01da02840cb851906b21a6407c826b03920f7c02783e529c20a0c103c15d02ca01ac2a085af09da15ba0e4c26b0ee2007c07680a1032e14641ac8699055207247eb9105040e01ec0ae92c102c9072605080f908ee13ac23e81a702f6105c24881c884d71dc400f80ed0142065c23b80f90a320d64275847d034e1a640bd84170922051412082f31fae0aa40e4c3b100021b4ca918c29275a0d441a98a27144a10146fa89e7073e171c3b7898711b214dc46b41978c662592050c0ed014211dc99e801e828b0b7c1998c92818f591c00740a181da0ee400f84910ee20f043bd8145034e028424e80c7113607241cf88f9032e07940ef82770762095c38889d519da13ec2d887d10cda0cfca9f419781da0ee43bd8145034e02840e48491073e23e4063801f0ee20b3c13b819704d624dc338860f0c1a052c3af8a6e84d7248c135428588ae232a135c0c7003e05ec07683c10ef605140d380a1093a0724248839f11f21dc40bc82cf04ee065c38a8aad12ea230c44d87730b621d4c3e8832304d60f440219683050a196c129853f0c4909ae44d85b10fa20cfc13b810f009204941b0826b08be1b74a22806b095e05541da82d306b60382167c3b9034e226c24883b106561c44a22964724a21ec42cc968307a219c455341c9828a031c00f80a107821dc40b882cf064201ac0e4832b8b5e226c3e887c7067202ec00785990b2e0f8c33641c98b5e226c0ef81e7009213cc92887d103920ce42cb800e8643226c19f8ff6859f05c400f80c7113603b43b8827703be0b3c392806a859f09ac1e04179803e226c24887710f26000413b87c90f8e065c19f85af150201ac0b8839e818f05140d3817b082e0f0407683b909221dc423e84eb018e00043ad910509b60b3c1cf93a3080a28647138df502f2171a167c79d15022b5433b92cc818f13ac23e81a70ef612443b880c7275a212c1d88405144e2894882839f1bea22d449b84d109b623e42e38075026a4c7214ac89b0682077c69290c8818f069c3bd849108fa13ac9d6884b080a1c8451240a1878205140d3817b082e1dec076801f09221dc43388295059e0ec4369832107aa35347f781730dbe11f427580a12666212c9d68351018e2892190c671068e2e346fc933308fa0f4421c832a859f069c33884170ee2485c1ea83471bf20f44167860d0ebe4ccc21c832b09d50b3e49b8a2524bd0a560a281a707821dc400087590eb6485c30683d5300626d2116c79324a10516076801f19d61f64441817b07821dc40a2834707aa353c116881b110611845cc841106ea2e24bd8835b2c063f24928422d868e0f543b88177aeea)) (q (ReplayFast.packedGroup 6 0x11f440988771ba612cc7458d231f36062c09d81b701ea004a0f4c06d031e02d40e540d780da16fc05a801101f200340c780d70022063c0edd1411ced035e3fd8a0319f2310450589c31402356c59d8b5f1656197405183491c1e0facb68913706d607e48df88d911ca3abc06b41cb8fe2204c43b85491c0e20ac95e418f8bae01b2085c3471f3103760e586a4814707446c6406d802202d4162806d1642069c5a1836316662dbc5b3802b140633e470780a3021616ca051c01106c62c845998b4307d602d40158a0319f20dac06281a725b2383c50688bb1416270cab1826f16ce042c8b483eb0c72177c2fd8af703a6457434f93b3087a1994347406d858a004405a806d0b66076c9018ee080db004403683d508fa0b140da83eb088202d424b911f07a2076c2fd8639031d01b600880b5058a1fec5018a0119f231746ad806d01ba023492f8c412afa07a418480a316460d2422a8a4f227a256c46686cb13061302051c309108e24dc5d98a4f24e20c4c051833280db1fec5008c5d140624d416286390d4602d400890350cb601b44aa95bf0c4e1104b5f42c580220b1417142d18ff60b4450142c5802202d4162920306420f5423e851b238d0c862d980e303e61f6c3fd8a03140224dc62e8d5b19a22f344249189208e17ac46a88cd06261ffc4b589830156141438f895a858b004416282e38056280c59082d192362dba162c2c50a3600441ea80b5062e471c23e42c5858a02d43fd8a0118ba023417182d0862712fc30642e38ff6280462e808d24be211c6ad8a03126e335478b833285a3317492f88470515028e36580a2858b02d416287fb1402317417182d0835718e440b80110356510421084f10d6e178c8f98ab30d1106ae31c8817035605741f042e38ff6280462e8a03123657fa168c0b5058a0b4400883d71a290b4605a828a858b18e440b80110cb6189c0ae81ab083e5104278855a851b463c58841e983d22ce2145cd6516710816131865283b711f40d383d5036a146c1a489d081bb19c40ed40b58c86004405a85f7111e4cf431085b10d8e078c0ee8d23264a0e4c19091d708623e9417182ed09ce39acafe87cd01ba320ca7840b58c8617cc44785b124f21b1c0c4818b2492177a008c0111006192c18c80b483d32d9c2208b28816b529405a417f96721fec76082c4816b004420e880707d202d40bf87fb140231745d18e631a2a2d0c8f38af6831f16cc27785de82ff0044401864b085e10b427885f3019a16ac14685b324f2006441a856f0a96164404481e90be1056e7978ae48023529400840678fd2063c0714011816a004407485fb05a20fe47a980671f1a08640ad86390b9e178426d816d280a0a2a0b6c439027e201a0adc01105a23d4c10c80e900ce0fe47c685fb016a5b5c2f289f307321f6c3f085b309b6081414589f5194602343a08a272852365a008c01102da12ac31c80b508861fec4038a0118ba2e8c0468e63168640cc57b401182da12ac03380b50022056c3ef87e10fc61f5c40b8f6f0bbe178c1c2851302fd0a2e5b785b718a905fe1db87fb051628043a28c5d1746356c19b83c521321d2c5b7415b82da019c0d58ca302b6177c2f184e70a264aac1c28381076e08c41458653079639d20adc7e901c605fca23401182da019c05a86a30b6620fc42081ab0bbe178c3b887b309b6139c28992ab070a0864008815d02b608c4102865321c250a41dd83131d022804abe8c6516d10046008914b0c4d12ae32185f30bbe1f846e341ab9a4621020b6c0b50ff606ac5008a0b18ba2e8c4e184ff0c7205b473188070cba0234276416d835613fc31c85d50bb2173c325881706b205b404084ab07961fac26985250b3a13e227fca0b19e228045d18c5d01d603142798e63100e348c42086a30b3e02346b644f99402282c62e89c325ce2d9c59c8e0916c112ae89984ab0b4e151a279cd2312c913be35185b30aba14cc2ed44ed938a1a7a274c469002d0fbe1c2823507dd110e419864b1f8a05b422143ef87de0e12221c3592a860fbe11d852a878b201c04683ef1e5e2d9a1bec54307890cde4038c9b1772288a189cb6f17c62dd2117c28d00d506ae2838dc680cf1e0c8878066831f0e140bfc38104620eda09dc3d1062e3b0a05ac0b5294a069a05ac47d016a190c447933d0d5e371c0da87e1066e572c88585b124f102d623e8447016a146c24b813b0c723f147628661144a24dcbd5938107a2183c17d80e90282205c324413b892e11f4bd583d102761f84b6b413b88fa125c6b48a27139a5eac1e880e9003e02d41d6945502fe1e2c41a87b305a25b5c2fd813b045e3d4c3f287db0bca127410c820509b61c043a0874d076105fe23e84972f560f4407483132d2d02d6419847d294a1e0c0d3818f12ca125c17d80670fbe1a8c73884ef093a095c0bf40678f0620cc83c9697016a06ac420806700d20df484543ef95da00cc57b431981d20c4e27885308333110c0cc42c7803e12443b486ed0ed508de00f849111c6240c3aa89b506f21daa0c2c185036902b616383b11f861e2c323888f0632446436e80ad220a08dc18989470a221f5c9594319863206d422882fb0c663f0c3c5888f0a36240c51385b10f8e1e4c92743199f861e2c4478520858f0b1c99e82fa858f1c54256847d1f861e543698633058e007c481895d13d2) (q (ReplayFast.packedGroup 6 0x4d1c31f863d0286170c03580c50c91035606b80d502fa25540d8417d82fa06c6626962682fb3de4a6d40d5809e02ae0208783014f4db4882404f80222d4459a80d703622d1a020c0d700220104264851b009e035c24b81a70cc211f424884eb109a0c2c8e38a25145606d41ea893713ce29bc26889c3102e107428e860f0c1a050429d853923d625ac1548a930f3a1daa027c041034e013c000851b014e0f540d39807036d029e00880d70082069c264851b009e0ec400086a3034e0eb423e8011036e275c5138a25093a240c4f3834505f660cc20e83bb05520f940ae97b109e60fbc383404f8082035c00884c90a36029c1d68011082e035c24b80d5034e11f46b28a27144a358448189e70bd213ec0d380d7092e2df405583450e2a1a8c24882fb06a21074561876d0ed20aa43c9813f009e531432940d587aa069c23e84eb068e256c6ca896d144a26644a091ad210a1ae2053c04101ae0c5a020c7fb0022097c5a880d716de1b345018a0b18da24dc4e18041210a256c2e180a7068e2c82053c0a716ce2d0c1b2817d241e3abc30680d50d3505f632e8b668083097c02082d1164101061c980410022097c5b786cd168605f42db8a011ab6280c6368b5112b643fc17f81ec82fb312c5b786cd1406256c0558b5114da13441c5817c87770d6420e83a12a1a20e41bf80e50c7a5b8a122c40f118a525a0b6ca0312b628245eb8a01003a29bc2688bd4808b1b343bb83ba8083004412f8b5116de1b345018a6f168628046ad8c6d01ae2d9c536895b09a21bac33281ed164210741c980410b6e05f41c5819902da17b44b58ac11f1a12dc06294bc8083282c6788a011ab6280c6368b6716a229b413782ff15ee11ec0e980ff023617b4020804509f6397412288be85ff0e8417f883882fb280c6368a0d11764bac67b86cd069a05f206ac5390b4203544768996878b24dc2e181a30c1d0ebe46c914f0b89097e1d78b3b04be1fec06b8b39149a280462e904d00e10eee11286fa875f3a5412fc66701ae2d7c59c825f16c22ee43a589e487271a8ca2a94bf08e5097e06b8b5f04be035c30b8b3884bf19ec33c879d1502211c03c892123c224e406b8011168e2ce412f805107261d4419692ee87271fdc5018c6d25d5097e49c89090e2a1b345a38b3914b20e4c3a8846f216a0a4c500835103ae2e8c12f8ce087271b343fb8a0319ee394c37c834d8eee433437d433786be2912190c817083a20f216ac60b05aa18fc65c42b989be229c544866f0c1d063e11386cd0ffa2604501834b069a33dc63687470dfa55ac1ed418b8e9622a206bc18b09d6004420b81a708fa1244447801f015a063c3c1933d107606d417d87df0d46035c1d880010da6466c0c2844f1206127433b894113d2353415c916107a9035e4478783015a20ec351884307d24cf40da847d09224464190821907aa3e444a08c4712665b4406b8fd9079a1b6c36c81490ece29f433a860c831f062c0d3847d0a36063c000933d036a02b44479635030a0f4432d85b11bb5063e0c583ad0a36069c2758011082e11f438a933d05f606d44ad8d950faa24144a789411222243c0c786af07aa0fac70a8d7122c229dc77583cd0016472c1598e9111f9063e17d81b5092219c40c2851d0f361e741bc85f88317063c99e818b16ea1b4c0f6418b83164cf43c1888f24a21e4c199cc4d1445063e0c5933d0f06223c00886dd220a136c4db818f0d450c861d7899e831f201ca02936b16a1062e0c58b6f0d9a063c0f6cc7d1665063e40b8dc70dd62c820c5c18f031643843fd8a03267a45044ad418b831e0c8499e880703da3bd40c5432b8d9a2d220c5c6330d4645042d8888f002220fc41d83e91a46062c36186c70cb6180481a8bc7027212a20f6d33d0b621fec0f68a0118ba19c481a41ed911e1a8c319883f1076348c0c581f50d861a0c0f6428982c61a0c313418fa67a201c1449009267a1abcbbb83090e96063a144cdc70fbe1f5c2d8888f15360a2464694888513371c3ef87d70b62223c3f18c8d18de1d043e387cf0f120a249aa4321967616f45884309965a0bce33890a685c704e4501884d1bde33e449a89b2858b19d42bd860c8527120c9688480851b15d42bb937283f338bc63892ea83d322c41899110836f13ac42541ab8ce20bca0c7c6711ed904ee32d8f50825b1a0c00740b98cf6041462540b5ad8a5ec49404099853e0caa04ac94f14062844725909880db1fc48ea87ad23910046036801109ca004403680bd0762069c05a849708fa1e0c04a83d103a60c5c66b9197145500460368293016a004459c8b4302762cf44e987fa802301b405a80110f06026427a8d29012a46d43ef87e5025a091cab18073140a2ca47678ae4813302e403687830022205c04c84f51a5202548da87e50fce1b843fd8a03140233e462e8ba30ace091c5d58439011a24ba099c34b0265026605c806d0f0618e42d986b307d2510427b85e3018a026474240b9802202d45908b17031e2c3c05c8c4d1d0d02e60c7806d0f061a8c31c85b3108213d405c91b4831f02d40088b17164204ec0c786612ef21b9a0c7c0b500da00443c1813b16362c5c59086390b661acc1f48d29012a1f9c14681ab087225ca09dc0bd00d9035e0a3843e80db035c0f483b1002201b4006847d031e06d405a83ad0ada12741d686cb036a) (ReplayFast.packedGroup 6 0x25663685c30b82457c49b809509ba1a4a04acc6d126e457c2e188a7026a23f498e406d801600a403d800d002201b479b878307d2025459a8b3d068e045204ac00b005201ec00686e901f2004405487fb140628045058d5b1386025405140a98152040406e800b00523cdc1f4878300f6003408ac6d32a5a1f5426d8c8b2fba1c4a06ec02900163cdc46781930f0621dc036807b01ba2d82080c00b00523cdc46781930f0621dc03d8011168e037656b8fa51fed02a6014807b068e0032036c00b00521b740368f36812b0d1c63681f112b501b64678783040d002e0058095092e0eb4008841708fa00a403d800d01f20454264813f129e26fc1d886cb09220d1c4ac88e30faa0404a96875519161384710806d0152037209fc0950052045403d800d089a0ec208ac0290fe2002c04a8011082e204c43b82b70f46381c2878115129e00a440982b708721e8c3f888770a1e002c703807b001a0d1c19d8595057d045607c865b18da24dc2e085c30c1e136c062814128361f943f386e50dc60b045c2833b245e162ca108feb0a520a44a53410181a60ffc8bf409580f6002c014800d01f2004404a86eb0ff6280c5008a0b18da356c4e186cd03e22d7a04ac5bd1691002e01480f9012a146c00f807b001a0d1c0088417075a11f4248800b076242fc6ca890511c6253c4cc8941121e1d544ac956b210a388403686f90f8a283c4658199034204040d483910c2a096c09a406d84520ff477e400b812a01ec01480f90022105c23e800d102609cc0368439036a0fac0da851b068e0eb424883251cde256c6ca88e3041a1ad44a789a7133225043aa80d3210a3e4400582c70452413c89e892481af16344ad409581ae438403d8029001a21e499e914112b6280c04a87fd2852011c30085b11f5609acc5c82cb011211aa06bc0290ce6048a060c4fb0cd901b6409887900da09ca053c359076e0bd203dc07b014e035c06081b5092e11f418b8eb507a204541d8919b0579045601480a70396030603d80c081af01ec06b849d075a00a407c8011082e11f4248851b022a06d417d835d00262414471952d049e094c081890f05ba138415c411580f6029c060c49708fa0c5c75a80c107a1035e03d80a7062e035c03d83ad07621b2c053849708fa3ad41e88491018206d417d843b14f1035e03d80a7092e00a407c8011082e11f418b8eb507a2011c1d094b90a36035c0da82fb2b62256ca9684fb137e136c1b892e681af0e8420e8359190a54341bf80db007e27e48ea813e818300a44098011081901ee03d802901f207cc06b86e90ff6280c5008a0b18da356c4e185c10cba4b9c08a828d0aa901ee03d802901ae4a7c5b086d3216a0d3c2be8b2880f700a406b929f03e63aec06281cb0dba4a7c409841d06b232149b486cf06b601ec01f80c1036204fa0f9c02901ae4a7c07c801102972d1c59a80a38ff6283445d8a0b138628046ad8a03126e339452884d10cba2e7c52792db014634f434d860d020615d429d813512d622ac46a8199250e433415588ff064e23841f6814a82db1b4c0b641b18a1a475206bc0a70052204c43b81ed01ae2cac1a787fb1406256c0e590e081af00a4409887703da029c01486cd06ca06c406b8b23069e2e1c0e5874b1679035e71986cd14922ca406b87fa83db515420e83590642348caac818700f506c636680110ff6280c5008d5b03620f2459241b180222d1c0148877102603e44d78f2f15d1035e75d8a03141631b42688a6f12b6270c84285c1009e137c4c988ab0c5223ac49340a7a6ae00a2027ca630061010603981b48053013c06b80110992105c24b80410f0600a40d3866108fa1244275884d204e289c5128a2b09b637d449b89e709a2270c88285c30c1e14743068663076200040528ac90a7214ec369876b12d60aac46a4029809e11f402087830dd2035c27581b1144e28944a288b5126a00a40da82fb014e0f5403983eb1dd6399c1b4836b028203d410c80c5079d029e02781a70022105c0d88a2700520bec8b981b5008228b445d8d61116a37d451284eb01ae11f4248878306ca029c24e850b28622e2c88284db062e4bac73f8103075d029e9898d4c8053010402781a709d6004420b80d700520f541a386e9065100a6020804f036228ac4e186a301ae125c23e8359014e0f441d28eaf076e196c01441b1809e069c06b84971ad211f206acc6d0789013e02780410f06004406a81ed16a22ccc3fd834f140642fc63681b116e907b6403940482fb228c64d40d580821fec501893718da205c02787830dd2035c00880d516a205f42688b750b823aec36990bf018a29bc1a28347164210744b286cf00f6061c0a086510c26153429d864082fb07b402040ab968e3b1459a40a78f06259431f863d00d609042a886ce809f02ac369804f00821e0c0be80a716e905f605586d3009e01043c180d7014e05f459e41ed8f0606c6750910482872ce466b8b3c8157013c02080d701aa2d0c055814316422dd45b387fb14022e8c1a389591ab628245eb8a6d0d461e0c1e5852703da0b540d885eb26e614040dc8a9503e610e414f825f0fd61b7c0b2824d07c22e1441b809884bf1f9c7fd836083632dd432d8029161a095c3a786910bce3cb2014c783005205cc14f414381561fec5018c6d00821e0c35183cb0b8207b426d835912ca))))) (q (q (q (ReplayFast.packedGroup 6 0x348c18b842503dd035605f851b075a069c05f849700061274248804101e201b433082fb036a061448188e30f3a1e6c4da851d23fe0de4306860f0a7605240a3851f147e093c10140bf80160104213800301e201b405f8c1d1e6e348c21280d5160a2c0c57d8ae10d9a432a06ac003008203c4005806d017e109c79b8c1d1a46109440980d501de0d3c0c79317033e0adc21c8465022a444c3648dd115dd03be5958ba102b5035606a8b5e817f010403680f1000603bc3c180bf16062c3457f8afb0cc20d3c2288c3302fa036458340bf8016010407787831f461f5c3ef806d01e2000c05f8b6716a22ccc1a78e3b16ea4464882823909b64acc27d865d24b902fe077804100da03c40838661214e02fa083c00b1122109c3c188431f461f8c3ef806d00062d1c59481072232441412089a509b652ec2e08aed05ee2662077c04100da03c400180ef160a2c0c58690c315f503be0778b6f0227444c59940ef83261d443958a0118ba035433080331e3a044c52480a481ab444c594406d8016224440b81ec8083002c020904900da01041df800a80db01b41ea81a70082125c28d801f075a0d1c001849d001603c465986610fbe1f5c40b81b508a2359c1d883250496324499940418082035400583ab00061e0c077410b80be002a020c06d0006010406a80f3801622443c180f281ab035403683ad07aa0d1c001849d0016007c28d8cb50e9a0ec418b93170f461fc41d984fb0539035603681a7075a105c1ea849700061274248851b01aa06d40788451068e1984a96890512063b9448e8c77049e0fd41f9915f07b5035603683ad0a36125c07883b9082e0f54001849d22aa0d1c330952d120a137c63b8907121e170c306860f0a72042c5cf8505034624044c2406d801603541df806c820f2c0c5948b671b9e2d82036c00b112203543c180f3000604a406a800b0f06000c03683ab01df3cdc63c84290ad21c2c95a871280db03bc03680d5001622443c180f3228203c400181072232441410c84db14da2c345a88b332a5a170436d8999134624cc64590d522c23fe409a865d0c1903be036800b112203543c180f301e2000ca018337014a2c92036c0d5001622443c180f3228203c40018b03168e2ca471d8b610dba25e48828b6709b626dc3eb8c43129e269c03640d5801603546598817228203c48248003032603bcbce81b113022c320c9c19316dd06c68a08003001611d4410866128060cdc3fd8afb226a1b345018a0b0ea231547408cf9138606c206ac0d501e10686335879b1ee10356001800b01aa204c02f9141031e1fc498b819f056e1e8c232833b0b2a0a720c7d4290c890356001818f034203541dc81be831f16dc0c741bf8ff6280c67c83370006002c23a8821014a2c4c5a48aff06560d1cb0281bf2589029633087fb14023174424879b179a280c49b8ebb0c1e183426c84d1014a14ec3d041b1b1261cba0c7cb6f16422c340c78b508343000c5af8b03162e2d1c0a8c751031d05061d880010da608da094c00d2f39041e0838b0d06c638ec5ba4107a8062becb398b2d0e9e4002079ca15001503be5af8b032d76260206ac00300e602fe06a8b248007002c00189ef0016000c3c1817311220d047ef9361092a050469381f118f2151c79b883d108604a43f087e3048e194407990c71c32061c6d682c08007002c083814101e2002c001805f2282003482480bf068222446938d7b18f207c40a880ef262e067c8ad800e81df43844ad8a0301dd05465af8b4919122bba077c7fd1c9606c45a54003800603c4005889116de2d9c590865d068e1b344828907039643fa05fc0030016069c18b851b00be07bc1f180be8007002c08380ef001603c40a883b9102e32cc22d80d50016054440b8cb30006116a06ac6710ff613646268a0314022f3406a88fb08c505460a080ef01e2076c0c9400396be1b340a08b17068e2d7c077800b0dea2f741f183a7000505060058891084e0e6c6a2840b0932348c001c00b06822244693848b18f2000a078c6a3001622440a040ef80160eb428d8207020e06841d884170016224418b80f10f264d841f180ef07a239cc1ea40f1862e06841d8800b003e22440c2881703da05441f180f08343002c00f884511221c543ca81a1062e061440b86f103da0f8c0a842078016146c65987df0fae205c35181b50ce20bec2288207076206141e18324840f1c5400086a30ce2205c9af81b482a30f541e880ff068e105c068895b0faa374405189a7191606342288edf1bd20dac166815083e719c410d41f1801622440e5c3e3091504a600583411122349c63c93611b22210c05d831f025106c63a591b715e10686256800a83272d7c8098b2a828312543c58d2308e636ca09fc3110961045e85f8b60822b1fc407c800f251244042ca862b28e104062f9852e80a7080434d869f0af2014c4ce40f7a2da0dca06ecfff0c4502c62288671236102be1a7814901ee032405740a9874e02c203dc3490ce231b467c8935126e439c89b956b21aa147436d860d0f8a2a2429c876713620f4a036d1251442411a014c7650c190046500816d1ab62172005c00b0dd200a403d800d01f200440368f37119e064c1a380a90ca23ef408b83c6815300a403d800d00da0d1c00588cf1e6e0fa43c18011082e3f0c1769119022a0ec2051cdb10ed5) (ReplayFast.packedGroup 6 0x16a0e0cc6d1be62b620c1c0730ff6280462e81c108b611d408881828363280c6568a0118ba31b465381b0838301cc0e08b1b159a2c3a0e0c1c1239a081c3fd8a0118ba096c61441c1964a072c59681298ff61b4c5018c6d195a209c746895a80e70104094822707aa069c1d881c1093a01cc23e8257056101ce094804107aa070403981b5092e069c113801f0002468c10c41c184de0ec424b81a70922089c37481c507720c5c00f800119ae1b4c5128cad20a2026c4be82430f8a24ac4f087570381090e828809b05b907160da822700020712094c12905da090c5ba81fb16422d0c58684010d010bb609480410ff6090c5ba81fb16ce29b458695630e9e1b4c15d82ed04330f2c10c42ed940632b40cd882284871fec5008c5d030604a43fd8a0917ae0a14121833716362be48d08bc2850b2d8493e8b0284871fec5008c5d140632b41af81b0843313d42d986992f7244ac3f386df20960594535824308260f920d8d05112fa026c142415f8e9e258a094c15f0ff6280c6568129036258dc0fd41b18ff6280462e8ce50252050c2438183840e0a2466a41298252057e5908b172342277a094c12903f6081c14481b082531fec5018129089a2dd2094c04103061fec5008c5d140633e41e584f5174a0d04094869902be1f9c36f904b02ca08f4382855b109a212421c879307c21f2c2d6944482531fec0948bb9145d057e8a984f51a521c3c3f58d3704320d1431d836d018a057a16ec97d0df1060e1af87fb140633947d38b2903062cca16bc60309390a1614286f885ab2a047ee88ca850b41342428849109619ac14240658e364492001c00300c90976001825c85a7000c35440b7800602da168c0032fa50b360019622851f000c147403d800600f2163c0030ac50afe00184a4857b000c6c542b980063b9a15bc00308690aae0019890854b000cab34297800639b2148c0032ea50a3600197568513000ca6e4273800647f2135c0030c59097e001953284b7000cabf425380065452127c0032af5093600185b880bb000c02e42478006360211bc00314d108a60018478844f000c23b422180062d02107c003163d08360018af48413000c5a7420780062dca101c00316c907ee0018b7a83e3000c3c841ed80062db20edc0031615072e0018b30838333547ae8a2503f6579a0dfc77f071d06e6001882316d906c67b387fa8253198409441a38efe209416b86fa833f1d2c3fc8a0118ba28245eb8a03033e0fec658419f995a48543a586cb0f3e2b3c2288a3883271014658418f86a60d444cd417d800662445b290cb15e904563d187f1054a1a1c1a087df0f9e2abc647410b8be616c4085811527f20bc417587cf218e077c107415181220a9434382cb0fbe506a093c7a3110a4d8202ac62f0b661afcb3d86270b361f7c3eb900d1f3e176a028c003024d012e0018b4114d22cc4abd834907d604e46f791f919be04f4b5e8eab09020bf42c28939065a014402a91ad239e012a0a4c6990511051e50c8a1f128a22ec2238208828333940c1413f9432339433e41299416270c5008c5d140632b4411877108b9045644d810b0b62127a080c5b10201044e0f28036821717cc9a1958f0092431c4798fe50672003a083c3a3140503c600181a708ee0c5c1b7404180820f541a3800308ee007c28d913880e3000c5b28b7b18ba413453494dd00e1034e20480d322fd03be55f8e4518520c144cd409f9f32027ca9640d78ff628046ad8c5d2312016a06ac7fb066e01b656c8a02808304bc001804131221baa020c7fb00060c1c58f4037882a04fa005c69902c607f494282d88007010400580030f0600da02fc2fb01a9000e020805f0d5e002c001806d26ae4cb40da81a721b20f42001c04100be1abc005806d26ae4cb40018b6f16564364577400381ae010402f86af00164cb4036935700062c3457d8ae10d9a19c472040d78082017c005932d26ae01b4357872b1402356c8898b33017f2b94056c0ff05f1017e02f800b0082190c056800b19661f8432196c91126210c21580cc815b340c691405f80be0eb428d801f082e0f5405f80ad034d02fe001849d0082002c19a9011076102b6001849d0016010405680bf267a06d205fc22706925b444a08c9d05a5017e0208003001602fc07780d7161a017c19a830f031d03be00180bf0082002c5b7805f066a45040c740d7817e03bc1a387510082002c366815116a2294402f833521122d2c06b87d504ae08845e8894f13aa4eac3968799037103be0068b20817f010400180ef160a2be457f86cd068e03c405f8ae081e3034437a40ef808203bc58c8b4901e24cf459540f38622003c0ef84ae81e3010422880f1017f180405f40f19d662bba077c041267a45044c040bf8016079c44993430b62133c7e181c12379010602080bf001603bc4488cc881df02fc07980ef01e103ce824800a81df03bc28d81a70016010421380bf19661f8c03682fb036a538c06a83d081df02fc0058041084e000c659904900da1f8ca7180ef16de044c58640ef81e6198407790a715f503be33090a701dd03ce5af8b2915da1b341a780d588a2374205fc04101aa03cc05f80f081e7002c2138f36817f02fc0d380bf01e60bec0da84970cc2050422880d5001601047d18783052e4412079c0f301ab02fc02080030016146c06a8c1d0216)) (q (ReplayFast.packedGroup 6 0x12c0fd8b2116660d8c7d383f714062dd404485b10afe2d448c387fd15ee1d3c30098b91619012e01b804b05e62c3a025c05d006e010403b857f239a16c40254077839629240398107164900f6100803700ba01042d8857f007a083c025c1cb069207ec3388209040e012c30086d3013d00f601b805d008215fc374803d16422c6c5878b130ce2415ca02936b26e6114c22a8057a2621404090403d80ae0174020857f006e00f42bf889b00965a0c32d860902f21dc44118a1318ba3354acf4057848607ea025c04b03f62ccc57b920d16a1012e0258349239a081c13980b0809759cc517403780ba010401b804b044e0f540d3807700fa015c23e8c5b07a101de02583d5008200dc02e8227036a3e9c512896d129e069c37484511cf20f4403b825c8097010401b805d0096015c04d81630d06022402086990b6202f43fd8a0318da32b407386310c6a0b6414888271a6e0fa43df829f0b0603dc02481250a8903de11e8f9f0e25039e0b186830dba05242cd87db09aa5954124409b80ae431c36e85b101ce026c26b82d881cf1f6c6c980e6813716c486386990dba03dc02481252caa135c035815d06e6026c31340f7a18e1a64084800f04ca613c69b878501ed042634c94210cfe0df4131809880af015c0ee81630d06022434c85b10c02378435586bf1a6e18c416c85450b06620414f40e78fb648ec14f40c785d2051202bd0c70d321b742d886011bc2015c3ed965509ae0b6403586ab06e6026e33f854480af1b746c9805680fb05ec03e81df0d06117c0b1800b038604241b0407d9136431c03e81e5013501f644d90c700fa026e69b87c70f9216bc897407d913618d420a81f5018d016e44d80ed288a0ea202bc6dd00fa0692025c04b05c207ea025c0370082012c58780bd0ff6280c5008c6d195a356c62e820f0532291458996892312451402d404b806e01740208057013608dc11081cb049e012c1f5813923f237bc677834919be04f4b5e84810b0a290c48480e7041a1fec5018cf9226e3e44932821281cf1a5c08780e703ae07e4104409b80ba00dc02b809a81cf2b2c2d9862f0bee366c2ef8fd71eb2039c7a1409ba39a380c59140578082015c142820900ee083412d8eb280ef16c444d968326861a0c31a82d9218e27ea02bcc7b050a01043748c6d195a279c7d38219194e414404d897d0ff6015c06b8a0112fe01dc3ce8c5d10962124180865b2d06071457240378252089c1ea81a7076200dc5c6847c806f050409483b107aa06c402e8041006e105c24e817b07a230144a782fd868e532a0afc4bb0c8104a60a081290362050402e804102be2914589820f16361fec5018a09140231b46568bd718ba356cb44918905fa2c449c8939d00b50bf658d803705f9057e0af8e9f040e380c59e415f8362050402e80410dd2057c53082071696415c3fd8a03140231b465689e718ba356c668905112fa462437c805700b62a044bf884b060205ec57881c59c36300427186d90edd057e0a081b10082017401b815f02f6071410681db01a21d3c15f41c5808201740d88037028231ec636815f194e07120bdc89b2d06079c9a1867f0d060b64198800e806f03b401b94450c6a34dc0bd41b183620b8e0fd81a705c32c84121d1cd166506c60d8820187aa06d411383f706920ec400f893a8363050402e81b1007a083c11082090396093c3fd83eb05c500f6ae6803d148a2c4c58d8b11161e11043fd969120b228045068c5d1176459c94380d6807b473401e41b1808206c4107820703961b4cb68899914021ff43a781db207a34dc31a9343052106c663d8c6d195a06c45228b1316362c3c3fd9689140231746ad918922ce0a6402d41b19f4e2cb452481c51649051e93e8afa82830174039c57f008100de1a080ed113651141708d3703ca07d401b405d80ba069c1ea822700e61c5402086e9028211f40a38dde8283017411384970402105c0d383d508ea007c18b88231432284c50e8df51ac231744e18df323122f34029405d848601740d8805d00a20504a368b1083830704501430587b23184540925711950bfe1cf8822820f1fec0838eba80bb0174121cb6714b2080c58b8201168e1fec5018a01195a31745d18d5b20a225f48c483d900b50176121820f03f608dc3fd8a03140231746ad828900ba33445e69189119a0d1c2688103226e229a167c4d10ddd0a1605e8040848708043fd8a03195a090c5a88b211d76209c411877906ce0b6c167895a84871fec23a814102222c4a0a0c7fb066e0502100c041017a01ce0398242836307ec0c1d117164101ce0c1807303622dd45a881fb16422c343fd874f140632c463682008363060c0d88b6116061d3c3fc8a0917ae0a120d8c1830ff628245eb81b1040e49f40ed41b180e6060c17a87fb14122f5c0d88b1b05fb49f457c42f7a4fa2b8217acb4b02bf057c57f41838306090e12181a685db007c00082dd89d65942121c497044e007c0008718830701cc0c1812996ea2d440fd81291641080674690be8307060c1008b170406380c59c420180e6060c3fd8a0118ba090c1008207057230a2100c7fb1416270c5008c5d140632b46368e4d194e1364413820105b606c45628b1084872c4c1048e03166908661048fa71649060e0c18eac838b1fec5008d5b18ba46245018cad20a233e44bb86eb1f12) (q (ReplayFast.packedGroup 6 0x67c13d80be80af01043fd8a0119ca317492f808d108e567c8b285b51311012e00285b300ae18bcae5804b165a2bc4068c3030ff5032e00285f30731015e02b87fb1402317456680b7a9b60a82058cb430e960fc442c40a980de2bba04dc041104e05342e140959b9e076a039c2731bdd0176002823b04624fe41174057965a2cac025c74b04fd01061b28004807b5a2406b400d8cf644ea002c005001a03e4020804b007a11f402b87a30fe252bc27d8027044e1a3424b4057807a089c02584c3000a007c006834712760ec201ec04b000a010402e803d004f1e8c44181230b62009c048911c807b00140068057007a1fea02bc005001a01cc02b87fb29ce3b8a039c07300bb012c002800d01f2010402e87a30fe21734a57824b09f61fec5008d5b012a293c10140958ff628046ad8ba314060ab440d8347072210e4439865b0bd10176002800d0ff6017401ec03d040d01763fd8a0301f20cdc1a38023022d016e69b8ce68097001400680410096089c1a3805b012a09b42e681b504963e9c4a7805d072a03fc1e84095868e0ec485f894f00f60f4417e82d680f700bc1d8405b844e0c5c02d87a30fe24194a5781b509f63e9cb19405b844e007c1a383b10da644e2025c04b000a2214020805b0f461fc408a8bb50d0e34dc0f2805d076a0754a51405d8d0e1b74a0d807a80b7012c002800d00b6017404a809b16962bc4583834701a203fc6f18c7304ea09f4995409b8da60d1c71d8037120a461457f4095805e122403dc1e7110a16c430093432126016439d84b0805f079c44285b10c024d0cb41909300b21a1491f802f2c1d017602586030009016e039804b800a221400680f900821ba4025805b0412080c1a3865d1ce6083402e82070f461fc483294af039613ecad88a4f00ef1b544d3405d8cba08dc3698e3b14f2076c21c8341074e122c18e9043056d016e00280f9001a012c19b87fb00ae008c5a3405791420352025c00501f2010402582030cba015c05e820680af0014006834700821b4c85f8e3b1dc63e644a781db0ffa1c740fb82968097010405e800501f2012c026ca6116c2008c326404b800a3a7c006403d889a280a01bcaf11c762b82011c65d0a9d0016002802303f6060c0d34023800a00dc011822707aa11f427586ac804700140a0803d006e00a4011804a80530ae4a024023821e1c5402086e901aa2c4c59a8077068e19c41589401088e25146b281ff2236518a002c03d008200a40028029164200dc0a08b5100460ee4020803d0e2a017402d865903f60d1c0698a6d009a269c2f585e9020613ec2d8866d09b61704a9689990db624cc958404d868e24dc4ad944d009900a60a080370052012e02583d507a237e420b404b8ff60cdc3388a03140224dc62e8d5b19a246245e682f9208e0c4c16788d48053008c01b8141007a0174020805b00520f5400f804a809b32b426889690129012e11383470ce2337489c87651e0d00a602087150dd200a411b820f041219c41a385b10c02027c02686d90db61b5400389a7130a411c26084fb058a19b44da84db279500a608787fb066e03545018a01162632b462e8ba320a20c1417f4023828200dc0148023100e0b8ca02822707aa1ab423e4029809600a4058404b8136089a014d1410ff6280c5008671195a2e8c18d882300ad008e02e9141006e0504054802903f62c845a88b0d16660fdc7d3917f01a6269c06585b12d06196c2f484fb0cda136c2e0952d1332268c36c8933191614740114029821e45042d896830c02196c025822709220f540da801f07ee3e9c2288829144a28f45098851126600a2025d141009608dc10781cb0412076c12d807b009a027c4a789a7144a1b6436d912510ba34143f6404b81aa012c58940a980820174054803c81634c240fd409b836a0f541e8920d082d015e0fd825b0549012e8e687fb14920704592403d806e012c11383d5034e00f423e84c307621244113801f00021b4c5ca8a1b14261d5462e98331c421da45d98c29060214ec46681331b4100f6025803d006e01740208141082e069c1ea809b07a2034402b409b8b62226c1d881a707aa4d0cb41809b08be06ec00f800101761b4c3e380590161026eb4193430c0216c40d3867111360ec4304801f000205e42ca86d31a6e0164292818709b6026c5128851087202c61ee82a9068e028a04dc227082e31b465690bf0b8e0d9c4144057844e170c4cc8bf30762124400f80010da6388c6ca8769080e10241a5810c8097012c01b805d00821ba42bf809b1642083c58d8b11162619c482b940526d64dcc224844b00ad026e04d911703f5026e04d8237040e08843389405226202dc37384490896140438f88cd026642d204dc57f1c0629340838b34811312e46764077890e2cd2025c03d006e0174020804b16ea2c8403b8295161a1d3c2d8857f16a23d2c6f187fd09b62bdc500866d2d06356c09d407796ea15fc369807709fa157a03bc57f16a216c4b41805b0c121654586866d0e9e1872025c03700ba01dc025820e80ef017401e803700ee01043388207046e09cc04481db0e9e38ec3fe8a4b14122804281850117ae31746ad83bd031a2142044c89b01da40f402d8341288a34dc0f284b10872094a03bc05d006e012e44d87fb140628046568c5d10461dc4116925e807b080401e805d0082) (ReplayFast.packedGroup 6 0x34c01c824700ce01241db810109e205bc0f84067800a019c17782f11ea5019e00293f9063201aa01cc005001a016403780d300aa0b4c05e83c10b6217cc89992ab100e030402483b7020200e42fe84f101aa1f2c39b87eb0ba24c0c03340d5800a16c42f991332556035400293f901ae15ca060c5b1017a038c3e587930181038e00280e90b6217cc89992ab2f164fe4a3d80d78686032c3ed8dca80ab00142d885f322664aac2d9862f2216032cae585db019a08d41db805509e2128c9aa868305d2474a06ac2e905ce128a069c005001a01642d885f322664aac05e806f189a034c3c980d527f208ec19e87cb05ca50348bb90eb0101035600285b10be644cc95580cb0dca098c10284a10fb604ac2ed85730a2a416a069c3c1144656845998b43069e1b3460340d1a18e51dc007405d800a16c42f99133255622242d9862f00aa177c88580cb0d0645dc02e80cd04c6431c10b833d05ca119a060c8712ca216da037c0590b62003444d806f0f46054205bc0050dba5dd4b2a806b0c6a0302037c005001a016403785b10ff6280c5008c6d195a317409781ad009204947c280b68183001436e97752caa01ac0f2889b03fa07d4863800f017f0ce47f140b7800a1b74bba965500d651ac08e81e5113602a49288277220a3f5c3c984db04720dec0a9819505b2497ca6940b1a18e09dc7f2824706720cfc035800f0ad6168a057c0051296065cb5740a9800a042c041903c80b3001400680591c9a1dc40ce83c080b300140068059100e02bc3fd8a03140228346368cad18ba22ec68b882301521dc421986dd220a5dd4b2a84db00d6534cadc817119be0fc41cf8eab05a902be02c8807001a02f43fd8a03140232b462e80a90782390c5a18955109902a659995bf20690166002800d015e01bc3fd8a03140231746ad8059015202c436e80d11eb502c63fd8a0301a22dbc5fe8b50815f003405e812e81532bdc6c28aec80b32ccc57295bf1cfd012e3fe8a031402256c5d18d5b042100de00284f501d217ec8d985e501c60a9c02c835a801b00dc103804b03b6003411086d32f6a072a025c037001a088410386d30396012c166834f1ba20832032c0050742220c2d8860111ea011c7d5852f098e621491f8b9d1b7d012e00281bd006e0a3c0e5400d806e081c00681cb0096180c15181da809700dc00681cb000a080c10380f900ae0834025813103b60d3c665404b80ae05f407c4037801a03e401b804b015201942bf86e9016229845968af1169602bc3fd40b181f21fec5018cad016e32fc3fd8a03126e32b46368b250da613449d1936b0b86209c53788230ab202c205bca0318da345c5918ae7015e2cd2054c0370096003407c817f0ff6280c5008cad1ab632fc054404b809600dc03287fb140632b41688005037a1d3c57d97d715f9012e0068037009602fc03280f90afe1ff45008ba3016e426205fc00d01f21fe45018a0b195a33c41689527018220bc3fc8a03195a02fc59c40c18ff2280c6568b29017f208c15d86d3033502c616d8692809b502c002404b806e0194025857f009a2cb44178b3c809b003405f80f88097001403281bd006e003407c87f9140628245008cad126e2f5c5d18d5b05a2148c411865d25b642fc306838d0eb6346201bc00500ca003407c8475026202c40258057009a1a5c2bf85b1006e0304583848916960d3c07f80d311e2253c4d39267072a291c76f88c904f2243408c811b019e0762069c005110a31b44ad85c10d92136cb2a97750e1651ac035873b13b102be07f834f14062804268895b015e44dc5d186d5114e499c33740c18e9e2bfc369834f2a5a03fc26d80c114f50136058800d01f2034c3a7804c81a700140328131001a03e45818a4100461fea058c06501a602c4002805715e204c42bf85b116961ff407f8f4b1402136c6ad8e390cd9034e00680b100ca03e42bf80bf816e1ff201bc34f006d02de5018c6d1a2e0042058c0570ffa280c71287fd141633c4a93800d004603e2054c15b1651025642e816c80cb01946f68b6880e70fec4144065878209fc3a5813f0371003603281fb001a09cc1994065801a01945ba8b332fae2d0a032c00d00ca003440389ea80cb2cb46dd8b3c807b4004101400d800a00f40fd81cb040e00340988094807b001401e8b3316ea003409882a3161900f601e82f3000a0034098803d00e6019444d85b10ff6280462e8b97045a441c69b874f0c6a455c32d82a080cb1fec5008c5d17462e5c03280b680e700f43fc8a0100e6226c62e8b97061a08b2039c7f91402317401e8b970f2a02da02bc06f000900f6006804b007a1fe2025c005165a1d3c0988afa807b00145048bd7165a04c40a3400d801a00f410381cb03f607b4110874b0ff2280462e8072807b003401e8b75166602c45b7403d801a00f45b487fb2afa319a01ec00d18a629845968b3d2b8e0fc43fd882d20b228045069691037e317445d8a4308fd003600681ed040e1d2c36581fb039608dc3fe8a03141228044ad8c5d1ab61b443a58bd706ae4624077400d800a00345b78b2b01a202a2006c00d16ea09c4599400d801a38cc596400d80961b2c3a587f9140628245008cf718da32b45eb8c5d18a2068c430879f007a00349108ace807b00f4592404b80960c2400284750096015c3a587f91406280467b8d5b18a2)))) (q (q (ReplayFast.packedGroup 6 0x1faa008c057001a00ac40d80110296029c00681190022010c0158031040e1734642819d228e1e140ea81528063029c101800d0232004402181db046e1d3c369825710022824500825117ae356c3cb87990e5a2e7c466930d0a0200c2053c00d002200ac40d8057014e052e44180e599d61f6430085b102ee595469b814501ca078c0e086c7030e04fa053c02b00ae03e408787fb140631b40538d1715b2052a053c037002101060208244800b029c00241f7894e001205ac0b5000905de0bb800483eb0f9c00241f18aa600120cec19d00090786111800483bf082c00241dd881600120ecc68b0009075e020898883ab154400241cf886e00120e5c27b0009030e0618004838b0a0c00241c3971200120e0c35b0009047608e8004826304c400241bf84b2001201ac0350009037e06f8004837b181c00241bb86ea00120dcc1cf000906ce2c780048363327c0024081810200120d6d2ab000906962dd80048347442c0024083810600120cfd2170009066e39c8004832f35e400241959e9200120c5c5ef0009060e539800482ff087c002417daeea00120bdd701000905e6b57800482df53ac0024169ac0600120b1d5590009058625e800482b757940024153aa8600120a8c4a30009053ea358004829b52ec00241478082296a0a2d359000905069ad8004827f4a04002413d9fde001209dcf0f000904e66a78004826f236c00240eb81d60012074c0e900090396072800482672e64002412d86fe0012094c0410455049e1c2800482470e1c00241218702001208dc383000904661ac8004822f1064002411588360012086c4110009042e211800482130904002410784720012081c23f000903d61cd800481b70e840024097873a0012008c00d005603e404b826d01b608dc0f682070e96004206dc02b001a025c13680db01e900460088e4a81eb0f0441840db8056019404b40c7800a33ac3ed888310360d6407495cb28f65034b01978b23aa218c6624097800a003401580f906b204bc11b81ed0556080c3fd865d14062824500895b09a224dc5eb8d5b06a64b6c5278b9f01ea13ec02382070fe21e8c642829d04c2123439f816101b61f948d440478e962f52015c057005607ec0148047001a0184002802b001a0d64023804303b6081c3a7828714122f5c00281fb06b2010c12f4075a31231746688096809b111c59a4043800a0e8411f87c1009900ae002804700ae00341dc81bd005618042d88043020601d45368b0d16862dd412b874f050e32c44388a031412101449b8bd7217e34641cf875b029d01d6002800d008e00ac30085b10206010c0de80c700e9040e00281bd06b21b740608de12caa4d6403580e506b6056416494210202040c7a394eb0fc20b02081c0050dba59549ac80c129561f5ca754101800a4d641ac8fcb1e9252aa063c057280a111c7c040ab95fe1d3c5a540758086011c02b8037021e1fe45018a0118da317468b8ad9151e2cd2021c005001a011c0de805700c2010c5ba8a6d161a2d0c3a7828702da1114082893e8087001400680470056018434c85b10c0206f402b835900861fec5008a0d18ba22ec03a8f8080c31b740304043800a0034023802b0d3216c430081bd00ae0d643fc8a01141a317445d8075000a015c02381bd001a1fe45008c5d0d3200ac2d8860106b2010c425884d0f26196c3558d370f96031c72d806b00b60ddcb2a82232a35010e0028047037a003402b87f9017228046688afd141232f40878457119622fc49c804324260e2403086c9170d01d62238d651096196c3c986ab1a6e1f2c19180c708fe0fa472d402b808e00dc087802b001a015c0238075006e043c3fd8a03140231b462e8d1715b202aa046cb030e9e2d8203ac0050d3208a40de835900c21f9436f86e102d2059432482c129d64ef49ac8e3f0cd21592030c0050d325954bba935900d60574072835b29d5011e097808d00ae07b402381fb049a0ae4020805703b61cac5008221174650c41048a0d1176280c6368237021e4bac15f85c100ea137c030408d80ae04bc0f6804703b61cac5008c5d03f6003403682b9011903de002862f0b66572a077c111167101b6002869901d216cc2fd96d70bc218ec31b84e700d6550c11a81650c9100ae5368b5100da00aa023c12f03da03540fd8057008e23d415c820709f6062a076cc6d195a026a033c0050682104464f8461110a56aa023c04700cd035e3d285a50f95032e0f08004810b19fc09640198c5e16cc00285f3207a032c12a80190f7100ee01d8004807300141cd8084801b03b401c80d7001a1fec5008d5b0dba1fc407c87a31b261cfc27d85e9149e196c1018027051a0b7a076c03903f6072c11b834f0ff602e485a90a71406280433c8c5d17464b5c7ce91370db62262071c05d00a9035e01c81cb055631f206ac7fb00e301c450040a9913602a2069c2690009034612584fb08d901be0028083024d0166002829f046243d201cc00d00b216c403780390f46220c013809124a21f3c91f82cb05d611ac0d98dc3296d00e678f80388183001436e9774807300340378039025e441426d87fb140631b465685c1104e554c5924047800a16c430081bd0742011cc42852f0ad607c2033c0050b6218041d0804711ea52e4479850901a2036c09b4039800a01bc02c85b1001a02f42f991332556) (ReplayFast.packedGroup 6 0x2ca00bc81b01f204641ef83e1058602cc0438016807359540a24015801a009440d8461038606c4086801d0022046444280152f62070409381691f9200fc437808b0672591c5c286b1022634dcabb4015804a2214006881b08c2070c0d880f9003a00440148181035e3ed469b8015002e073c05082c3010205a2014c10d023212c4b23833f205a00fc09380eb2115009601287fd1402356c00e803903f6011c014801d004a00e4008820d0ffa28046ad804703f6317415c884b0f2603045d1800d057a03fc4a682d9072e4c2c3ed814901a1011e008820d03f602b401ec011041a00ac0234039804a1ff45008c5d040e07ec01c8e09044100e601287fd14122f5c0fd801d001a04f412f402b80fa0032012c069007a00e400887f9141633c400e802b2a4e280462e8a03195a31b4012819300822d4443885c10ee20362012c025166901060d582fe807b01a423a80390ff228046ad8025005b00b45a8403980721fe4501806916a200ac5cd801c807300e4015801d017a0074006869900221fe45058cf12a4e280462e8a03195a31b40208697009600f467793a319a20172038c3970f26092c716404b8022549c62e800d02322cd45738cd12d1202e416a839f121220946be83e900963c62020c0110ff2282c6789527140231745018cad008200f4038828b0cf619e49d1805c80e31fe45008c5d007a00445058cf1003a549c5018cad001a3f3c0d082bb11aa01c4002807587d232c2038c6dd0206067c5ff877102e2100c4124039805600743fc8a03007201a45cd8b50807300ac00e80b7005600740608069001a1a6408c8039021a11d400887f9141633c4a938a011ab631745048cbd140632b4636807115da2c0c5a38fcd01fe334482b96890bda0b541cf86f909f624244128d7d18463c6412580c50ca611b40e08fc9037901c600887f91402356c08886671b5101a601580bd003901060778b34805b00440568ae880571fe450688bb141633c45018c6d003a0044020802b194e00b45ba8af7168601540b6402d8ff2280c6368ca71402356c62e8cad00ea00b202ec8cb073e21c202ac011001a04640e3844501f612041f4804b818a07c2016ca0118ba28245eb8a03167a546c36996ef1c8900ae02087f91402317402680410ff228046ad8ba314122f5c00e8011001a01441db8057005629b45ba8af7161a530c12b94cb1e5a00b40c7402b87961fe45008c5d003a0034b13865b009619c49fc86990b6600acbdc86df0131012e3fc8a0118ba050c025805529b5012e008814324be012c7e08bb880ab1fe45008c5d00ba00445058cf12a4e003450688bb138628245eb8a0313ce32b41dc939100aa2ee46778a310da6391489489cb00f222c43bd8931131a38a202ec01115e2335c576405780d204240a0404d96a20134aad4055a722074c04e4051820607d408f8d3701d6054a025caf1200a2bb2020c475004a0102022c559028d010600e800d027a1fe45008d5b01da00cc0208f310afe029a020c5b3079600ac0ef81b9006300c42f1403394122f5c0088af705ee2bc200ec01104fe0834006801d0ffa28046ad80f9046e291c0b68f2f040e09b4101401d84fe07b400e82090ff6280c67b8e53046e01040ed80450066014437c4033809609fc0fd80330ff6280462e8a810572212a028c27f003a082401982210ff6283445d8a0318da0ae4975404b84fe00cc11087fb1402317467781fa808309fc0fd8033044200741048011041a1fec5008c5d007a07b45018cf71ca60aac50688bb141633c411b800d077209bc15c8cdf109a0d3402088cb12721be40e68292808308dc0e381a92d4a010201ec449228500ce13f803303f607b401e804b00a2076c3958a011ab609fc00880ad04190146006810d015d012e44d827f055600740f6800d0d3203840ed87fd140633dc537804518da00441068209046e1344049403d84fe07b4038826a806709fc10381fb04e609fc0f686cb03f609ac5018a0914022f5c62e8ed12dde30a200ec27f00220834006801d009600cc13682031e621fe2019c27f00660884025801d0e2a07ec3fc8a03140224dc62e8d5b176619c42f48cd1179a07a2019c04b003a09fc155800d20ca015c0ed80a904fe07ec0f68237040600f43958661006606845018a01126e1e7422c88cd157a3652025c01d04fe012c02e805501f2014202ec01104fe007402580f900ba0af2025c27f003a015c0ed80f9015209fc0f68011041a1cac5008d5b008f0a2473f401d84fe081c06b827f03da0044106823701fe392c0258a0914020d4400e835317ae356c5238046807b09fc01e40d784fe03e40fd827301ba279411040c3821a16cc31780d70d32030c0ee816506fa0c4206ec27f01f207ec139820703da0374b3c81da81bb0034086827f01f207ec13985b30d32046407a80c30336048431b80810a820372005c45f00150386006810d002204640ec80f50682091c05a961101e6062c3d2904281af1a6408c96d3010a189a041c8f30621015e006810d0022046407a80c30336065c1a08083034a035c0ec83111136015c070414baf62070c7c68126826f176404094ff03ed03b617a8b50814f0044b04867116cd00963fb8a03195a208c00683b90fee32c47a58a0305b600942ac80ec80af3ed409b40318c6e18ec0a9810900d500ae08c86990b66)) (q (ReplayFast.packedGroup 6 0x18140d192cb04aa033426d84e7029e161c17282ef245a06b40b084cd025a04dc17d400f8002180c003c00d000203e424b8317075a0ec43698007093a1d3400781bb036211c41e8400f801a03e424b801f05f6240c8a689b5044a087469e80630011001e006831700020ec43698067007607ba000c00d0022005c0068019034e19c41d886d3000e04c424e801d082e008c08c86e904ae00043c28787029a0f4473f89a7135631b449b84d114de2f5c2e0851d01121902000c011001a069c00c801f0002468c24b80070b6219c444d8131003a105c9288ff701760ce400785990b2e5a0c33683d109b6496c73f401d8022003400e8019000e069c00f91a30afe125a00cc00d034e006400f8001001a004416e81a6804b051434c813b02ba5ec40b4806a8033003401181a70762007400f86d3021a1a6400c4023801a099a00ec00d0002069a00cc0110232208cb288a1b08721d549d24007801a0044003801785da069a003c00d075a069c1d88007002e226c00c801d093a1d34338800100460f447bf8f5f1cfd008e006849d021a025c0f384af08722f647bf401d801a043444d81a70752077400083d1087219c49be4019801a006424e81b507620eb436581a708a2095c7724019801a001c00b83b1034e19c400683ad0d960a6c0c24017801a001c1d681a7092e19840068011034e00047824007801a004400a83b1075a1b2c0d380170032105c00e8699003e0004011849d0e9a3dfc4ea8bd719ee279c5378a291e0641cc3b4876b043a137c15480070386263421c968510a1008e34c810d0232226c07a834102f20ea40ee961103ca01641888085207a36ac05a86230c62062a00ec00d034e06d417d801d093a00341d88257075a1d34228800117b5007600681a7036a114417d83b1075a1b2c137801f0002240c4f48a27089e028c999876913920abc15a82b30cf22ae448a89610252235c37f4019801a005c44d83ad034e0ec40e583d100321a64061801f000212743a682571efe27544ee89e712ae60cc67082a90872070a00cc00d002e072c1e8862f1136069c1d881b505f624640b58a27116a532c00c849c802f003400881a7002e1b5c34c810d001a004408c83b1003e000410a8c29143610e43aa815707bd005e00683170501005600684908023089c006c01d001a005400b826d0406004407c8f330419005600e8015002e0ae40fd8011041a1fec07f8a0118ba2e8c6ad8071109500863c984ca802b007411b8017001a043483281fb0042005436e813d018202f4b2a820900d60294101889b03ca591c01180250fae364c25a8311022605541ee87b7062a52aa012c023002e005406086dd003a0034b2a806b004208dc05e820920ca07ec052820303ca226c0868025296e06440c381c1027d009600a801701821b7400e800d027a5954035810d002201240108237017a082483281fb014a080c2d88125023a226c0f29647023233fc30494211fd6123c9bf4023802a005c06086dd003a003409e965500d604340088049004208dc05e820920ca07ec05282030b62049408e889b03ca591c7eb8ff7020e451c247815902010086006801720ca007400a803d120e282c1634015801a005c832810d003a005412681ed015e035200ec017001a00748328022803b04bc00b80c10dba5954035800d028a008400e8011000a0edc3eb81830239008e097801701821b74b2a806b02e211d40118021001a0ee43fd8a03140231b46568d5b1a2e00b401985c0804704bc00b80c10dba5954035802100220074024800d0d3200ac0ae847b010604ca010c12f017a005a00ec12f002e3c7c0cf4017802a003400b801d040e1d3c0ed8051004a082200ec00d0042206c008802300620074700800480630084006881b002e004408c810d0362118444281c300625ec409381c102d200fc7e483392e9e3f945c24031802200342bf80299f6a00a2012c017001a040c08c804b26f6049a011c00d0042005c02880110206206c08c804b0ff6049c50197b1195a04ec8ea87a90b4e208c3b881730f960cf44fe4021802e00540068021040e07ec3a781db027a09cc15c9008804300c400e8015008e02ac7c08023004a1fec75d8dfd140628040108405195a31740204025808a0052011c047003a003434c80150156005c08c87fb140631b4656882710460fa43b88023004a00440068119018a5ec42e4807f09b6037a025c00d022e045402d4047803a005c0818031001a04643fd8a03140231b46568c5d009a209c1f481272462037a022ce9b16e900ce4138045104500c600b801d002a003409e80ab08ea0ee43fd8a03141600cc6368cad19e246e4413882305b617042ac809a804b07040938165021205ba011c6df1ff5007600b80150022003402884f50afe02343fd8a0b19e2549c00e80230b6600c200ec0eb03724dba00bc12f002a07b43a58206802b0044006802501f200543f88017041a1ff45008d5b1e5e33ac1014017804a005400e80d310e1005600a80250ffa28046ad80f9040e08dc04a4015802a00440068025002e206c00e81190ffa280c5048a0b141a31b46568bd719e222eca93807503e20314bd885c302762d2c5748b3523aa4aec0c980550ae2232c17f4017802a003400e805100ea003400e802500220edc02b881b01f204640f8815101d6041c00b807f09d2) (q (ReplayFast.packedGroup 6 0x18435581b50cb6007c9374009802200340018001003e208c50c8d6100121fc43d194af09f60c5c2f4400980220034002847d003e003c41140058002000c36e8005113600243f886870b622a6c25a4009801a069c0048671000e105c00186e9000200d41e88e7f134e31b449b86d509a229bc2e0851d02be1832004c005000602dc0004005801a000400186e9000e105c00280f90fe21e8c83294af05f60c5c27d8f9900ee17a2002c00d002a00440038417092e11d400080030dba069c18b8f9303ae3e544d389bf1bea2f348c48f610b0215e2001c011001a0004001847d000a002413680168013003400880030016069c27583c102cd0016008800d002a000c23e800b00021c5424b801f0a36208c9d08a191426069c6b08933062e44e4004832f116617a2001c00d0002001444d8003034e1fc43d1861b0d0e1f7c0e78091011d000e0068015001619c40028007082e0eb4000851b00060f440f78e7f01fe390408689a703e602bc636893714de01242e1804f0c1e02c40ba88fd1725000e006851b000a16c4000800b0ce2226c0038417012e4d0c30080030926027c6e182fb0bfe043407940058022003400280010036419428d8012803700340088007062e125c0028475082e002c1d681a702ce1a544e5818d08ae39fc4df8a2500a5006600684eb034e286450988b51ac231741cb85ed004206da005c011001a001c07c800b08fa069c1e084eb001a004400a851b082e0eb410a9651277628643ce879b0cf6126a00bc51b036a0bec6cf801a801f284c62e8a1d1386003424b81a7062e3bcc078400b801a005c1e8800f01f2069c000851b003201240d980b10016017c0da4019801e0004057894b207a042c8638dc303f9005e00780970b625a0c9a184930109003e0068011002a125c07c8475034e0eb400783d1062e39fc6b081d6801f003400a80110002001c20b849701f211d40d3810f012e00ec0f0831703ae2b1c6b085c30bd2031427d800f021a05ec45c8122801f003400881b505f636149648a24800f000405e800d0032146c000800707a2003c23e801704da06d417d97e68033003400784eb0032069c003922307a10066007801701c60002007c00f002f003400383d1062e609c10a8010801f02a40004007801a0054008800708fa003c07c801f0a36005c06384971046284c50f89331176032c24e913900120d4c1a885390a7625ac0cc8bed026a10140e88e26802f0044006851b003e004e17d9138801f0034008800708fa069c00780f70dae2a3a007c011001a069c003847d092e003c33081c92775003e0368011001a001c0d3847d036a11041f883c1062e4052003c0e90002072c04b80070fe21e8c037817f001e1d0442a91470235001e006801102b606d40d384510396001418b901507d206fa002c00d0391000600683b1000203e400f8007002e0064009801d07a2008c01481b5103633ac00287d9007100a60088015001a105c23e86d307e220947118a191436284c50f80cf019237d46b089030eaa206407e8c2706aa1e644c8851f055e14ec3b64023801a0064000801711060ec4369801f0206008c1a282fb19d61f6409c817d17fe1e140b181530e8606240ca8865296d007600680190002005c441800708fa0ec400e849d233606d440d80e4803b0034008801907621b4c00f80430206036c1a281d50246240c1f484c48033003400a800101f2005c003847d07621b4c00f83ad0026105c00e806507a203fc0118353003228646fa88b51ac214f42e08e7f148e309c33784df03d5008e89c8010803b003400a841708fa0ec4369801f093a1d3412b80191432273445a88a51206409495d8c190e5a0d4c1a884df0466266c22283968033208c0084013801a001c23e83b10da600641e880ff002606d400b800119d61f6c40d81191106001c2d885f3003a04ac9fc81450bba48fc7a286c508d259ec942401d8002005c44180070b6217cc0d19278803300340088001002e001c23e83b10da6007c063844f036a284c7214017801a0044003847d0002007c07c83b1092e005c37483171396269c4df8019006e105c4118cdd25ce149c50c853b1bea15542e04019801a0c5c24b8eaf07a1005e008800d002a000407c849707621b4c00f83ad1046286450d8a1d1bea1d544e18e21002e105c84292e70a7a5e0200bc011002a0034000801f01f20ec424b80071046286c3aa8e21143a270c5098933143222941d6847d0da60c5c0049139206614d429d835106a60f444b580cb152612743a694c2800f00340008885000e00642bf801705f6206c0dd810d036211840e197b1038205a47e480bf0585005e00683b1000e04c424e8019000242fc03d894f002d006600680070dd211d4000801f01f2003c00c801d0232206c0dd810d036211840e197b1007e049a00ec00d0022005420b8317092e0ec436981b505f6113c72095b12a5a240c10d9241142626f42818555136a041403988290d3a147430c4019801a00040038131093a22141d8801905f6206c0dd81b108c200a40e14019801a42fc4a78037002f532c1e8400f970a5d3a003c00d076200043698007001e00bc30183d1093a03fc12b80170232206c08681b108c2052a00bc00d036a0bec4a48994801f00340008007075a22141d886d3003e2e3c0e5800f093a01243a685f30b62) (ReplayFast.packedGroup 2 0x1000600140048027002200340028007034e007c2758166800f004400680030002030400482d9000e001423e86dd2caa01ac00583d101fe007c00c88251c860fa40da869902ba0094073816f29c20712005c011001a000c00080c10dba595403580090b62069c002847d0c02))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h41 h43 h44 h46 h53 h58 h59 h61 h64 h91 h100 h107 h116 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z811 1),Z3858,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1494,(R u100 Z2267 100)⟩,⟨⟨(R u71 Z308 71),Z3297,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z973 u28 28),Z3947,(R Z973 u28 28),(R Z973 u28 28)⟩,(R (R Z1610 u28 28) u64 64),Z2411⟩,⟨⟨(R u27 Z486 27),Z3449,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u7 Z1124 7),Z4039,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u43 Z1760 43),(R Z2567 u58 58)⟩,⟨⟨(R u70 Z661 70),Z3642,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1318 u122 122),(R u7 Z1976 7),(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3158,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z854,Z3880,Z854,Z854⟩,Z1517,Z2311⟩,⟨⟨Z368,Z3318,Z368,Z368⟩,⟨(R Z1000 u116 116),Z3973,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1627,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z557,Z3505,Z557,Z557⟩,⟨Z1158,Z4062,Z1158,Z1158⟩,(R u100 Z1840 100),Z2607⟩,⟨⟨(R u7 Z697 7),Z3713,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1415,(R (R Z2034 u36 36) u56 56),Z2824⟩⟩,⟨⟨⟨Z141,(R Z3209 u122 122),Z141,Z141⟩,⟨Z889,Z3905,Z889,Z889⟩,Z1538,Z2366⟩,⟨⟨(R u65 Z412 65),Z3352,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1051 u69 69),Z3993,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1656 1),Z2484⟩,⟨⟨Z580,Z3563,Z580,Z580⟩,⟨(R u120 Z1207 120),Z4100,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1883,(R Z2642 u116 116)⟩,⟨⟨(R u71 Z732 71),Z3760,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1434,(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3254,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z925,Z3927,Z925,Z925⟩,Z1564,Z2385⟩,⟨⟨Z454,Z3408,Z454,Z454⟩,⟨(R u70 Z1089 70),Z4015,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1710,(R u121 Z2523 121)⟩,⟨⟨Z619,Z3596,Z619,Z619⟩,⟨(R u121 Z1261 121),Z4141,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1941 70),(R u53 Z2707 53)⟩,⟨⟨Z777,Z3794,Z777,Z777⟩,Z1477,(R Z2167 u122 122),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3099 u116 116) u122 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z826 65),Z3862,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1500,Z2276⟩,⟨⟨(R u71 Z312 71),(R u120 Z3301 120),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z978,Z3953,Z978,Z978⟩,Z1615,Z2422⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3469,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,⟨(R u7 Z1130 7),Z4045,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1775 100),Z2586⟩,⟨⟨(R u70 Z670 70),Z3663,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1333 27),(R u71 Z1991 71),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3182 u46 46) u61 61) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z863,Z3884,Z863,Z863⟩,Z1522,Z2326⟩,⟨⟨(R u1 Z379 1),Z3322,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1004,Z3977,Z1004,Z1004⟩,Z1631,Z2464⟩,⟨⟨Z565,Z3515,Z565,Z565⟩,⟨Z1168,Z4082,Z1168,Z1168⟩,(R (R u100 Z1848 100) u116 116),(R Z2616 u59 59)⟩,⟨⟨(R u7 Z704 7),Z3719,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1419,(R u120 Z2045 120),(R u120 Z2840 120)⟩⟩,⟨⟨⟨Z188,(R (R (R Z3232 u59 59) u61 61) u64 64),Z188,Z188⟩,⟨Z896,Z3911,Z896,Z896⟩,Z1543,Z2371⟩,⟨⟨Z425,Z3375,Z425,Z425⟩,⟨(R u6 Z1060 6),Z3999,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1673 65),Z2488⟩,⟨⟨Z599,Z3569,Z599,Z599⟩,⟨(R u57 Z1223 57),Z4116,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R Z1903 u69 69) u117 117),Z2646⟩,⟨⟨Z746,Z3775,Z746,Z746⟩,Z1445,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3258,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z945 u91 91),Z3935,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1576,(R u43 Z2389 43)⟩,⟨⟨Z463,Z3415,Z463,Z463⟩,⟨(R u70 Z1097 70),Z4021,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1722 100),Z2541⟩,⟨⟨(R Z628 u69 69),Z3613,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1291 u28 28) u58 58),Z4147,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u70 Z1949 70),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z786,Z3805,Z786,Z786⟩,Z1481,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3104 u116 116) u122 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z834 65),Z3868,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1508,(R (R Z2300 u46 46) u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u120 Z3305 120),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z983,Z3961,Z983,Z983⟩,Z1619,(R Z2431 u107 107)⟩,⟨⟨Z528,Z3486,Z528,Z528⟩,⟨(R u71 Z1144 71),Z4050,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1826 100),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z677 70),Z3690,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u71 Z1999 71),(R Z2804 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3192,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z873,Z3897,Z873,Z873⟩,Z1528,Z2357⟩,⟨⟨(R u65 Z396 65),Z3328,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u53 Z1017 53),Z3981,(R u53 Z1017 53),(R u53 Z1017 53)⟩,Z1637,Z2470⟩,⟨⟨Z570,Z3524,Z570,Z570⟩,⟨Z1191,Z4088,Z1191,Z1191⟩,Z1852,(R Z2620 u59 59)⟩,⟨⟨(R u71 Z717 71),Z3733,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1423 u91 91),(R u120 (R u100 Z2054 100) 120),(R Z2858 u117 117)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3237 u59 59) u61 61),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z902,Z3917,Z902,Z902⟩,(R u27 Z1547 27),Z2377⟩,⟨⟨Z437,Z3382,Z437,Z437⟩,⟨(R u6 Z1069 6),Z4003,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1681 65),(R u57 Z2497 57)⟩,⟨⟨(R Z606 u5 5),Z3575,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4122,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u6 Z1912 6),Z2662⟩,⟨⟨Z755,Z3783,Z755,Z755⟩,(R Z1452 u61 61),Z2152,(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3262,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z952,Z3939,Z952,Z952⟩,(R Z1585 u91 91),(R u43 Z2394 43)⟩,⟨⟨Z472,Z3433,Z472,Z472⟩,⟨(R u70 Z1103 70),Z4026,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1730 100),Z2553⟩,⟨⟨Z633,Z3618,Z633,Z633⟩,⟨Z1296,Z4155,Z1296,Z1296⟩,Z1958,Z2753⟩,⟨⟨Z791,Z3830,Z791,Z791⟩,Z1485,(R (R u43 (R Z2196 u41 41) 43) u59 59),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z3143 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z845,Z3876,Z845,Z845⟩,Z1512,Z2304⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3309,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z991,Z3965,Z991,Z991⟩,Z1623,Z2444⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3495,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u71 Z1152 71),Z4056,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1832 100),Z2600⟩,⟨⟨(R u7 Z688 7),Z3707,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R u27 Z1348 27) u59 59),(R u71 Z2004 71),(R u53 Z2819 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3204,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z880,Z3901,Z880,Z880⟩,Z1534,Z2361⟩,⟨⟨(R u65 Z405 65),Z3337,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1031,Z3987,Z1031,Z1031⟩,(R u1 Z1644 1),Z2474⟩,⟨⟨Z576,Z3545,Z576,Z576⟩,⟨(R u120 Z1198 120),Z4094,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u53 Z1866 53),Z2638⟩,⟨⟨(R u71 Z726 71),Z3753,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1428,(R u121 Z2107 121),(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3243,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u27 Z909 27),Z3923,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u27 Z1553 27),Z2381⟩,⟨⟨Z448,Z3388,Z448,Z448⟩,⟨(R u6 Z1076 6),Z4011,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1687,(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨Z612,Z3589,Z612,Z612⟩,⟨(R u121 Z1249 121),Z4137,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1924 6),(R u53 Z2701 53)⟩,⟨⟨Z763,Z3789,Z763,Z763⟩,Z1457,Z2161,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3293,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z961,Z3943,Z961,Z961⟩,Z1590,(R u43 Z2399 43)⟩,⟨⟨(R u43 Z478 43),Z3441,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u7 Z1116 7),Z4032,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1744,(R Z2562 u58 58)⟩,⟨⟨(R u6 Z644 6),Z3632,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1307,Z4166,Z1307,Z1307⟩,(R u7 Z1968 7),(R u53 Z2761 53)⟩,⟨⟨(R u1 Z802 1),Z3839,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1490,(R u100 Z2263 100),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3085,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z814,Z3859,Z814,Z814⟩,Z1496,Z2268⟩,⟨⟨(R u71 Z309 71),(R u120 Z3298 120),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z975 u28 28),Z3948,(R Z975 u28 28),(R Z975 u28 28)⟩,(R (R Z1612 u28 28) u64 64),Z2412⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3452,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,⟨(R u7 Z1126 7),Z4040,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u43 Z1763 43),Z2573⟩,⟨⟨(R u70 Z664 70),Z3645,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1319 u122 122),(R u7 Z1977 7),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z856,Z3881,Z856,Z856⟩,Z1518,Z2323⟩,⟨⟨(R u1 Z370 1),Z3319,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1001 u116 116),Z3974,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1628,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z559,Z3509,Z559,Z559⟩,⟨Z1163,Z4077,Z1163,Z1163⟩,(R u100 Z1843 100),Z2610⟩,⟨⟨(R u7 Z700 7),Z3715,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1416,(R u100 Z2038 100),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3210 u122 122),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z892,Z3906,Z892,Z892⟩,(R u27 Z1539 27),Z2367⟩,⟨⟨Z417,Z3353,Z417,Z417⟩,⟨(R (R Z1053 u69 69) u117 117),Z3994,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u1 Z1659 1),Z2485⟩,⟨⟨Z584,Z3564,Z584,Z584⟩,⟨Z1210,Z4101,Z1210,Z1210⟩,Z1889,(R Z2643 u116 116)⟩,⟨⟨Z735,Z3762,Z735,Z735⟩,Z1439,(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3255,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z928,Z3928,Z928,Z928⟩,Z1569,Z2386⟩,⟨⟨Z457,Z3410,Z457,Z457⟩,⟨(R u70 Z1091 70),Z4016,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1716 u36 36),(R u121 Z2528 121)⟩,⟨⟨Z622,Z3598,Z622,Z622⟩,⟨(R Z1263 u91 91),Z4144,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u70 Z1944 70),(R u53 Z2710 53)⟩,⟨⟨Z778,Z3795,Z778,Z778⟩,Z1478,(R Z2168 u122 122),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3100 u116 116) u122 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z828 65),Z3863,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1502,Z2291⟩,⟨⟨(R u71 Z313 71),Z3302,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z979,Z3954,Z979,Z979⟩,Z1616,Z2424⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3470,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,⟨Z1132,Z4046,Z1132,Z1132⟩,(R u100 Z1778 100),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u70 Z673 70),Z3665,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1334 27),(R u71 Z1993 71),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z866,Z3885,Z866,Z866⟩,Z1523,Z2327⟩,⟨⟨(R u1 Z382 1),Z3323,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u53 Z1008 53),Z3978,(R u53 Z1008 53),(R u53 Z1008 53)⟩,Z1634,Z2466⟩,⟨⟨Z566,Z3517,Z566,Z566⟩,⟨Z1174,Z4083,Z1174,Z1174⟩,(R (R u100 Z1849 100) u116 116),Z2617⟩,⟨⟨(R u7 Z706 7),Z3721,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1420,(R u100 Z2048 100),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z898,Z3912,Z898,Z898⟩,Z1544,Z2372⟩,⟨⟨Z431,Z3376,Z431,Z431⟩,⟨(R u6 Z1063 6),Z4000,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1675 65),(R u57 Z2490 57)⟩,⟨⟨(R Z601 u5 5),Z3570,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1225 57),Z4117,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R Z1904 u69 69) u117 117),Z2649⟩,⟨⟨Z749,Z3776,Z749,Z749⟩,Z1449,Z2144,(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3259,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z949 u91 91),Z3936,(R Z949 u91 91),(R Z949 u91 91)⟩,(R Z1581 u91 91),Z2390⟩,⟨⟨Z466,Z3417,Z466,Z466⟩,⟨(R u70 Z1099 70),Z4023,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1724,Z2545⟩,⟨⟨(R Z630 u69 69),Z3614,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1292 u28 28) u58 58),Z4150,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u70 Z1950 70),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z787,Z3806,Z787,Z787⟩,Z1482,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),(R (R u121 Z2945 121) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z3132 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z835 65),Z3873,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1509,(R (R (R Z2301 u41 41) u46 46) u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3306,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z985,Z3962,Z985,Z985⟩,Z1620,(R Z2433 u107 107)⟩,⟨⟨Z529,Z3488,Z529,Z529⟩,⟨(R u71 Z1146 71),Z4052,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1827 100),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u70 Z679 70),Z3691,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u71 Z2000 71),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3198,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z875,Z3898,Z875,Z875⟩,Z1531,Z2358⟩,⟨⟨(R u65 Z399 65),Z3331,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u53 Z1019 53),Z3982,(R u53 Z1019 53),(R u53 Z1019 53)⟩,Z1638,Z2471⟩,⟨⟨Z572,Z3530,Z572,Z572⟩,⟨(R u120 Z1193 120),Z4089,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1857,Z2632⟩,⟨⟨(R u71 Z720 71),Z3735,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1424 u91 91),(R u121 Z2096 121),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3239,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u27 Z903 27),Z3918,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1549,Z2378⟩,⟨⟨Z440,Z3384,Z440,Z440⟩,⟨(R u6 Z1071 6),Z4004,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1682 65),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨Z607,Z3577,Z607,Z607⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4132,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u6 Z1915 6),(R (R Z2668 u36 36) u56 56)⟩,⟨⟨Z758,Z3784,Z758,Z758⟩,(R Z1454 u61 61),Z2154,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3263,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z954,Z3940,Z954,Z954⟩,(R Z1586 u91 91),(R u43 Z2395 43)⟩,⟨⟨Z473,Z3434,Z473,Z473⟩,⟨Z1105,Z4029,Z1105,Z1105⟩,(R u100 Z1731 100),Z2554⟩,⟨⟨(R u6 Z635 6),Z3619,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1297,Z4156,Z1297,Z1297⟩,(R u7 Z1962 7),(R u53 Z2758 53)⟩,⟨⟨Z792,Z3833,Z792,Z792⟩,Z1486,(R u100 Z2260 100),(R (R Z3050 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z3144 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z847,Z3877,Z847,Z847⟩,Z1513,Z2305⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u120 Z3310 120),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z994,Z3966,Z994,Z994⟩,Z1624,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3498,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R u71 Z1153 71),Z4057,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1834 100),Z2601⟩,⟨⟨(R u7 Z691 7),Z3708,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1412,Z2005,(R u53 Z2820 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3205 u122 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z882,Z3902,Z882,Z882⟩,(R u27 Z1535 27),Z2362⟩,⟨⟨(R u65 Z408 65),Z3339,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1032,Z3988,Z1032,Z1032⟩,(R u1 Z1647 1),Z2476⟩,⟨⟨Z577,Z3547,Z577,Z577⟩,⟨Z1200,Z4095,Z1200,Z1200⟩,(R u53 Z1869 53),Z2639⟩,⟨⟨(R u71 Z727 71),Z3756,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1430,(R u121 Z2109 121),(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3247,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u27 Z913 27),Z3924,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1558,Z2382⟩,⟨⟨Z450,Z3390,Z450,Z450⟩,⟨(R u6 Z1077 6),Z4012,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1693,(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z613,Z3591,Z613,Z613⟩,⟨(R u121 Z1251 121),Z4138,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1935 70),(R u53 Z2703 53)⟩,⟨⟨Z771,Z3791,Z771,Z771⟩,Z1460,(R Z2164 u122 122),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3294,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z964,Z3944,Z964,Z964⟩,Z1601,(R u43 Z2401 43)⟩,⟨⟨(R u27 Z480 27),Z3443,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1118 7),Z4034,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1746,(R Z2563 u58 58)⟩,⟨⟨(R u6 Z647 6),Z3633,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1309,Z4167,Z1309,Z1309⟩,(R u7 Z1971 7),(R u53 Z2762 53)⟩,⟨⟨(R u1 Z804 1),Z3840,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1491,(R u100 Z2264 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3088,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z3860,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1497,(R u100 Z2269 100)⟩,⟨⟨(R u71 Z310 71),(R u120 Z3299 120),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z976 u28 28),Z3951,(R Z976 u28 28),(R Z976 u28 28)⟩,(R (R Z1613 u28 28) u64 64),Z2416⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3458,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,⟨(R u7 Z1127 7),Z4041,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1769 u36 36),Z2574⟩,⟨⟨(R u70 Z667 70),Z3651,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1320 u122 122),(R u7 Z1978 7),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z858,Z3882,Z858,Z858⟩,Z1519,Z2324⟩,⟨⟨(R u1 Z373 1),Z3320,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1002 u116 116),Z3975,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1629,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z560,Z3510,Z560,Z560⟩,⟨Z1164,Z4079,Z1164,Z1164⟩,(R (R u100 Z1846 100) u116 116),Z2613⟩,⟨⟨(R u7 Z701 7),Z3716,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1417,(R u120 Z2040 120),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3211,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z894,Z3907,Z894,Z894⟩,(R u27 Z1540 27),Z2368⟩,⟨⟨Z421,Z3372,Z421,Z421⟩,⟨(R (R Z1054 u69 69) u117 117),Z3997,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R Z1661 u41 41),Z2486⟩,⟨⟨Z590,Z3566,Z590,Z590⟩,⟨Z1216,Z4114,Z1216,Z1216⟩,(R (R Z1901 u69 69) u117 117),(R Z2644 u116 116)⟩,⟨⟨Z739,Z3763,Z739,Z739⟩,Z1440,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3256,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z931,Z3933,Z931,Z931⟩,Z1570,(R u43 Z2387 43)⟩,⟨⟨Z459,Z3412,Z459,Z459⟩,⟨(R u70 Z1093 70),Z4018,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1720 100),(R u121 Z2529 121)⟩,⟨⟨Z625,Z3602,Z625,Z625⟩,⟨Z1269,Z4145,Z1269,Z1269⟩,(R u70 Z1946 70),(R u53 Z2712 53)⟩,⟨⟨Z781,Z3801,Z781,Z781⟩,Z1479,(R Z2169 u122 122),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3101 u122 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z830 65),Z3864,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1505,(R (R (R Z2297 u41 41) u46 46) u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3303,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z980,Z3957,Z980,Z980⟩,Z1617,(R Z2429 u107 107)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3472,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,⟨(R u71 Z1139 71),Z4047,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1784,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3670,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u27 Z1336 27),(R u71 Z1994 71),Z2796⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z868,Z3886,Z868,Z868⟩,Z1525,Z2328⟩,⟨⟨(R u1 Z385 1),Z3325,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u53 Z1011 53),Z3979,(R u53 Z1011 53),(R u53 Z1011 53)⟩,Z1635,Z2468⟩,⟨⟨Z567,Z3519,Z567,Z567⟩,⟨(R Z1186 u56 56),Z4084,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R (R u100 Z1850 100) u116 116),(R Z2618 u59 59)⟩,⟨⟨Z709,Z3722,Z709,Z709⟩,Z1421,(R u120 (R u100 Z2049 100) 120),Z2849⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z899,Z3913,Z899,Z899⟩,(R u27 Z1545 27),Z2374⟩,⟨⟨Z433,Z3378,Z433,Z433⟩,⟨(R u6 Z1065 6),Z4001,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1676 65),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R Z602 u5 5),Z3572,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1226 57),Z4120,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1905,Z2651⟩,⟨⟨Z751,Z3778,Z751,Z751⟩,(R Z1450 u61 61),Z2147,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3260,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z950 u91 91),Z3937,(R Z950 u91 91),(R Z950 u91 91)⟩,(R Z1582 u91 91),Z2392⟩,⟨⟨Z468,Z3420,Z468,Z468⟩,⟨(R u70 Z1100 70),Z4024,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1725,Z2547⟩,⟨⟨(R Z631 u69 69),Z3615,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1293 u28 28) u58 58),Z4151,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u70 Z1951 70),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨Z789,Z3817,Z789,Z789⟩,Z1483,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z3137 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z837 65),Z3874,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1510,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u120 Z3307 120),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z988,Z3963,Z988,Z988⟩,Z1621,(R Z2434 u107 107)⟩,⟨⟨(R Z548 u28 28),Z3489,(R Z548 u28 28),(R Z548 u28 28)⟩,⟨(R u71 Z1148 71),Z4054,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1829 100),Z2594⟩,⟨⟨Z682,Z3692,Z682,Z682⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u71 Z2002 71),(R u53 Z2817 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3199,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z876,Z3899,Z876,Z876⟩,Z1532,Z2359⟩,⟨⟨(R u65 Z402 65),Z3333,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u53 Z1022 53),Z3983,(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1639,Z2472⟩,⟨⟨Z574,Z3531,Z574,Z574⟩,⟨Z1194,Z4091,Z1194,Z1194⟩,(R u53 Z1860 53),Z2633⟩,⟨⟨(R u71 Z721 71),Z3737,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1425 u91 91),(R u121 Z2098 121),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3240,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z905,Z3921,Z905,Z905⟩,Z1550,Z2379⟩,⟨⟨Z442,Z3385,Z442,Z442⟩,⟨(R u6 Z1073 6),Z4009,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1684 65),(R u57 Z2502 57)⟩,⟨⟨Z609,Z3578,Z609,Z609⟩,⟨(R u57 Z1234 57),Z4133,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1918 6),(R (R Z2670 u36 36) u56 56)⟩,⟨⟨Z760,Z3786,Z760,Z760⟩,Z1455,Z2156,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3291,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z955,Z3941,Z955,Z955⟩,Z1587,Z2396⟩,⟨⟨Z474,Z3437,Z474,Z474⟩,⟨Z1110,Z4030,Z1110,Z1110⟩,(R u100 Z1733 100),Z2557⟩,⟨⟨(R u6 Z638 6),Z3620,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1301,Z4157,Z1301,Z1301⟩,(R u7 Z1965 7),(R u53 Z2759 53)⟩,⟨⟨(R u1 Z795 1),Z3835,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1487,Z2261,Z3052⟩⟩⟩,⟨⟨⟨⟨Z35,(R u121 Z3150 121),Z35,Z35⟩,⟨Z849,Z3878,Z849,Z849⟩,Z1514,Z2306⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3313,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z998,Z3967,Z998,Z998⟩,Z1625,(R (R Z2457 u44 44) u46 46)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3500,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u71 Z1155 71),Z4060,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1836 100),Z2604⟩,⟨⟨(R u7 Z694 7),Z3710,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1413,Z2011,(R u53 Z2821 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3206 u122 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z884,Z3903,Z884,Z884⟩,Z1536,Z2363⟩,⟨⟨(R u65 Z409 65),Z3341,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1035,Z3989,Z1035,Z1035⟩,(R u1 Z1650 1),Z2482⟩,⟨⟨Z578,Z3548,Z578,Z578⟩,⟨(R u120 Z1202 120),Z4096,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1874 u5 5),Z2640⟩,⟨⟨(R u71 Z729 71),Z3758,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1431,(R Z2112 u107 107),(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3251,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u27 Z916 27),Z3925,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1562,(R u43 Z2383 43)⟩,⟨⟨Z451,Z3401,Z451,Z451⟩,⟨Z1079,Z4013,Z1079,Z1079⟩,Z1698,(R u121 Z2516 121)⟩,⟨⟨Z616,Z3593,Z616,Z616⟩,⟨(R u121 Z1252 121),Z4139,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1938 70),(R u53 Z2704 53)⟩,⟨⟨Z772,Z3792,Z772,Z772⟩,Z1475,Z2165,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u120 Z3295 120),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z967,Z3945,Z967,Z967⟩,(R Z1608 u28 28),Z2406⟩,⟨⟨(R u43 Z481 43),Z3445,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u7 Z1120 7),Z4035,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u43 Z1757 43),(R Z2565 u58 58)⟩,⟨⟨(R u6 Z650 6),Z3635,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1312,(R u7 Z1973 7),Z2770⟩,⟨⟨(R u1 Z806 1),Z3841,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1492,Z2265,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3097,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3861,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,(R Z2272 u107 107)⟩,⟨⟨(R u71 Z311 71),Z3300,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z977 u28 28),Z3952,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1614,Z2418⟩,⟨⟨Z501,Z3467,Z501,Z501⟩,⟨(R u7 Z1129 7),Z4042,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1773 100),Z2577⟩,⟨⟨(R u70 Z668 70),Z3661,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1321 u122 122),(R u71 Z1988 71),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z860,Z3883,Z860,Z860⟩,Z1520,Z2325⟩,⟨⟨(R u1 Z376 1),Z3321,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1003 u116 116),Z3976,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1630,Z2462⟩,⟨⟨Z563,Z3512,Z563,Z563⟩,⟨Z1165,Z4081,Z1165,Z1165⟩,(R u100 Z1847 100),(R Z2615 u59 59)⟩,⟨⟨(R u7 Z703 7),Z3718,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1418,(R u120 (R u100 Z2043 100) 120),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3231,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z895,Z3908,Z895,Z895⟩,(R u27 Z1541 27),Z2369⟩,⟨⟨Z424,Z3373,Z424,Z424⟩,⟨Z1057,Z3998,Z1057,Z1057⟩,(R u65 Z1670 65),Z2487⟩,⟨⟨Z596,Z3568,Z596,Z596⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4115,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R (R Z1902 u69 69) u117 117),(R Z2645 u116 116)⟩,⟨⟨Z745,Z3764,Z745,Z745⟩,Z1442,(R (R (R Z2142 u41 41) u46 46) u58 58),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3257,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z937,Z3934,Z937,Z937⟩,Z1575,(R u43 Z2388 43)⟩,⟨⟨Z460,Z3413,Z460,Z460⟩,⟨(R u70 Z1095 70),Z4019,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1721 100),(R Z2537 u117 117)⟩,⟨⟨(R Z627 u69 69),Z3610,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1275,Z4146,Z1275,Z1275⟩,(R u70 Z1947 70),(R u53 Z2719 53)⟩,⟨⟨Z784,Z3803,Z784,Z784⟩,Z1480,(R u43 Z2188 43),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3102 u116 116) u122 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z832 65),Z3866,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1506,(R (R (R Z2299 u41 41) u46 46) u61 61)⟩,⟨⟨Z315,(R u120 Z3304 120),Z315,Z315⟩,⟨Z982,Z3958,Z982,Z982⟩,Z1618,(R Z2430 u107 107)⟩,⟨⟨Z527,Z3483,Z527,Z527⟩,⟨(R u71 Z1142 71),Z4049,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1798 u107 107),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u70 Z676 70),Z3689,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1339 27),(R u71 Z1997 71),Z2797⟩⟩,⟨⟨⟨Z88,Z3187,Z88,Z88⟩,⟨Z872,Z3896,Z872,Z872⟩,Z1526,Z2356⟩,⟨⟨(R Z391 u41 41),Z3327,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u53 Z1013 53),Z3980,(R u53 Z1013 53),(R u53 Z1013 53)⟩,Z1636,Z2469⟩,⟨⟨Z569,Z3521,Z569,Z569⟩,⟨(R Z1187 u56 56),Z4087,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R (R u100 Z1851 100) u116 116),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z714 71),Z3724,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1422 u91 91),(R u120 Z2051 120),Z2850⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3236 u59 59) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u27 Z900 27),Z3914,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u27 Z1546 27),Z2376⟩,⟨⟨Z434,Z3380,Z434,Z434⟩,⟨(R u6 Z1067 6),Z4002,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1679 65),(R u57 Z2496 57)⟩,⟨⟨(R Z604 u5 5),Z3574,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4121,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u6 Z1909 6),Z2656⟩,⟨⟨Z752,Z3780,Z752,Z752⟩,(R Z1451 u61 61),Z2150,(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3261,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z951,Z3938,Z951,Z951⟩,(R Z1583 u91 91),(R u43 Z2393 43)⟩,⟨⟨Z469,Z3432,Z469,Z469⟩,⟨(R u70 Z1102 70),Z4025,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1727,Z2551⟩,⟨⟨(R Z632 u69 69),Z3616,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R Z1295 u28 28) u58 58),Z4152,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,Z1952,(R (R u53 Z2726 53) u61 61)⟩,⟨⟨Z790,Z3823,Z790,Z790⟩,Z1484,(R (R (R u43 Z2195 43) u44 44) u59 59),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z3138 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z840,Z3875,Z840,Z840⟩,Z1511,Z2303⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u120 Z3308 120),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z989,Z3964,Z989,Z989⟩,Z1622,Z2435⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3491,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u71 Z1150 71),Z4055,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1830 100),Z2598⟩,⟨⟨Z686,Z3696,Z686,Z686⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u71 Z2003 71),(R u53 Z2818 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3200,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z878,Z3900,Z878,Z878⟩,Z1533,Z2360⟩,⟨⟨(R u65 Z403 65),Z3335,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1025 u5 5),Z3984,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1640,Z2473⟩,⟨⟨Z575,Z3539,Z575,Z575⟩,⟨(R u120 Z1196 120),Z4093,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u53 Z1864 53),Z2637⟩,⟨⟨(R u71 Z723 71),Z3739,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1426 u91 91),(R u121 Z2100 121),(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3241,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u27 Z907 27),Z3922,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u27 Z1552 27),Z2380⟩,⟨⟨Z443,Z3386,Z443,Z443⟩,⟨(R u6 Z1074 6),Z4010,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1685 65),(R u57 Z2503 57)⟩,⟨⟨Z610,Z3579,Z610,Z610⟩,⟨(R u57 Z1235 57),Z4134,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1921 6),(R (R Z2673 u36 36) u56 56)⟩,⟨⟨Z761,Z3787,Z761,Z761⟩,Z1456,Z2158,(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u120 Z3292 120),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z958,Z3942,Z958,Z958⟩,Z1589,Z2398⟩,⟨⟨(R u27 Z477 27),Z3439,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1113 7),Z4031,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1736,Z2560⟩,⟨⟨(R u6 Z641 6),Z3627,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1306,Z4165,Z1306,Z1306⟩,(R u7 Z1967 7),(R u53 Z2760 53)⟩,⟨⟨(R u1 Z798 1),Z3837,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1488,Z2262,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3155 u117 117),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z852,Z3879,Z852,Z852⟩,Z1516,Z2309⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3317,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z999 u116 116),Z3968,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1626,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z556,Z3501,Z556,Z556⟩,⟨(R u71 Z1156 71),Z4061,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1838 100),Z2606⟩,⟨⟨(R u7 Z695 7),Z3712,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1414,Z2013,Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3207 u122 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z886,Z3904,Z886,Z886⟩,Z1537,Z2365⟩,⟨⟨(R u65 Z411 65),Z3351,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1041,Z3990,Z1041,Z1041⟩,(R u1 Z1653 1),Z2483⟩,⟨⟨Z579,Z3550,Z579,Z579⟩,⟨(R u120 Z1204 120),Z4099,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1880,(R Z2641 u116 116)⟩,⟨⟨(R u71 Z730 71),Z3759,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1433,Z2117,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3252,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z921,Z3926,Z921,Z921⟩,Z1563,Z2384⟩,⟨⟨Z453,Z3403,Z453,Z453⟩,⟨(R u70 Z1086 70),Z4014,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1701,(R u121 Z2522 121)⟩,⟨⟨Z618,Z3595,Z618,Z618⟩,⟨(R u121 Z1260 121),Z4140,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1940 70),(R u53 Z2706 53)⟩,⟨⟨Z775,Z3793,Z775,Z775⟩,Z1476,(R Z2166 u122 122),(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3296,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z972 u28 28),Z3946,(R Z972 u28 28),(R Z972 u28 28)⟩,(R (R Z1609 u28 28) u64 64),Z2410⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3446,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,⟨(R u7 Z1122 7),Z4037,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1758,(R Z2566 u58 58)⟩,⟨⟨(R Z656 u46 46),Z3641,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1317 u122 122),(R u7 Z1974 7),Z2771⟩,⟨⟨(R u1 Z808 1),Z3854,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1493,(R u100 Z2266 100),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
