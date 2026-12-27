import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 111225344864161882050265136) (lf 286739) (lf 286739)) (node (lf 127005338427555) (lf 3342701) (lf 127005338427555) (lf 127005338427555)) (lf 106115691389105) (lf 53332555767885)) (node (node (lf 117108525703317) (lf 2089087) (lf 117108525703317) (lf 117108525703317)) (node (lf 1941677) (lf 131952670539816) (lf 1941677) (lf 1941677)) (lf 1035945575865450695) (lf 15369789635)) (node (node (lf 1270031589472165906) (lf 3424537) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 29140480991253) (lf 119861129461846) (lf 29140480991253) (lf 29140480991253)) (lf 1695943) (lf 62129454243881)) (node (node (lf 1335331) (lf 3211591) (lf 1335331) (lf 1335331)) (lf 101716973658265) (lf 53332287348821) (lf 62129722712141))) (node (node (node (lf 13423149193) (lf 8892402629997261095088) (lf 13423149193) (lf 13423149193)) (node (lf 89464347826477860678582280) (lf 3506547) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15235326147) (lf 15101255887)) (node (node (lf 10256632915856673923090) (lf 141303956250849) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12819226795) (lf 1474612) (lf 12819226795) (lf 12819226795)) (lf 119310502125705) (lf 13134550210374361710628)) (node (node (lf 2214830101) (lf 3227941) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579666835947558) (lf 128657893703776) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 132506252353743) (lf 136904835916005)) (node (node (lf 15235080355) (lf 3342673) (lf 15235080355) (lf 15235080355)) (lf 1400987) (lf 66526963769417) (lf 1957999))) (node (node (node (lf 5570207763) (lf 16712114389) (lf 5570207763) (lf 5570207763)) (node (lf 8560118005452542083208) (lf 3408255) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11953940561512800755778) (lf 53332555735073)) (node (node (lf 963870386419859607) (lf 3416479) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11216124835161333661736) (lf 116561118134336) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 12175256455500821782594) (lf 9003074085041038983332)) (node (node (lf 4228112407) (lf 3457327) (lf 4228112407) (lf 4228112407)) (node (lf 35737953558581) (lf 131957099724906) (lf 35737953558581) (lf 35737953558581)) (lf 48933972254741) (lf 136905372803241)) (node (node (lf 10773348927599370608674) (lf 3178845) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 69823350956079) (lf 123709622493337) (lf 110620845065368920025317422))) (node (node (node (lf 29139004465171) (lf 136905641238713) (lf 29139004465171) (lf 29139004465171)) (node (lf 1053937981860438178) (lf 128653061865496) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687883331) (lf 141302345474209)) (node (node (lf 88520954929289) (lf 3326221) (lf 88520954929289) (lf 88520954929289)) (node (lf 3557187619) (lf 126457259802696) (lf 3557187619) (lf 3557187619)) (lf 7315497029) (lf 131407143526599)) (node (node (lf 53330676293661) (lf 3522871) (lf 53330676293661) (lf 53330676293661)) (lf 35737953443865) (lf 1098999269854716052) (lf 109411845445267746617638954)) (node (node (lf 30239724216359) (lf 3506533) (lf 30239724216359) (lf 30239724216359)) (lf 12819292335) (lf 12765561280206010400794) (lf 140203773485231)))) (node (node (node (node (lf 1335443) (lf 132507192107241) (lf 1335443) (lf 1335443)) (node (lf 1035923583082487970) (lf 3342703) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 17248559289) (lf 12839366271999003951132)) (node (node (lf 954848893111279762) (lf 210015244632126) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228259887) (lf 100067638165556) (lf 4228259887) (lf 4228259887)) (lf 57729259987013) (lf 15504007331)) (node (node (lf 120407194837147) (lf 3162395) (lf 120407194837147) (lf 120407194837147)) (node (lf 1387139475112755220) (lf 128657222615126) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 53331750412361) (lf 66528037642341)) (node (node (lf 6644080675) (lf 3408201) (lf 6644080675) (lf 6644080675)) (lf 136902151184553) (lf 53332287348809) (lf 62129722662989))) (node (node (node (lf 147339658756124) (lf 1007715) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716705222823) (lf 3408249) (lf 101716705222823) (lf 101716705222823)) (lf 1017924579749298371) (lf 17114603679)) (node (node (lf 100615582834835) (lf 1157564758855909568) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040583343) (lf 116560447045686) (lf 16040583343) (lf 16040583343)) (lf 128106595131529) (lf 128108474425541)) (node (node (lf 1286299) (lf 3227943) (lf 1286299) (lf 1286299)) (node (lf 101717107957927) (lf 139653010145376) (lf 101717107957927) (lf 101717107957927)) (lf 131956429430990) (lf 132506789404873)) (node (node (lf 1351717) (lf 3473749) (lf 1351717) (lf 1351717)) (lf 1581237) (lf 123709622509781) (lf 69826572574823))) (node (node (node (lf 3422773267) (lf 16443416757) (lf 3422773267) (lf 3422773267)) (node (lf 25841543503907) (lf 3539327) (lf 25841543503907) (lf 25841543503907)) (lf 125908377215173) (lf 1585320401323032608)) (node (node (lf 13745439023113) (lf 3547567) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030849705) (lf 125357211287616) (lf 132503030849705) (lf 132503030849705)) (lf 129207314800843) (lf 56631493189671)) (node (node (lf 1319071) (lf 3309873) (lf 1319071) (lf 1319071)) (node (lf 35737953558569) (lf 136355548954736) (lf 35737953558569) (lf 35737953558569)) (lf 12544182333624451366932) (lf 9150666052579048063144)) (node (node (lf 125905692565667) (lf 3318163) (lf 125905692565667) (lf 125905692565667)) (lf 11732417495893667069982) (lf 136904298930377) (lf 140203907735787))) (node (node (node (lf 46731190542357) (lf 141303956054201) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703013) (lf 139648178307096) (lf 3288703013) (lf 3288703013)) (lf 12027736550504854511682) (lf 1859683)) (node (node (lf 101715094446217) (lf 3260687) (lf 101715094446217) (lf 101715094446217)) (node (lf 12282405043) (lf 1638472) (lf 12282405043) (lf 12282405043)) (lf 5436465223) (lf 1071984270166999238)) (node (node (lf 10625756967207516225564) (lf 3408193) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 106115288719541) (lf 1761367) (lf 130307900334251)) (node (node (lf 56628540137507) (lf 3424615) (lf 56628540137507) (lf 56628540137507)) (lf 17114325151) (lf 12765696388194831515674) (lf 9372026984762366017710)))) (node (node (node (node (lf 1122313) (lf 141303419363537) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 3457393) (lf 26940786663461) (lf 26940786663461)) (lf 4765294659) (lf 123709890928797)) (node (node (lf 47830433718291) (lf 17114718399) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449468967) (lf 117659824472116) (lf 7449468967) (lf 7449468967)) (lf 99135754527527676485877768) (lf 1876069)) (node (node (lf 120407194820755) (lf 3522847) (lf 120407194820755) (lf 120407194820755)) (node (lf 16443154581) (lf 139652339056726) (lf 16443154581) (lf 16443154581)) (lf 62127843418185) (lf 66527500738601)) (node (node (lf 3422904355) (lf 3539273) (lf 3422904355) (lf 3422904355)) (lf 9150449853405433594024) (lf 48934106505241) (lf 132507057873125))) (node (node (node (lf 1433759) (lf 811059) (lf 1433759) (lf 1433759)) (node (lf 101716705222821) (lf 3506553) (lf 101716705222821) (lf 101716705222821)) (lf 46734412128323) (lf 17114554575)) (node (node (lf 118209782161559) (lf 3162371) (lf 118209782161559) (lf 118209782161559)) (node (lf 62125695688745) (lf 125356540198966) (lf 62125695688745) (lf 62125695688745)) (lf 8560226109437932765320) (lf 130307766132933)) (node (node (lf 1286293) (lf 3424553) (lf 1286293) (lf 1286293)) (node (lf 101717107859607) (lf 136354743648356) (lf 101717107859607) (lf 101717107859607)) (lf 5704933395) (lf 128108608430249)) (node (node (lf 55528357404707) (lf 3408215) (lf 55528357404707) (lf 55528357404707)) (lf 1482909) (lf 123709622509769) (lf 69826572574767))) (node (node (node (lf 12013707411) (lf 206716307046456) (lf 12013707411) (lf 12013707411)) (node (lf 11745468587) (lf 105563317338136) (lf 11745468587) (lf 11745468587)) (lf 125358554259650) (lf 15101305041)) (node (node (lf 48930482233365) (lf 3227913) (lf 48930482233365) (lf 48930482233365)) (node (lf 132504104607917) (lf 136352327729216) (lf 132504104607917) (lf 132504104607917)) (lf 128657491869899) (lf 108202919607636519910162470)) (node (node (lf 1302679) (lf 3473717) (lf 1302679) (lf 1302679)) (node (lf 66524279136297) (lf 139654620758136) (lf 66524279136297) (lf 66524279136297)) (lf 134704738771141) (lf 9150666052578913616040)) (node (node (lf 125906229502117) (lf 3473761) (lf 125906229502117) (lf 125906229502117)) (lf 12953575599) (lf 9150593986187843240136) (lf 132507192058063))) (node (node (node (lf 10182981046451145187346) (lf 1153058410180837560) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11611234469) (lf 109962437656616) (lf 11611234469) (lf 11611234469)) (lf 118211393167559) (lf 6778806307)) (node (node (lf 6789122479188201341064) (lf 3195157) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1499315) (lf 123159530176596) (lf 1499315) (lf 1499315)) (lf 7449731143) (lf 1071983720075411622)) (node (node (lf 106113677893785) (lf 3547567) (lf 106113677893785) (lf 106113677893785)) (lf 106115288719529) (lf 12617969311018801217558) (lf 129207851638955)) (node (node (lf 10847144912193109418018) (lf 3309929) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1581121) (lf 14698504347) (lf 9372022478413690945710)))) (node (node (node (node (lf 145140367032329) (lf 141303419347121) (lf 145140367032329) (lf 145140367032329)) (node (lf 57727649128485) (lf 3359091) (lf 57727649128485) (lf 57727649128485)) (lf 6644359235) (lf 15101288663)) (node (node (lf 30238650327059) (lf 141304358969537) (lf 30238650327059) (lf 30238650327059)) (node (lf 11879702695) (lf 126455917625396) (lf 11879702695) (lf 11879702695)) (lf 110514274869385) (lf 57731139018789)) (node (node (lf 1286173) (lf 3277089) (lf 1286173) (lf 1286173)) (node (lf 34638441930775) (lf 131956025983066) (lf 34638441930775) (lf 34638441930775)) (lf 12396716465226540220488) (lf 62129453998121)) (node (node (lf 12013838499) (lf 3260747) (lf 12013838499) (lf 12013838499)) (lf 1564851) (lf 53332287332377) (lf 131957302051044))) (node (node (node (lf 1204243) (lf 2007219) (lf 1204243) (lf 1204243)) (node (lf 128104984289417) (lf 3342715) (lf 128104984289417) (lf 128104984289417)) (lf 55530505183301) (lf 1008926177661403294)) (node (node (lf 118209782210711) (lf 3227907) (lf 118209782210711) (lf 118209782210711)) (node (lf 62126769446957) (lf 136351656640566) (lf 62126769446957) (lf 62126769446957)) (lf 1663051) (lf 9003074085041039229092)) (node (node (lf 2214846487) (lf 3162411) (lf 2214846487) (lf 2214846487)) (node (lf 828762948696850582) (lf 131956831289446) (lf 828762948696850582) (lf 828762948696850582)) (lf 6107586627) (lf 136904835899593)) (node (node (lf 55528894308389) (lf 3539287) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 119311441666201) (lf 69826438324303))) (node (node (node (lf 801725406134829203) (lf 141303956283625) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11745452195) (lf 119856968712216) (lf 11745452195) (lf 11745452195)) (lf 56629748359235) (lf 15101272225)) (node (node (lf 84628054252200188107194376) (lf 3195149) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1080969475564880044) (lf 117661166649416) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 5436448837) (lf 128108608643271)) (node (node (lf 53328528793625) (lf 3408183) (lf 53328528793625) (lf 53328528793625)) (lf 66524816023605) (lf 121510330671253) (lf 59930565173323)) (node (node (lf 1026919682631073957) (lf 3375461) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 106115691372703) (lf 1794139) (lf 140203773485287))) (node (node (node (lf 117108257235091) (lf 8523833451) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450157) (lf 123156577386536) (lf 1450157) (lf 1450157)) (lf 127008023044291) (lf 7181459523)) (node (node (lf 7969822190145161576584) (lf 3227927) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1466515) (lf 131955623329876) (lf 1466515) (lf 1466515)) (lf 16040730831) (lf 57731273498697)) (node (node (lf 864779649745649816) (lf 3227973) (lf 864779649745649816) (lf 864779649745649816)) (lf 136901614297257) (lf 14564384919) (lf 1062978719843958954)) (node (node (lf 100617059377319) (lf 3178861) (lf 100617059377319) (lf 100617059377319)) (lf 1441187619047669792) (lf 53332555817037) (lf 62129856946225))))) (node (node (node (node (node (lf 548883) (lf 13577312605488510795824) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 3211631) (lf 127005875298467) (lf 127005875298467)) (lf 141300197744817) (lf 53332555767837)) (node (node (lf 117110136316053) (lf 210015244730478) (lf 117110136316053) (lf 117110136316053)) (node (lf 1433647) (lf 136350717116456) (lf 1433647) (lf 1433647)) (lf 1035945575865442498) (lf 15369789603)) (node (node (lf 1270064574955225115) (lf 3473689) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1387139475112869924) (lf 123159664394326) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 16040714439) (lf 66527500755017)) (node (node (lf 2617548835) (lf 3227975) (lf 2617548835) (lf 2617548835)) (lf 136901614280873) (lf 48934106603593) (lf 62129722712109))) (node (node (node (lf 368669) (lf 9445818464107209818288) (lf 368669) (lf 368669)) (node (lf 89464347826477860678565896) (lf 3539315) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13624729795) (lf 17114603735)) (node (node (lf 10256777031044749778962) (lf 141303956250817) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 16040452267) (lf 139650057355316) (lf 16040452267) (lf 16040452267)) (lf 128106595147913) (lf 13134568224772871192612)) (node (node (lf 6241394717) (lf 3309861) (lf 6241394717) (lf 6241394717)) (node (lf 11437260579666835947542) (lf 131956428636256) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 132506252353737) (lf 128108608659657)) (node (node (lf 12013887651) (lf 3375445) (lf 12013887651) (lf 12013887651)) (lf 12819259563) (lf 53332287234073) (lf 62129856929895))) (node (node (node (lf 1812127763) (lf 16712114357) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034123400) (lf 3441023) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111478853827) (lf 1585320401323098192)) (node (node (lf 963870386419851410) (lf 3449251) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 97318524526761) (lf 117660629778496) (lf 97318524526761) (lf 97318524526761)) (lf 12175328513094859710530) (lf 1892455)) (node (node (lf 10551816850933027127318) (lf 3178801) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 31339772813353) (lf 136355146301546) (lf 31339772813353) (lf 31339772813353)) (lf 51132995510293) (lf 132506789159081)) (node (node (lf 95119098552483) (lf 3195229) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956063) (lf 136903762026697) (lf 110621361578709332567638062))) (node (node (node (lf 46731190509587) (lf 136905641107641) (lf 46731190509587) (lf 46731190509587)) (node (lf 1417261) (lf 131951596797976) (lf 1417261) (lf 1417261)) (lf 56630687948871) (lf 141302345441441)) (node (node (lf 101715094462601) (lf 3162383) (lf 101715094462601) (lf 101715094462601)) (node (lf 3557187603) (lf 128656283091016) (lf 3557187603) (lf 3557187603)) (lf 7315628109) (lf 131407143526567)) (node (node (lf 53330676293657) (lf 3277119) (lf 53330676293657) (lf 53330676293657)) (lf 66524816023593) (lf 1098997070629994644) (lf 109412288167125515646877738)) (node (node (lf 56628003282983) (lf 3539301) (lf 56628003282983) (lf 56628003282983)) (lf 12819292319) (lf 12765696388745191374874) (lf 140203773452495)))) (node (node (node (node (lf 1597587) (lf 141303419363565) (lf 1597587) (lf 1597587)) (node (lf 1035927981128999074) (lf 3375473) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 17248559281) (lf 123709890978005)) (node (node (lf 954862087519248530) (lf 1720444884832075838) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449485359) (lf 105565196386356) (lf 7449485359) (lf 7449485359)) (lf 40136939708425) (lf 15772442819)) (node (node (lf 10537361555) (lf 3195163) (lf 10537361555) (lf 10537361555)) (node (lf 101716973740181) (lf 131955757547606) (lf 101716973740181) (lf 101716973740181)) (lf 62127843434569) (lf 62129454227529)) (node (node (lf 2886000675) (lf 3424585) (lf 2886000675) (lf 2886000675)) (lf 136902151184537) (lf 66526963769431) (lf 62129722662957))) (node (node (node (lf 1417373) (lf 1007699) (lf 1417373) (lf 1417373)) (node (lf 101716168335497) (lf 3424633) (lf 101716168335497) (lf 101716168335497)) (lf 1613893) (lf 14698602703)) (node (node (lf 118207768879251) (lf 1157564758855778496) (lf 118207768879251) (lf 118207768879251)) (node (lf 8781505959783715651750) (lf 117659958689846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311039013001) (lf 130307497681093)) (node (node (lf 10805813397) (lf 3309863) (lf 10805813397) (lf 10805813397)) (node (lf 101717107957911) (lf 126459138850916) (lf 101717107957911) (lf 101717107957911)) (lf 5839167571) (lf 132506789404841)) (node (node (lf 29139809902627) (lf 3490133) (lf 29139809902627) (lf 29139809902627)) (lf 1581229) (lf 119311441764553) (lf 62129856897103))) (node (node (node (lf 82814444134824463330082835) (lf 1117027413064843444) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 58826892337187) (lf 92369177608216) (lf 58826892337187) (lf 58826892337187)) (lf 116561655931074) (lf 1585320401054597152)) (node (node (lf 31337759301653) (lf 3383707) (lf 31337759301653) (lf 31337759301653)) (node (lf 132504104607919) (lf 126456722931776) (lf 132504104607919) (lf 132504104607919)) (lf 129207314768067) (lf 61029808136231)) (node (node (lf 10671579287) (lf 3375413) (lf 10671579287) (lf 10671579287)) (node (lf 35737953558553) (lf 1966192) (lf 35737953558553) (lf 35737953558553)) (lf 12544200348022960848916) (lf 8855486620552901755048)) (node (node (lf 125906229436579) (lf 3375457) (lf 125906229436579) (lf 125906229436579)) (lf 11732696719620923834398) (lf 123709622395033) (lf 132507192090831))) (node (node (node (lf 46732801155093) (lf 136904835801273) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315267629) (lf 98967321215016) (lf 7315267629) (lf 7315267629)) (lf 113812943986883) (lf 6913040483)) (node (node (lf 119307280490633) (lf 3293455) (lf 119307280490633) (lf 119307280490633)) (node (lf 1482931) (lf 139651399532616) (lf 1482931) (lf 1482931)) (lf 7449747535) (lf 1071984270166999206)) (node (node (lf 106113677910169) (lf 3440961) (lf 106113677910169) (lf 106113677910169)) (lf 101717107974313) (lf 47834326425623) (lf 130307900137643)) (node (node (lf 56628540203047) (lf 3457383) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833775) (lf 14832853195) (lf 8855513644349823500462)))) (node (node (node (node (lf 40134926082057) (lf 141303419347177) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174565) (lf 3482023) (lf 31338833174565) (lf 31338833174565)) (lf 5033730115) (lf 123160135155868)) (node (node (lf 30238650343447) (lf 140754603065534) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449600047) (lf 119858847760436) (lf 7449600047) (lf 7449600047)) (lf 99135754527527676485861384) (lf 57731139264549)) (node (node (lf 14698143899) (lf 3178785) (lf 14698143899) (lf 14698143899)) (node (lf 9002839869819446395028) (lf 125358956118106) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 62128917192781) (lf 57731139051561)) (node (node (lf 87650737709102135901454371) (lf 3162443) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9150449853405433594008) (lf 66526426882073) (lf 132507057873069))) (node (node (node (lf 1695903) (lf 679987) (lf 1695903) (lf 1695903)) (node (lf 101716168319113) (lf 3539321) (lf 101716168319113) (lf 101716168319113)) (lf 55530505150531) (lf 17114554527)) (node (node (lf 100615985488019) (lf 3187075) (lf 100615985488019) (lf 100615985488019)) (node (lf 62126769446959) (lf 126456051843126) (lf 62126769446959) (lf 62126769446959)) (lf 8560262138234951729288) (lf 134705812644037)) (node (node (lf 14832345237) (lf 3457321) (lf 14832345237) (lf 14832345237)) (node (lf 105015642742935) (lf 1867876) (lf 105015642742935) (lf 105015642742935)) (lf 6107619411) (lf 136905372803301)) (node (node (lf 55528894275619) (lf 3424599) (lf 55528894275619) (lf 55528894275619)) (lf 12953493677) (lf 136904298930391) (lf 69826438324327))) (node (node (node (lf 10403111059) (lf 206716306915384) (lf 10403111059) (lf 10403111059)) (node (lf 129204361732267) (lf 109961363914776) (lf 129204361732267) (lf 129204361732267)) (lf 125358554284229) (lf 17248821469)) (node (node (lf 84628054252200188107210772) (lf 3293449) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132504104607913) (lf 1572928) (lf 132504104607913) (lf 132504104607913)) (lf 5436448843) (lf 13208337187768711561254)) (node (node (lf 1564831) (lf 3506485) (lf 1564831) (lf 1564831)) (node (lf 66524279136281) (lf 2080894) (lf 66524279136281) (lf 66524279136281)) (lf 119311307415701) (lf 1925227)) (node (node (lf 810742502202319010) (lf 3490145) (lf 810742502202319010) (lf 810742502202319010)) (lf 12953575583) (lf 8265118743802991411352) (lf 132507192058031))) (node (node (node (lf 10182981059645553156114) (lf 1121530463204868280) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1417387) (lf 116559507521576) (lf 1417387) (lf 1417387)) (lf 127007486189767) (lf 7181492323)) (node (node (lf 7969714099905612644488) (lf 3277077) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12282388643) (lf 125358553464916) (lf 12282388643) (lf 12282388643)) (lf 14027448523) (lf 1908841)) (node (node (lf 123705863938201) (lf 3490115) (lf 123705863938201) (lf 123705863938201)) (lf 106115288719513) (lf 1540279456911376406) (lf 1071986469458690250)) (node (node (lf 96218610196643) (lf 3391851) (lf 96218610196643) (lf 96218610196643)) (lf 35738356228129) (lf 120960977551514) (lf 1974385)))) (node (node (node (node (lf 110512261243017) (lf 141303419314353) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727112224777) (lf 3391859) (lf 57727112224777) (lf 57727112224777)) (lf 97322144410151951708749891) (lf 15101288655)) (node (node (lf 47830836371475) (lf 141304358904033) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819243183) (lf 128654940913716) (lf 12819243183) (lf 12819243183)) (lf 119311039013063) (lf 59930162274341)) (node (node (lf 2214830107) (lf 3359011) (lf 2214830107) (lf 2214830107)) (node (lf 34638307680279) (lf 1785946) (lf 34638307680279) (lf 34638307680279)) (lf 12396716473473078771788) (lf 66527500509225)) (node (node (lf 15235063971) (lf 3342667) (lf 15235063971) (lf 15235063971)) (lf 1564843) (lf 66526426865737) (lf 131957302050988))) (node (node (node (lf 1543675923) (lf 1859763) (lf 1543675923) (lf 1543675923)) (node (lf 6789194545579406164104) (lf 3416479) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042054213) (lf 1144037465285836958)) (node (node (lf 819742003801809042) (lf 3260675) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 62126769446953) (lf 1490998) (lf 62126769446953) (lf 62126769446953)) (lf 58829979623499) (lf 8707908163813707907236)) (node (node (lf 4228128799) (lf 3195179) (lf 4228128799) (lf 4228128799)) (node (lf 855785096552431766) (lf 136354877866086) (lf 855785096552431766) (lf 855785096552431766)) (lf 6107586579) (lf 136904835899561)) (node (node (lf 55528894341157) (lf 3359067) (lf 55528894341157) (lf 55528894341157)) (lf 35738356211759) (lf 136903762043033) (lf 69826438324271))) (node (node (node (lf 1220629) (lf 141303956283609) (lf 1220629) (lf 1220629)) (node (lf 129204361715875) (lf 123155503644696) (lf 129204361715875) (lf 129204361715875)) (lf 47834058006599) (lf 17248821457)) (node (node (lf 84122774184073) (lf 3244301) (lf 84122774184073) (lf 84122774184073)) (node (lf 1080969475564863656) (lf 119860189937736) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 6241787981) (lf 128108608643239)) (node (node (lf 53330676293663) (lf 3424567) (lf 53330676293663) (lf 53330676293663)) (lf 31339638497305) (lf 134704470204565) (lf 61030076801099)) (node (node (lf 1368103) (lf 3391845) (lf 1368103) (lf 1368103)) (lf 140200686117047) (lf 51133398278219) (lf 131407411994831))) (node (node (node (lf 117108525670547) (lf 8523833435) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906250925) (lf 125355600674856) (lf 15906250925) (lf 15906250925)) (lf 127008023109831) (lf 7181459491)) (node (node (lf 7969822190145161560200) (lf 3277079) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1482805) (lf 136353669906516) (lf 1482805) (lf 1482805)) (lf 13893198023) (lf 57731273498665)) (node (node (lf 1008894837821505688) (lf 3293509) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 136901614297241) (lf 14430036119) (lf 1071985919098699946)) (node (node (lf 127005338443943) (lf 3195245) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238511067168) (lf 53332555816989) (lf 62129856716849))))) (node (node (node (node (node (lf 548899) (lf 13577312605488242360368) (lf 548899) (lf 548899)) (node (lf 127005875364007) (lf 3285391) (lf 127005875364007) (lf 127005875364007)) (lf 141300197744801) (lf 12839366271999406604316)) (node (node (lf 117110136348821) (lf 1720444884832075838) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719403) (lf 1376296) (lf 3288719403) (lf 3288719403)) (lf 1646665) (lf 15772475619)) (node (node (lf 87421711769747) (lf 3490073) (lf 87421711769747) (lf 87421711769747)) (node (lf 1387139475112869908) (lf 125358687682646) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1958095) (lf 66527500754985)) (node (node (lf 2885984291) (lf 3342663) (lf 2885984291) (lf 2885984291)) (lf 136901614280857) (lf 66526426882133) (lf 59930565189709))) (node (node (node (lf 630813) (lf 9445818464106941382832) (lf 630813) (lf 630813)) (node (lf 101716168335525) (lf 3252619) (lf 101716168335525) (lf 101716168335525)) (lf 15235342531) (lf 15101255839)) (node (node (lf 10256777044239291965458) (lf 141303956119745) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12819226791) (lf 105565330604086) (lf 12819226791) (lf 12819226791)) (lf 128107132035269) (lf 13134568226422339960868)) (node (node (lf 6241361941) (lf 3162407) (lf 6241361941) (lf 6241361941)) (node (lf 11437233557518980268054) (lf 136354475212896) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 123159329751240) (lf 128108608659625)) (node (node (lf 15235113123) (lf 3391829) (lf 15235113123) (lf 15235113123)) (lf 12819194011) (lf 66526963769369) (lf 69826572574827))) (node (node (node (lf 3422740499) (lf 16443547861) (lf 3422740499) (lf 3422740499)) (node (lf 8560118009301034107016) (lf 3473791) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907571876035) (lf 12986944727638820388896)) (node (node (lf 1253401) (lf 3482023) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 119859653066816) (lf 132503030849709) (lf 132503030849709)) (lf 120410416439491) (lf 57731273252903)) (node (node (lf 10805829783) (lf 3211569) (lf 10805829783) (lf 10805829783)) (node (lf 31339772813337) (lf 1917034) (lf 31339772813337) (lf 31339772813337)) (lf 12544200349672429731908) (lf 136904835670185)) (node (node (lf 125905424130211) (lf 3277149) (lf 125905424130211) (lf 125905424130211)) (lf 69823216672815) (lf 119311307448473) (lf 110621361574202983892762670))) (node (node (node (lf 46732801122323) (lf 141303956185305) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288703019) (lf 136349643374616) (lf 3288703019) (lf 3288703019)) (lf 12027664488512367419458) (lf 141302345375905)) (node (node (lf 119307280507017) (lf 3211535) (lf 119307280507017) (lf 119307280507017)) (node (lf 3691405347) (lf 131954818023496) (lf 3691405347) (lf 3691405347)) (lf 1695823) (lf 127008828350631)) (node (node (lf 10625612834976808796184) (lf 3350935) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 66524816023577) (lf 1098999269653250196) (lf 131407546245323)) (node (node (lf 56628540153895) (lf 3359079) (lf 56628540153895) (lf 56628540153895)) (lf 17114325175) (lf 12765696388745191309338) (lf 140203773452463)))) (node (node (node (node (lf 1597603) (lf 141303419363561) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652258) (lf 3408241) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 9445602264933327044768) (lf 123709890977949)) (node (node (lf 954862087519273109) (lf 17249067247) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3154468903) (lf 109963242962996) (lf 3154468903) (lf 3154468903)) (lf 99135754527527676485877828) (lf 15772442787)) (node (node (lf 14698127515) (lf 3244315) (lf 14698127515) (lf 14698127515)) (node (lf 12416622741) (lf 136353804124246) (lf 12416622741) (lf 12416622741)) (lf 62128917192783) (lf 62129454227497)) (node (node (lf 3422871587) (lf 3457353) (lf 3422871587) (lf 3422871587)) (lf 136901614182553) (lf 53332287348761) (lf 13429734148749316948012))) (node (node (node (lf 1409180) (lf 1007667) (lf 1409180) (lf 1409180)) (node (lf 128105521160359) (lf 3449251) (lf 128105521160359) (lf 128105521160359)) (lf 46734143692867) (lf 17114554583)) (node (node (lf 100615985504407) (lf 1157564758318907584) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450033) (lf 119858981978166) (lf 1450033) (lf 1450033)) (lf 8560262142083443769540) (lf 125909316706469)) (node (node (lf 1319069) (lf 3375401) (lf 1319069) (lf 1319069)) (node (lf 105015777091751) (lf 128658162139236) (lf 105015777091751) (lf 105015777091751)) (lf 6107603027) (lf 136904835915977)) (node (node (lf 55528088969251) (lf 3539285) (lf 55528088969251) (lf 55528088969251)) (lf 1581213) (lf 136903762043093) (lf 62129856897071))) (node (node (node (lf 10134659219) (lf 2039929) (lf 10134659219) (lf 10134659219)) (node (lf 1342097980676988962) (lf 98966247473176) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 125357748953282) (lf 12986944727638820388896)) (node (node (lf 48930482233367) (lf 3178761) (lf 48930482233367) (lf 48930482233367)) (node (lf 106114751766697) (lf 128655746220096) (lf 106114751766697) (lf 106114751766697)) (lf 119860593516738) (lf 13208364209916567371846)) (node (node (lf 1302683) (lf 3391797) (lf 1302683) (lf 1302683)) (node (lf 66524816023607) (lf 139654083887216) (lf 66524816023607) (lf 66524816023607)) (lf 12544200349672429617172) (lf 9150634525732254580904)) (node (node (lf 125905692598437) (lf 3408225) (lf 125905692598437) (lf 125905692598437)) (lf 11732696719070564040734) (lf 136904298930329) (lf 132507192090799))) (node (node (node (lf 46732801187861) (lf 1153058410180968664) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234853) (lf 100066832859176) (lf 7315234853) (lf 7315234853)) (lf 118210990497987) (lf 7181475939)) (node (node (lf 119309428007061) (lf 3326223) (lf 119309428007061) (lf 119309428007061)) (node (lf 12148170915) (lf 117661971955796) (lf 12148170915) (lf 12148170915)) (lf 5302214727) (lf 1044962122311188646)) (node (node (lf 123705863954585) (lf 3506497) (lf 123705863954585) (lf 123705863954585)) (lf 101717107974297) (lf 1540279456911474758) (lf 131407411962027)) (node (node (lf 10846928735012546469922) (lf 3506535) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 140200551833759) (lf 14832853147) (lf 9372026984762365821102)))) (node (node (node (node (lf 145138219417609) (lf 132507057856721) (lf 145138219417609) (lf 145138219417609)) (node (lf 31339370061863) (lf 3506545) (lf 31339370061863) (lf 31339370061863)) (lf 6644342851) (lf 121510666338460)) (node (node (lf 47830836387863) (lf 141304358969585) (lf 47830836387863) (lf 47830836387863)) (node (lf 91277957943850287122169894) (lf 123157382692916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 114912455614661) (lf 59930162520101)) (node (node (lf 14698111123) (lf 3211553) (lf 14698111123) (lf 14698111123)) (node (lf 1499191) (lf 126458467762266) (lf 1499191) (lf 1499191)) (lf 62128917192777) (lf 66528037642313)) (node (node (lf 11208532131) (lf 3195211) (lf 11208532131) (lf 11208532131)) (lf 9150449853405433495704) (lf 53332287332425) (lf 130307900350637))) (node (node (node (lf 1695919) (lf 1666398938913718322) (lf 1695919) (lf 1695919)) (node (lf 128105521160357) (lf 3187075) (lf 128105521160357) (lf 128105521160357)) (lf 55531042021443) (lf 17114521807)) (node (node (lf 118208171532435) (lf 3195139) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737416605737) (lf 128655075131446) (lf 35737416605737) (lf 35737416605737)) (lf 8560262142083443769480) (lf 134705812644005)) (node (node (lf 1810589) (lf 3506473) (lf 1810589) (lf 1810589)) (node (lf 855785096552530086) (lf 139653278580836) (lf 855785096552530086) (lf 855785096552530086)) (lf 5839151171) (lf 132506789388489)) (node (node (lf 29140078370853) (lf 3473751) (lf 29140078370853) (lf 29140078370853)) (lf 12953493661) (lf 123709622509721) (lf 61030076833871))) (node (node (node (lf 12013723795) (lf 1693419987324829752) (lf 12013723795) (lf 12013723795)) (node (lf 11611234467) (lf 116558433779736) (lf 11611234467) (lf 11611234467)) (lf 1630279) (lf 15101272273)) (node (node (lf 84628054252196339615170568) (lf 3326217) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 864788446912544936) (lf 139650862661696) (lf 864788446912544936) (lf 864788446912544936)) (lf 5167996997) (lf 13208364209916567142438)) (node (node (lf 1318945) (lf 3522869) (lf 1318945) (lf 1318945)) (lf 35737953542185) (lf 134704738771093) (lf 61030211084363)) (node (node (lf 1026915284316102818) (lf 3514795) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 17114341567) (lf 9150593986187843240088) (lf 140203907735759))) (node (node (node (lf 86321931657363) (lf 1153058409375531192) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218155) (lf 117659019165736) (lf 15906218155) (lf 15906218155)) (lf 127008023060679) (lf 6913024067)) (node (node (lf 7969822190145161576596) (lf 3162391) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12282388627) (lf 126458065109076) (lf 12282388627) (lf 12282388627)) (lf 14027448519) (lf 62129454243941)) (node (node (lf 123708011454621) (lf 3178821) (lf 123708011454621) (lf 123708011454621)) (lf 136902151184567) (lf 1540278906820018198) (lf 1071986469458690218)) (node (node (lf 100616656707747) (lf 3441003) (lf 100616656707747) (lf 100616656707747)) (lf 35738356162593) (lf 1810525) (lf 62129856946281)))) (node (node (node (node (lf 11275534473) (lf 9445818464107210014928) (lf 11275534473) (lf 11275534473)) (node (lf 89464347826477860678582308) (lf 3424627) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 13356277955) (lf 17114603739)) (node (node (lf 47832446984211) (lf 141304358904001) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040468655) (lf 131953475846196) (lf 16040468655) (lf 16040468655)) (lf 114912455614601) (lf 13134568226422340206660)) (node (node (lf 1946378261) (lf 3391779) (lf 1946378261) (lf 1946378261)) (node (lf 30239992635415) (lf 125359358771296) (lf 30239992635415) (lf 30239992635415)) (lf 123709085573321) (lf 108807751488355205353373736)) (node (node (lf 11476983971) (lf 3178833) (lf 11476983971) (lf 11476983971)) (lf 1564827) (lf 48933972287513) (lf 130307833233580))) (node (node (node (lf 1812111379) (lf 16376414386) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034123428) (lf 3359103) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042086981) (lf 1144037465017401502)) (node (node (lf 963857191877664914) (lf 3326211) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11215908654132681343016) (lf 139650191573046) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 58829979639883) (lf 9003056068993060733092)) (node (node (lf 2080595991) (lf 3244331) (lf 2080595991) (lf 2080595991)) (node (lf 855784546461073558) (lf 1884262) (lf 855784546461073558) (lf 855784546461073558)) (lf 1744981) (lf 128108474212521)) (node (node (lf 10773132750418941878306) (lf 3391835) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 35738356211743) (lf 123709622493385) (lf 69826438291535))) (node (node (node (lf 29138736029715) (lf 141303956283577) (lf 29138736029715) (lf 29138736029715)) (node (lf 15772016811) (lf 125354526933016) (lf 15772016811) (lf 15772016811)) (lf 56630151028807) (lf 17248821409)) (node (node (lf 101715094462613) (lf 3260685) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466419) (lf 123158724870216) (lf 1466419) (lf 1466419)) (lf 7315529805) (lf 131407277777095)) (node (node (lf 35736342732825) (lf 3473719) (lf 35736342732825) (lf 35736342732825)) (lf 66524279119913) (lf 1098999269854716100) (lf 109412288176133265261609034)) (node (node (lf 30239321546787) (lf 3424613) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117039) (lf 51133398278171) (lf 131407411994799))) (node (node (node (lf 117110136283283) (lf 8255266907) (lf 117110136283283) (lf 117110136283283)) (node (lf 1417381) (lf 126455112319016) (lf 1417381) (lf 1417381)) (lf 963883583378350274) (lf 15504023779)) (node (node (lf 1269787) (lf 3375385) (lf 1269787) (lf 1269787)) (node (lf 31339638579237) (lf 1736788) (lf 31339638579237) (lf 31339638579237)) (lf 1695947) (lf 66528037642343)) (node (node (lf 1008911880453079196) (lf 3342661) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115288703129) (lf 118761685827734) (lf 1941613)) (node (node (lf 127005875314855) (lf 3244397) (lf 127005875314855) (lf 127005875314855)) (lf 1441187618644951072) (lf 51133398294605) (lf 13577312605488510992464))))) (node (node (node (node (node (lf 141841429446674) (lf 13577312604388730732592) (lf 141841429446674) (lf 141841429446674)) (node (lf 819750800968704162) (lf 3309935) (lf 819750800968704162) (lf 819750800968704162)) (lf 12953526449) (lf 12839352759550854397980)) (node (node (lf 810733705035423890) (lf 210015244730430) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3288719399) (lf 139649252048936) (lf 3288719399) (lf 3288719399)) (lf 44535120453701) (lf 15504007363)) (node (node (lf 10671595675) (lf 3522841) (lf 10671595675) (lf 10671595675)) (node (lf 11363446580124630417428) (lf 126458199326806) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1712209) (lf 57731273269289)) (node (node (lf 3422855203) (lf 3375433) (lf 3422855203) (lf 3422855203)) (lf 106115288604825) (lf 48934106603545) (lf 59930565189677))) (node (node (node (lf 630829) (lf 9445818463007429755056) (lf 630829) (lf 630829)) (node (lf 92919941079177) (lf 3375481) (lf 92919941079177) (lf 92919941079177)) (lf 15235375299) (lf 17114603727)) (node (node (lf 87421443301523) (lf 141303419248833) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452263) (lf 109963377180726) (lf 16040452263) (lf 16040452263)) (lf 128107668906181) (lf 130307766132963)) (node (node (lf 10537361557) (lf 3211559) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579666835849238) (lf 1835104) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 131955422773448) (lf 136905372803303)) (node (node (lf 8338730055520019054755) (lf 3424597) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 104465551409306) (lf 66526426767385) (lf 62129856929871))) (node (node (node (lf 5570224147) (lf 16443547829) (lf 5570224147) (lf 5570224147)) (node (lf 1400875) (lf 3506559) (lf 1400875) (lf 1400875)) (lf 125908377182403) (lf 1585320401323098144)) (node (node (lf 18143619768341) (lf 3514795) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751783081) (lf 123158187999296) (lf 106114751783081) (lf 106114751783081)) (lf 129206509461699) (lf 61029808365639)) (node (node (lf 12819112095) (lf 3244337) (lf 12819112095) (lf 12819112095)) (node (lf 66524279136309) (lf 139653681234026) (lf 66524279136309) (lf 66524279136309)) (lf 12544200349672429731860) (lf 9150666052579048063176)) (node (node (lf 99517413499043) (lf 3342685) (lf 99517413499043) (lf 99517413499043)) (lf 69823216672799) (lf 136903762026649) (lf 132507192090855))) (node (node (node (lf 29139004497941) (lf 141303956185273) (lf 29139004497941) (lf 29139004497941)) (node (lf 3020251173) (lf 1245208) (lf 3020251173) (lf 3020251173)) (lf 12027736546106405347394) (lf 9445746396616225063072)) (node (node (lf 119309428007063) (lf 3244303) (lf 119309428007063) (lf 119309428007063)) (node (lf 3691405331) (lf 136352864600136) (lf 3691405331) (lf 3691405331)) (lf 5436465227) (lf 131407143297191)) (node (node (lf 10625756950164884652056) (lf 3375425) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 66524279021593) (lf 9003002018649834291348) (lf 131407546245291)) (node (node (lf 56628003266595) (lf 3408231) (lf 56628003266595) (lf 56628003266595)) (lf 17114325167) (lf 104576584816600607743361050) (lf 9372026984762366017742)))) (node (node (node (node (lf 13020446866) (lf 132507192074449) (lf 13020446866) (lf 13020446866)) (node (lf 1384489) (lf 3441009) (lf 1384489) (lf 1384489)) (lf 1597507) (lf 121510733455517)) (node (node (lf 1237015) (lf 17249067199) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 116560312827956) (lf 4228243495) (lf 4228243495)) (lf 99135754527523827993837576) (lf 8634112179769926238370)) (node (node (lf 10671579283) (lf 3277083) (lf 10671579283) (lf 10671579283)) (node (lf 16443187381) (lf 1753174) (lf 16443187381) (lf 16443187381)) (lf 53331750395977) (lf 66527500738633)) (node (node (lf 6644097059) (lf 3490121) (lf 6644097059) (lf 6644097059)) (lf 7084382990303170461848) (lf 66526426882121) (lf 13429720636300764741676))) (node (node (node (lf 148439304618014) (lf 811091) (lf 148439304618014) (lf 148439304618014)) (node (lf 128104447402121) (lf 3473785) (lf 128104447402121) (lf 128104447402121)) (lf 55530236715075) (lf 14698602655)) (node (node (lf 118208171548823) (lf 1157561459784024256) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737416622121) (lf 123157516910646) (lf 35737416622121) (lf 35737416622121)) (lf 7969930299079227113608) (lf 134706081112293)) (node (node (lf 14832378013) (lf 3408169) (lf 14832378013) (lf 14832378013)) (node (lf 105015777091735) (lf 131956697071716) (lf 105015777091735) (lf 105015777091735)) (lf 5704933443) (lf 136904835915945)) (node (node (lf 29140078338083) (lf 3359063) (lf 29140078338083) (lf 29140078338083)) (lf 1482925) (lf 119311441764505) (lf 69826572574799))) (node (node (node (lf 10403094675) (lf 206716307046488) (lf 10403094675) (lf 10403094675)) (node (lf 1342130966160048171) (lf 100065759117336) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 1026937276696404162) (lf 15101305049)) (node (node (lf 18143619751945) (lf 3211529) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030833321) (lf 131954281152576) (lf 132503030833321) (lf 132503030833321)) (lf 128656686538946) (lf 13208364209916567371814)) (node (node (lf 12819095703) (lf 3424565) (lf 12819095703) (lf 12819095703)) (node (lf 31339772715033) (lf 2031736) (lf 31339772715033) (lf 31339772715033)) (lf 121510599237829) (lf 9150666052579047833768)) (node (node (lf 125906229469349) (lf 3440993) (lf 125906229469349) (lf 125906229469349)) (lf 12953575607) (lf 136903761928345) (lf 140203907735783))) (node (node (node (lf 10182836931263069331474) (lf 1153058410180968632) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11879686315) (lf 105564391079976) (lf 11879686315) (lf 11879686315)) (lf 127007083520195) (lf 6778806339)) (node (node (lf 101715631349897) (lf 3424531) (lf 101715631349897) (lf 101715631349897)) (node (lf 12148170899) (lf 119860995244116) (lf 12148170899) (lf 12148170899)) (lf 7449731147) (lf 1071984270166769830)) (node (node (lf 123708011454623) (lf 3522881) (lf 123708011454623) (lf 123708011454623)) (lf 136901614297269) (lf 1540279456911474710) (lf 131407411765419)) (node (node (lf 10847144907794660253730) (lf 3539303) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 9371810785588483047582) (lf 121510733373595) (lf 9372026984762097385646)))) (node (node (node (node (lf 145140366901257) (lf 141303419347153) (lf 145140366901257) (lf 145140366901257)) (node (lf 57727649128487) (lf 3539313) (lf 57727649128487) (lf 57727649128487)) (lf 5033746499) (lf 123160135106716)) (node (node (lf 47832447000599) (lf 141304358969569) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702699) (lf 125356405981236) (lf 11879702699) (lf 11879702699)) (lf 128106595147973) (lf 55531981545509)) (node (node (lf 981871590655615122) (lf 3244321) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339772796951) (lf 128657491050586) (lf 31339772796951) (lf 31339772796951)) (lf 12396644407632502292552) (lf 66528037642281)) (node (node (lf 11476967587) (lf 3244363) (lf 11476967587) (lf 11476967587)) (lf 9150449853405299277976) (lf 66526963769429) (lf 132507057823917))) (node (node (node (lf 13825851550) (lf 2007267) (lf 13825851550) (lf 13825851550)) (node (lf 101716705222793) (lf 3219847) (lf 101716705222793) (lf 101716705222793)) (lf 46734412161093) (lf 17114521759)) (node (node (lf 118209782145171) (lf 3219847) (lf 118209782145171) (lf 118209782145171)) (node (lf 62125695672361) (lf 131953610063926) (lf 62125695672361) (lf 62125695672361)) (lf 8560262142083443753096) (lf 9003074085041039229124)) (node (node (lf 1302559) (lf 3522857) (lf 1302559) (lf 1302559)) (node (lf 855785096552530070) (lf 128658296356966) (lf 855785096552530070) (lf 855785096552530070)) (lf 5839151123) (lf 132506789388457)) (node (node (lf 55528357437477) (lf 3490135) (lf 55528357437477) (lf 55528357437477)) (lf 105565197271196) (lf 136903762043081) (lf 61030076833839))) (node (node (node (lf 12013756563) (lf 1693419987324829752) (lf 12013756563) (lf 12013756563)) (node (lf 15772000427) (lf 117657945423896) (lf 15772000427) (lf 15772000427)) (lf 47833655337027) (lf 17248821465)) (node (node (lf 84628054252200188107210760) (lf 3178765) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1080961229026328744) (lf 116561655005256) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 7315497035) (lf 13208364209366475784230)) (node (node (lf 35736342749209) (lf 3359031) (lf 35736342749209) (lf 35736342749209)) (lf 35737953542169) (lf 134705007206597) (lf 61030211084331)) (node (node (lf 1026919682631049378) (lf 3539297) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 106115691372719) (lf 9150593986187843141784) (lf 140203907735727))) (node (node (node (lf 99516071190675) (lf 9445854496202495295672) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686309) (lf 119858042454056) (lf 11879686309) (lf 11879686309)) (lf 127007486173379) (lf 6913024035)) (node (node (lf 7969822186296669536392) (lf 3211543) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1466531) (lf 128657088397396) (lf 1466531) (lf 1466531)) (lf 1712335) (lf 66527500755045)) (node (node (lf 123708011454617) (lf 3195205) (lf 123708011454617) (lf 123708011454617)) (lf 101717107875993) (lf 14564384967) (lf 1071986469458493610)) (node (node (lf 127004935774371) (lf 3457387) (lf 127004935774371) (lf 127004935774371)) (lf 1441187619047669808) (lf 53332555817045) (lf 62129856946257)))) (node (node (node (node (lf 13423018121) (lf 9445818464107210014896) (lf 13423018121) (lf 13423018121)) (node (lf 89464347826474012186542088) (lf 3473779) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13624713411) (lf 15101288607)) (node (node (lf 47832447049751) (lf 141304358772929) (lf 47832447049751) (lf 47832447049751)) (node (lf 11745452199) (lf 136351522422836) (lf 11745452199) (lf 11745452199)) (lf 128107668906183) (lf 13134568226422340206628)) (node (node (lf 6241361947) (lf 3178789) (lf 6241361947) (lf 6241361947)) (node (lf 34638307581975) (lf 126458870415456) (lf 34638307581975) (lf 34638307581975)) (lf 132505178595529) (lf 132506789404901)) (node (node (lf 12013854883) (lf 3211601) (lf 12013854883) (lf 12013854883)) (lf 1466523) (lf 66526426865689) (lf 131957302001836))) (node (node (node (lf 3422724115) (lf 16712114405) (lf 3422724115) (lf 3422724115)) (node (lf 8560081976655523119240) (lf 3383707) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11953868503918762827842) (lf 1843297)) (node (node (lf 963870386017198226) (lf 3350935) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11216124826914795126824) (lf 109964048269376) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 58829979607107) (lf 9003074083391570215076)) (node (node (lf 4228112411) (lf 3309867) (lf 4228112411) (lf 4228112411)) (node (lf 1515577) (lf 139653412798566) (lf 1515577) (lf 1515577)) (lf 46734814781461) (lf 136905372803273)) (node (node (lf 10773348923201055662114) (lf 3440987) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823350956087) (lf 136904298930389) (lf 69826438291503))) (node (node (node (lf 46730922074131) (lf 136905641238745) (lf 46730922074131) (lf 46730922074131)) (node (lf 15771984035) (lf 126454038577176) (lf 15771984035) (lf 15771984035)) (lf 56630687899719) (lf 141302345474257)) (node (node (lf 119307280507029) (lf 3293453) (lf 119307280507029) (lf 119307280507029)) (node (lf 3691421747) (lf 125357748158536) (lf 3691421747) (lf 3691421747)) (lf 6241755205) (lf 128108608413863)) (node (node (lf 53328528777241) (lf 3506487) (lf 53328528777241) (lf 53328528777241)) (lf 66524279119897) (lf 990910679573102740) (lf 109412288176133265261609002)) (node (node (lf 56627600613411) (lf 3457381) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117023) (lf 12765696388745191374922) (lf 140203773485263))) (node (node (node (lf 99516339658901) (lf 1702429936633856090) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218149) (lf 128654135607336) (lf 15906218149) (lf 15906218149)) (lf 1035941177416278210) (lf 15772459235)) (node (node (lf 50029859659795) (lf 3408153) (lf 50029859659795) (lf 50029859659795)) (node (lf 31339638579221) (lf 139652204838996) (lf 31339638579221) (lf 31339638579221)) (lf 16040714443) (lf 62129454243913)) (node (node (lf 1008911880453079192) (lf 3162439) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 136902151184565) (lf 1777753) (lf 62129722712165)) (node (node (lf 100617059360931) (lf 3309933) (lf 100617059360931) (lf 100617059360931)) (lf 17248559295) (lf 51133398294557) (lf 13577312605488510992432))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x57403380d2916b28dc45a4d5182c22e6e5cd802e9a9f09a41fe406385c6018c1824d4d85be0c8a6a5c8790f6633926a4c15b077a0fea62cc06b18b1351e0b1864a9a8b0f944494d4383b61b3a6a0c7310dd134fe46b80289a7b07f468c4d3b8a5634e603585469a6f1c3c69ac43b0d3934ce1af88529a630b8c4594b9398561a72459c8b3172534be22f856c9a5b28c461885469a5701ac1824d298876281e34e89df0a891f0601787c111d627245034993946a264a693c41f08a1349602a80ba9a470dc4690c1fd0485347e10086ec9a3b1f4c68dc2010dd534661b8833499e711ec6794d17817200da68ac00d08f2344e37486ed0fa6081a685cd0b1a2629c43868ade9a271c643858a7a9a231f4c4124d0b9a162cba687c67d0d7934361ad801301b1342e5728713150134266848ae10e2629f2684c6f90df629c2683c4730dd1335e66b894c9a0b16bc2be4d038e521baa680c35910a533fe5dd884e99fb21ec66a4cfb904e0a7440e48c1918227343234cf99452213a67bca4319eb31c4427498d94262632679c7d10dd133c63be86b699df197407c4ced99d2215a675c1db064133a66138a2899cf231c5184ce5877e2212671c66919c3076c3754cdf90860e144374cdd8d0a1ba266dc1db0671336646589af0ad9335e51d892e99ab0efc4434cd388be221c668cc010ad926ce51689b2999f2eac2b64ccd947e26ba645c3851915332e15d822299932fa44ec43c9805e0f24663c8e9140a258a662c45f0d99330e03e811500b123b64298c0d145122fe01788bf11d933061fd87fb0c9532fe28a864a997b279451f8986992332442a64cbb934a28ec4e64cb99066152265bc41d08fd32d616f830699670dbc4394cb1822a0e9a49bc8c9126d32be3de8882926328b44984cad983a2762655c4490d6d30ee1ed8c3a99531ea4653c66b0d99329622f8ca38cd61b4a62ec3cf18b932860fe86ea993f11d43744c9d8c8e326e4418c99983a272a64bc0d9192b0c2463f88fe99270a9401b4c91934e1934461c8c3139d2e965d28a3c991f1c9c4364c8d86de322e4218870991331fc4b44c8789d6220a642c3ad19070eac0164c8190860dfc4384c7f94762532637cc6f110531f64c489db9476276a63dcb85125931e6518890593aa24125ffcbff110931de39f886c98eb1ecc36b4c7392ae28fc4b34c71918628aa637cc1f16e5242651a890898db28f4465896707f131ae3a28c2498d3054c1f7490b946e242a633c8e5092531961788409066d318e2b684f1110531863d7888298bf0de462ec2f1066d316e51789eb0d9d3166295854898af0ba41b783369267254410f88c5918a24ca62ac835129628fc50c4c538e5e0e244374c518f9e224a627c5b3189b22944364c4b908216b44394c498b5a21c2623c8410b5a21b2622c89918870dfc4374c418b6e21b261fcb85129530f646089e698770ba41b48336980b301410f4c399196289c4294c1386f2304a4aac8c912a930de1c482d3048530d64658a3d110930ce5148a3b129a0c1a618c8c7135530be22a857c985b1a84615c54913bf277c50989a8985326ac4ea8952984f28ec4d24c2590860e0c4394c2397622542610c885183f289c60eca3f1479306e3668c1997d2289a60bca2b145a283a60ac45d0d99304e1788338982328f4465894b061124a65128928981f0dd44374c0d918225341844c05980a24ca605c37510e1302623a8bf291cb263c49a48b7805e239445b890b0201301e390886c931f231c4c74c05918a28bc42b4c038b8621b2600c9b317ff28b45214bfd86fe228c4374bfb88ea1bb25fcc8e7130728944c14bf78a662fd6231856c97e716ac2be4bb9977225325f8c2e906de0ce25f7c72717db22844364beb85be0d0c0f283070da6252c5f4ca3f13c92f9e2b08be5826a00b25f1c43b0d412f86335869e97bf04d43094bdd80fa15825edc87d0a5a20d25ecc2df147a290c46588c31296259c4ad830507f2031c1914bd7850a09325eac993146a25d25e9c6b917a31e5c0164bcf88961af25e2c50317892f363f28503006d2f2e12f877a979319b43bf875e978f210c41e4bc5855200da5e1c3410dea20a415d81e503721b3c5e0c21d177f279451f892c977b1a0c41e4bbb93b62ee651d8a28976f027c04e8bb2976b25744f5ca1313d52ece0f481eb16ff2dfc0034bb1918a277a5d7c09706452eb60f2832097572e944d74ba98d0a20f25d3c8c1134a151a5d2c8cb13452e8e35f86b70e76074a5c5c00703762e2a5d0c775173f0a040164b9d854a069a5cdc8e5173300a446cc8b711b12e5e3d186ce972b22cc0328b939162001a5c8c68b09961de25c7c06d171b001c5c5c029116228d446b4b8986422e1e5138b85947e255a5c1c7090d3d2e0641d8b7088d711ac262c4c508512dfe01788b5146e23925bec8e5005d2dee50c8a3f144d2de6210841f0ee52dde1bb80f896eb02c42be4b738dfa21425b8c1fd0dd92dbe178883c96db1c244284b6b8106158a5b4c6fd109d2d9e54c86fd15392d961ac8aa496c72a941b18a6c96c315fc5aa855d08922d7e5af8b030b422b625afc58b0b1e2b725aecb5b154a0d645444b5b868e0d345454b5996ae2cc459d86f516912d5e5ab8b2b0dfa2cba5abc6f70e122ce25aacb5516ae2bb42c58af096af165c2c28b0296ab2bec58685811649) (q (ReplayFast.packedGroup 6 0x3c1e39d8eae916319ac33a8677000e06fc4588a35123d3c162c98d9a9e0709bc16c4f0185e23a7277fc16306ae0fe277ec1350c2d3bee00d80f89df311ec3784ef7947a221277ac50509ee2092779c81f09f2209a778c4c90d0a1f6c3b94eef8ef61dcc12b879e9ddb006c25a4ea987123aa24fbca1313ed3bae00d80fa9dd3076c22a86ec9dcf0c0c4a7ca2d129d27ce51d89f29dcb09441554ee38a662bb2770c7930059238e471802e9bd7117c6f54edf8a0e192a76ec26d06053b6e14982910641237e01489c911bd3b66299856c9daf20bc34e4ed588561232508ca1114262742769c2df012e0d141928daf0ae53b4604783249d9f0eac3ce4ecd919e22d645a800692f727244bd48d9857a00a446c894492f328944bc4ecb80b60c12764c8331b3525de51b89769d8f1d142e788749d8b013c093808a9d87065c0eb4ec1803603c275fc50708aa12d275eca3d0ffd3aee00d85cf01f13ae661f8324998f17d432349af935e213a360c1e90cee1b3a35dc6bb106e1b021e5c7ab0f5a00bc66383ca9d6f1d142db88749d6b1ecc4414eb388da15f2758c5b71d5f20fc4394ead885611547564e039c061b32756c507095d3aae41f873b10dd3aa641f886e9bef1ff44f2cdf713c93a9e3a288749d4b14cc5774e03905e15c2515c8a70a4620924d7ca27147e26bc5158a2d1486380c4414ea3874e04a45d0497f946a25fa750c69f0d4a19bc21f4e9f8cd61ea43674e9d83fa0cd26c2cd851b113a6e3868d949d33080c19e4e978e06117c4278d9d0ae53a561e388869aeb1a246ba4e93812e16442b84e9187c62f12747c82d10a63a365dc83029d17192c744c4e90ad938f62048e3c9d0f22544364e858b023642741c6f710a230643694089862604c40444e8187b202b419b4d298cd634a273fc7411af9281e2968595140d286e50d88349cfb071435c4e7b98fa123a73cc7d71cef0f9c4494e7585921f5c4124d938b2a14b46c94e738b6e31da738c7330d8139be2d6856097b710ec5ed869d1762287a736c1b91cd2376a735c66b0cda2cda471ca3511c539a661183029ccf107c2674e658d9a332434e49a5906a26942b64e63805e02844748a0511f5277e2a289df0d4139860638d7a9cbf0b7c5d74e5d8576201a72dc2f10679269e51689a693bb28b44ee4901945a2402729ce531489396644c88709caf228c6474e55914632024c5ca2d131525864b889609ca727ac3664e5190f222123b8c771074d25364278a291476253416f8d2a9c9f0ba4423883c9c9b20b44424e4b852622da724c45f1c8f15b43668e4593d626d2721cc1f110537062c48dc09c8336f44414e3f83ee1baa71ec3ff066938ee1dc83349c7319fc41e4e378e421baa71aca451c672014718ca13142138be2c48e2d88be14542464e2b8e2a166c714c84f1c4f33a42a24e258cfa073c39286bc9c471dfc70d4e218f52117c70fccd11105387604b834b1b360efc6d783229c3719b434f4e19863e1b5270bc323176e0c82473c8e7005d385622f85709837306c4274e13823a0402708c86b0819383e379884e9c1b32643234e0b82c6191c4618856987326bc1a68c389c1319344e9c9d513a5381e35b86dd085138162998d9a9c0720ac2b74e0190521b4a6ffc375081937f666689ca989321046244dfb8f52220a6fcc955060528f651e8df7947e282a6fac7ef0ee537ce04180fa9be321b44398375115937be1bd80f89bdb1e8c6f5c6730d99373e2d087151b9e379a6f4c2df0609379e28a85a10c8530be0478c2e9bc337841fd4de58772224a6c7c4551b1d377602d8ddc9bc70b7c1814de187721e844494ddf816234126d2c5a51b490e561c880830729377621585629bb706e45f04dd98eda0e9a6ebc5bb191537562cb884e9ba71a145b74d8990f236226e8c77d0d392fe65fc802e9b9f230c4274dcd88ea1cb42db84b49b9716dc4394dc98b2e2da26cfc5991b3d371e03583069b8b07943674dc38b2a370628a8642987b079441a86cf187a286a6dfc3bf19aa0c84521895b945a256a6deca4313d328b44f44dbb84be1de26dcc1b90606308c5f14db7948e30c42a24db58d0a1dca6d9c0b101f136c62cf836510a536be4db89d512bd36b6004800b0d1d36ae1ea8892934b26c451d8a1a918323044d24da98a56117c21d856d175615126d3c67d107936961b2816310a6191c461c8c31455333e6678d7a9b4706e41844da18372332a4d5c2bb0441232e04b81630ade26bc46589cb0c8d231e4d588c712a60c126cfc1630c8d36766668a269b37025c2b74ce7936e339c42a4d99919626bc2b74d8b9b160c12213c4270999365e175883c9b2b0aec3ff4d93887615126c8c52b0a89363e3d086cc9b1b0de46904d8b999a252a6c4c7a51105361e3d088829b0b32b434f4d83873e20f26c0c379067135fe3878cff17c535f61c1886e9af714ac2a3499399fe1a7a46bc0290982264c46b4d7997761a7a5bdc83516f621526bbc2030de135d610186ec92df1a3c41e48c9919225ba6b9c4cf0be535c63d986cc9adf058c1b083fc9adb14543fe4d6b8a2a201a6b4c6f7109d359e3d986ce9acb08441fb4d6388721a726b0c42f08ae123a6afc535116535762fa842b0ac9356e2978531171935663368785087a1a724abc957147e23f26abc32117ff2ffc4ad4d558cda1dfc384869c9aa7) (ReplayFast.packedGroup 6 0x3da80dcafb166221142b0495392a6241406a5019908a11242ae501783562e32021c537008615ba80ac4470ab9404e29880650a8d40464f588e8a01f13c42b6500d99a232ba805c6850de1402603480d8a00f1ca464f50058ce219bc45a50039f6e34e4800c52f0a6222d27f4c953120a30c44a8898d176201ac2cc801308763fa4686864109253ffe21586bc9ffb20fc33e8f7508f22f3a218c8e316fa239c45c8d3f1f6e10c27fdca41110d3fe600b821e9fb7173c7ed4ff78a562c427fac8c71af53fce47589d90d3d3fc617982f5001d3fbe0588fed8b7211d42be4feb88f600da7f4c43b0e2615144178be285170a2c148821c9fcf165c4298a29184e238c4738b7d1a7e3edc21888b90a62019469644318a5e10c42a24f5986463b6c7ac80a29fcb321c3214fe38b2e214a7f0c43b0d493f7e2db8f649fbb2cbc3d28b2c9fb71ce44364fb987163ee27ecc5cf1ec93f5e2db84b69fab14bc33c88ee9fa701ac77f8fd199120c127e7c52b0add3f3603683049f97004c1104fc98026124a7e3c67d0e3e1ae27e2c7890a261ff27b6c66d0f763db27e1c1b90d493f0627e8e669f7f09f40e94d2d9a5a214a7dec7bb11093eee3e386e89f7316ec4384fb78c0618045cc453f860e20bc29f86a09f6b14bc29888b29f6714542d186429a73166469c4fb18a7622e27d7c78d00522802234c41108d13eb638d8ade9bbb276c63f86a11bba0c1a7d5c6791f5314e44b84fa783c6077c5bf4fa59c862142287c5f90a1e190a7d1cc09193e14140a8863a9f431af435b827f03a53e7e15d83f69f3b02c419b4f9b844608840c181f09f3325fc4ba4f97857635ba7cac1e51acd3e4e15d88049f232d0428a8ae29f1f13fc2664f5b8b0214ac5218a47134e26cc7ad88ee9f1b32ec2a24cd999b2289a7c5c7a91936370a7c4c42b0352343a7c3c2071f0b00340ca8bce9f073e0c578858315b93e0e2c0858915ad3e0660088829eff3bfc4648a489efb1ccc35c4877871621da7bdc6730f6625c47bcca4111053dde281847c9eeb19f439086e89ee7111c2144f718cfa1ada7b7c2b110093db634f8b7d0f0a2e62479c071117623ca7b5c72710dd3da62e38f6786f621c27afc8410b8e3d7a7b2c72d10d93d6e4e9856d1eb6190a7b1c4411ec3001c4be4f5b883213a42a3854500ca121c26c8f5a9ebf0e2c438411b8272010c08d81009ebb0dec4374f5b888225d44bf88b30cee119a7acc8f911cd3d5e17982089eab25c45204f538c0210f42a24f518a6615ba7a7cf4f06c60d645354f4f94de0d745454f4d9e9a0d441ae8a889e9b29ac1a38a6c9e97094c3bb4f498ac610742be4f478c6a3d1631b80369e8713dc28084b49e83003c212857c9e7f097c7514f3d8a2614345cd4f3b812e15ca79cca790b4229c279bc14d022d3cd61b3801304453cce0a4817a9e630a8c15381a69e5f08043784f2d84be3b843ba4f2b9dc21dca794c7290dd13c9e3888e0a9e4b140427e84289e4705440604f218a02120a6b3c6731acd3c7e3d1875c9e3b19b434e4f1b8a2a004c2484f198a0a1fbc78bc0310c793c5634682ed10793c4e345883c9e23054405e4f0f905620b42b78daf06493c367868f0f0b42169c52d4f0f95ba16945294f0d964a29942d18ae69e17110c2574a37947628da784c15101853c0e34386e89d8f3b1c536834b14953b1e1b08349149d28ee51d8b030b26296a736c00d034636a6266877a9a2b1a2c654c68d001d31ce2b181330ab928fe05b83369477162c2d28a569473107c7774a23909200241778a22946f2c94586858d14c928d654a8a910b162a7a2b5c56b064909c635f8197832e09c2516c71710a128962f5860f04ea00b2511c07d03ab0c4c13e81d49443132c2f5844d0ab9287e42085c3143b1cb44394a1b83720c0a50cc4cb0851284e42085c3140b1ce443942758ee609d43bd427184e2074a4fdcc7307ed27560db8be093931bec73649c38d0e34524dec5831b5126ee37a8ca892cb0a5c781402992ca00a2003c965000d23564b288d4805f272401748d39392234a46eca0511b922f650288bc9177281445d4999940a266245cca2511712486512892091f3289447c48d1944a23424dbca3713f5265651b89c292e728dc4ca493b946e24ea478ca3711e124e651a8938924b28d449248f5946a23d2477ca2d11dd012e516804a92e328ec50d41939476064a4a0ca3b137923ae51f88ea91c328fc470491d947e26ea0a1c9710285241e4b889068837275420d491b93aa26da14aca13052921fe51c887e906b288c41a4911944220d2477ca1d106923ae50c883491d3287c41a441b92e6106a14ac9410529064e48e819291c3246c0c941439222050a025c8ef009500be475802e91bb23a4017402991c200a246dc8db005122f646e8028800f22f400348bb9176001a45cc8b9000d2f2e3468bca97b719b45ed4bd9868a2f621e5c7a907953a5e2c78e969b731c4c6dc4e658cd63992694c6f91a51381e3438e06974720fc5d14b61909a2d82741c66b1d05354e1ab8d5298cb0f946324c758ce631d2761c38d1d8d3a7e37a8e9e9d531cec7544e9985e63a6275dc38d1d7539c641f8e709d030dcc7404ddb8df6376a73fc8431cfd34763448d1c9a3f1a2468f4d018b163402758c7391d6139be1388ec29c4b21047374bd7908e3892132c26517ad))) (q (ReplayFast.packedGroup 6 0x16d42be51ef8a0a1dca8f6c13b110d47ae14d82d8a3d30dcc8f251e78b0a214a4b1c2a504110f364b183cca3c722748f151e5816231728f1c3db1125478614791e0a3a306348e851e1850e0fda8efc2e70a6225c28eec4e90a35476e44a8c8ea3b3161c6cd51d78576475628a8804a3a706d418151d183060c0a8e7c303239b09a41fb51cb83f61bba8e4d14b01e5471e39586eaa38b09741d351c3a11a00528e0c29f0ee9063e0c7892903dd46fe12e877aa37b0aa41f751bb84ba0f9c1d34d65877e0b7c1a08a431492253c4ad88c90606359419051b985be0d041de809f0645405e0da9016a36f055407951b58f4a39428d9c38d23631cbc43951af85460e9a463c06b0b0e231c69d51ad90e221b439d838e9fd301ac7f451ab81aa255c19251a98b9221b28d3c8a30e7e21d285fc1b90e2642fa8d2c2070de1468e3dc88e2a3430d1c16f8e8d10a1467e01e8100a33b0f1c0498322a33736742b84699922220d44b88c3112aa28a42a483070d3221528ccc66b134930fe61f8304a1eb173487a5197882613028cac9610649464e04f856ea32336747824e238e1a388a8c7c9eb145e2dca62dc8eb144d28b60f2835118b628b28c6c7a30ce630f28c5c7af1111462626c84db1b21461e1fc8123024235ea8c2c16107f1460e1598edb0ffd46060fc83d7067545fe0dd8302a2fb09743ba517b877e0c828bcc15f0c9945de38881b922eb35e442851738b6645c64528c80a2df263c4b6516d8cde19c44594fe983723fa418350bf88762f8c183882f217d45ae1c68870a2d30aec10e51679a4a00cc23f495392a60c1a700c1e51c01459622f8dec9b1714ac2c3806b1b16366a8b1c96b07ed36fe43d8dbea2c303ec07b814502f9457e2958d2f1bfa370a832c4b320ca12da8aec58102c6230469d515b887606e44ef515998fe0c0a8abc6d322ab02547d351538e8a21ca8a8c06d229f10f421a8b8c975716042958d9b175634e28a6c4fd0be5452e0a4817ca29316a42b04e1b8376386a8a3c795005945160f28675064a027445c514380561e728a0c571227f3914369513d997a124289dc1e5012e117c38380131d2626d44dc88c5120e258411080d707ea0c9a89cc73f096d44de230846316fd428e2958587214544d608685f2a267148c25a5131883a120a897c5230ccd44b61d38273076d44ae13983a6851b1ff460b885083170a340c5824ca253211c0e786b8a24f0aec38b8804a24b1c3433687a50d3a448e74d912193b62832711c66d2166388a88fc32322060ef4471511d8d3e446e4188302a233432c305903b144217ca88bc14902f1445626a843ea22710ec2969111a1661a72887c67105c223ba5c5c1b3171544361f680bc9c77076c71d4fbb8d0a3eea885c67105c225c2884c36f066930a61828c290a8d441e34391058d12003a881c323051e0c92880c1fd06f2090287fc05d05c60c1287ec42f1719409e4519026a1f71cf487cc01b09652e5e3398b96a1ef1c4442850f582ee03ea879c621196d43c63e386eaa1df15f42808cb6a1db169c2c88b0ca04316fc81050eb8a5a178a874c60b1635439e2cf806b1a662ee65dc8304a1cb16147e74e1f8f5e116c70f50e3831206fa870c8a51ebd437e06b90dd920e26e286dc8a51815436613c82d6a1af211486550d58a92434e61889109a570d5c69550d1892e433e20e844ca19b160c57450c5a18a2df2865c60b0ac143260918168a18f1c3471150c5a00a23aa6dcc66d1b71430e21184fb08f9430633384f70a4d42764f489b30b224272711c1b91c4542fe6148548a17b220c6c487a9166d42ee4ce8516a17318943108036a16f35546568d88a16b1fe410e50b3976223a2858c7b1110942be21b848ca15b233400b50ab8ce625c2854c0291341429e21e87891f8540d633e9034a14b17f42a250a380d61522850c5bd0c16406284fc589213b117c84dc6cd105e15b284cc72710e511a62d18468a07b0bcc81e5097856e201a730c9b3134e39847e750958892211435b503187b240c2849c78b0ffd424633b81df0d9d423e20f844c99571c8c655508d91a2236a845c16300e141ce839848ca113144c27087fca10f14b42a2508588ae41d2841c161024a191a840c05b0ac941fe1448220a0fb137c7e1507ba08a059a83cc5cf1409394e3de845d1ca632ba83bc4490ac541d629a856ca0e733344c350718e423aba502c83f140941be295856ca0db1cb464f506b9302119250ec5cf143937be05885bb1bdd41a620c8466a0cf192c28781591735419627a8528a0c70c8c55d50618b86406282fc7910d6d417628684c2a0b7065c3bc50598cd21b3a82bc2f51079415622a8ddea0a7140431d50518b1214546e081230c95413e28887810ff94136179904b8d1a20f2824c013091d40de3dc9036a08f05342f9416582ca411646e8918a087192c26d8646a0830814378503f811e035281ec1ff066940ee093804f010d40e64228b3288d3004c2488469092540de0dc87111ed940d63918c9ea06700542484f6f8f623dba284c50908b61242818c3d7006d32ae33e8caa9ed321047b4502f8cd61bec350502d8b4a34ca815c9d30c8d23d647a80a0a04716bc8115029807614dc2b75027907e1ccc60750258a12192a811c0b1066e341441c82f305ea157420e800ea0430dd44208870a03f112435d501d8162) (q (ReplayFast.packedGroup 6 0x3fe63368ff8a6df162481252118b0e48428e9c35523a5429e38690a68a1316242844fab90fa3eaa79ac71b1e6935c63398d70a677210c99d4bfd90862ff28b2c6ff22c934d63368d34a4e71f4c939536d8b0a35ea9b5c87b195d3f6e41f8fda9e5f1a247974dbb8d1a36ea9b4c7d9201546061b89180995721146554c07907e301a88ac41322293dce3408f728d571aac9565367896613d425b4d079a0e00da9b2c7e3179a324c376521b80a6486a9b1c07900b14d8657e92eb161d42068408306a6bf241c4d6535d86f641e29adc82911054d6690985708113211c00481cb01114d5e480893101ae336c10f53558682378a9a9c3bf03ca496a9a8c2f7107935460ad8d50a69f305c42b534d8b424b3267accf50ff94d2e17c883ca69316ec1c28872a68f004c1b082229bef145437f87a31bee459267accf5141d4c261789308a68b15cc6008886a6870ba4058836d06714d0600480869267004c4998dc6a67f0ba404492c90012258a99ec5a1109d4cee3998bfca67301ac1a28304a66b1cec422933497732ee4429533787020c4a99ac5c726670e344395331877e496a997c2f11c714cb60cf8206a65715ac6cd5329a32a27ba43bc8a310ed4c9e44c8f5ea64b0f9419b53238b163d42990c5c50ac14c7e12f87749daf309c4ed8ed6a63b2ee4428531b8012022a98cca29223b276c88e5317877a0fe2144c3f907fa0a2415f53158f9222746d553138d360c2276bced70a894c4616f8324a61f19c40c1869ea61b28243e2530b87b63462984c3e506694c1e3ff9243142d340e3e78d02a60b11d43948fbaa60710ac34e530192960c0a63dc32518f6087a640cf5f1902021a97fc00b010d4bf66058fb901754bee389801306c2058c15d85150c96273c4e88931131638c41118fc90d3635aa97cc1b9181a26c297bc43d1c514bd613583fca5e7138c26e864ca5e302dc02c52ef8cd61b3a976c37b017944261749108a5d716047e750f786c643da974c78b1a7d39361a483bf0cd61bec0f286cf13de27ac4b08a451c9a45ea973c1b923413bde3d28ef71d354b964d98a4319a94b8e7db88cea5c322b44364a39888e28e2701c45f1c054b7e44392dd828215ba96dc37b10e54936159924c9eaf0cdc7ab833aa5b3076c92d52d78e4221ba96ac19d074d4b4e1a5806b05be30fc9674c63999a307463141438786050a968c7191997004c1b08cca99e310ac67852cf877e2eba966c715109d2dc63928b709b0f30746c352cb983a2e14443882d175d4b26189804d01114b1e1af90e700d632e2962c42508fd4b0e2128482a58309ac1fb52bf867a08b419b52bd909e2eec35052bb81da0232854d0a90a314ae62c78e48a56f23247cb52b58a56392269ac70b1a694ace08a85f2a563145421d87fd22421a72957cdbd110927261a189c8a55b108422652ab92e225645d752a98a663d548fb52a780aa20f2952c3c50f622222951c82b11054a862f983a10ef14a7e02d8308a53b03ec07c804d01854a6e28c864aa53321240418560a52f12d489884b6a52b120c212929388461dca931c72524c54a463a0928f86f221ba7fcc77f0eb915ae419856a835b289c5c2882d064a027404b8321028220a451789eb118a1b3c22f8edb226e238c0d688cd1ff1258e19c8963066d4a169428312a51b0ebc945c3b100594a2642382ed0d064a1e18986b9250b04c45cf4a09917e2822941c8830ada13c42334b9d8d1a1d9413f8b9d1d454a0617b927f85f2003a93ec289216149ee3978c24a2af2fa4666909b0ada15cc3de882f0a6a14dc8ab509b97d2333484d527987060e1400e527785c62e3269dc5871a753cde0948f36a20b16447244d358efe34d27d8c8410b5a1572725c5391f6122de055910489df250443d85df21d6221c277813f007a0474725411f8bd2177c09f811f116d49d6296859b16f549ce395927183f61baa937c7e524db0f74449526b9132314a934c6810d06003a933cc0924cb054405d52638e561e7a930c523114e199a92fcb6d1776355292ec58100da495c65d8d7a9333130c4cc890ea3330b7c8cc525b85be0d0419052598a261804321525782c2180c32352558262021a929c7a315354946788833ca49f129c225524d85722e6a83ac41120e9400e03581632462485c06c9003119e0062925c39f0be549260988560a48f21ec44152458b8a03ca921c8c907f9490613c82d8a47f1e84378523d825e05ea91dc3c311112e2e21e8435171548d6335923713aa0a2c91d49d597c2275491a523b9f4e2df410e826b17310a2e0f1828b0d9d48e604a856ea46f06dc91ac1ad171948ce1b883cf1e0148c60d982e1060d48be04b80d2a45b1cfc8d4522b8b923d92914c7a11a8933a66748548a44f01ac61552258e8221d2810c8a52041488e34287dd22f9488627e84cca43f1f64449521d8e22215a90dc14b017948663958ca098571c4c21d8c2b217d485e0dd8308a42b117c76c5213811e0cf2908c0951f9d483e15a81b7043948360dc8c0ca41701ac184520981720cf28e0c209054e470285fc1b9217e20c45f152078f663942902c42f0cde1a8288ecc7f2239480e28384b099b7023c66d520183b609028ffc16301a547f67e68d3ea3f725ac77f51f5811e47d28fcc8410b7e225c43851f790f6221a8fac3b9066d47ce2e484b2a2031cbc88051f18162) (ReplayFast.packedGroup 6 0x144421c848c838324840e053cb80f601629e4c743104d4f1e1628822a78b19b45bd40b5816a003a9e1c0ab015e003c9e0c201006d4efe4b88ffa89e713cc29253bd8296053c1d353bb854a4e62053c0a7001d4ee641c8151276f054c19b53b584de0b529d9c2050dd54ec64b88a4111154ebe0a988370dd61ba49d6c50119254eae13e8f30a753221c0a08574973b132c0868115005a2e74007425384a600b29bed37d11254e9e4218aa0a74b0a040eb53a38e7e172425653a18b02190a9cfc34106aa29b29cec02b0c2d4e6e27d84230999494e37c86f515c9272633589c897b72a749298a9893931b3437d86f515010c6659e8bdb13920c626d0c4f30a51272641f8b33112a2d2c37a889915a6216c42e8859164e19ac4218aa110822bf441c888f111a272431a862d0c6e00dc58d852d1b420cdc2be8abb08aa0b7c9cd887d202340446f6539ba7322d128ffc59902c6230469c4da18a5a17dc047857b1b42299c2cc8d3926be2f0a6d0c52d0dea19ac41c8f9d15760b7c9cc8b450f461dfc43e92b1231a44445748a85085643e24e4c83f16662d2c37a8ad3164e210c550884115fa20e4587858120e62ba44e4808f02a23f3c4d889b5137226cc6138c7f118a241c4e792571786299c8ff8da1272b04b40be51ff86820d5455d8a85066a006c0fc8f43006d36868ff805b1dd603ec54280111b4147fe0a88b0f0b0214ac2a385492462485c2fb8601086a2c6c6d18d3f0c622a1445980370072030c8ccc1f906692f0e035835723fd272641f8b3310822bf45938b4b20e62ba42c0852b15a6210c5508839066e2aec1a089c923322d143d1887d17862c6c542863302fe3aec533809700d6058c6cd90dd01a505fe0be817f0256006c07b5199907e210457e884310720cdc55d883723324e5401b9399907220dc9cbc25d1d454e5655081491b16299c07a8ea32727095c9c8c131076d466627e8eee93930d0416f85810a5619ac8cc883512e24e34231846112aa26c41dd83bd1f9e239c04e88b910c706cc181431997b62c9c59e883f166619ac4218aa110822bf418c89c911261e8428287c90fae2d147a38037161e05440a486330a56160458d85f710fa26f45748863106a24444aa8c311a7235ec742901314ce016c0368b8b0b9e0c0c19f80f490c700dc0a6815110862a8441c82df1576218c19b938f86f20e9c0ce8208a707366c53349c990862a8441f8b33164e0f9455d884115fa27245a282df077219ac0a98e79006e139431a8631161e2c6c29585810bee21f441a9199137a2584230938315d14e362958581134a20d4231846112c2385a4e4cb2707ca2aec3e4815313923cde73c80369393210c550884115fa20fc59988370c6a18c427e8b0f16361dcc2fb877d137a272218ccbdb164e2cf45a58f3706322aec9c6883906f20f944498335066e1f7c0a892cea71b2cf45ed8b2716963cdc18c8abb07ca3cdc59e8bdb164e2d2c18c8abb27164e1c41c88930f421f7c43180370412053496a538b87d6286a9c3c63526ee224c9c2c7e11e8d0c6641f8b3310822bf44218aa106322c3c85acf4707ce286e3f088928633160429582df0dea19ac8398ae9270a118c23090b512a225744da93831b363f3c18c8a671d86286c54250b5a0e62ba42c0852b0dea19ac5d888c513d64e1c6cd8fcf14ce2edc76186cf150a0d0c0dc90b51bb54e1e2c089b11372309c4b093830772224c3d087e10fbe4bbc01b81370c662ecc58d85f720254e0e16f8e171c360d0c9c1538585be391c4d2856d0f4226d44dc889313d625841dc8e011c364e0e9c28a84a0e7160429586f508be10ec28a90731a5d3cde41f8b33167a2d2c37a8bdb164e19ac4218aa110822bf441c8b450f461dfc9c388930a0a1fac15182a71e6e2c3c431852b0b022aec723845f13932ba416f8d8b14ce3b0c4e48a849e6f18b458d938305be2aec19e83a7016e3cda9c1c87d0a5a17dc4748911176230c49c18d3914cd4e1e41f8b3316962d1459e8bdb164e210c550884115fa0f9455d9387161e4e2631a937ea70f0ee49c383d515a54e1e29582df0efe1e8c33592b115d24e1c53393831d8627645428bc311d54e1e1a0858105be025c0358163175e255c06953859d86299a5edd38117b54e0e8638d35150a3b0c5744c3f987e2eba9c0c62726ff054c9bec3e7006d2f6e4208afd0c462c3c2958897167a20fc599866b10862a8444987a10c4e18a430e92cf1636218c55d82df006e1f5c3f08b4b168a1bd43bf887d17b64444474897115d210d45d889eb13621b346ed92ef150a118c5db8ec30ade161c533486390822bf4587852b167a20fc599866b10720cd419e837910c621841bd8a85003a299c78886fb220a002c574848326f711442595379829e2f129bbc3ed26eb0fac01b5373885612ca9b8c01b04854b3e1538036a31b1c048c64fe986b63fa289dc591227544963bf9124a1cf0d7c8734f2786c63c9a7fec34b259d362e16f8d8a9cbf1c847fe4e0b8b4a382a70dc3451cbd28fe3c38e1a8fd30bd451f4127824e00b23f3c7e7006a1fa2958c70b25614b1e2cf92c6a17f1c4c85f4fe98e263fa2516c705145944ee1a4913a9cc3161c7304f7b90f23dea793c5a51e4d4ae638192b89aff166c6bf517786ba45da6c5c3451b153ff681a8ffc9473108451c4e6d907639b2705c3651c15)))) (q (q (ReplayFast.packedGroup 6 0x2a1c59f8b5128522af2a9bd51f16a554d64538822aa671a8495e89d9183a221ca77d4ef15fd54c65af8ae7161a1624592552f96a62d14a258b3c9aab2ccc5a58d55168954b654c8a9115364594546552b99d2213aa94c0f701f204ac04555278ce61b3aa92caf70ce62bd2a91cb4f16962d145428abb167a1e8c3398a2caa432cb45828b2b15be117c6b8551f90f22d12a8ccb4f2a3254765138c1d168a481c59e551b965a1ecc59555199e9e215aa8bcaa316a22a1c59a81b9257954465749511169554565998b3d150a2aec5508e6985be39a2a89c689107954465a98b0f168a2c9c59e92a322c9543e5a68b3928962d02735ce6b165a19cc59553518d064d42a86cb4115022cbc5a48a9d0cda45da656ccad0d39542e33692bcaa132d2c5a98b4f168a42dc5994af395e62bfc57b8af9216e2beaa83d5072a1229542c68af0aa1316042c38a5aaa0f2c0c576859914ad541616f8320aa070b7ca145501873a4532a7ed4fd153d53fe5a58ad3168a2ccc1ac925ea9fb2a2454e8a9b152e2d6c92f54fb8296014c06154f98c1e3892a7bc0fb1e0e0082a7ac1b906aa087aa79c6f725de306442854f18e6a4252a77c5970b0a2ca430c8b10a9db0d7c3818854a9d719f42be850125891ede3db86cea02319cc80841ad83ca28bc4f592ef09e2289c5c2882d035a0c941908edb08ca05045fc532b9362256499554e9a29a539e73385f2977315942ae805b0afe2ee2137c823103a0a5c137873705a953966c885450a5a2c02a71c5330b1615b2a70c2ed05de003aa4ac67d03ee5252a6fc67d0dd21bc43928206a9bb19f439281c5179d536e17782ed294933c6718898d0ffa33c424651c382c2058c8e154d9919e0052a6bc5df123a289aa6ac84901065072a69c5a1269e35aaa68c67d0e4a1baa7cfc3631f3d51d623a9474a99f349c25854cd81560162a65c6e90c6e3faaa21c67d288553260548396a7db211433e872327d9531e863877f224553160a682f129830e9c1398260a947299c5a58f1b164d3d1631a94c1111e22347a286370c6a530c10294c510760bcca5154c5840a0cf4904857b1e5d530e17a8037040a4f92a60cd45297f18d43f28f44a97b17dc69c54bb83f20cf2a5cc1b3116552de2b18c73010d52d62b280df0ab952be32b94aea9671cc42378b80a9630ddca5554af8ca61572a56c70f10ad50963f19424a9570fb4a54c0ad0675471e3e791c6a94f132c3b954a588f2003a904d20927ca51b488394a3a922003aa50c59f0b36294a904c3ed2411527e1788334a93b0ddc01080f2a9370f8401b549987c2525e1f1803696e319f45b854958e4a1bb295dc05902624aeaa49c3d907ae3faaa48c4790de1523e098808aa91b04c4046503fa07e0cf2a45cc09016e441aa44d3791a79521e2d584f71e154f5e14d8822a01314149eb415d82ba4022a42c7dd0fb600daa41c7d10fa600daa40c825103a09ec16a547f9242236aa3ec2e906d63a728eec48f23ba124aa3dc243048209dc16c4c7986ce004c42b8c7901a951e61b38013180951de37582051a0d51d639886eea8e713d423e54718b824fe42b0546f840a0fac19a546d8fc651ae3f280368cc7008407b80f10cc61742a34c7cd05922082a33c84527d951961c3817701e9518e64d8648a8c3067c0cc823ea8bf1bdc1a3885485af0a6416b51a38f76468a857d189215d466e2c2852b23365062a2ece7911261f5401b545b83fa0ce2a2cc2e926863e7474083b58c42324a1d9c3b5076600b2a2bce2528ab04c40165453821a00b2644c3f719120c0aa28c37b06f20072a27c8410e8a170c1bc8872a89b5134528834d149d51361b283531549445e88b8666a743170c39f8e869f1b17dc21d8f8d2741512e3d98e411acd3dde3758f770dd951263be8d6c84b7096c01b54479126054c31383dd006d505e3399416a88b1f9444954438e46341aa20c4bb173550fe140879ea87b0f94984833d06ee3c42a1dc89328730a8ca1bc505006d50d63e594338f9a00da990c079264150c6a188a7b0e0a2caaa18c6f70e2229f2a17cb330e222a12a16cb4b14ce2ba45698a850b9e4892a15cb33107e2d3a62dc52b18b6479aa14c70503ca2e2442854278e521f44a12c4730ddd508e58d91f716a5508633586f70d3936ce1bb8db2a83f183c016541d8b5e158aa0dc3650b26215a5b9c35916e550662c2884e9c2b163c70a541798b62dcaa0ac27d03ad504e1bb8f9ca8230d5c87f540f8d0e003aa06c631281718cc01b528591264b3c19e5129839e211c9429128a8132d341df8acea80f2fa45c293eb10620c9248ac8f112295016321908321514de619c86ed26f21baaa01c893259e396aa00c04d01754ffe1d48ad29cd30d0c37d866b037239a435053fd90761bb478193fb854e081a9fcc61100594fde2c48d2ea7eb0efc44453f3905a20ac70e53f196a64fbe43d8b1aa2eb1c248ba50938572424a9f6c4490d6e1af4639827f00594a8e4f58a4513da246c3d48589254634ba9f5c1e50e0e1b4a912c389114648929f4c45f0b2245947228572898f00342638260a7cf1cbc3754bfb8e622fea9f2c0b706794f8e0e28f30a7c30bdc00753df806200d423e93dd801602f29edc66b1a6d05e60958178a7b31c7c37553d785524f560a98036a6e31d0c9b853d380b2003a9e8c01b04754f3e3d687fea79b) (q (ReplayFast.packedGroup 6 0xdaae2c0372aef07e419a833d06ee55daae1c7e503f61bc22abc55708a153fe41c94feab7756eca9c55c1885618745aa8b4f109e56ee5148d5593b63552adbc2c70819569e27f8e66ab1f025c55d555f82de4982aaec57d2aa70134007425b8d1a096c3ba54c9867a0cd4a64800eaa8b0b141554ca98afa20f405b8ca8aa6b423c3a687c71b69548e5878b3d1a5e2ba252bca570b1e294aa8cc7d3059654d2a7fc205067950de5928a650b322bea5adcb5b16ca2a229b1c1b915413d2e16588229683182c228439d96662ba459e8b4f161e117ca268e82873350dc210839d0d660e6255fcabf0f521e9459b4abf96721ecc5a044979b862afa1ced43726c6054c210841d1e960e7421584970aae507c5b795b72a322dbc15482a50de20ee49469552892f50dc9b181531e960e7421586f308a61cfc3a2872d2b6e2f9401586172b160f845a98e6b092e279cacd5437a9fe50dc1ce8f4b08561144226941f0e8a1cb412b95bd2a46132494694992a29548e3bb82a90a0a569aa8cc3ab07dd50dea1b94ff8d665712a1bcf4b249e10ac379844d0e8a1cb4946943707ca5452a1bd5371cd60ee4aa2524f8e661cfc2264f4b9e96493c35984210731493e7a5936302a610ac92795b72a114d8e210953b16f2054ca1b524f9e96108420f839d249e507c990924f073a573c1ce924f1e96182c0a995bd001a002c379936305e255729b1c8ab2b860fba990c2570ef1493e7a595bd08a610842158153249e54ec5bc87cb006d493ea9b93209e970e74a9185572b8a3d2a831d363001d3d2e1ce95232b7a5464ae8941f0ab2493c21586f3089a12a439883ab0c16507c307958f251a53f4add868d107653fc7a583ef029e044c9e94f4b877253f401882a91e96003c0be85ef00b2023c0608eeb067e557c5138c1d170a2d4c443882d20c553fea0f95c1055217ac7a554fd969e53fca7e558f8c16183c2fa83e302fa563c5a78b2715a6369453355d18e6e1d0c22655cf8756507aa8cc39d2a46155ca8c86a92b9554661ce95230aae56f4a8c842b0e925424ae6c6852b974a0441e55c98d5220f2ae3cb3714fe540c55a5429957a2a8c16f9428aa330e74a9185572a3257163548398ab8700d4ab893d6aa330e74a91941f07560e742268729094a12a4ade9523283e1564307860b249e1bcc45593d7251a570463483b907c605f4ac78a372a32095c01b943509921ddaa8cd51916a5570663483e32af956fe5878aa11576386c53355bd87d256de1f38bf287330e6441e5523873a114422586b30d521c8c39e87352b6e3bf4306802d2a4656eea9d82570eea1de426487eeaa472dbca9155b9ab4a2c3aadbc45108961cd439e87230d6656dc1cc8e38ab6f0f94a9155a58a565692927c54f249d56d63bc8273005956ce306802cab632bf42958b0eab5f0dacac35165968a2ba45878b3d22ca2d2aad6c59f0b0a295aad5cced1b2156962c28e28ab470db4ac3559f96662c9c587858b2579560617495809d8f3d3c7638ad0a7af0aa49eb553f8cd21bc47355533964e162c587532187721bcc5998b4516a62d3ca84866d0e521d0c59e8a85289655841099532892f276caa1439d873a54fc24b86a92a764c8422381532b3d4c86a9f84970d5254ec1ce81532b3a4c84ab2c445001d4c86a9f95952641125eab28153092e5674a9f839d2b46110c00755a3a11e4c8680495a497e718c401b4497aaca054ca9f839d085600d415483d107ce0f84a9d92232b46569441b908f094e125c2529321251a1584a00807b17e618f488b95ab0e8a5452ad5c8a90e865452ad4c34d10a1569e39f872d0fdd56963bb83a50be5568e1548b79001d56866de9206aa7f0e74ad081532b3a5624a9f55a1806a399ca9f559f801e567601b84fd2565566e5a28abb167a3e545425599aac62b5c2c78aecab2f163c2c28ad6ab27564c57f5595883e112aac9caeb0b062c42ac8cb4715d62d345888b3f08be14ac33987a31c8d563e079832f01f5563645588230e8d55761f083e52aba562e30d8036aabb5574420883d0842003aaaed537077255f4aae800f088654c2ac4c41f001d561e174831298fb31f47e44bff968a2aec5508b0f167a299c3d98bff1c35561655e83471545560e22f8e64ab030da40ea555daaba2d4aabfc8a3181555f63158036aaf7125cabcc41d08f955de02980bcaaeb2d143d98b3caae72a7454b8a8d14d62a5454592fb149955c62528524aadf14ac723556d983a3334443882b164e21e45718b3727ee2c22a8bcb35168e19b4a8b51a58e5e4692581c595160555ae2f99569822a003aab3c1e5172d5596693953e96cb2d9455c834115a12d965ad8b64aac750642cd8ad8aac354dc5a98887148631c4aafc851169d216642c883caabb221c5218c71109e2d3aaadce6b2a89556652189dd2a87550c599555795fa3754593555595fa5064587554b95c6166c57b5501894a114a1ced50102a600dcaa5839d29d1554e73595370de654543a09545966655145a95551948631c4a9c53e995d22d1459e8b0f1696299c55d809727d1553e2bb847caa9b22b44385541aa822ccaaa5c68d2a75552617b82a52a8f09640d35545910e290c4ee95438d3a55065a2877f169554fe1ce85f2a24b2cc45418b43224a2b42a9ecf4d10ad54ee15482a10ee954e67a68850a8532a1c5a88aa306ba) (ReplayFast.packedGroup 6 0x17cc1d0839f0042411c21086f3190a114c455853d0c36186432b865d006e0aac0ed8205107a0e445b1855b01f6408ab00cab9077e2b42a8dc39f0742572494686f30856206c4068399190a2d4c5a795371156546cab0861b006e57460fc82aaab23166c56e554b95c62bdc5848b371b3a506259bcaf7166e2c24aa58ef18a5634ba070d28d01c12d8e5a98ef116c60d341a88a6e9de354dc4288a27183a2b4c407ccd515750386070844f083e411c37985f3021a1084950924f0e521cac1cc880f006e1f4c1d0839f004210ac0168453190a09e429e8823055655c432a81db040a186441e94fb0722156c07b8ef12047580455c4ef194ae58ac9b18b32901f3bc413c802c81c34a34227841f0be61084950924f2a6e10ac379880f01c2113c20f85f3208e1084950924f2a6e043400683990de61d345a99415169e564401b95710c7a0b2441187a1259e3e9419f823b003e114c64290232ac1564677882cf00593bc627b850510450386227841f0be6411c21092a1249e54dc21586f30c36186401b80e1101f110c3a18ef1190a5922070c44f083e108495095370be60434006800b07321bcc3a69591282a2d3c5a980e1190a5582070c2c90de607e415587a1101e3e9419f833b04763c4407080e50ccd55865a98b4f2a6e2d6c42895611f4a289cb1787b3183a564e5668cd515695646128802ca49f0e7cae44c83ab76220c5a18ae716762c34521867313d23312253d5932b21113eae88fc10be60e7c82392b319064a341cc95352c6a493c31880372c7a5724227883703421144215844d094e1d142b0925501ba5452227d5c92c6a216441e9637108209f4227874503b158f644a8e78a49f320cae88fc10be60e7ca9a963508561bcc92795c92ab158d6b1a88412a255566a9b8e6b16a62afcaac8882ab931accae4552faa6e54bab16caa31532512c54d524fa49e320e64195d1873258b4ae894fcac5b36ec2f89516aba355ac3b8c83b0be21dc2a7ed2a10be2545c93f83a704ae09740168131001e53f4ace551785ee58b2a7ec15100b153be31982f9022a46ecace4ef196a253bca8b4c83ac8a5744a7e963d251a3bc43798b532a6e10ac6419649aa362d3a641cfc1190617caa8dd6471452276c735951b26c61a82b23cf4f10a15916b1e94fd2c8508d60fa8335046a069ab21c42b2a1157e655f8882a9fb54d41cc95f9022653f4b218631006e1f5c12c81f305920aaab21d4fd2a6a58f4778928d07321d3425295f9021a10aca0687d704b23d2c1db82c5055607fca8a4f4b8fae22747a554fdaa6a58f4778928d07321d2431694fcabbf577c58654fd85ee57e40898631021a10ac01683ab2b8a53f2b20cab5077e2b32addcf4f1f4954d67e0956aa24b49fc41e4ef18732449477892232c8254d4add82f704be576601b8113074d54d6394872b2a6956eeb2095bb224a590491186850ea2129c00782f9022a4accace883d1a4e05442ad95d8ac834494359964105ee38e2b20d1250d6658a693f8e38a24b58f4b149124ac7f4d8ca8552e796862cb454d8a7f25ce2ad2b00cb0d153e2a0c573901b14ca0b7c0dc83430026025c63d5125ac7a4a34a748113022a58fc00791252b771cc42264ebd9b121e9475e550d8a02141437851258d120bdca74810d08561bcc01683ab04fa55045a9960104065434add9124ac7f18b4318957b006e1f94af253c185ee1a249e09546ac7b1acc35494e9022a58ee9f0883cac730b7c55b90c714d9463616f918c9c5b38b465e9164ac6f224c3188f310fd5404616f9010ac6b1c84396844ea6c74d8c542563385be388ab18cb4b0f4a2d4aa04d409156d58be56583bf15655826b04884e99070434641562d84be0e9ab15cb332a162d12b14c729089943b65a78b53167a2c3c5a28ae9109e19cc876561f9cd65504599869d13b628345428b3d16962d1456987a31d35546e5988a7b1592546cb0f5627806e551c79882991045589601b81ff2a8d588e52189e922c9551eaa38036ac432b842c78b06ac3f0d8c7d2561d9b76003ab0dc7732bba1fba78bc0351e2d586659e8b3316962a145698abb0f523932b09d6132c2f081419a5591ab222bfab0aca6b1b8a2a226fad5dd23de37d2b09c86706f6445a7c1c2e906de561c41e819b03a92c0e7c18ad916062bb2716cb3d161e2d2c5938e2d15d158460568036ab7356e457e4a7394ea5064539560f8026059ab06cfa70da557c65a88b47167e2a1c5758abd162219cc1a8858f08be57c442a40dd866a037419e50ed8f6630646624a5794ae43b42c98ad8ac17170494c5609944e3074aba8882ac0f140423f5605957e3e92b01cfa511060d645218ac3158231c4a0c405380a6003ab00c273034d57fe4c68fc89fef3fdc57f55fd810251c28f7c4c923dd57ee967833aabf317cc3188e66abef007c1c9823aabeb2c1c6cd8a5e84d7201413587fcabe729545398f97158156b6ad68b0d15f6161c53255adab5a2bb42c98a54abe328bc4f593eaabdf0e4407855ed88be4faaaf5caa71a5e2acaaf4c1ff067906f6a3f81bcabcf54ac0928e28abcb00dc797800eabc707ac04e9136abc314ac78255df9b162992aeec77305461de2aedc34706be293aaecc56110720162aebc1f3034d57565588a97068e0c12ae9cb0f15fa2a8462c8a66ab9f1a14778921f0c6622349b48775053e))) (q (q (ReplayFast.packedGroup 6 0x2c41e95dd16821cbc1958c8511592d8e28a8ae8865754dc43892fd065602ec1c2964a96831bccaac47e79c662742229c4530c3a022c77e84530c6255ec1cc822d0c3a320c04585f508561bcc4208d830fce1cb439795cf255a20f4aa082eb1e3a27844e98b408fcf320c2298d830116507c2ac860f0a9e08b41cc861d0bda17ac895883b26421f9c22192808fcf44ac17c82f11e121d2c642914b27d20e3407a44538116114c77e84531e2e022c641822d283e1f9c5b1885923492d8e045941f16c61f9a5a0cb2715d22c3c6e08b4a8fcf022c2f683991fd1114e3f38c83045a022c2f5842b0de62d043058421089e114caee872d2ab11f9e641822d011617ac35487210e721f9c78c8f170ee6360ca88844a9b07022c2f68399088e493a3f3c22d0e721c843548c83011617ac1cc860b0c1a186c30f844b2c3600dc39d87e69907022c11687330e7e114ca0f8741255a1c9c2f68399085621045b7912b05d654525b1c25717212bce1518551853e1bc2253cb4d15ca2be4afc859b19ed0e763188633288a00da116c22d01163bf4116951b011617d421586f30c3a18641ce84a715e62d3c5a995a516122c2c85b8b04894f022c1ce951b0c3208b46c18445169e1874a9b860d005a17b41cc86f3225632141d7962b05e22d6cb0284a6873b08b4045839d08a61d0c22786530ca2183401682c510461f4c2f68399085644ac1d794fa873b022c306802d1b06113c16286530ca2208c39b84450fa61e84a8d861d2a6e18642f683990de644ac64283af05e2320caf8422d9b06111c221951b08421074215822d0e8e1d44a8495c3281908b61cc808b0bda507c89582f105d6182c6c1951b0de608b43168c852ac222ac2a8422d8732022c2f6941f22560bc41758d83088e182c2ac860f0a9e110ca8d800b08561bcca988f0916c618c4a0695710fae3d2c162825122960aac0ed8ec70e5608b411780fb07393b1e01092e701e63b1cb228b4e96c7360c1cc808b0bda507c89582f10c16110ca8d86f32ab61cac6428b63169d556ea9890ecaa37360c0458b9104ae2f92a80d5b9169d502612b941e9b07022c1cc94091b061142a04c5ed249f507c7f4ce2d24fe44aa716c2f704aa0e9a6c1d2812b911ace3598aa08ab755042ad8b4a90bf18bcabe48598a0a1fb2227c61b01c3187c01b408baa02113c20f85f3021a411cae08421254203841cc842b0de632148a5808b0c6218b401b8d8310b21d143978b031c5921669278421083a10ac379885f16061d2c01087e5288a1bc4432886710b2081494e82dd05d655cc359cae915fa2a145998b271fd2299a045cc852a02113c20f85f32b82108495080e1073210ac379808b1b061acca8d87450e5e5024178837923315026a9b8b532a82556c2ad9408aa3710ac379845310bf1cb4b0f46b3aa6e108437986b30e421cec5b78b532a42546a045c41f208e00dc282862b234a5444045874508a5022e20f9047006e141431585f3021a4694a88914b08420034005842b0de65934b09883910be21844218337066a022c788820901f61cb4010551188421acc39d8b6f2c254696210841d001a110c4208b6f234a54422adcb4515d22bf4599855b164d584e210841d001a46945a995370de657e4a90ca4313d2566aa80c44f083e1084950839901c21874a9b86190be6570421586f3190a360ca8087450e761cbcaa08e6b094e57e452189dd13d21a74a905501883e411c30d80370c3a54dc2f9810d084210ac37987e72a02593441c885f108658d45a995f92c26546ab26d53716de20f4175964bac6a546c5a95635aa82290c4ee8f1d966658d478e8a9a8fcf108400686b30e422dbc3f3820b005a0944b24c2790555360e2108d82ac6b3c747e18a7eabc31f5c01b55c181c21ccc39f8453089e107c2f984211b060382ab7d63d006d360e4208d82990304c464054fb85e25452811c397066d36e65a18b3b15ce2bec58686730f6620322a8c421083a18ac31795710aa200da59bcad70b422bc2406c45f0b0655ba2adc66d0f4a4ac22a8c7d310460a64378439f966e2b8a188c851144e307443c8fa5110e1eccb1740e1889e107c21092a10be6411c20e86f301c218c43168037101a0c44ae084430e8e570c3a84311889e107c2f9810d08424a84070862d0c3a411c31880372ae2203420e800b073210ac3798f4b0fae452cb1a87290e5654c401086f103b60814a7d839f0ba2154441e884b062203cc5a7884f144e33345878afd1576578453345518ba22ccc010953105ba0bac04580f31d8e15445a18ae715f62a0c6dc8a9e8aa359145a2439f8e521cac010841f0be6108421586f30a7a0e7c946883d25ce0e442ad855101f63b1c8119645909e289c5c2963f160a2ac452e8a972c6f025c9885635901a1084b1a9636ac87289c6669522ac6f0e7c946884b107958d64068f4b22961f5c21084430e9a00b4161825105560e7c0ed822d045e07e441e94fb0ab603c41ce480d88421acc6c140e1889e107c21092a10be60384406810d2c8658ae21086f30d661c945b7802d251a2d4cb158a9f16862a0c55c8b491b1235941d58ad0ac5754dca9c8a27183a0eaca8dc8872b263624a04480d81c2113c20f8421254210ac3799559089e107c92785f281c3113c20f84212542411c2f9839901c2546c946872b0e521c7c40d880d083e) (ReplayFast.packedGroup 6 0x2a12aadc99d0a315566569955187662a82a8dc2130de6546caa5cc8515a5546e3f9951b15f954b69468aa0aa3719ac3a9928d2a362a82979ca3113a628a44ed81630b4a4bcc32684d92841547604780d294331a2c50c41e383c61efc977550195fa10f4a808f4d89c61a726e8c5bd1e990da6379842b1ba2022a109cb45167a5474116874d0de654b4542954b1cd60d9c1b187b310f2220ca258a43042627744f48c710d42566c5698a6708560da4a84c8492a11552e3d988791f4954b61168b32aa3706e41ae88511452276c350843522ee138451789eb118a0a2c51988c9144e307463f951b0f7a552c1e192c12a5a1e3441689ff1f9a237aaa5c35d11c627e43c6802322fe0b8c91a552da5821e344fc952d11c5546e0dc835d10a228a463f951b105a0c0aa96d1ed07f154763799537150a55d4550951b86ba3e92a88c97d087d52860dc854306115166a508a550b4e2b5a1b4c369150a555caaa836728b2299aa87c07d0ac954262e28b6aaa0702a400754298cea1b32819c8d1206538662c7845f1c32380a357c8bf13421aba945c05d1f4d493e1ae8367149941fe0f1907e8d5f123c24884d90a351a9e305960a86231ac4045422d845a1a9c357928d16de0c445a786f3190a2d4c5ad8851144e30747cacb4b167a2aec56987a927e93d2e3d48b4a95a30cf419a83731e210c4611686af0d4e1e4439b8c850de64a345b78ad11e960c445a94f4bac022d42568d4291e962b42539d28d0e6e29cc1dc83e507aa3592539c6310c662ae4340883b24d2045489583b7026a1ad626792b284ab1cd439b822d0d223e549458839108a1ad442395bd01161bcc318863304aa29cc01b8e7904b222741d38f37821a0eda539c6310c6629cc55cc89d1e6d29ce30e862d0c620edc0868131025a0e9c2f98261099e0a7c0058ab9067a023c5a78b0f2a6229cc5138ccd1f9e15cca7d8af4957317447848c831572406e539954b167a53ec92746638be210a400742558c3a18b42e88631090218cc8958525022a3b142f88429001e09540d383ab2c4a589c0ed83911e12198ca818ab9953e2ae4aef901aaa0729ccaa58a2f13d62cf433994fb0da54a2e946808b0d7e1cdc116827d251553f616f8a8d2bda29aa945c1d3032e56f40ca82f7074e04340898ec717e61f5c16582aa9f2b08b47ca8845251618749ce54fb95d2117c587524f945e27ac59e8a8515d22aec33993ea9f2b022c35f8f9504fa493a7cac27d2b65129e0cb877486233d3c1889641094d36ee0f28f9505be2ed48bd4d8385ee0e9c1558d82894f571c54d422d845a129c33f8dbaa49f507c77e4dbba3de36eca9d93d49b7747bcb0d84cb0bd653f25afc4cb08521dcc281961a8fdf36ec12f81a709921dd415387ee894f2d4c94684a694fb11b421444a7aa6e08b404586f314fa1cf492788370d021a0cafc8a4318e22d3c253884f16be15fca7595530ac5493e53e873d045a022c37995372bf2290c6388b4f109e129c2bf88450aba1afc0e6941e894f54dcafc8a4313d22afc92784a70c3254b46429602a4ff2d146f68b4a94fb08b455f95370de649fc53e883b0d0649a408a83a722560984afc829f148631c45a78fa52a720cfc19a549ba83e4a2ead98efc94ff1a040074a7d8de608b40458a7d0d7e065c93f827d03a60bdc1d3810d190a3b1a53ed53724fe2d3c41c95f9148631c44f48abf1f4a54e419f833503b6543cb16835d14fa2e5c53f527f957e54dc93f8b4e88d711ac007527f87723d2c44283cf2aa108b65a7822d0cfe1cd439b808b0de64a2c33f917d073e49fc0cb86bf108a526c30f862f2a6229cca6aca27199a56c4a91549b873e4bf68be8036a4ff2e443bc85f1006e054ca8b927f074d4bc642382eb1c714a2e42386bf03a24a2a8bec7cd22f942de5508f1da3422aea6dcc7cd27310e7e26487cb0ee508b65a995370e6a1cdc04586f3045a36e442392f12a6e0e7c5af8f1d16790e7e59e839f1e3a289cacc4db9845a54dc39a87370de636e442290b725e32cec5738b43161a1ecc7208deaa5cf291444150b781161bcca9b8db921da2d7e2bf8b5f1e9b182c2ae4f1d909e28bc51389eb183a33344418887195e1ecc5718b0914fe421422f8e97216e34ba6dccf1d1b7139262c18e489e3b29cc513839f167929ce4278a7310a2558c1ae8a8e873f307466688830f660e7a116d5370e6a1cdc04586f30c3218ac317822d05d63d34a6a8f0d2c122cec5418b432896079455c8f1d022a01f49784f4d8de61cd4a9b861925cd08b69738845045a2cec5418b432896076c0f28ab905e22dbc934949b27c908b659e92fd1e1a08b43d995bb1f4a47a47a652fd909e289c60e88830f662d12973cb4f249f2cdcb0451a58aba159404185d6a16f050441785372c19077e895941e835706ac17081df11c13fa613e802c966f2cdc2cb95909e975474b234f1d908e49a441e4f1983a200b26b2cb3d150a2d3c5698abb15420d8ca814ad196762a0c5a18ad1153e2ae46b292069d8f09f41db4e3386fe07526c1c113006d320e01095ee968329d45838b0915560794a9344538cd633121ccc7c916f10cae33986d2845b2b8c2d08b20811708b422986191dfa022a116c08b0bda0e64a0f822d08863fa2116c08b0a9e08b442084530c5e18b430c8c830bd610ac3798d8321a21134956885f0afa)) (q (ReplayFast.packedGroup 6 0x48ba746c0db1d1a204c9c9ce7928194a861f3929594fa003a8d2cb3d1de22bf289ac68b09964a82746d13501b61f24016810d0c62469406d86330c621f244478e8d23cb1dd441d83a6a34b4dfc449513581b61f2412b87750eee13249bf8770a22f02ac00750fd8016133a876c9eb1c621eb497782870ffd1a6e3c48d3f24620c1c7da869b0a91418e3fb8642971701945c54c6d98da481a80ec8331f993d2e3358be117161a7275ac8d512f933fe2d2859f15e1271e04780f8935f14a425748a9822a0be494a47478502507a06dc0db16a51a9e58f858b160d129659385a514cd08d601489c70c09036e64280da845b0d1c6a6421384be069a06dc0db045a2d3c3a38749094a22a45998b3d090a083c379866b16962b4c59387a90d4e2a841ac8b7329e628a45178a271462076c4ed8c7f1c6227ac60e890513a60da47e28883105a547c8bf8f9511120ee41e183c104262c3c2c589af102a023c471833b119a34fc1bb80192106058406c8a6684270bc41098f3f001e1a3412f82348d4f2c9c56986f30d4e213c42895a90afe16942c5833f157633fc53346a796961ea43538ad299ff2c3c041801b203922a61168b33045a036c3a48747169e1294454884b167a1bcc3358afd1696555c3d48a29145e289c4ed8c7f1c6227ac60e836911062d2c59387a91f8a2b4c550835929e619ac416951f1f9a45fc69f8cff161e222440a923b0782238a67fc1db0f52084c7ca888905e22dbc1dc868d17374f9400748a9967a1bcc5998b4b15a6555c3d486a7945e289c4f58c1d1d3e22240ed82eb07720efc55d836b0669129606d88a9045a2d3c3a387491736186430d861f094a2cf43798b4b15a62a8401b87a906b22dcc7d28a272a3e307412e8f9507c20bc4ae283a6894b16f430588490d4e432c2ae8085094a445a5cdc0db045a2d3c3a486f30c32186c30f8b3d1d6a2ccc3358afd161e50645148a2f144e276c63f89eb183a205467f882d16961ea45699501154200dc91d8359050645fc7e68b9a9d6b2d3c5998afd161e50645178a2713d630746668f9521ca0dac0478b4b1d3e00dc0ed83e1067533fe7a5888299ef01040384b5b8f6a2eda561cc7f26a9036e06d8b528c2f04cc30b49fd8d42308c9aa49f993b60da229fc9db18fe14fc4b848239b5a4d2a404c8791d6914be46793da81b72d3c37980db0e8614bc4048ae9161e163c87648098a5e036c3a186f32a6e18645749575164e220c2d08cf68d5f29f4831800f0f263b84265941f226914be5a7822d0a5e2cca298c849234914be4fe80db0e861bcc357928d0a5e290c638884f10a21684a988f0d067e2a541ac8347158e4794557452f8d5e4a344fe852f01b61d0c3798b3d164e19ac2d0884f145228bc51389db13d633341b4853113f220aca9188231e7e003c53e95171012044c6c7482393fa1abc59385a10de6213c5138ccd01b61d0c297928d167a19ac51489db06d228bc4f5853113f220aca91882d1462274c5c28c7f15420ee444487a1104633fc007862f2b3a0f841e88b5b15a622ac8bf8ac299ff1a3412f8bcb05ee1dd4264877d17c218bc0d48c932a8d2b0e1dc80390c5e18acace852507c24f5c55d877d1dc2496ca10930f023210e487e4823964e1d0c11685f5283e190c3c982cf0a0e208c1ff958c93f3220c44387a1077229f4007811505f23cfc8958f17283e5674642815127960eda298c4cb0a62043430785f28d5f27f4297822d01b61d0c379860b251a33fc30c86af148631c442788510afe163c52b855f152202041ac802d07562b0a357c7430c1633fc30c86f3167a27e4357884f1056590a4fcc58f0c322c3a357caa10c1618fc3f98883110e32bc3d087bf077227e42bf85a90b8232144278b0f14ce2b4c5148a2f144e117c74b835f078631fc4c68ccd0ada1abc02388e7210a032491888b899ff022c84791351dc127f606d874315d127e62ae855f106e20e47518c85272514be5a7822d01b64a3459e8b330ea61d0c10787f30de619ac5748afd19fe2a842cd843b1afe06ec0d9852f09c61e344fc89ff1f6a27f297ec3010a914a5603c94cca1ef4bbc14788849ab715342a2806d1ab533fe5748afd25fa166c67f4d8f8d1a0e7c94a49fdabce237a298c68b099610a46c78f2a8a5f2cf45748afd154219ac2cd843b1afe213c71481b3145228bc298852f11723ed46138ed7131a27f4466854d0f1a01ac87b53db802a124a13ac68b099609d297ecb3d15d24f6c57e52958d1a4bf287bc01509ba124a06dc0db169d418e53e800f0d16529a79fc11505f218ac1d3862f1d1b097401b4a7d8d1a0bdc79f48158f7a118c366425b83b60cd206dc22d01b62cca109c68b099629f206dc22d0e9a084c87b87f301b61e4c40988151dc2507c7468b3d0de60eb412d4e8d8b7a04b433340db967a1bcc10990f701b61fcc642825b950a096c29e928d2c8e3d3cadd8a29144e28cc3de87bf183a2324569888718fe276c335875307862df447889b7164e2a849b19177205e3a3427082e30f1a008c15a92171ade01c26e8c1250611096e4168a8515a64a3455093631d19036e045822d0e9a148c2de860b1ba2186c2af86190c3e20dc41c9433252a096c3b984af099617c400e80db20c5546e03c800ea1ef546c59e4e8d86c63a3487b556389d21b32ab0c27905a9546e1168b332a36) (ReplayFast.packedGroup 6 0x228439f852319f55a36417882916a62d2c7108ae8ad1711040488f60ad1314944124a1b87ba286a8d3c38b0b9e469ab43c3dd2d0b22543eb8892ad07173c00d87451e8618f40a881491d755a063d19650acff0d5c527567d871a3aaa479c34126aa0c140d988f2acf71d1494756798e7e173c743567793a6331ab3ac60d228d3bb62e585231dd959ce03686030a8d59c60368546acdf1e2c0dd8be089df14b427753d7905e4f5a0d6c6fb0359275637d89d497ff547c5ff51458cee451270cc7031c313e362c08f8c9def1dfc77b52a990f64aa297dc5a325f530fe16f8c3eab930024ae44c798b4e31e2a3cc71b28f153160a994c4a89721e4a2544538df2114aab3c7012acd560e3f99582a8af2f94a2b53e585ea4f92150c7d90c5a1a1490f86350c6e324c378803705424e6c3bd52358df648d234dc78b0d35400e1ab90029edb1ee47b652838b164a0a7c6c52b1f193bde43c8ef69fa70d5c7e949fb868227ea669c58919a553f641894fc9f07210c7c150af8b0642ba499c35b126546b641f91aca2bf16548af500d88c640327fac5811fe9572617a95c8a1db1bd48764dbb86aa36ea719c8431c6555de0189576ab571614ad54c798e3631e2a3cc5a728f1534e38a94d2a98b00c4a6254f7a0f253da5cec76b1739501e0f29406a4bb180c92e52598b024962b2ec6772cb9078e37d81e2ac4b0bccb12554785ee551a913c59d244d537600694dca90f11c4a4354ed8b4e53b2a4ed49d01e94f3638593cc978716645e153fd801a4ff29f9c58d27e52f9e4228be69de3160c77852a18fc24a82ac1c6c32b052dae4248b6a835719dc0d554578502515ab36c52d297935de3448d76acd71bdc42a53e38d064f8ab34c58924294e8e29193a29fd708147f54f2d8d1a3cb2b16c3f12c5955ee420957a96cb0bec5b24a57909a295aaa7c5012a9d4e8642093a0898f00d4263519789aa465ab33c41f09992f961408be4accb2e6469f8b7d2cba22cab31d08908815986036860326d93fd603686031fe94dd60ad9374acbf056c323565d8f5a079c367565b8f5a478436756598f562df2b2bc3c10f7e2222a19c7912865480e22a9202acab2a545268a89012e4baaafad5f51565594e2dd8872aca31dfc9584ef3904e3bcc2924bb5976a1b52b27c70715092a06b2787070dfe2a02b27cae50e0229c26afc5371abd593633f8e4ea513072c944564b913221ba61fc06b068a30fab22c5cd2c7d3ffe0e783832512091412082c9041931660358587134e253c62c8fff0611590e2e692daa0b719fc3c886b70d72565482d563f871a21d2b16d60306962932b15c8c50439589e74388951eba174ab0fc38520f13ffe0d48ffeac270e3483c4beb8df62faab06c8a50b9a0e2c43a4c439086310ab05c84306de21bab04c4550a0e12b2913c35b244d58161698243048a0654a0a520183524802b01c341068a2942b00cb3d0b76173c83955f9801a075aaf8cb0f15a657be8ae8a66abdb19ac21d95c0abbf1c1c53d55cf952e1dfc54d533f86de4cfaae4c0b712c5571e2e78f66ab83434c2a255bb968e1dfc74d912117c156e61a1835b149d27ee4fd925aa2df2d2c15d8b2714ce528c8b78d6eab5f251415e54ef96962ccc5748b0f2b3653baad2c55b16a5567e152820cab372d2c3d48b52ab3309c4533559185021afaac6c84306fe3962ac1cabf0f462d1aabdc60b0b7e157289ed13d0d9902261768088aae7554c0ea54ef8a5610ec2c184532b06279c3c5878929dd41ce5938b0f169641cc57455718b9a3d9aa87c195001d54261b788431e2a0ba47c1883d12c61a2caa954ef984e53bc6c85501801602eaa77d4ef0a9133b62c28ced26d953be0928234971701b45c554d59642058c53054cd839e56ba7a6c4df1e99529e01980310fd551761dc8f9ea7af19dc9bad1370ad93c7e3398f1ea03718a49ba4a73828e053c07c474d945e2dca1efc3dd07be00da138cafd161e34ec5504255969e1d3439b873501b61bcc31886330c5a0954138945d17724a3480d4271a7ae00da12ac0db0c3a18b439a8737062221141388a7304aa1e5c5e8941f18e6159404085d694e729cc06d545d81b6204c5398254a86719fc1cf42718c3a18b433f87c90f221dd451288450a6209c2a02c1d1283e14c29edc5ed22554f5e9eb88131cf14f5e12e87d707ce45f43b887768d5f50343eb83e70d5e53bc9c9c2f903bd1d363a68b4ea1fb3b841cf509f9092543a3a6cc850e993a3657e8585161d2ee61f2945c8e9b036c3a6939294770b7c5dc474da51a1d320efc5ed03bd1d3606d862d11363a3473587f30de61d345aa884f1452289c51889db18fe33344e98a3b090a1d0c7a78b45167a2ccc5698afd164e2a845879501150a58fc2958da3147e2fd42a1940494775354427474d81b6223c31686330c62204c045889b1d1a39ac3798a3b1452289c51889db18fe33344e9874d0e862d14242853d16663d3c3168ad3164e2a845878a8526c628fc2c591772b3e1e1483a843f12fa00a484183088e9b39ac06d86f30e9a54c487e8b45144e33345c28a2f13d62cf45698b2715d22a845878abb2a46427c22f91b9210a14dc3da8bb30da543f617895c522560e9c01b941f053e17cc87e943c863b1b4c18e88eaa7972b4c5938abb161e4f2c5334a3b8de6213c51d95310e865424b2353cb82c6))))) (q (q (q (ReplayFast.packedGroup 6 0x25d47b196630a26382450a4e038316086c4808afd164e160470187010dfe2a1457496132d6d380e593858112b61a44b5c8a8506aa5a2c7018abb2c020794b5dc09d2621380e4f489b305e20f941bd935d066e2ba40478e02ad1727a484885811202269c53395992ba601ac0b18bc30c021054686968aad732c9c2c089b3120214acb5b96132a455ade5938a6700d60d5c5e193cb011e0bc41f28379066d41663488f6321221b04557ca7126ba29b220ac461082a1b324bdc37926122dbc0ed905884372a84b5a8aaf164e062c57e897b0e0e14ac2c08c590d2226cc2c089a706aa253c480936114ce5664ae9809120ea01ac0b18601088203644ba821b11660b846e3497b964e14ac2c08c590d2221342c089b3134e14acacc95d327ee41d4300871d088225ec4f856b5ad522d2a93bd6a914c52abe5508b2715fa49dc295818b0b022abc62cc9b312b63162ae3c83f0e66417a557cafd0a56160493b8aaf031626cc4d3883f16964d8453395d3150a1ccc04a80910ada41d421584631f4e417ca975277ab8e062c55789e924ee20fc5a587332cf2416c57496b39bd62d12b00c9e92122256c0f291b90daa496c1dd9136aa0f04341d3527795fa541c93b96a9164549de4808b4b14ce58f40358357178618c49e5808f006e0f9487fc113271d2abe550927703162bf455790ff164d4b4e3348b6ea1ff16044d9895b0a5631665a995230ada4d74231846113362aea557cafd24ee062c39d89e91366253c4d3852b107e541cb008b2914b648e41ab92d31a7643fc6958c59155e17d441882e10d021a0c36686cf226e003c0ed82832b3a02cc6094d438cd2350ab00d5070e7626cc4d3883f16964d8453395d3011e025c2158abb20be304c0ed952ea4ef2bf40c592772b8f5aa454e5277a4ee4dd6b3e8895169549de480883f2a0e2d2c533889500d60d5c94893ca8fcf144c3f390429a87350c609512385761c041aa925d0b0214ac4d3894f136627a42b6909108c2448c5228a47149238c44e988c90ffe496493b92c125ea474c1e082e326e949de46f8d3f13fe22cc3c782e31ef5448e23185812476595c441913716fa20b480991d31f6d057e0af8646a127290c50789cf2126192a887c15b0c95437620886a0a12722241fa8804a0e70f8cace4f4b8b022f0c86e8fce85171ea4664878905760d5437a866b13ba24c44f486a1051626ec40a9091082210fc4ba88e311660f0c1718c889993448c6ed499b85be0efc1a08e168ec336b482b4261934e24044a7900283172a84130927703162c9c4568b0f167a2bf4569959b16662d2c5a9852b0b0219ac37a925d20e6391c849846308c2253c4d989e9221e4d8474f882d011e2edc0ed8abb05e2571cb3d833914ce4d8c19f8dc6831709842ec8b0f164e2cf457e8ad316662d2c29585810cd61bd483996b1168a5504b0087a313ea283c7e287ff0ffa0ae4159850d24ba391c46f802908c224fc4cd84c10ec209340c580010d9e33247a556b18c625ac2b00c9e9129e24044d389dd090a2ccc59e8b4b0dea19ac5938581168a550c8638ded08562a1480184550e8a299cb0090f8ad6318cc01b92a1a5420be408a91baad5b173c999c74526654a863f0825d25421a2cb49c4cb0ef549de130884d10722c3c5938b3d15fa2b4c18c942b2b362d2c29585810cd62d4c37a925d1c8e118c230910f105a424c4a789b313d24d8474f808f03b62edc55d8339067e0dec1bc8a6726c6371a849c66b0b0214ac37a8e4708c6273c5078a4324b2595c91d88e3212634fa887c6f50cd6220c52189dd134e443c477966f1ea649da9c6d39d0f3d1d761f387e12731098655096ad006a00ccb54826116a62cf457e8b330eba20b4a8f84c90f962f2c9c685f52b3a17cc007810d2be31a2c87e538d95a62c9c5a98b0f0fe657c4b498aba8ebb2b4c57e8b27161e49742958b3d0cd616045a984e5006a00cc2ec938d05e257c42fa86012b3a5ac4aba8b4511063dec5218a4105c20b8c4d989f30eb95ac626487cb1e262f2c00756ad95425aa478b863d029a05440a9938f0fe62c3c5a98b27167a2bf45698b330cd64e3455d882d2a3e5a4ca8b85f5208e132c007969585f244ac9c88058a71f0bc419b938f0679578e1a0895b136646e492d83232bc615b2b49c341077e160429589bd2d26273c52186432cbe595c44487bd11c6267428c918913462e14b4a80031c2d5a4e29589a712b626cc80991b924b615b40f59692abe32c9c58795f1137a0decb568ae8ad5f221c44183b90f4229f2b56c5cf0e7e21cab54d63d2819098658793a7063209845a984fd09ca20dc42685d92d5243f408696ab9dfa17cab54ce6b2a6e2c9c59e8afd15a650acaba8b450b02497429588831ef6290c52082e105c6269c4d989f31ea61d762b684611172265c46d84c10f0e1d72130c319107218f478b814d02a2054c77e83a7225617cc1db813100b209829c6cb0f164e2cf457e8ad315760efc1a082df27190986b5484cf001a0982b54c4cb04be003ab53c5cd25395a962e48a04ad47073c94496a1848a090414c820ca0bf19fc82f569f8e022a12b4ec9e727d55a6e52189b325d55936b269508ad330facb4256978dea3a6c4f28dc4ad2b2e1466691b924b615b4b49c1e9226d3a9e1c48ea6ad233004778568f8dfe3312897c5c9225d58161c4960499f7) (q (ReplayFast.packedGroup 6 0x239a081c2f107ca415c789929481932bf42c0818b00961e8457e852b107e2a84acd8b530e6655d433f95c70f221ae45bc87750896065c5b78abb2d060b7c70e8a6680972b4c5938aa103160acc064804b141e2bf408185430e3a117c54281e519e21b522a1c485107e150c37987071502589c5364543890a20fc5428abb23ae1b5c5a5410383160acc064804b15fa150c38e8315107e2a14574873902062d2c44a96790c830e3c437410386820b7c507896b1b2a0aec6a488050206231c10dc50d0a260d0415d8d4905be3fd41fb83bb11c6086c79e41038c06190497a81031e79150e0c582b30192012c4b585428e3b5a7cb5a46d78e66589a2a1ca8515762b8c5338f97169622543198bb885672a840648afd0096290c1598b532c9e2e52159cafd0192012c521818b082a290c5718b530a862a1438082b28a87220c444951f16962aec53383b90cfe1e44a19917d1e9600dc04790fe8567290c50789cf12d60acc2a185811486273c4b5923b24b2424c92e8a8514ce14349268d6e8a872a1c7cb8a6885671a440628aaf0a860d546ca82bb101248ec441965724b2201492e882d0a1a00bc47189ff0f1e086e8e98cd71c11040e1dd82b307f50326550818b0096290c57e80c90206121437f821b0dae24949ba92768daf1cec41f93750ba63c1c7438379156d086e20a883f16a62aec441932f2a3d040e57e804b12d6062c081817f04362494533421b8b02086c10786910dae299a081c0c90096290c4e7896b15fa062c08187e7124a058c1ab806b041e16042958691109a2a9c4d189ad199a241c7458bc3247203640478019119a234c47189f10e3a0acc1fd83b90782317c55e4aa7841e1a4436b4925812e3d2a36bcd3b0c02428c2c0816306ae01ac7a58091124a036475a86d71c8a41d2492c8ff11fa31fc66690751ec60b8418246d780323ad4466800508c219d449286d723c207b2081c18b0096290c5538ae28193062c39d8afd0096290c41f80c9090a34ac2e98c591d0e1cec2c0883f0206304a695c73b107e3164b3e889519e2304e22f8cc51de219a42c089b518262d2a678c9ed12363bc24bdc51512f531665ca8b52982714546784b958b024d6c95a40c983162bf402589cf141e290c0bf80c895c72aec9ae8ae8954f584c9fa8aea92f749344024415a7ea2d4a0bfd61315d10326107858101921f9c035835702c605fc4d189ad17d2241c4aa9059178603640488019119a22cc33b82e10d9e060c6e3417f8fce058c1ab806b041e1604348817f136a26e44f5890720b210523f3c83f14d220244448a61077e19fc5b78a4e82ff1604107852b0d22299c035835702c634ec85185f50c023a2c0bf89ed120a036483a8eb482ff058c1ab806b041e1604295883f0d22416475a844101b225f447f8c7f02fe1f9c178837916de19a436781db066a49a41f090728fcf2af491c9657117d1b164048b4482ff0b7c69540c98b0203240bf89b881931604064821b935a05fe48396b681931604064810393da2414b5b40c9ad5214ac2c0883f0d2241644bd8a6706ae058c8518b4b2d6e2aec745966311fa0b7c04b8975170a447a025cad313662bf4295818b107e086c3f98e0300962a54551858125d64fdc2b6808f151a115439c80c90e0229ac0bf9655115a59ea064c52b13662a549fb8a8d0fe627a44ad8691020629ac0648a4d26ba2a24b0a834903ca20c48bd40c993d2424415d8581136614ac2b6846108c64fdc9758931134e058c1b0809124721f9c7d38f63044203242a441038a5626cc54a93f7151a1ce42c0856d08aa4bac04789e9107e05fc6a1965480972c9c10d804b0dfe1c0457e8e031366256c48089a70a56062c348858102062a1c2b6846308c2266c5578c5900d60d5c0b184159a76428c06c86011d69040e57e852b136616044d3821b00961bfc37987f31c06062c41f8691082a0e34081854325d615b4047845508c205fc55382f118260cdc0fc81f507720f8c5b78e392ada1a0457189cb001e3dec92c80392b3a0b842fa8f630a8905fe1c6801b0b9e3aec25a817f006614a22a1caeb26ba2af2081c5810a560b7c1a081032c262baa20acafd0b02086c70187f3136614ac0c5883f2b1d040e4d9895b22f61b142b6404b964e2bf410d8e031366062c2ec85431de21a448918c590a5616044d3967313d24164498804b155e040c1aa82bb2122180420a8e09172a152282cc461285138264668d3f002e06d4111441593d2253c3488415088241644be82e323a600a2081c9e9155e424429589b30b02269c34885452026105470488bb02b623ec050856e809714ac2c089a72ce627a44ad869105be46e4360968b0c02012c2a480652c020b7c0818a86ad171a448918c590a5616044d389e90a8a404c20a90590a26422450a95e393a6190a891c9b30b02269c4f4890100d60d5c0b18d3b1786428c06c8601012210547788eb521223d8a62cca692246292a2a1c18b15fa14ac701858118b25a2a081c3bf2bc5012e4f486c10a5610542a184411ec625d404e804b1212040ab45c20f0b0227a44d98901134e20fc348968b00d60d5c0b18d3b2146036430084151de23ad600c8eb508815a2e2c089e91366256c2958a6925d615b4047846308c2266c5278d439a862dbaac7c8ad2a46299c9b0967b2b1d380e7018aa09e37117c78d4e099166) (ReplayFast.packedGroup 6 0x2cf45338ad31d561664819469b809603243a087b30b6e30946098eb10d360e34315862f006e36e41648c9326e1304e02580c90e821ecc2db8c251a56304c34dc69b164d3ace00780bb1d651a6e34d8afc8f672d4c94687b298db2cf45938a6715a62aec5a28163069631b24fec6f917c51ece75b861701921d04025884d13fa54dc3d9838d2ca64e9c57e8b3d1cd650ac5698abb15d255d45a286f9077e0b7c1a08d571ff614fc4b881e913b631fc0dd8fb51ab247f23d9c7b3167931b61df8c6c8f67007ca9b80c90e82012c5a287b314ce2a84569862b0c5e220c1ab8fd293fb1d04025884d20e64e9c315862f15fa2cf44fe838d209527f6a158ad315762ba401b866b0df210ec6dc82c9192608f40d489fca0e72bf402587411a56412e34d8b26a0070bdc8254ff583ae5a8234dca6715421a6c5694eb780963ac61bc8d4d10bd185e5a9804b01921d0441f8d2b0c2e3adc2db8c6b1d623bfca9b862b0c5e3fd47ffceab2c5e221a7fac33f164e1d047ff801120e6400c55d83bf1fea1664533507395a640ce521890115760efc7fa8a671542058c03580d8a0072b042cc8a509fff2b4c7e9ca4315760efc7e98ff594aa2f645474fd392b6253c5338aa1006e0b7c92d82c91b8e076c0d4823e9dff20fcae38e39088a4a0275bcb3d009603243a0883f1a56185c00f8fff164e3e447a595371d6e290c5208a471492274c4648efe9f233e4456b859914a53e462ca85a314a93bfe4ad8eff164d3ade064804b1d6e3d2e33f879122fa217a77fcae9168a2b4c55d83bf1e96295477f8a8e9e9758b41df867323be299c550816305be496c8128fd5233a2eca79ec16314cd3adea9b8eab9012564a722cbd10d6d34ae1c696528c2f20fc178837916de35343408683001e045405b87e900b20f8c30b959c999f14a425a4b2d90864d22591c73b07065a8a444cb1d16462b7469a8b208c070de48a940c98096180c45688890b7616dc5a995a5107e2cb4064928d071e21bc3798ad316c72d145508b3d150a36ec55d40c98c06012c44485b72b4a2cb42dd857f115a3aac1c18b2715fa2b4c5a98f951576291c4e98a451c62290c4ad8abf16c6495c72283bf0c022cf45a58ae91542299c66b86ff0192024c4bd4b6396a63e5452389d30c862d8c5a54b2d85e2012c44485bb115a180c41f8b6f0d021a0c0078115016e016456a896306de333c099808c95ab0de475548898c062b5459687e70c062cb4ad2848515fa2c9c56a88ad041e1d14761886d274e2d4c4448b3315a6299c130ca430b320982596cad50c0622b441f886d0de61cec5a9952111112b5630188ad00960bc46468f3d15fa569475b8aaf0c5652645968b3f15aa2cd45a68a87168e34ac5514b2d957e2cb47a0cb4515422b4c5a594c715093ade1bc8eb69e7b20fc4368b6f0e721a0434194eb1d6b02dc0074e4d82c63262722cb2129aa3e443254e1d877e350a704c5992005380e59f8ad5166a2d345438b472b061bd4a6395bb154606a499f4df59e82068419e4d6f896610849bd4b2d96562b2458e8b2f152e2cb453d8a5d10121c045218d6f1202076c9098bc29adf2caca258b2c9a9b0bc41f091989a8756846b84d3b86820d245354d2bab06531a678d5cf1539335e1a08d4c999f4acc31584ce9933192c64c88089973045455780b715012226444962f11122024b204c59839a1ae2301d28d0c062bf2540d48d00b11fbe14e82428daf0a041db46039502012c3018b3315a62cf45508b4b0e3a2a14acd8cc90efa1b5c345868d18b11b5e178804b0dae31643f78c9184fa076262cc00f10be0f8479f4aaf85e20dec7ce862b2931180e540804b155e2c9c4568b3315a62cf45508b531696299c33586f52b3601ac1ab859902c6180c5748eb706f21a6e55d82df077e3f4a301c43b0a2a4ac464886032126269c4a78cb90d35304e1788b6f06f23c4c346800f0fd202dc1f1862b172b324c19c4aaf841e03141c688ad16662b4c59e8aa116a62d2c75b866b0dea566c5748b270876165428a92b10f121e2c84989dd134e262c5f18493036600549718d5a95032bf441f88ad009619fc5b78e3905f20bdc569800f167a2c9c5a98b4b0996566c4a885f50c562abcb0d8f951fb659f43be8a4515022a147188d94955f2a8456991ad14ce15fc2db806b02c62ba428a8c91085615dc21449518cfe37d44a885f2954f10340bdc12d02f528268698d3893e313242f9404b990a012a4a8c10d228d24961c590788fcf2d4caba87e691a7225473f48c795a62d1455d8a850f465a5a444cabf111121fe2958cce8fcf2cf45698b3316a62a147268aba8f872f941cf441595a6105455d471dac322d4a36bc4cb1be9150e5a58ae91bee2d12159c02b0f35012e946804a83171afc04586b88097012c58741038dfe4752064c8790ce61bfc729404b967a2c9c569818b00962bf408180c88437190c275817f94121f0a081d6b5154222042c087a10a5620fc2ec87a30f5a1eac5a2867f02062aec16f817f12b626cc8dc88bf10fe23bc36393d7013a15c20bfcaa1107e2d1433f810315762494533896b139e0acc0bf871d150a16048af821b0c8505fe492817e856725ac550892514ce0d0416f817f0e3a2a1415d81e51a922df47db91d3036a58ac4a8417f939e083c0bf86ff0a2a117c2c08ef10c9626d40ad898d2066))) (q (q (ReplayFast.packedGroup 6 0x2d2c5698abb15423aac542959b1a760b7c4ae870103ca27ac36788291aad1996025808d1c061c744a885c900360e3453983ef006a1992701c04b0e3a0f841f1958a99932cf45998b4b15a62a846648a8497ff547c5698aa119ca2afe16f8f548ccb17243a2801b2c8a0e3494b866525391c7638e8abf12a32d4c55d8ad3077e2ffa38ecabf12a2023438e804b0b924cca55fc951009602342e48603089e49dc95a8e03157e4ad402585c90c063d067a08b32a56b0bc412e8f13074e0454801800ea4ef0bc41bd8337207a02a40078f1315032ccc5a98abf1e812546025808d0b921ce493b8951003a21b495a80350cb64a5a4a8d2770096023439c85c90c064ad401880c112a24ce417c811515014ce69348031006a4ce400781f3038a551a99cc44525771adc819879aa3b314ac8ec495184ba4aec4a892e39962003a4a8c67f099611145af967512a14aee17b93e314f94ad6227804aa5630acc36b52778096023439c92770c3e113c01a92b52562002c17c811522560e9c92cd5b3099e4962958d26925c60bdc12c83a72562043436b86b8a56b00d433f825d256a0a9c95d92e319630be465852e3aaca3e8295ac25d0cfe3a8c17c92b4a5770bdc9589546a56b097433f8a7d0ef656247d052b1832e4a56a838ec6a4ef4d7439c804b0b92006cb22838d24ee00c432e929ca4ef51ec10681c52482091291dcd0924762b7a92cc3a10be50236642808ca4a722843a096052c8a007a046d28d011920365878afd167a2d4c5749575101948eeaef8b2aa427002c35a4f67867a190690d83a6811b3d9c3208261009602343208f67114255c48cc51fda2861b5a8cccb0f15fa2ccc5748aa1150a299c29592269ecf023402588a10e82591400f861b0c3e00dc1648f67070621d41218655054e20927b3c08d0096228494887412c8a186c30f8037003e19047b382c90c3e186c3a088a110da19544128827259e3f4c11f82f727493f4e018803505464b3c1d3823f021a3b1a7b3c3b915762ffe5878afd154230fc5334641809602347b38bff1fa64a343205123853620927e9c04b1fa6023282dc00d1f412ffe046804b1ece187c30d88a10e66591400f8b23006e416c5ff8aff16222af45518d8b14d12ffe5698abb077e2ffa82dc7910cfe45f2320c733114219027e9c733114217344364f67811a1ccc02588a115aa582c436905b0c36193c8cc8b6e9c3b0e2c0bb96a6811b32140464659914a436c1e783750cb21034a4f8299006d0236025863f0bb23f4c02591232b66194c30685eb0bda193c0468e1d065f19fc12b91470ef102361788f67191a21c4895808d065e016453f51d58b9a45ac3a5886ca247448c025863f0bb23f4a89dc94b26a9448e89d91d522464fa28ead32f00960bc430d883d23331a0426792b314fd44ee02585cd224627f40108e1d0b9a3d9c1bd865d01f202a453f51239c72400c4a882f921ff132c00750d385be4ce2849d033005938765878b3d16a62d2c5748ad3168a387455d507389925262825d28d0dad350e37f8d429c3b117c37f8e1c94ff4d4453f8b6ea0671af413f86b69fa73f4c57e4ce5957e33927e9cb3d1666494ca778b3c9e97400cb144eff961e2cf45748a67150a44ec55d49fd871a3c1a025c04b0c5a27f275bcb33167a231c5a54aa785960f5c5534eb180561e7a738c86d081221ca726cb3d150a2aec0f2952e99730be408a92ba98272a8455d82df15422aec5338b95868a371a59fc38911461d044374aaf8b6e454a4fecc8501911f9e058837b172a3e72359c2c903f2090a34dcb3d166619ac4fe419b8e8234aa064c0c903361acc9d38843107e1a6c5a987e70ea61fcc569939f18251a6e359883f108620e4064869b0e7e012c2db819b155e007459f885f07c232e4738846d096a141c5a98afd167a2c9c5698b4514ce16647264e71a6f6003c2bd95e8967f2d8c42f46b3a51a1acc34d80c9009616dc39f887303360e3c59f87e70e7e18ac7389351001e1a042228fa09ce30be408a80ab00b201d45e88efd1d8e4acc7338e709d572cf45508ad3150a4d4c55d4df5a4d258ea59fc04b0d3616dc064873f10e61acc0cd838f067e1fcc77f90031bea003c17c8115015620f42be80590cd2115402d8eab167e2a1c5518abd166a06e45f54eab8ea6304a6fac68b0996217c3e691be98272bf459e8aa115a62a1455d951516660b7c0f2843d22f625644ed8c7f1bb63f348e98fae8d67012c34d85b701921cfc43982f116de0dbca2886b3182635bc4118471293215ec6fa4c1385e23aaa359c2f10096400c7898c128d37066c34d8843107e098434d883f1086066c0258aaf0d652d8e1f08db88f67209c40e829d05a91a6e9468b5303361a6c3d98b6316de066c178804b0d663aae3408683182732e40074b6383361a6c0258aaf0f672cf45698a8515d21c1c5b1469b833603240258f4b0d361ace57e8a670d662a845998a8515d220cc913469b8192012c7a5819b155e098230bc0ab0af9098657e8b3315d210eca8a419b96a6012c06487b3090a083c426869b03364e9c75895370c5e185c5938afd167a50ac5338ad304c23aaa30bc7410b6e30941c6801b272a3aec07d80ab291d066e34d8617009603243a087b30b6e3094695860310e6208c19f9537164e18ac3178eb305ee00dc0f9883d0592066c11f801115fa) (ReplayFast.packedGroup 6 0x2ff4437886d0716441c35a857919711ad631e8f170ba6081ca13465987fe012c07086850d121a1c41d9107022a3cfc01a85779dfa1ad2071c67d106e11d42db8d6f0afa21cc071801c87ff3214025832d0e4e038441b86551142186c89183ff006e32c414b8d1087ff012c88380e0865b012c07086850d121a1c41d832d07fe0f3c1ba9617001e0454a6043ff8cb2012c070867d0d0a4ce4196804b01c21a143448687106e0ffc3158c910aee39c21ffc659065a012c07086850d121a1c41d88370c7a3c5c00785010a0a045437794c1040e0ffc6294659865a012c070883b106e186430d88a50cb2314c4a8872d004238740609107022a01641d4948c865b0cb46b980e100961a14396867d2b4943fe4ad8cd69e7f0fbca604d738096038434286871076186c6b99107022a00dc1f08cb1225649626b9c04b065a1cbc02580e10cfa1a14a14432d81c220dc4a8832d0a0218f42bb92e0865b254402580e10d0a1a24343883b106e324401a8505001e1bbc08a94c107de0cb4456886e9923324464993530ddd324664880370dde003c14f8cb09923216415192e292a3012c07088370c9e186c34286890d0e218635a800e8ab700c492544159a3a00da070cc85009603843938237082a003468e80370c3e044c0a995170ab51f4e9ed92e48ab73bf46b94415809603843938237178e10543e394d5005a04342ad861f2a751b7656983bf1575156e9ad90ff006d105602580e1178e156c30f811325da003c20a84232a41105602580e10ab653143938bc70dd21bb43d081db16a61054521895b1576198e550933115a5156e3938bc7046e4d6c2ad800f006e523c658455b8e4e08dc5b1800b006e107479f92730fa6543c45093fd23fa207a11bc5010a0a1ba2070d37100962f1c07082f72a2620fc11b872f10c2156c08981532772545ca14455b80964dc45e380e105ee544c41f82370e5e32449e0423785ee08dc018811302a6545c3f68d82846f0bdc9ad80372782096494a40e180962f1c9b882370e4203842ad8663006e044c976800f0996411c9c6877301161b7450c455b81c2012c9cf823681c3012c11b872126e2156c0708663a87e488a2adc61f009608dc390872f26e200dc2ad86df28522dbc43083e1293d156e11b804b0e421e64045872f26e22bcc4a88cb10cc6156a9a4c5f1085125469a993488ab7531c1d34237a6e2012c4a888ad0ab620fc41e82f9001e3cfc317823708de111450c8f369e7f18f4a528b628ab725449b8804b0ab655b431e8b6326b63cfca52556d8ab625445e381132a774bb400784cb2a433bf482352ed82a2054cb4a455b92a24dc40258f370ab600c478b948f26b632c4a52455b80964dc401b811302a62d4c2ad924ba50253022adc46f0ab525460258bc726e2186430f8b6326b6038487f948f249632c441f8a7f001e10747d089510b9a27f287fc7dd04ba1dec65890fea497012c9b8861f26b6186401b948f1962492ca1482f116de585c97694feaa1f0a7414c86ea8cab195432d886ca91f0a7c15186eaa497012c30f9371006e4d6c5b18bc703f64f9c1518cb1001e11bc211948f1072492c327c64f0ca621b2a47d415291d4dc602585050a021ba43978f752a1a54849b8950eaa43012c28085051eea1ba427e8eef0c3600d40198799011613140078efd2b39543e1019428aa0f583445285c9096a3a9c00e54ef93ba1a8c18088eea9ab095c3c98774a98f0bc4a14548f853a3f4c11e838d003d512e41f90329fbb3f7459a542996a62aec56983bf1c054ff641f8fa0a7b72bf49ebcb270b022c3a9cfc72126714dd61c58a1ca6e313243ed8bca87a30f4c1e88036a6b72d8c6498bc50dd54d4e15487eca6930a94378533f9666152421d8ae8a5cb2c3c5698abb25ca15b299cc72d2b49131623b84c4978f0bac5e352b596662d2c55d8a852c662a824fdc2bb13f548ee54b82df156146f691180369e6f1bb437482a70fd9360e3758201033a57626a6c3791e01334666893f496c71bb496786e88e3b4a341c74237907e012c390886f180e19f42e983852cfa3d7411b800d1f421c7441e42378cfa11f411b8bce89ff13fc27d86e8901b1bac28186ec8e3b112cabc93fc846f543c376404b846e18740254261ac5a59fa11bc04b0c3232146c1883f108620e4025871d1142186c30f880d04c2172439f852310ea4a5c8918237071e03bc89793db2b6508de99c823684c320346c1883f10860984406804b0e3a360c4218a8112a12036025861b0e3a228440685c90e7e148c43a9451252d20366c1804b0c36187c5ff871d107e113c91d8b631cd620325ffcd4d006d2a0645087412c891c766c1883f1086012c57e861b0c3e00dc38e8a8117fe35361bc8d4c8e3b20fc30f861b006e210c41c88371e6e097438e83a7021a17b42f886d725692ffe5a98abb1cd62c3c2958bfe9e6f0f8441c939904ba4b3c658833d066a0dec788471da87e1c726c1c04b0c320232413cee10eed199617b8d83074e09e479b408d990a012c04685c90cca228463b42378e7e08dc8fe8826a24746f489183eea6731cfc11b80370f9a209295ad2b3226a587293bc6730ebd3bde3808d9499cb54dc59e8b5316962b4c5428abb168a33946de95669c072d4c5998b4b15a62a1477b8b448e3b54ec30f83ee8ccb4a34701871d0772199469dcb3d16a6)) (q (ReplayFast.packedGroup 6 0x18ccab78dad1fa6210413086310c663d9c50291f919722f1c511940e9973150c79186330c620f7465c82f9022a00dc02c83e700f644b265cc84104c228142bf83dd281a1f941f39445001e2194781845519713f4e42088710aba223c0ef82f905d652da7b3c72f236221bc446803703f64f9c37786872a9d3ade5e38a23220d36b68fc854304c20f7442085c7236231cc319802122964a72502c2f72a251a3e0be929c8a8709844208dd3108209843b0854306f60de41b7868f0cfa415c7e9800e8d1f150c347884110474ab45b7468f84c221041f282f10d1e21a43188633104600da347c1df0ab9150e42082610a861a3a411c3eb2889150e13085c720e2150a3b0c2f32a251a3e1f28b6f05e21a2419b946f243653022a1c2611082171c84c88730f32022c2ae830b87ca29fa130c62d04c20c2c44a88970a861d84b58868e8ec3170c5028739089251449b3916e8d1f09842a1884110460dec3b0844307ca2dbc178868f034a06847b34823861622543cc82610a86170c4208873011615744478a7e8ec3210413087610a86170c41194b694ff0bc40ef4543ad620c2c44b8b27112a2d2c5748b3d0dfe2c3c1ee8ad304c22d148b285430f4627a4aa08a0f14fe475c542837912f5330e1aa8a4a977b0bcc5de4a7f84c221042e3837b10e60c442b1807914fd25ee3188633111e00dc0fc833b066a0bd4788482384c22104174836f107a36b441181a112f607e4a06497b9e22258a411c36f05d22fc4886833484c318b418596b1112a225c1ee897b24a2170c5878b4b167a2d143d1867315762c9c56988412a82208c5998eb70dea3ccc9998aa104c252dc533842b0b1a550c73289d913c211842318be9170a241497791b9279601745d9497b8616225c593889516962ba428a8b3d0dfe2c3c2c4845f15760f7456991650a862d144f689ef13d255043c087830ce61e8c48289d312c2283c661913d23ae2a848e18a85068246e4326936f266a4f2c092897aa4a31ce4318916e998721041758747107a18cc93480c1198505f60be812b025e15825b5c67f28cd1fbe01b92cf0fdd1d1e2e392990e8e171c420838516d6022c439516f8b861124a3392c30a5212b2799c5c318d53adeaa08e6b1d6d39de6fe864a93cb21044f24c8190823202185d6b1061534561648036861718c418549e58b8e45aa4d7c9e523ad0c2ea05861d1cf20c2a3f5c6ab01150c2e73b83dd0f4218b418585c70fd601e4420887101d2322c436916b135e20f468a8fdb2a82332268ac4810e960c442ae85eb1ee64f824d7d2c324d21e644d7874a8fd7210443685630fd648f2185c2a3055221046588d15107a3ccc2e18c0310da21c43cc808b296e0c2c2b14f339082345441e82f11e653f4e420844727fa21aca5b4f338c5a4fa2708d415047d345601882a9259e0a8c658862d108220ec9288d15190200c415492cf054632c4934879907ba18b441d92511a2a210400f81df251a0a741548fd324aa022c2b24d15a5860074934879927d2170c66789af811626ba640c5c30e8a21b23f5c84110da0c442b143dd8c6222641ee926f28150f7631887eb0c66226401b83dd287632c2601c8410e72300a3f5c6311a2a49c430e916f0c664c9c44c92950fd60f747998893003a18b414e92c327d2170c6678c811c211fae44c87eb1b55345668a9271908220f417b927110824d2a708ce11062248f63cc808a9c2321042b28563247a3842938c6310c664c9c44c929524e2286c01b52e3a496117c4178e929e3716343808f1aa52b18cc44c83db06ea18b44498f112bf53cce1c4889907ba0b1c206812d1e6549c68b79327001e18b49f493271082110c2e1958d296d45be319863122dd49661ed83751ead492e22f81e5069e025c99493eaa2df5a1c01b51238fba49c277ec47d16c535f64218d7c9ce3112c9fe4cb3908632ca5f9c1fd06f24de474e46598efa1adcaa043ff8fba1dea196c0e10c6603840258659065a0ffc77e8bf3001618c47384efd87ca1a24101946d26121bac433889297e7038432c83ff07ca0bc40258bf30c6200dca37886728892fce32c83ff01c2012c31880370fca003c10286870dd51966070804b11320f54a228bf287ff0384025832d0c5a18c432c872d1e5e3bf41ff4f3f95a62a145748b2725f6299a797c00d006e11f43f28f2e87ff038431680c300961964396872f00421c84318803707ce003ca22868710ca219c5e383fe8cb30384318832d0096360c32c8efd801639c601b92a10aed38761c28a1c9b071a2417b803726fe1f946c1465981c218c402586590cfa003c5b18bc7006e2f3420e86eb03f64ff2648c3e72889196619680e10c5a38740618631009600dc3f283e7001e3c0c449868708461bac5e381fb00425aac8cc810d1d8a19648a58c909c3b0384318804b006e35ce3f2800f08de3c0a6b7c66d2ca132e66858cb895f32bc4af98af899732b4c542916f15d1324643480f08cb30434762817d01e50ffea949198865b1874070c04b01c21a1c3448685065a044c0a9855a865b038441b804b065a1c9c1ff865912a3228c60746598cb20ffc196804b0e4e0384344868712a218ac883803707c2530a4a8c63d1e2e003c28084f70a0a5674377939d03fa0b5435acbe510411966025832d0e4e25421ffc04b065a1c9c0708689106e0ffc32c88a3167e) (ReplayFast.packedGroup 6 0x4f2a511c6a7108a03b422485652032171481d85f3281a18b4558805b16c218cc31883e714462b4417c804d147631949424a3b95662a7455b95db14752ace5ea8a29109e2da44298b67068e2aca5eacc7f1542576c6f48aba95a32114224856521264062511c057115e2114076844907ce288c151889295631c8c7334a35a4aa1592511ccb121311a9e02b8b4f0c6618c43538036912344545ea91968d4f4a3402b8a230fca0a8c07688910f421a9c51a844314ff17b4a0f8e2d103528d65ac8e6b0bd617b4a0f8cb103be29fc6428e2d10762d740078851085228bc22a89eb0d9a2cf2353ca2305462244658805714461f945ac80ed112218cc318862d0d4e10ac22194e9001e0bdc6428d5514522144b2395c516b91a9e02b8a230fca2d64735829d054603b43198631259e22443d0862d213220dc41c83a70be22ac42bf8a37146a1a9c2af80dd15a2003ca0a842908aa1b344f58a2f10a254e419f93d095a32d6479881a91e392ac6151889110720e9c08685f1106e1f9473595410c6618c496787a10c5a213c51789eb15422cf436684550852003c79881a91d8e46844c98ad1156142662ae85652127171492a508fa20e2d6a7e9cca51ed537d62118f209a37137c26c8642994b2d143368b32977720dc68d4b5b88de10a2592c6691079288e3198631006e0f9c02b8a2311252b7e398823c95732ba45878ca5166514c613c823e81db5ac407643af877a2eca161c68303921ae20e9c6f70e062b7a076c2c303a6015c12a80ed281a187431887d7075d0e066b48bbb284103b602b8b4f058618cc3188ab901da3f04a7492b3070221142238df487030e0442482eb255a20f21c0c10d0586074c02b82550c3a18cc3188381177200dc4468525164a00b21c0c1d300ae18b430e838081db0b0c0e9805704aa1874316853101da21142b2855d0bae02045e88ec70d7503b65ad80ec964b0b145924b5b9072187431680570a620b0c0e982550c6218ccaf085250f3a00ac59282c5006d1e76016879d021a208440e888f074e0a5ca064381aa622d744298a2f13d6289c6668380964b1b5c41043819cd62cf45878ae9168a2ccc55d845f0e063a5c662908516b6328a076c61d0c5a015c29881d32a6218cc31885650aba175ca5a80ed07011d3e167824504fe20821c0cb3d161e2ba45a28b3315a600dc55086f71ad2117c74b83e706b2289c84d8e83199a1ed40ed908506762edc55d42c3858617b4a0f863107024dfc716438183a618b43188481164a0b0c2f58f730c66206c01b4311870244a2161cb25108a0b0c1888fc1088e53a4959810d005a003c0e486830756412c35c42c3964a503442285650c5a015c30e855d0bae01e4075808101da074c318863307ce49a46429093115e00b43a78893039a0b0c967823a964b015c0e98b590c5a1874a989541164a213c5178df793d64592592cae7161a2d0c5928b491bee2cea0e9c62d03a53dae5998aa122ee2a12733c67d09fe399c95d4f67a89a214a791c71515bd2cc63858b309dcb2d2c3848b329b072d2c5428d9515a5342e5a58b451ff22cca67ac89d24dd21863f281fb0dd6154679186ee8a872d2c5938dcf15d113163bf8cf483a75ac40e942618d0e131401b41d383a6098431886331e5e150ca0f85eb0aa2503440dc3e72726003a2a8c7cf0d0e56f4a068c5104a20b1440982ab01161b7c21445438c6618c4797886104c218740e9872b0e3e1f3c02b86872b7a5034628889d1036204c04585431072342c2f884230aa20e9a685c08b0d0e10a42f986df021a3b9401645438a621a1ca988b6f107a159416e805b0a85288e64288ae83a7074c35a86310c6655e49568b628d6b211433e844726a244920e9c0570c6218cc30e8d8303a609843e7937d006e227444783af0a6221ac2b2855d0d6a175c178820501b921ae41b8839291e543c1d3810d0dae149441046b58a6254c42b2855d00b6175c03c800f0d0e20f493982dd0a872d3c5ae8853145231fcaea85430a9f1c3c3888a708a8754f45148c7f15420f769b18306875f507c16285250d69074e30e86330c62015c422867d20661af45b1940503a650345e6839d83f65342130cc8500ae18c4319861d115e51ac9be411588de12b202bd6b11082098450280570b861cb443686310c66223c01b8d7305f204540ef8087a9d2157202bc62d2d62015c1ce884104c219f441e8721140a2f1c17c800f088e512c35e86b727fa507c11293350aca471c1598086873b098442083af23b60e7413086310c6655e4956879901162d8a1d7c261073a423c02b886b0a9e18c431992b32af2441c5b1439d84c20e7444a86310f9e18cc9be439d90820984abd80570a86288c2ae83af0e8e0e341ee95bd07390f7668585f500ae0cfc420888f03be0b745938b4b161e2ba45a28b3315424d8c6e0866d1bba27321d7c8410aba507c13083dd075e1cbc1c1886d296e223c9c943af875e0e3a511c6330c620984434937d0fca503202bc2611082288c7b3867d0e4241c4223883d0a9e53a402b800f033e2034abc86ec9ecf288c42082611b5a3dac31895791ecd3dae91e88729ecf21041308a05211e153c959940d0fca0f9c007839d10ca3c0a791c68708f936b644a8f6a99733cfc5994a2384c221045028a230cfa1c845e3886f27fa2234a6886310c6607ec01b4a238c62)))) (q (q (ReplayFast.packedGroup 6 0x6c604e846308c2027c5d98dc9145e27ac5148c270dfa1604295866b1ea606c43d692ee80af50349508056835f1a14397912280af3214318805704961f5c0d7804b2d0a225439382a505364ebc64786ef2d12126c68841af969e18b4587928d00ae092c2e8862d03e609545aa863315fa06bc07691e7067e2d745dc84ab12f506be0f9862d0496015c3f98b5515fa28a46138a27199a41bc51889d3164e43940478455170a276c2e8848505062d145508ad3167a19cc92e846308c221845998a7f0aee2aec04e809f176e06ba2bbc63114f20f9c17881ff0aee0cf4007829f088a4d241d34a7f88c2118c17182e1226e22ccb2f815b133a180494d48618dee356451f8029173226845be8519221d174694685d08f6b074c570870f165517465a7862d0c622c3c2bb80570c5a07cc1f385d116aa218407691e70f6a2d72430c0570c5a07cc1f385d116aa289c666886094f315dc93448618c5a14aca9147b585e207e4a1e45d196aa2bec5788aed15ee54945608af515ae2a3c3818e9708be34040478a2f144e27ac5c28ccd21361b4c9fb90850f6a076c1d78a7883e7092c31881f30e3e347443081f30cfa1744435c8471b2d1746318862d0c66092c0f9871f0cfa2d8cabc87d726b63474939886b1f4107ce946824b0c6217440f98d1d10c335cc2bbc00b00ae15da2e8c0570c5a092c31986311e5e21841f3884b0ba20bc41028b6f0d0e53222e8c391233200842e893952539218639588608497015c196824a91af44846b5481b85762a12125d28d04950ebe29b8833069a0ebc70b41b188c2027c04e9665226e1e2c0d8899284972d3c40d8b4a835f06bc89b8b7d0496235a0d7c463184e49748dc809d226e2df40c981af11af3edc5cc91890c85206e40d88d70dfa2cf246bc3e700ae18b440d8b55109e28bc51389eb199a235c5478a9b17b62a6454890592136549c23190e503b62edc0478e5b1511235e5a2862d161e206c02b862d16aa235c4278a27199a4394047906f145e27ac1f386330c622cf45cb846308c22edc45794031575235e02b884f144e333451789eb07ce18b42ec8af115da2b0457a87a3172e37b4231905903b6235c2b7808f176e29e672d8aa891af213c51789eb0f4641641ac8a3113a638c451489f318fe20cc46b90832639235e41587a306b229e43ff828d1e3e0ae428988d694f31e043c18d3f23a2357a51ac7312395206e3f2881a91132c8458e8a95218e29e240dc3e7115e224a3cec88915e1015e30e80568d5f05f4079429790320a5c3ba407980f6159202bc0790d5e015a332d43110a117c600d92448aab07f4a1244a18b8a43e224fc1fb0617006c11f41f38e520952076cf4f10a5015e318863300ae00dc07680090016206a076c6312426015e946940d01da0c2c221800f00ae507c2f683e71c59015e03c87d7061603b4224805703e633d444e82cb04aa3b3c40f41f3861603b422181f3001d07fe1f581ff05e60cf20f9d4e900f21f5c0768449085618cc31883e7021a09647638665278207fc0f995148617503403c80ed0616211439a926928ce40cc2e2941f14690c2e03c87d701da015c24f941f0bd60b142508255061622745f2881e8617127c307914b061512ae1bb801b0d6512868838bba861701e424f941f058a17ac3eb862d01da015c1f3830b04a2077c53f8f09055620ec41c908f08522f940ed825508aa208424d849d296e03e419f8b33169e3a0c59e449f80f21f5c24f889d24d9127e02b8b4f00f2015c07686310c662d9c2aa855f093e095431685c51e2215fc1f388390fae128489583a704b239bc14f879d067a141c25583931ece5a84518943113a630cc58e8a5d1a8e2b22250c62d01da15542af85c51e220f9c5b388390c6618c402b84a12b8a408a250c0ed00f218c43198b670aaa157c24f862d0b8a15fc1f387d71ece289c5c284a1001e096433281db1565128607685c500ae0e4c2f8807904aa0f9c41b87d7001a10a424d84a117aa082c086802d074255125eac74f1fe9127e41b87d7093e3ca42118bba8aab49541f38b6710720204896808116ce155402d88370c6618c4316807901da015c2f88bbb04aa2d3c5ea800f1e4212cc763801b2c4a50c4b238a2918fe32c4619d363216d2f5602b8b4f0be220dc006842908aa39ac31683e7107218cc3188c332b8a0374a188f4f03b62f52619c45501020f9c03c87d71866082c01683a12c9132c691d95d498672d7403c805704aa020407682c900363b1c11f81db167a3a0c81c4bd590a228bc4f586d316792eee5ad8d030402003a5b3d09901d92d8616495d095a32ccc8178a84956f2ccc6538b3c95672c3c5338aa115760d7cb1b4079a81a4a8403c4ab1872608f254fcb6516ba2a7a51dc3eb2975127eaf2800f093e2eea03cc61d00f1288e5a28b4b1e3e2cf2353c7230cfa40ca347c3871df5128e6198850872b058c1a5922e80f3015c5a7928d190a288ca0f80ed0d4e112442286330c6201e401b83e704a232c4a5b85eb283e03b4224884507ce49a453f9033093e3dca03cca230616288c35386330c6200dc0768449108a17142b180790bd618cc316805707ce49a453f94671ee61cf425183950d1d288e51183a90d4e2114511862d16c203b480c85c50892427c788856500b618cc3188057115e00dc17583e7250a51347b38a31120a) (q (ReplayFast.packedGroup 6 0x21042988b3d23621cbc1c6886d072a22b2298c8410a6232c61c6916b0cc721cc3a088ac8a631b0c55d8aa115a62c9c5a98a671d92058c33181db196214c46364cb196a60efc7bf45319082400c599866b0d862aec55082df15a60d041df941507f225ac4ee894f12b60c1466b805b011e158ca7c857d20f60da424c85310059198e5698abb15422c9c5338b53077e32c4331471d967a2c9c76485ad14ce210455d8ad316a60efc54281e5251a2a841c78eab1a7621cc4ae86f30e7e1ccc4628ae91666004ca7a43dd90822c9c76485ad10e61c741cac72710822aec59f838315a62a841ee85ad21de0e5474385610ac62d4c9768f3b0d6a3d2279dcc09011e3f421eecabb07062a8416f8841167e0cfc5338b0f07ba16fc4348b271d92015c58d8f311372258462883b9175d0f763938f3a872b1c9c1ee838310820e542d690ef1d0e46aa7bfcb1b1efe33f28d5c5ad108220f4ae5805124ce52dc2238f48872b0f741c18aa110822cfc02d86870d1219f4aa983950b5a43bc6048e871e910e5642083951e773a1c6478ec911422c9a1cacb0f15a6299c55d85bf10d22c9c76483950f9e37921eec33f14ce016c4208abb150a3cec005807d15420e3c16f88a3188e21b4587857f0b86025c5748013235603540ed88ff1eee31fc33e83dd16653cee883805b251a2aec542833f14ce2104550838f05be228c623886d161e15fc2e1809715d2004c06a91ab11fa076c66686ed08aa3cea976d3f12a6e507c34287c729a93b265878a670b1a3b225eec15110922f7405e4d039a06479a80dc8930c4e406a974c6031bda0c62972c6232a454ace09a8614a10f43fc8438b1a8a4b1494a4052a1815e02ac20a800ea52b149468852758af605445b152718b6e11d43968fdf106e499611b925596c605442be525186aa0aec0dc8c89877e0b7c64444ef90f613bc4414c7d88761c4c2cc851518fa34d20a3c38505d237bc7ce814727293cde23a8dcd20da13e479b522f8cfa3dd4909d3fb0dd9480e7f69007015e520a8fcc83306be0c1268bcb7108f207f4392867d101a21849f2800f05e63a649f18d169c871ea47218b68a3b73d0c94b51d186f23c1a753c8a50b923a9a8e5cbe5026a1a2c20f95b4a32f2114223856517ca1afa80ac84520293c6e3098e249e233c4478d516f913244f650d8f46a25b0aec37f85150026058c32689cf13a224c44c58e31135612443658102a253171c04287470c264a6272fcf7508f240d433e87211cbe06541128e70a19716fc86551258056184a890c52d221f0cb458d510da84e00da764ca6715a63b2455d4ffd865a2b72764cb5327e63354521895b13663b22689c6871a253b267648ffc9a2710746894e0d94ce2b4c55d8afd16a62c6c0b185991c1a33f27fbc887180241ba752cff700ae2c067528b0115d943fe574843b16652e4e21d8b929d4b2c0475250f997ca1592688d50f1a2143be45085b310d942de9af80d8a13f1d046125099a7e22d4cacd8882a12744ac9c84fd199aa0efc87f8a429e9316b44208fd10ac6113400592651e913f462d6884110e60e2419f8fd116a62c9c5338abb15a6058c1df83f89fa32a847e882df15753f4602d8fd0a04715f40a89022a11f0544a00507b8b5a43ba811c0bb001611327fac8410ac652dc026800b2c0e15f2798c0970b1a3d42797c78925d13c8e88d8be2880b37bc2028f9c9e23261c66696689e1306547bb4efb83fa2fea63bc45908ba2dfa232c8a318ed057e2fd815e84d31044232421197c21ffc9878269042206f256ecb1b164e17dc57e4a5b9f222b742ce8a5a876b20e419c83370c4a0ed2775c34705be1c3c93a49578cf625c21cace1b0b1a255c1ca4ecf8e5e21ba74bc3b31159396e22a93729bdb20e441b8dec9c5b1a146f6c72f17e537a60a88638930b22fc4c2852b1f9e15b4731800308cd0b361218241059a075a6e4c67d19422dc41ec8bc49b4311bc22284b09af720ec2144d7395fa2c6c2fb86468c7b19ac4c946398c72015c31e4d5582e23baa681cd9d21c9036e02b80da99ff2c0467f8546960314b42958b00858f07ec163824299ff17dc58d4cf98016030a67ac5851452289c5188c27199a274c74294e30c8610ac9014085810a0e142e3812d01f52f061a481e517823712671c9a9184e26344e6849323861932658c95b23f532b62be86350c6e015400780370fc239b2619c7df0fb211fa09dc13b02720c8a1a9c35310a53066336877f195a36225edc2b904da1ffa5eac2bb03c241ec1fd4bcd92e2338c190461d8d9a3064ad440578c3a015a5ddc2031aea219c19a4bb3884611f24d7c9af1b892d9e3cb8820966319f438f86e8965733fc52a859714b52c760fb91c694f31eb453c4ac9833a081a559cb4516961bf4a934aa98cda1c243164a7f868e29fa318c6311a7d2a5642394cc95231ffc3fe9189249929fe16f8c5a94f307ac977497b96e207f443094b1179921860fe94d08c671e0c15b87fe8c6322cc04e856e8c5b25c467c45d1887654aa24dc49b16922cbc3878ae48937126c5988ae68aef19f49ec449b8e123c8a152cb3d0dfa2d2a12acbd3039a00b2125cda1299d07ce2308463075e2edc2b741b18b0214ac6e486fd1b9e28a45178a27146238a461389eb199a274c83a8d1b1af643948378d9b2052191c04f8463024205940d8965d1ec5) (ReplayFast.packedGroup 6 0x58b4b018a8a962f1cec6958b230706364a54dca61162e59b454d54bd94be2c5458f94bd15312fee0fb8bfaa88312f4a2054cd88b6123289fc45f227e34baa63c037015a0f647ab5023962a14b457a4adb8afa408c0a894010ac52966419882f0a662b6c53b8a59155a492c58a4aab955614cc5564db78b2a2bba589c95d13d623144ac89db0cd607949f581b929ea122c8174a9395262ab2577c5f71b6d2a4e5898adb14ee2a4c52c8c2315dd02ce059800ea98716dc39694bb88ea141492a52cd9fbe22344564a8f913236aa546ca8d1a6a2a3a553c031154d230e96688c3197d3d3e6428f4ea67319dc4b8818d0da5295699c8a54a427484c37454b7ad363622a58c455296152d62d99348880b375c1c282e91bde101432e8146a9631e847ba54a982a618e26bec73b1af90b5613b82d4a91b470419e444b892a112a3a7c6270e9d51ee33e93fd10de0e3c7ec922f1ce211dcabc51d78e32475a945c3850b9a41c20acc35b01ae03540ac928aa8e7283c4f4930903b62e5aa13c893294e2be6282863895831cccb05496d94aa2b04578816315f222b44b6805713a62b743234c43914a310a9a2c08f26893df633f87911ef94d5e3978d2a95bf06a49ab474f8c5200da24ec50102a200da054c1fd0e563a74a2d814f26f2520c88386890dde02dc054849d28e6007c3a781d7048112760fe872b0dde509c01b82c90d662b7c24e93a5104151be1bb94a8a58f00343448f76a0b7170c5b542f98cfe400c71c8fa105f2111c007407390e621c439f88ac8077035c06c803b00e5203640686ed1eee55e482d520d86aa4832699c59f1a6628a463f8c27258e01ac1af9312a8db1724456546b8dea1eacab187fc886722d42198b98a8b31d0c18543b185be0ec4550544d8a6614b45878c4715f93be63ed8ef8a7ab20fc71c4abf957e335299bc8931cf24f528e2c37118b93af61f091c49a63020409a856097030aec386821c927b171c1c2808301ed130e5c0945a809319ac21a843d13d214b443d8e9f0f5226ec4778883031a29044a089f321d6177c02484ed117224f44cb84c30efe3af41328bc8837b063437a866b0bfa17fc10888db229e24a40de86a084231bd4b37878b042106f60c681bd05be0bf4b2d81ec965f46c4296870b0876083c348889727e22d4c5338b3d0f5219ac4418a4313ba27a4477869d0d422adc0c3878b0f12116459785ff1e5e34c40de4b2f91de0b7421d8b2f154227744d386a10a9606a402d9336a86f14b458d4d93955e007a597c9dd134e23bc5f183010a952b965728d93165d4b263d492469333597c321810109ce2662944c52d23fd230603581631182153224bcd39184e27348ff849695af2b5c5788aed16022c0c6e08dfd1a5d46b628a91aca133183c0254fa98b7e00b42b0901500f701ec0074b9585be2e52762d0991679037e7629092809b4a2417495871f52258c06f804d2aa64b249349287888e1af27d4c67d250d2c3633a8fa88fdf51ec01887ee961711bc22184ac94c7298c2c98b0a95cf1a1c23c8a658c42495252bca57161a29942c88ae69e33212478c86b896572caca1b543d806e081ca86543b8cfa1c8ca12c23716c52beea2c8a6515f61674573540b8d0a4e6ca054a119422200aa07d4a50de250360a98c928fdb1bac40687ec96931e945a4540b8eca1ba2084c1090be542fe0bb85cb0d1d371e0fe872b21e1308e035859d03720d0c16f8dc7184642faa02c5cd17dd500e23a93fbab863d1a9f9c4731e5143c634290f0a7cb17f469f4c0f9132303a9f1cb330e1a2a129f0c0e5003d4f6643994511e852ac631a863708ea28d401b430b86162ac2702c5931c094f461b68f9ca797076c6ab539f8f9e401a8b5c5cb003645aa9cec00b296d4e560ca8206a72747dc6008f508aab22d480084110a910fae1f583ed0aaa00da9c8c8611a2e07f45b88bc5029e0ce423c8ff0a6fb1c3c99e409381260ef41915373907221c2149c8830526221a9b8c58b0c8d4dbe41f873b2c954d4e39e90949c9314b4724448f8e3223144c689ab1dd2123a9a5c8a510e949e639c8a130892300c93c84b70cbe41829a4c89710d94ce621d8a529197163446552fb8b5a11d439692ed9e86333a971ccbb1b25499e8e88b22a3f7210469551ad82c6168c32650ad9a361512855c83105c20b8c45c8fa711ce1efc3674ef78f463bda83fc87d2155046e3d6811a9c33289c5c281e506a228bc4f587050d9e20c41928321028219d436a9091199a231470c8097013a44dc45990ad20fd46ae13d82d899d353b40358ce8a2d7148c3a184b494570b4c3a18a2aa267246c2b74f7f9f023d42710c53310f6388279dc1b91bb936de2968db719f930de3a08c369d5f1c9c7dd4eab83ca0d0c16f809725c636be6d793109c1b21042e184649973172465c432f865e00b265cc73f226531b6040817301e5086e29184ae823728c44e986430c8e28a44a0821b16fa144c48589730236130c2f0471d8a6a19e44b845eb8aba17ac2144663a90a5a4a298c66310e10e561ca80e181c20f765938add1c190e565938ec9072a1c74298872707b914c64208b4b115a3f7c6038cb8872b21041ca8383213e55321cac531164e3b245698abb16a60efc55091ad115a1ccc757838f072a3aac4ad8cd7011e31b439995c716d641ea755caa114ce2aec1df91fa8a63))) (q (q (ReplayFast.packedGroup 6 0x41340074b4d9fb24dd44564b11a2464f1240dc7a9164e2c3c574968d25465a3a3b5c1c52bad11ae295858519b2479a060c83f1779016602c876b065901669469147021a015c3ca87910cfe11ac30c95b30c3e186c01b825d0be6132c3b292811d463af40988c9310362d345a88aa31622561455e8b65001e016404780c11a0640e457f4b65aa8e06a40e291a10e2e2a1a40dc46b0c3e186c8a3810d0f2a56cc01b85f309964a0412e867f0eca3a8c6498c8502623af430c928d0f222d2c5508b4f15762b4c5b290d700b2003caa381a9038a206c64450d7961e023c0608d0315fa40e62e090d69c4f545c8048bca8ed7451c0868795108a1daa235d28d0f22451c08687950cfe1a445a58b27169e11ac57e90390ed7507c2f984cb1e9511ae550810d27a2462c55d8c8505e21dac569862b13e20d6458785f50266340c7138dcf011e10ac574805908d5462e02b8b530232462c1d68ad28ed704341788ebd006e0f8c09a83a70ed604228c5c3591fc628cc4648a27170a30745148c7f077e0b7c9aa92a524b6462c1fc91cf0306056c7f353d1aa2e097c8048153190a1dec56984fd06b23f8ca4c8c932a8e28a455d81a915854f2e295858518c5389e2c2852b1c4e479a08ac44502294f1601b87db1a0d4e9638893c4a6235254a6f529ba0864a6a96bc83b067206844b152cd86a228bc5138e1913d62e14666940727d6027c4178831228a403c894cedb11cd3fa63d08a8e828f02c41bd80212b92051ca944df381620e2c89443b581620ed26ebd69123ed24f604793109153117c299867320fe5a72307c6670c4e149a177c0810c1e15820a2c0850059030e04183850b8e210401080851be624f40a288a901860bbc7f48312915322a46eb51ab8106568a89dca3908993cee16f866b06861bec79d5129876a436a883d30907ca225c44986290c4e4b3a85ec84305e20dec2e793d107ca52643108072a0a721ec55f4ff385be06e4475913a9f0b0b7c0dc8ff29e931c847ae8c072cfa20fc390867d1fb6171c66f947b1f0a203278bc5cf0e5a21d2767c83f25ad3b263968fed298602ae055910691530e142dd9299225219863308df28cc716ec1c5884110e6185c838862f11522814ae594a52afa17ac579808b0cc61e6230bd1070db2185a708c2372b9611e492a4d93801a11e49174c7d8e5a327c9a492cc978b1cb423a8c9f0dda1e849e547e986f616ec5ba847b0fd2054c5e2883b0fcd1fa63f48c7c978b16ec5ba847b02a61f9c5e282f305ea503a6c2c23726b531f6a52857b1d3130660a9935a94473ec4503cc730c25259639680e3298524e62fb843b0e26281a14cc3e320a5092e122824112ca0a648d587792736092a132c97512720992093d41f0aba158409394e890d3020c8b044959082170c039440b82c2192a118c05700f20cb4118957b08562d4c5a28b3316962cf437a8c18880716b44208c4705b321cc1c488ac846301e459395411cd60cb4599805716a614f42ec91b716962cf437a9575168a42f460c8a43148229144f489f31c6251ac51187fd0a2a224203cd28d00f10446690840328f901e6397832d0222170c8d9801f00f20e244208b3f00ae08c412281a916a6170caa08b45166632945a58ae90e163612118c32d00f221042058c5284574b1c1664079865a46cc08885c3003e16fc2d6872f1082015c24a92c7045621a416c823100f20b62527d4830ddd01e600f823f059e507c01680790dd63ddc37694830846411a03cd107255a01e2118c2310aa34e9477942d9a58e007c708827905b200d414e85512a1d08ae3978ecf045622b228ec72f06f231f224ac111065a46cc0fe85bf0b5a015c23ecec9164d0d5e6c98a4f15120d5c552422b8486090496382cf03ad0446196884123620de41c491b300ae0e54088832d108249ec8d990cb2af6182c81d95a70be50446196884123620e2493d872f10da015c23e8f17045600dc08886eb0dd207dc114846f0c3e015c420886d115a147424a91fd10411476007856300a220f2115c4730dde08ac25a851d0a3e22b2088c111006d3c5e23e832d24f646cc02b803503f651d478b8841219655ec305903b29cd11f6397832d1e9211f401a81fb0aa24f9a7a4c84123620de493d91b30e5e015c30c8f4888fb0cb4420872f23620de41c4927b2366015c23e883b0d0e04441f7844d0ac653b681d90928223441c344883b02224e760a994c088fb1ba4a76803308fa55e49ce54ed846e00da8d9c8410b8e46caa61d4c3193d31f68808d2104ee075a5a3c6eb0452209259ac3791bda46c2594caff168e2d345948a6915d62cd463e8a86a97b11e478151b79672015ca9b4ed1871a3b3a6fec64b1bfa366a46bc71905761dfc46b90c696732ce45a24d39941e38c44ad8ed1135227442a3864d00b646da52acf911a72151452a8a5c9d67299c57e8eb315d12e9e0ae85ff174e23fa661d02314a2330c5265023a0460d6c1ab8a6ea0472a2c1b08a6a9d672a845429227166532ee5338b271a722bf259cc87d16352c865a58ad314ce2c9c8d68ae895372a6c5904af78fbe1f8401b4a8d953a2a3454b4ae58bee59b45728a5d1a6a294a54dca9b15ed2c7e618893495eb00340058aaf0b6e11b41bc857d02a23aca565cacb14be2c5459c8af5163e408c57094bd0bee32eaa67c05b152932ee65d91ac9b27) (ReplayFast.packedGroup 6 0x215c5138c1d199a33f47a895232326046c04085c508922f942af411b964e2c6c5138ccd1db211845fb8a2f1c6228a4613853315fa2b7408d8a9081e31d945a7806f2a6601645938791018a2c6c587853316962cf437e8691157603c4569813915fa555c56e8a29144e28c47148dcf184e33344e98d1b20ea110467f8f512052597c47a8974827301bc3b2879101e222bc3be914700b22d3ca99813916362c3c299808124522b4c5878b4b169e2cf437e8227152a2a844278359144e0a34666909b0a0e548c22a85c508921cf4256422795a62a146c18363269d04e65a58b4f167a4fc47218b5281e31d945a7806f2a661e44587805916362cf45a59147023205c41b98139010203c49f88b532b363dfc40d808f0b8a03d2078c08102e205d4422867f01e2140427e8f7303e73fc441e40f1908a0dcc31c8de9298e52ac74080f1044e08bc9438ff082eb00d4018863882730dcc1f89533164e03145878b4b167a1bf458d8afd2aae2b745148a271462150c6138c1d199a274c67f8ec517ee3d446b9805b07b6023c09c81651d820a0c7ab406f961e016458d8b3d0eca2d3c3c88795228e01bc65681f302ea17042e58b4b167a1bf4aaa8b0f167a2ba45138ccd242905d604783f102e62d2c37e8175217e2a1409880f5067e0dcc1be885515762a84513809f03ca0b7c70c8b8507960c820bac17316961bf45748d3b28ca04cc0ba889f1c422d4a69dcae908be2a1401080f9067e0dcc42a92cd157532b6587857f1d1a163c3078ae883e72c3c3c88b4b169e1bf40f985c10b962bf4574845f23352dde9c5874e83e7451c587879116962d3c37e8059163607cc3078afd2aaa289c6668fce8c1f020430884490abd07ce0b98b0f0a662d3c5748e15123628c45748b0f16961bf4710955516a6184444f860e80df05cc08c877d00de2114afe406f95a618fc0628b0f0a662d2c59e86fd0d222bf47469555145228bc5138a33184e38c466688c917ee07cc55d90e51de2548c2b6808f0b9611845bb8a851b0630843d691890a2e32b44cf81410272026c0374b7780362dda037c97711e22e6422082b92a560fec1ac806e995b43942998b7d1cc625dc814952b0a8e17f422041f3961e3a3459e86fd2aaa289c6668bf7145e38c45148c2715fa14cc6568a910f5a239c468834d167a1bf4aaa8a27199a2e1451788c51d1a2bf40628b0f21ca3bc4a91856d011e005c2e5845503e626ac542801b21f603cc215805b2a5532b604f90e48ecb01648a38791251a015436e8c330eca32b49f88aa1167a2c6c57e8b0f16a6566c9238a4313663bc457485c91d4e474456982db15763f4420f808f02e63aea656c79100b24a3402a86dd186640e43b2cafd195a2d2c56e8aa10eca2c9c5878ad32c2657ba656c38926de2b746568b4b15fa1d9483c8a66995b2b740629599174a3b12619c6dd00aa1cec946883f00b21e446958c3315ba2a8458d8afd164e299c296966d13463074762916f23fe2b4a619c055107e1cec695928d00b21e44a5a8c4f0b664fc48e88b5315422cf455d959b15a6299c16d8bd911092b2e63f8ffa94b7304c57e46dd80aa1cec946883f00b2451c3c8867f0dba296c8fd85ad1fea4744223907b1596100c30891490c4a5002565c83d22ce32b252dc055266a20fc8a38a5b0c2216fc9244a5b81f6015436e80590f22296c2bf8acb16962c9c5878b1b0a66294c4d989cf15d22b5e28a81a30c952b2e3c8805900aa1b741c4936f12d9296e41f914718e6111c94093d492db2d2c5a98b3d16362ba45338b0f0b22388236ec73b20b5015607d80548acf0f0c926441f96022aec57e95bf14ce2c3c4af80970b0e44ca02acc8500a905d60ba90c084170b6c69d405580aa082c16dc6dd16a5082e3c8928d1a76015610580fb00b240e402a928d0f221df416d856722de107c58d852d15f9107e39c86f315ba25b45a5802115422cf457e8abb150a2c9c5748ad30686107a4b6cadd19862b2c4b68b4b150a2c9c5748ad3225a299a4b6cf9114b62bc22b3c2db00aa40e402c87910e7225b216dc83f0cfe0b6c41e441f85be079415d85950a2a34e46b542db8f224a345a580592072015433f82f725024ff422282db1e8e2cf456e876515ad0b6e02c867f006a1f847368e7127fa107c8df420b8f22159c8b780fb0f2a0b6c33f883f107a0bdc1058f4707ce1f8452cc25d0555159e2b38055207201643c8896d95fa2d2c56e8765967a2c9c587915f15d1159e64280550b6e173c39c857f01f6016481c8add251a20fc3c8867f071e2c3c43793511f4210ac4b68d91184e2c9c4e681a31ae50e8e02d808f01ed068e5938f3d15a5015602a80fb907e4cba02ad28d107e451c1d1889900aa284c2e18449071e02042b34055907e01648a3867f01f620f42d68c7320f6111c02a800f195a068c9cd8c330ef503ee8a38059107e4a341d188990eca171c040802114b203ec43382f894b304b48a347658d622c3a05fd2a7017d1ac652c84819dfe2b4a1d1d039228e300c35883a311261f7c3b3876515f212040a68f7325020e9a529d5f52bd615bc697809714a50e8e41f867f26fe1f7c27e877b074620f22b3cbe50acd3ea641f86111f5140e69c08cd8834f072c0d34cd9912e224c3f0874e98431c0472e46b1907e16b462386b118e52d965a98b4b2b3630845b44b51a0ae)) (q (ReplayFast.packedGroup 6 0x123e1b080130cfa23142478f8925a145162a4935f01a944ce2e68c8aa25b1c045d688311b89051e2dd8146a1f7533c2a3412d8a8e016c09650d78bee457a096c38529ee04b48b050c1811e15d25f6c83f0e662fb285bceb520f5426e4048a43136627a42b98cdb18e9416e340800ea0af2254948501b936627a42b685731946011c8aa4e3b8b12334c71d8cac8a630de42984ff78bee14b437a92c91486269c02485449fc3225c8ea4fdf9082171c439453f836614fc8854f9182ee0dcc2064f3d8e8639d2760c82b10523d3497b4ebd8b2a1c2c21d878b05723b5c5068d6a9d771c2c3c581b71fc139b62db8c6b003a3f7c6e6872d08ea196c9764e438f1606ec88d8b829c430f0c4434e158f62382e1e088848533210441c837b0fd216ec0588f9d00960a642be4dfd8af648fc4414dc9a3da191a69ec7251b9234f26f0c08f1ea136d61718065060d14fe415882f106614fa6d9d0050d3e1a740d98432970f2e1c1164d3b8d0e1a24aa94d138b622992674c15129090416059810527a5332e2e08561202a546a293c6210a4d32fe36d883c995b19ac89f4ca9a16e151a644cb270a2a2d2a5eac34917a908460138210828f1fa40a343af8a6a0eba463c66b118d206e40d8b52974f01a45d34c219fe2532260dc8312289294e2b48a52977716047fb4b698b1a37f25b2c34119112306335946a8b3316644604b5f8b3e33a2589c66b2d2d29e602b8b5e91eb3fc465448c38e262c4a3cac5a1118519d60068d128bc30bcc5dd44c58e1213122b3c66d2d01156ea70957282e3166c0b8429d8b4232fa14bc29d052d150e087855a85db1bd4b3741a785da069a26cc6f514f1032602b80c8811b015c04644d385e23af208bc7d91b6901f6a598ff0801f01f4007410b8216003a082c105001d043e087800e80eb01d4007407780ee003a028c051001d013e027800e807300e4007400b8016045a004c009022d02ee00480ba817b002405e437d950a51e4574422786c245a208dc361225902de08d80b724d2393a0d8cb4b150a2b4c6658ae882370ba499240f18b3e01aca9540118eca01648a387910efa2d2c5a78b3d0dfa00446428ad302362bf40d8807f01e221442cb859f0b3628bc5138a33164e299c5748e31183a23241be8a851b065174113437d82e6006c6d9862304434fc45a9959b05b62212078c765169e2cf4008811b00b22c6c57e852d0f222d2c37e877d109e28bc5188e3113a608842fe80f11c521ff4acd86231a362c9a113d59b0f42134a110c79116961d945a78b3d0dfa046c57e8c85109e289c60e8a2f1c6200445698059228e04643be8221044e1ffc3d0837d0772134e44983cb8c4622ba1bec765169e321451988c9228e2b4c1fb807f86c60d941a68359150a299c55d8aa100fe2a52113c77d0f22451c08c8059169e2b4c5a586fd109e28bc7188a27183a088411387ab249a1e445a58ad30dfa213c51889d300b20df458d42278f222d2c8a3811915a61a443be8b4f00b22c6c15c88db044e493437e884f145e38c45138c1d044228c44e9837d85ea188c59342f58bee597a113c6fd109e28bc71887fd12f228a44a0852d0a16139c2748c1b105219dc33a85e9088222e401e952a84432d2c37e8b1b27e22d4cacd8b6526d6159c3ff41b195fa2b4c3c88b4f16961bf402c8b1b228e04643be857f109e28bc5138e31183a06c49f88b532b362d949b587fd0ffe0f0c078924c83631e445a58b4f0dfa2b4c02c81b10b6216e45938add1c16299a0d8c79116962d3c37e8afd0afe213c51889d300b22ba43118b2703032b746e141718a5a17f421b8e288237321456987910eca2d3c0088b4b167a1bf408d857f0b5e16a42d58a6703462c9c57483650a2a215c518813993a6192a08dc845228e31cc2238f4a81e314b42fe84d91c5100465878765169e00445338059163614cc3c88b4b167a046c5138ccd01e23c1455d40f180b22c6c3b28b4f161e004453385930a6603c42b7411b961e2d3c533859316d103c65878765169e004453385930f222d2c59e8b69161e00445338091012a023c3b28b4f0b26016458d8b3d17ee01bc31f85330f222d2c37e914702321df45148a2f144e250471889eb183a4b245a9811b0ffa416409c8b7d116a19dc66280f082730a0c3a740f196fa22fc48589a101e1046e59e8bf70c7e14cc3d087ad20362df445f874f25ca227c32b865b12162684697856d03fe2b4c22a80f118422a1439e8a3b095a0bd4ab240f18a2e134c26d81010bc101be5878765169e0044533859300b22c6c3c88b4b167a1bf48a381190efa2c9c03788af15a6068c1b2941b1c1628bc5138a330bf238c460e8ccd11923b145fb8f51012a49346f087fe80df01643c88765161e2d3c0088a670b262c6c2998b4b167a1bf43be806f145e289c7188c1d199a3b1476c8f511e0a023c04a809115760f6c0ba91c5150a0bc419e8209030244dc15893ce80df2da45a74011961e1e445a58765169e2cf402c8b1b228e01bc593953301e2046c1f8817102722da45878533167a289c6668ed917ee3d44a918461011e2edc0084139964e2bf456e81b0802328c44e98a2f118a1bf404085c5089217c492280f50abe2a14008833f0bea386411087fb0c85046e0788765169e01bca9980590f222c6c587853316962cf437e914702321df43a98ad3069a) (ReplayFast.packedGroup 6 0x210c70e4ac7a91e4ed44104ac59f421af435b8195101638da55acac7159e14542d18a6f002603147ba8455092226344e88ad6955b4a046d34aab9076465ca704aa598f2336ca3c4a9d8d06416a53bc4470d7d29b63c58b8294d711d44fe867d0e46484c68f8f47046e50ec42f92550c4a16ac1ee49fd9fda02bca1d46af81ee04ac8a541c99d9207242dd8c0720e219f431b8f47111a38dc6d38e5f0402014435741c98b762fbc0e44897a712224a293c51516d105e60bc86531f62433c202928d229216cc098852682f310144fe889713fa189431080370c3216cc2be8c470de621c494684050c4e436c1bc83310e9605e430893f10a4e158c21592ad20821f74b1a8dfd16a5149e97f93412ab905e620285b3229205e429349fd8b6621c462389fd06f218943a5847b08f21b7c01b8ff10af60f8419e49fd988e43442d98871188e4a342028ff50e5e32141c748978b6615f431294012a0211342b144058b66225c64584050ca64a62202c8970b6629b453589fd00424a2c2d989fd0c4e101467282eb27a929ae44b8b2d14da189c535872f0fd250a43428bc694d70cb444b8b2d0b66322c1c28b4b018a1d2c57e8ae90b662ccc5978b1a8a4f149c33348978c4e2d4c53681c9112e29ac3978a8b1542189c5a585b31f2a29dc5214a8b8c4a18845ff4a7793d2256c5698b33167a26ec22a857d23e2023c55d82db19ad29b64528fb894d7189c44b81c90e961fa42d9861716a62a845698abb2b9611e42be8619011e29969f88fd0912f07242d98627189e34acb218b5305b6586470186b195ce57320e4c5b313fa1ac44369643112e29ac32985b30cfa2b9c532847b1c4a0204a8d8625005a07249e04a6b8d6216cc4fe9643112e19f45738a539ce219f45e788a9833220f244bcc4f11511ac62d989fd00421ac4452886719de02c444b48a98c4e082a44bc6270e42082a358c7210b6627f43138fb92ae2082a313c623112e29ac5298c07167a189c44b9133154229ac3588b0f107e225c313957114a640e48db8bed16964d2439d87390de6015c4548a7114ee29b422f8533202122a63588a5314d6225c587883f0c4e55c49a4873900ae2ba455d8b1b05be22a2358d0391689189e6428623161e29ac529883f26921cec39c8897180e015c31386b095131eb4b2c4a6ba55629ac3f2874e94d70c6453592ab0e9e1f5c7f08623112e294c43893490e960de43f093e894d74a34955874f0fca189c552938128d632143f087d70f422ccc5448a8b15322a745358cf116252a9644b8a53270221c419f93490de651ac955874f0fc21f9473586230f422ccc02b947503722a944198b011bba279c3138aab16812a9659994750372294c9c093490de63214955874f0fc21f9473587d70f42015c5528b1516322b1415d8bc10c4e2ab2552d475265227d417d889714a64e04438833f26921bcca358c8525561d3c3f087e51cd646dc3eb84850f422ccc313838f018a2d2caa081b91f0a1a7c5528ab513c60aec7118ff9126e088c17182e1097e3b3400b5475a70251ac54253299666294c9c093490de651ac955874f0fc21f9473591b70fae188c02b9475037229d453b8533265151d64ee95410d3d4ca63139328a7034aac3a787e506314ca64ee88ef2c720b7c55a4aab955614cc6e28b14a557225c88351c7933e146a883d381112537de19f8343274e21c2320c1e526523712313c89707ca441c449862306f618a43a786270546190266ccca514ce0d149554c918cfa1c8441f87cf238e3dd411295791a1d294e9c085b30b7e17242e6857f112e3364a3a8c91112651eca53874f0c4e0a8c32088811d4a294c6fb89b48c830bc43209284949b56e4526834f15113e1e7c3880ca8f758f43a754758b662c3a648c89719221d3aa35c5c90e8a4d2286dc5b321b551963978ca0a8bb1a144208b6ea837365451eca3d248d503e3438eb4a80f0f3ca4f53eba076158a9f3c53324710a4636982910d99382e3df8e0aa7a358f47a353cf8b5a0dec1b78ff4a79316b4420887319660dec7fa5391811655ea9c5c5ad1ca94de6a8d80f6a1a7229c169852327912dee299858f16f5315616f8c5521a54d7eab493d2a69f226c73c874ea6970afc1fd43339aee3ad419986870de14c9639581fd0ddd4bdeab0882085a30b449fc495785ca255a055c57d015e02aca1252a188f211ec95052618b964982968c05716a54b3656e89bc9b571ca428f881c829722743e78daa80a7014c0a5800880a7014c0a5800aa54f190c32384dd1aa11a9669f8f2f03761a92952d379066914be39880da89b7009c27184db1b663f0c297454d88761c3c2cd882f257a34dc0dc81bb03663ed44668d3f09c613742a6849300d60052951c72501b54a1e60f91f6a4d30ee44425249906e52ec64f4d1388ea20dc6895151a6da15148099150a48b20dc29188a71a22520c683523f86f62872914c379272147ee1ba934aa3ab13f4a5451bf8b6e49c423a88a525da00741c491b1106e530a8c5c8410b7e2fba78cd1ad091e27425a8c68516a114a639085c3089212cc25b84730a51313642085bf1899072e42086b91e3207440e58fa8a31314cc465516186de0ba41019160a2d30d844d5516785d221043b0883d0d0e003a8b0c33517e2053e0a780bca2bf3c5400751558e3239727b2c8410b863d927c4c07d1c59)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ecc683885d2771039607281c91f062d2c3d28f950f424b441888fed168a1d6c41b86e90dd64ecc683846f04060fb42a1475b9f0a2b4c91f81a30dca287c2e1944f067e0dbca288a851542204459990c70372278c49b82f107ca2e049ec81db1bd20cf2372cb27247e299c2c68afd15ba35cc8ae89d7154223247cb8a8507d651f2188c869062112fe83789b1184e3642188c7a11f0607240728485236e2d1455d8b1b06221a447ba84550d5e4f6c57e8add0ada21fc4d88c27128236442f185df09aa00f425f875b1ec60b944d246af8b864fb2188cb4b168a072458d8b270f4a2d4c3d08f951f060c4407291b7194a1abc50f85c31eca2264372858d14ce4ccc1c292b48dcb2aec37282fb05be4ad44b896ad13624e0a372cad3143e0cfc5938aa11c3a3ccc53381a3150a3cc415d924313711abe58d8abb164e2bf456e86af154238746228a6723122b4a357cabb05f62eac95a96ad14cd0c468db8837108220fc9d38abb0dd23a949ed8ca505be11544d240e583923e0c3d291b70d5e3fb402b80e506222104421883f274e3a943728b0f164e2d145748b1b19122a6a188c1c9161e239435787a11f2a2d2c7c181c91fda039402b91b714de2b4c5938b4515d22c6c644858906222a6c33e8f7508aa15b44da8755131a1fd476a865895372ccc95a8f8d23662bf23aacb27136a26cc71889cf22aa370454291b315b90c4658d8ae9164e1e841c28fdf15fa1d547c68b330cfa3dd45eb8311083a5382549c07727a529be47286af16960394293cb2715d22aec53381a30a4d29a62c48ad691cb07247f68057161e21a62998b1a81cb1e847ca8f8303921abc43480e50f4a3a947f6805716962c9c3aac75515a5039659a946503fa29a42e9883b01ca36023aad1b715d22d1456e8a850a2a2c3c58d8dc1139a27444a08e310bbe1d548aa486995d22c9c35787a11f2a3e0c543801f14d221a44728a6690d31abc5288b4b0d5e29bc38c8acd1fda015c7c187a1156a21a480848e58f423e547c18a87003e29a45428b4b0b4614544208f831f2a1e84009836111ca2a3450a954122a92a361b080130e32058c2d18515120a263c4e980d91f9246b402d8d5c91cb1c6433e8f750dd611540ed88e4950f0dec7ef4a69a20251940fe83791a4220ec19a827723d529569d7889292731af40ca93fc8f3b0e2c7ef46af8f4a1e845478b5283933e540e4879d0d5e22262048c468d5f22247c181c90f3a0e2c7ca91bf0d5e0e243d287a1151e2ca2444cf8303921e741c58f9506ea46fc1c4837f0d5e1e943138c4d1fba2bac5348aff157a2a8c6118a868f3b3e0c7ca87a10f3a312c64f85b724922abc071479d9f2a3e0c0e487a1297a1e945a988992c9621d441b954f0dd11abe7ca81c90f4a1abc623889916a51abe3d08f951f06072433e86eb107e1e94357964b16a51abe1bf8e5e83933e0c0e48f95107e1e84a5e8aac83933e540e48c4b0d5e20dcb2988730b6616dc7f680570afe1bbe56e8afd1b4e421a372cadd1b4e0bec49c8a548d5f1e945a981c91f2a1b947c18873274e210c3d086e908f641b43758c4b00ae189c31b8f4724ea3fac0fd80210dde1abc07c46ef95ba24e46d38a930f3a2a6c5728afc8dcb3e0c3d0906d1f2a1ba4a5e954e83931b947c18f950f421bbc0e4867d1cbe1baa0e4c6ef1fda189c02b86e515ba07245a28f830f4224e44448ab1151a369c52ac79d15fa50dc52a4da7984e2734590488983923fb402b86270dca1bbc49c8b451f062d2c7ca801d1112404423a85b725d924e64f08c3116362c9c5508a672cda2bf2377cfed0c4e015c0e48b4b1f063e543d0884307061bbc73689388ddf52f4a7088431b4d1b967f681c91f063e543d094bd188e437c41d867d0d121b9437784752266013c007888f212544ce2d68841255a158a372c6890cfa16b442086270dca55747a3856303f6007497d844ca1bf21047c18f950f4252f4ae54b9380d62e4a472c49111ca26aa0e4c7a516a62b4c31387a11f063b241c68021070a2d147ca94bd169621345938ae915422a1446b8b33285619f47ba86eb08f64f0c0e44c45908631123d2c7a51695433e6668f508f4b1e945a24c019c42300491c5067a1be3d42832c5c702fa546c0794f959f2a015c7f64f95968a3e543d08a8f2c61416e2d1905120cd30ee9938a671082189c5938a85166627744d990c7154256342d68b0f18763cc455d4c3b86fe30ec8b0815127ba156a81cc5bf22e13e567ca86271fdb58c45a24f95968a3e0c390872f1f2a2d2c7f68b2720232a145698b3315d2235c5504fed9f061c847ca872f12732c9c434ca852a82008458d8b33194a2ba449c8afd1e7e02161c285c7010a21a254eca9d1fc31aa42b14f958e5a3e0a7c2c3db1132224a7c1cb3d16961e8c5a24f71908216fc9c888729d9b459c7c1477190820bc478987709c47566c59e477190822dbc826956909a617cc8a6803702a61dc2701c2f101623e744b192d704be526480484fd0ef5364e3908d929b7b1c847b84d1f886a1a82678c8790f4a3fe2677c8390ab933963988d2097ff38848d18882978351042ef4aab8b5a1c8439c8ff483a30c4c0e88be686272114555831296834b246de8e9e9023112439c85c320c90cc66048475096a0cc440886ee965f1cc46504b19865a2c56420883c962721ec3d78fa4959f) (q (ReplayFast.packedGroup 6 0x3bba1f6d253048906be64280df8d0a1cbc06f86ed03b637b41258a1c81bf092c4208ded274e20e4342872f01be06bc1f647d385b6107a1f6cb5319861e8437581db16321f4a0d7c0df035e11ec01b8ded1082092c196862510820f7206fcded04961a140d7872f071a037c1f686eb03b628765a98841274e0cb43e9cb1b15a62aec16f83411b7d0fb622a8841155e2d4c3d087c70fb600dc1f68883148626cc1968f8f161e433457e46e7ab621f4a1f6c5bb10ea189445640df871a1cbc00d846f08e6037c3e386e70fdd037e00d838d0b9e1cbc0d78685278a29cc420884310721bac0fb80a701be03da125d0df0e5e1f641c690e3035e0fb4342908d110246cc75280570c4e1ba422a824b143a2c0c9cd81170efa39be5a58b0f15a62ba464487550ad9216e5818add161e2bf487f84be8497437c39787d9071a438c8d981af07da42343138057109a20e441f884314aa216c1258ae9161e2c9c58d8afd285632247c6424b8d0a006c9e2824b14e639bc75150e3912a29546d650df8e5e1a143ec81af28ca1bac84681db0dd211543138a67161e2c9c55d8ed3178e2a82769c58d1da542ee5938b1b15a62aec5339189161d423634287d92995092e00d824aa0db2a847998ae8a077423400c49fd88ea27f2809c3b92a09404642285ab089231ca73ac7430a4639d43a74fed80360e1c0bb90bf02a24a727f5c10b0059378619a8de106793f7643c88869a7b01f469e4cef9fe2110c6774fd58b8e37bc0a4817c809b0dbc0268cb29f53110c2ae4f9983b643c2546c7910d0a2a32674c68508f21bc4674857c9f2b49f415e4f8f96363cde76c8b0e9e0f2d4caba8ab69daf1a2c2659135264256ca73fca2f1ad12b362cf806b1a59071642086b9038a07345664c378b7e2fb22a8c84125321d1c6988612848b0e2445182d30e8230dc73f8245032a1542703c423101610747034ed5908a2f443cb95fc9d9710ac2af4e7b9fd61baa0c5c67f108a062a72fc89f0fb2511a728c67f0f921dd26fdc26d28fe37ea60cc23718311f7e44992590fbe37a25dacbad03ca2ed271ac3891e0d387642088730ac20cfc7654dfb8d2a438a6eac5971baa28a461390131c5259cc8a74de186ee486a6c0c72b01b5143628686429abb30240a880ba9ab731cc0164d57909e305c4034d2188ce3e6421f44c58a1a1e9c2624d11984e3b5c3c48d5a821304d4098810909964f4a67dd6172c220cda3e6d51b0ac509f613e945484a71f34129877499872abc57e8a6715762c3c04b85871efe443a0f1c1e30f7e0f049574cb995fa2c3c5938581167a37ec620cadd1602290c4d3854715f91fb6452922a8f4b2a145a58aa1168a463455d4633990a067e39c928d19f6067c33f94c31971067e67d8bc1115a18fc946819f0b6e330c00e8739090a2d4c8db87a50fda012c5508a8516362d2c57e8ad314ce2d1459e82bb0a5a01ac3808633188227a4688927f0bfe17f422a8d3f096a2ffc2838e3498832d2c542870115a60aec5078a431882360a688c9a713d2152c72d927e99f7067c946801d0e722d4c67d832d16362d2c57e8b0f14ce2d146c485871486269c4d995992ba63b6456e842b08aa47ca67dc67f19f620fc5b74cfb865a33ea222c67f088933ee946819f071e5a941ee47ed8e7219f479b419fa51a33ec39c935d0fda20fc0cf846f1e95067e33f883f245e1bb40cf951299f71fb465cc67f0e7220fc02a804b088b1ae435b8197088a199a620c80526d62ffc26e90ba8c6718cc0da8a0f1807253c1844bef9d0a160421586432c1241ba5e0c739107e31025c9c2f10ac612dc81d851f2126134ca4b4b4d8e5a530a594cde118b92a363e38774926b2a3449a41d18106074257fc05b029203ca578c16306c2035a575c5ad1082395c9c58ff495b716b44208ada95cb3cec4f34ad78e0e39ec8174acd9f5200b255ec833249505e64208178947b097c5d047b385e22c622abc72d0b9222840778523234e323c5f69507003a491423784b70aae557a333c7751f1e1de230aca3d100903be30a8acd157a172439f88a110ea199c89780ef02da05cc7a18cb9006e107467d8bd108a1199e56685c90cce2fbc57246678c2a2b342e4873f114221d455e837b107e155c33a8ae48c2b2b3455e85c90e7e228443a8523274644e407786670a022b5c41b883f15d63444a4080370f8e187c30a802b22861eca575c73f1142148c2e48875157a44e40778667159a2b9602592b295af22849164acd914221049164abd8a46228439f85c9003a32e425b841d156a11448c58c4723b52ad62e48bec955f0cb49f847ed955e14f43f6910e955f4d742e78739155e2ad4b068afd24f2284c1c6820b256232aa55aca6f15e12abe31f8a6f15f91fb65a98485107e14b43f6863f155e2d345718b45167a0b7c7bd47edac3e2d4c5a2852d0eb64d7439c8485236e2b8c5938aa12c1a0b7c56982db068239446ab8a43148229240ed894f12b63f54477894120fe23248e78fcd19ae19a433d8b3d178a1fb458782832372027445993e517812abeb0f8aa094df300c537892511592a8e659946d2c152a6e1c18f0694df300c50988ad0712007440848e58b12391a434c09501222dfa42ecacf01851fd62ce8b928eb71e940e4862716a507260e480e5161d0fae1f5837900fa3a721f6c89914aa49aa188c83714aa) (ReplayFast.packedGroup 6 0x34fa584c0811aa9298e23a862f284929861b8807d03fa5222043c08714c6497c584859314c13b2e02d8ecaa6df20c417082e30d42001ca88536788923d84a7844a386ba128a9a4cc7f22354cb641b85609aab0e1c6aa527788e6445628f84b4a19b1a343e644a38e2206e42514f61908a43323d1cf612229099643e87a31e3e49dc3ff826522294ca600d8377005a4d9c221824303ea540c9bc4243848209dc1214a3d8d1a28f2983c12909a54bfe39387c7103d4b460ed8375280d47562e1884105e23c4c98288f5209a11c475a863b00620f8c8ea52c78f5e2df249ac2bb126a4d1a5b2c2bb16c947ce4d389b323e5423e04794b69b5f3ec48478e248ec321043b08daea1630e347ef4a23908216b451143c5878a42c26cbc67f107e365c7a59015088e184c099941d15553f5695b89ac8dbb19fc41f873b04961b7435b844725022c520a3c83f26ba16ec8e880211faa051a961c8a1033e1ce42e18449096612dc32f8fb0a56720fc33e81f2a5633efc7e34bb987ca5a645dc815123ab05349c74a1b912647543b947dfa2de286c31383db0fbd3aa641f8721181e3114754926f2562081c9969512a56319f43908f47101935ee73b93f6852b35ec9404191831a064414a52af91ce24a40f64f0982da029c07946678cfa3c2435c4273805a09cc3335275a00e302439487d124e94ab61c4936e9583225456046618cc24a62847d08f20f511a65fc8468836306c45334e979d2e3232143c9e91c623a7c135828702054aae2df88a119194a8e5058c1d1011053e179814ea4fb16b492291d1207a1a042238e4f1fe940f67f88eb512c513d61f0903c8967112425984b709ea4b0ca334b8d8d822e32930c15120f543468688adaa4b338947d8805b2a3a41ea254c8950a4a13dca4041d18b8e0e140e84145870a3f7c2548144a4a7237c4ff878ea48b491422393cea48b4f3c06090b6a45f05840ad9440850f0a1c46c4d478a2a351a3d4c7a9283548ae0f28dbe831701640c546d98db2536c41e4efd806a00c477e4daf8a3a513c00f4dad812e36bc7984c91a49a4c1a508ca110c952d6e3438b5a960f11e47b94ad995b21c1c5834b6790da22847438394968f19f46d688950f9e324459884f5168d2b160fb92c68aa700ac5b3827717a50c4e33e8ac4839f073c93d838317ae154c189504795d22c9c2d08b0f2a46538c3e7903388aa2cc25dacae9161e53ec5da8cbd20912e36223802d007204645c64fdd8e0a29c25c8ccf329064ecc01b4b438e6a407a582c15b2499026e471809b11651de63468778899f2c3c2d48b2682131d6c5a1408794ba164c58240338062044c019800d2066021c175939c810f40cc6428109006600345c8861f022600c402b84cf10be054c0a48151298a530416e8fdd010e11f465884430ab203cc07a838d00413f76019800d206600c402b84cf10be5314642861f0b8e11f2658cb53168a2a8423e82db15a62aec5998fdd0682171c5218563129e016c1838cb126c5133e81984cf0062217a819c03309961a2c823941f16930a0499044cf806600340898031099e0bc41f194c0899f015c30f8c85169e54dc1e9caa105b62b4c5878b53164e221c60f8d00821300cc0068113006220e40a8810907a640cca60410982a2212441c8033001a054c08980312256530408483b6806700cc940815303bf05448194033a50200cc0a981df099e411a5a1cb4916852e46089803302a62e44940912b283e411c0a884cf2067044c8959517021200b25c8d03300b22e44a049134a067111c340800d245e054c422811300625304175924520664a8c9155245a83e15940988c85076d48be4228113245e507c92294550ac9492e9a88f4b0a85491642284471e9653a2917c113245e111c9408153225548be42293510226054c895883b05d6512c39d922b9f7e56428edc339066e076c8ed521b816a4f4a901c5e90bca392c2fd88daa2530b7caa84c1b9062289c5c283511c32306c894431d944e333451789eb063a15c28f9c9d317dd326e3d48c9b1f6547c6ae38b4494df3cec4ac490f94de18ca45dc8bb121d476e1dc91da9d271c1c7495195812e0efc9c941bd837a3a7a896c7a906924fd4521895b13d244b26ebcb3d161e0b6c58d8ae91bae2bf28a0d57514f53aae7558a849d27117c0f280970b220d3c7499141137220c48ca4eab961e2ba45338eab1541476e95792ee9c834fc459e8e2329f6390455b4327812e0d3c1934fad9502469c0774cc588be160c43f4bb58e0e331253dca8515762cf457494fb0e0e2ed2046c60b0119153e2a78fad14f547065998afd194a43fc350414f8672053c19a51bfa7f245228d6c893074e053457c519790de21c42db874aa31b1d0c2564af3a31a2bcc564518d8ef613f431d8da9006200341034b118e621a1458849c38d0e1a2405a48b78b72480c23a89c3116e15f28b3cb0f19da2bf28b0c52d0bee165c696515582ee49828a6c7151ad9130e23a873106e23bec2618d75281d452ea41947681571cc423a85b9015544be397963e95872b0c4975101a2763ec286fc72d24924dd48df40b7907e2c5c1c180b6a19b1a0c34087cc89f31c8c33e8475193e12b427c9254a18b3334872809d183a4f2c443829306364312846d2f90ad92bb6acb8ad90b362bb258cc257020e00b2581c33d066e0ddc8e04a1da736))) (q (ReplayFast.packedGroup 6 0x15c58d80e515fa435c58785bb0a5a165456e86ff06320fc405b81470cfe30cc542802115761dd43b982bb06920794aca86bf0352065c10e8b1f025908960428b3d15d2189c5938b4b00ae2c6c0728afd21ae2c3c2dd852d0b2a2b741f88c8904ce02dc0a38225150a008455d883123ae0d240f28d3884cf2ba42ca86ff1666421c87f8d291d7a26a43c48e3123ae338a112cae90dfe0fc43138225164d07460428b3d15d2189c5938b4b00ae2c6c0728afd21ae2c3c37f83f1168a1d6c3398567044a2cca072cae91696021459e86ff0c4e2c9c02b8b1b01ca2d143ad867303a22c3ca7d853311c907460428b3d01ca2d14339875b15d22d2c37f83f10c4e322459381d1044b02dc0a38a85135e2aea0e8cb450ce61d6c8db8627164e2d2c02b8b1b166655043fe8a0f141a28544ee89f313a6342c5e4954317c210ac1338fb10bea3d1c3248283245d039604280e503a2089489d926115ed089631380571445074607285c7010a0c64313805703a219fc619883d25020bdc2239015224a2e8a072c5c715d22d2c0428b3d0dfe0c643138b2700ae2c6c5879669136a26cc4c689cf1c5e370421585f50ab902163138b2716960fc45748225108246cc07285c7150a008459980851542235c5a287d922761574420862700ae281a159d4912b9508963138b2716962ba457e8225150a02dc1258b33168a1d6c6b7422595d2189c5938afd0b2a015c56e8b4b1912190c5748719163614b44e789d1134e38c42a290871cba10ac41f877d1b79046e5a580b7150a2ba441f8627164e015c53385a3044a2b4c0d1811b0e42039456e8f1882370d843138b2715d2168c5a587191912015c58d8b3d02363c442fa8add161e49647d88903085657fa112d5511132189c5938ae914ce168c05b8a8500262d2c38c8c8900ae2c6c17d8225167a3c44587916f168a0acc6238c4915560dd42158abb1f9232f4ab342b3a36e2a141ad82fb1132189c593805716362b7457e852d2cda01ac3d289ad19520f6c1ba890702aa0354206808f04f20b5c19d422591323aa2072c0b7150a2ba45a587190c4e32249468aa10e4219f441f8b2700ae2c6c0728b0f101a16240ed893908560894533801306b63f244c38991199a24dc79889ab1576303c56942258e4219f4072883f016e4a344068939088e3bf40ed8627164e2ba4587858900ae2c6c2998a8516961c646448aa1264e3f7c5438ad3067e2aec9ca82bb0d721df46b58e6f0eaa283c50a84571ea224c44e9809d043a4144287901681cb1c8433e883f0b5a384205bd52d0e7620fc0728d2b14ce4ab456980b724522aec1a580571636089457e852d15d2189c593859515ba01ac16f8c28816f1cec41f80e51a56299c1128afd0c4e015c56e92ad164e2c6c05b8aa12cda309c4e693d11641039602b8b1b044a2bf42968ae90c4e2c9c2ca8add161e0394a9189b11366309c4e78dc11696234c44a967d2b310396587862700ae2c6c1128afd0a5a2ba4593859515ba4ab4569873b107e19f45a3824b16964a348db8b4501ca370455089cf139a27448ff925d134e256c4a08e3114ce3a142ef897b085612f455d8659115246e45484225a55a1cec41f8627044a2c3c24485270cfa2f5c5a3824b1cce36f432c8b4b01ca0acc508452780ae2c6c1128b0f0a66189c5938ae90e7642c453385a3255a548c59e89b11366273c2938ad51afa2aec55082df0dba41fc5a2448980ae2c6c1128b0f0a66189c5938ae90e7642c453385a3255a20fc22384892a4626e44d98961139e149c56a8d7d14d11226112873b216219f424442258c4e2c9c574873b2162299c2d192ad0346311c44a8c890c962ba4313873b188e22546448b4b18960e0c1bc8abb0b5a4ab485881a314ce20fc4e789d11202262c4f48e310dba2d14112875b209e1ff4135877d0d6a36f47fa46b5907e4d445748627188e22546448c4b067e2c9c2d1805708561ad42469259167a11648928b8c94d356fc1dc889324962be2293c627164e22545348b4a8913015c58d8b0f0a664ab439d883f0c4e2d1c7bb85271695089639d90b1255a189c574883f1696015c58d86ff167a19f4454844709120acc35c82250b5a2c3c7bb85330a4f07f429342258cfa1cec41f887310da08944468e3689132ba45a586ff167a19f439d883f091200b43be8c5891532ba45a586ff167a19f441f92ba8f37015c58d8afd0a5a189c56e867d150a121441f8b271542249457185cf15a60b7c63e8b0f27b649743cd842b29ca570425f89a3135a106433d8ccd123a25542ef84bb23a618c23cdc67d107e3e844548d0e8d4f20fc65584490d4e1e6a6c6c627164e015c58d849795ba4a2457e4489907e1d6c5a580571636189c55086f315d21c6437f8a85167a4ab47338a1115ba2bf4296848926ae369c65d448980ae2c6c2968ae90c4e2c9c2ca8b4b0e322a1495686ff167a2c3c6e08497139e299c4d38e85091239ba508d3410c4e2c9c574851500ae2c6c858801f14ce068c2d19383161e284429982ad1b1a149a9c1c67d0c4e015c41f8b071e36014441e53418c4e015c41f94dd158a42c49a08f1aa703003423b94dea6f306bc59f4eb786fe3ada1e6c8dd0799014e0948052971f01945c7525f80ae2c6a70bca29144e2c345c28e16813735a451889d3145e0e048768d1b087e026c4ba4d558872) (q (ReplayFast.packedGroup 6 0x33bc5d480e4844f189c5938a67161e163402b8aa104ce04e444c81a315a622545a580b7010a191c85d89cf07d61b944988a85003a204459980e527c64d8c34287d919c2089a133c13911322b4c05b80850c4e2c9c02b88371082530c56e8afd22ba2c3a09cc0b7010a189c59380571eca49c456e8afd161e099c53382251576582c550915d15a6303c1ba8f8507b620e43f1813884cf02dc0428ec31fb63f6478b8acf14aa0e2c3ec87cf01c9089605b8627164e015c58d918917562b4c6228aa0827337a419b403f80ae2c6c05b944d010a189c59386c303ca0c64436886f0afe16dc2e185cf067e2c3c56e8afd14ce2eac7988097154226c44dc89b31e1e3114613894112c2273c56981a319fe151487585df064e0c94322803f027e104c1dd82e509ce2dfa05bc0850e721cfc09c95410e5a2cf45998745150a2d2c05b8abb168a559c4f389db218e2a841d488c6827302143a2873f027202dc3968739251a07465428abb15a60d245a58b3d03ca2ccc550936315862e020e4ca67150a2b4c55d8b3d166619ac6e2817ba56e27ba09cc0850e8a2a143968b3d016e2aec0f283190c4e2c9c02b8b1b113245bc58781391cb256346fb838b154236b4533413980ae2c6c29980850e8a2a143968b3d016e2aec0f28739166619ac2bf85c30b9e2bf453391d9012e0d3c4d88f0f225225c205bc0850e5a0c6439f87450e7202dc44c8375232e1f7c1ed88990c4e509a05bc0850e5a2cf439c873f16961d1454286f315a602dc4338139168a5504a398ef6827302143968139016e219c3a283190c4e05d4984904d041104e609c80850e7e2b4c3968b3d0e722d2c3a28a850c4e2c9c5a2954101ca3bdc50b88c91f2e42f45334139810a1cb43a287392a1204e20a3c3e514f904e605b8867010a1cb418c874502721e841f282f114fa3c4c81e413995a602143a28a8515420d5439c8b3326c602dc43388650e7e2d2c3968b3d0de60aec3358e03261200740ed8b81125e24b449889db17d2283c35086d11d5a201205bc0850e7e1d1439c80b70b6e32349c380e58eb63d0205bc0850e5a1cfc3a2862707ca0bc44499427235a14143b3876d04be37a4a4640858c4e2c9c57480e5161e162402b8b1b0a66021444a8139028e02dc4698b3302f62cf418c952329f61be4335886f20ae26e4723838d12c21e846f295be82f702140a388d3154202dc09c8057163603945878533112a1f3c628824b14aa0ee48db90571da22aec16f8cd8828f04e40428895028e05ec3e78c5121c60f7c2008ef482f731140728085112a2cf418c886f12a20e2c7558aba828f2a1409c8627164e2ba40728b0f0b12015c58d8533010a2b4c0a38b3d0632548c38389b1136a26344f5817b09025a6425487a10f925aca0bdcc7f184e03945878085112a21b45748a850e0e53ec02b8b1b0a66189c66f8aa11eba171c55d8add15fa53f4700933923a62c3466290af171d051e31387cf02ea12a209cc627164e2ba40728b0f0b12015c58d8533010a225437987410e661c9c5428b33167a32b40f28bb91575046e0098af081cb021407287d71e8d02ee05d95010ab503960428895112d02165748627164e015c58d808514ce046c2d18b3301ca1b0c09c8899028e45bcaa0817b15ba2bf42968d2882f7312462383890e95051e09c808502362ccc072866b16962ba43858a6700ae2c6c58785331fd2441209cc0e50c4e2c9c574808514ce168c64480571636068c09c8b0f0a66051a09cc0570c4e021408d81d103462d2c5748b330e162c9c53385a3191207240bd87fd027228520bdd541270a5504313817a83a32c9c5748a670b461bba0e4c62703921e840bdc05717be44020a3cb271af62c3a072c057167a039459c87d9151e05ea072c1d1167a03945a58ae9010a046c599870b0c4e2c9c53385a31912051c569817b0eb655043fe8a1513a6351a0bdcb3d010a046c5998b4b0c4e092c79f414794ce189c5938057163622640bd8b450fb2051c4da822482f72104935862700ae2c6c5a58b3319121d4c3ad817b04ce2f220bdcb33108249ac5428057163605ec7fc8267987627d20bdc2d7136a1dfc44c8627164e015c58d85fb0bea1c2c53385a30bb6099c4f089db131e28347e4880108560ab415b82851f625104587813723262aec1ed817b1bfd0b5e5d88267a18e55420e8cb3d16962ba4042811b16661c2c3138b2703a21d6caa082671c6235b2133cb3d01ca21043138b2715d2021453385a31912015c58d89b513a22c8444c926b151e1f8c3f283df297e2c3c3228f3102aa2aec86c8dfe844b49bc44983db1e8e2aec7988b0e83a3021408d8a6715d2189c3ec814713a22a3c590414784962a140098b4b16661c2c3138b270b463224462898d092211549b481db025a0ea48b48ad2825b2a14550936306b6087a072cb4b15d2021408d8b330e16189c5938a670b46322402b8add15fa421c87f89a91762263469a8fc9168a092c542408596962ba43138b2700ae02145698899264e0e2c56e8afd0b2a039459e8ecf1666421c4d48bb11a6a2d143ec8a8e81cb015c58d808515a64c9c57e8ae90c4e2c9c44c8b4b0d860c647dc90d7161d02165a58ae90c4e2c9c02b8b1b010a2cf40728add15fa16542968225025a2ccc8438d29184e2734831412d844a1e840e88085167a2ba43138b271696) (ReplayFast.packedGroup 6 0x5ee2fa906115b9022602f80850c4e015c04484491445022602f80851782226456985b700d204e418c808926662c5c5338d8d1541022602f80851782225409c8319016e015c044961f01ae30cc22240d780ae2c6c57e852d00d204e459e91b70f49022602f80851782226444a8a8500d204e431380b70632372c2db8a67003a0e3c976845500be0bac09c8b3d010a2f0444a8b4b0e0222645698627164e4f540bd927e80d3017c09c8319016e02143138b2700ae2c6c9ae8c0f14ce2b4c0348b4b0112372c1bc945106de2a14550881115fa3f54b364089810a017c9ae8139016e02242e1944f003a12ca044c627164e021402f935d14ce2c3c2c6813900ae2c6c29980b70632303c0d18ad315ba2bf46b991ff139e2a844d389b306de0ba467f8fcf0112016c0478a9512c501a605b81390632303c569808500be4d745338627164e015c58d889527422b04a268add15fa47fc550405f82720c6405b80850c4e015c0c2805f112a59e49d08e730f92224c5338add15fa2c3c0ba8153044a18e455d851f181e415ca40405f830a04e418c80b7010a189c02b805f0f42035c60780691b9616dca28836f05e2051c7a38f4325da09748dd846d02161b5c0afc4cd0eed01a604280b702720c6406b82d7030a189c03485c3289e00741788f131e86120c97640698c4e2c9c04280b702720c6406b82d714ce2c3c2c68b3d00ae2c6c2998c0f03462b4c5a5805f0f562ccc57e8d73139e275c4d389b3119233fc7a98fcf242201a492680cb07f9035e042862700ae2aec06b8a6702be16dc2e18227161d057e06b8a6702722d2c02f8185063202dc04280571636189c436887311320cfc56981c9184a2a846c6815f03462b4c5338abb164e2c3c2998f3116d226e43fd924282bf189c02b8af50c6a18dc9409003006e057c8dd41c982720c6405b886d11322b4c06b8a67167a2aec5998b4b0dea02143138b27150a00740f292ed08aa05ec65140d782720c6405b81c90109017e09c8319016e021402f80d714ce07262e796ad10da21cc44c838503a1035e02f8b3302722cf45a586f5030a0c6405b80850c4e2c9c02b80c501ae372c2db916f03920e0c4368ad315ea2a846c68f47111a223c12e8a7d25020e9c0afc04f02163c6a06bcabb166604e459e86f50cd6189c593805716362c3c79880970b1a26c44da89b91366276c71889eb120e273c7e28dc502be035c113cadd044a2bf206bca85018a2ccc09c8b3d010a12143138c811e662264550835703460bb481d80d680bf2ccc09c8b3d16961bd43358319016e02143138b2700ae303c56982270f161e241258267161e0b5c533805f0b1a170ca278e47003a1154976405f961e2c9c56e8afd27b6391c23184611b3e273c4d389b313d233fc908806900be599216bc5cf25b5099e05b81390632303c5698b33167a2d2c37a866b010a372c1bc836f150a4d8c15d8dcb28a20cfc2db86270c6a4ddc667845508da15ec7f8833d03b608745df86d084972ccc09c8b3d16961bd43358319016e021402b8b1b0c4e20cc299852d161e2bf46e585b70c6a513c19f945106de333c550936308aa37744f38ab6844f02dc09c8319181e2b4c5998b3d16961bd433580851102092c2db85c31d4a089a125c0b702720c64607808525d232cc664422782722cf4587862700ae0214593857f0b86173c7238add15fa299c2318d9f139e27444d389b31c6233fc90880691521061609c8b3d16660c6405b80850c4e2c9c02b8b1b1102089c53381850afe16dc2e18b0f15ba2bf475282251576303c56981a31b3e47fc4e78aa1134e26ccb058cff1ea63f3c9088bf7112a2d2c03480cb0eb6550437a8c90830b089c5338b45236e2ccc09c8319167a02dc042848500ae2c6c743886d10e62d2c3ad954111320cfc569824b07060de45508abb1b1a0b7c29e82670a7214ec0c28533161d061629e82df16662d2c37a9541168a19ac2b482d713b627cc6ee95431e3e2f240c287a285af1bd44f38a0d194e1b0446088b520d5099e37a866b12e223a488889e7141a27dc3608264849704e418c80b710da226474395410eb62d2c5998b3d1e8232cc463422782720c6405b80850b9e59e4b56886d10e61d6c44c83851e8104e605b808500ae2c6c3138227159e173c5508267107e210456e8afd02720fac1258abb236e329416f9249164e2c3c29988ef12e224444e789b118622fba09cc267107e02141138acf0272226444a80b701ca1f6418882d684cf02141138acf0272226444a80b7247e5ab416b91b7168a0394133879a85af015c34287d90dd61ba4239846f1b520a1614f8ac884cf02141138acf0272226444a86a701c9089e09c889915a622545a580b7010a189c59380571636299c1138267161e0a1479985c3150a32cc55d8f31256e26e2142c627010a02dc09c8895044e099c58788431132068c5698b4b00ae2b7437290ba84cf210c7364227827222645338ad3010a2a841138d8d08ea22543138f4725f6223451a801c844f299c3138057161e089c2fa8add050a1a143ec8266850b02143138057044e2b742e18b1b161e14cc5508a67164e46dc1428abb1e620b7c9f689b1194a25c2142c085143e04e444c8895016e189c1f594510a520392133c0850b862a8413381391132225405b8627164e1abc37586e903b611547698abb07d6)))) (q (q (ReplayFast.packedGroup 6 0x2bf40258b1b15ba14b46cf91ff139e2a844d390fa818343bc01f8b670b5a012c1ee4055807e0144399883f21de2cfc0cd922916ce16b4070405180a20cb441f805f15d22d2c028805501aa1c840608d2b14ce48a401f8b2715fa2c6c03983dd139e0ecc4d3966d15410356593803f155e2bf45a98b3d00962b747c540c180aa20fc01f8721018216ecb298c07071622b2060cb4b00be2ba4542871900a22bf402a8b270b2a322441f8a6700260304718898d2946124c22a842b1eea36f43d0944881832d2c028805500be2ba4042c9d1065a01ce593818115f9015601f8051155e2bf45a5805f15d220fc5a984050b66299c2ce80550e4219f45738c4f179e2b4c0d48073150a123c4818a45010a32cc044c2db110d0216533805f15d216cc41f8721189e19f45738bcf035201cc542801320e20cfc57e859d154239c41c7806b0c4a06640ca8d85207d01ce01f8aaf16a6474454d82db1596296a02ac83f00be1014533801f0b6600fc0288b3d009601548e88e3524ce2aec16d822115a62f64550405580a22bf401f804b163614b402f8ae9167a388c41f840514ce16742d98691150a004c02a82fb22e22b4c1b08ba700e62a145a58ad305762ba437f8a43148a24c44f48e31036242446c1880504da13740e088da80e700fc7118051155e01a64418b5280ab20fc02f840514ce2ba45428013007e388c0288afd0b3a2abc5a98aa106b601ac02a808f01aa23f460e888280ab017c0288afd0b6620fc2028a6715d2167401f804b163614b4542801315420d6c03580691c462abc5a994eb0afa11549738a8500be2ba45a58b3d0dfe00fc711883f080a23144f586d524fe079402a8abb0d7e436c0d481b080d310ac8a2808f21e615f2028c05f107e01440349173189a40842028aab0e421894354907b1a4a2c52034c05100d2222462540698b5a017c41f80690d021a0ca7595531fc101a641f8721007e2d2c02f8ae90b5a014471a8a850e322dbc726883f107a4a0422387210b5a365c02c8a7880a316b45a5805f15d220fc01f8b5315a6014459388ad10da301c39d8b3d1c462a148eb8a0b254630745a28ec50cfe3d2c02c808b14f101462d6883f007e0144390873b00d2082c54e886a80d30144390883f00be1014060927c80a301440608051107e017c2028069188e312c00f86530c4218946d78037291e543c10081a7071e51843b54051907e017c2028069188e16b43298e25202a014458a40699896017c41f867d248a193c6d7405f907e00fc02f8bc10b6e021403488ad00e61124a574073807e017c5e085b7010a01a44568ad30e7220fc6e5833f0d222d4c57e8aaf0c66083cb09837907062aec16d8aa105be186458d80890a5a17fc2fe807312ce252c8e78c1311b624840df8189277d022639c883f00be372c034803f0c660de455d838315420b7c5a98afd2c26299c03585b7010a0b6c5578b1b0a5a01cc4d1894b0a96304c21581a90d7a19a49df407396a60b6c60e88eb044222143348b3d0f42327a034c03f00be16dc0428ad30e7220fc6e590ef164e01a49ae836f14ce2a840398afd011210ac06b8add0b31035e39c80c90cfa530a044c03f00e62abc02f85b7010a1ce441f90ef00d24d740d18dcb28a22c9c5a984f92b8e3f5c02595750a0e2b74a314073807e017c2db80850e7220fc877806926ba068c6e59451164e2d4c357844920322dac7eb85f5236e55d4283946280d3017c39c883f007e16dc0428abb05b62d9c03484491ec2519a034d61f15420b7c41f96ad150a00fc5a9805f0b6e021456987391b960cfc57e8aaf065a2c6c915852d157e2cf43348bc480bf01a455a8069251a2a8402f8afd00e62aec5878691164e02248d38a671ffa2eaa044c03f164e2aec55082df155e2bf45a98b0f15a633547fe8f5a80d300fc02f807315762c3c39c883f0c66584c5338097011201a459393611362309c1d4832d15ba5662044ca6715fa2aec01f8b0f05b64a3461f8aa080bf1abc02f407380be1abc06b836f15420de401f805f00e62b4c9ae8a67161e2bf40cf80ef01122c9a06bc03f00be01cc569935d14ce2c3c50f96a515fa2c9c94680b7954202267fe915c80e70dd48138d3d143e18ca02fc03f16a62c3c39c883f00be4d74533807306ea409c03480851426388c593857f00962bf4557888302f6290c5238e6113a635ca039c05f0e7220fc01f80732d4a17241bc9451258621b2039cad300be4d745338b3d161e1ce401f8b53164e068c2c680730b86012c57e8b011ae605ec8ff89cf13962a844d38c1d15463644404842b23e101ce01f8b2715a6017c9ae8a67161e1ce441f80731966514455084b300962bf40bd915c80bf2cf401f8b53107e2aec02f85cf2d5a587c4929079150a082c5508ad3067e07947d682df1b7e2c6c06482ef17a24d9a02fcabb161e1ce441f803f14ce025c02f8069164e02142e1804b15fa4d840bd8bab13662a84521933b1d89021641f873900d2119471a890e80d322948d4405f95762c3c5338097007e2d4c569847d0b922fb47118cc324f242845328aa0807f015c3138b1b164e021402f806915760224587853302f600fcb0992ad14ce232c569403f80ae189c042813900be02240bd8b3d00d22aec18c80b7150a00fc44a88992176587c0c280d700de11120c2d0790b9e112425980e90ac5) (q (ReplayFast.packedGroup 6 0xb7c02f405195763f7c1c28aa105be013442085c7067e00fc3ce82db150a2ccc0288b3d00bf29bc5d640519fbe0e142e3803f16a62aec026884110da1e7419f8051169622845428ad305b62a8416f805f16360bbc2b48a0500de46dc6588fd10cea023c940951b26bd01be8788ee12446081a02fd22b255236fc59e8f991949014655d8aa1009a2ccc9b1803f15a62d4c5b28a84809b00fc41f805f009a3214569805100de1c8433e808d186e2d2c05b928b2c864cd4550880d15760b6c064ca8503b627ea05bc06f00a202342df9071190a30dc5a5867d0e422b4c0268b0f00be2ba441f803f16a6299c2c880c9150a123c52280b71966203419487b327aa2c6c3ad9246816f01bc028808d186e2d2c0268b0f00be2ba45338591190a2b4c41f872101922a142478a450b7e41c433e803f16a60b6c1c79423236a02dc0e540c9809a2c3c02f8ae914ce16440378051011a16fc8388c85186e2d2c33e8721007e2d4c0e28379039e2aec16d95bf012e256c9c98a43163646d405bc0591689023619680b7190a017c574804d161e2bf42c1806f0cfa1c840288ad3007e2d4ca118a4312b626cc83784550dda3dd40ed87a1011a2aec661925b25162a82046c05f15d201345878afd0b0600fc642808d016e508c52189b320de11545228b4b00de1c840288ad3107e590c5b88a67091e2a1205bcc85011a2d2c02f8ae9009a2c3c57e858300de19f4390805115a600fc5a9883f07720b6c6a687b32c862a1458d8a67091e26d452280c920dd023602f8ae9009a2c3c57e858300de19f43908051190a20fc01f8b53251a501404683b905b635343d9880d1636080c49c8e71085610740bd95d2811b0cb441f805100de501494688a100be2ba40268b0f15fa160c01f8aaf0cfa1c845a9841f15aa203410189391ce210ac20e95d31eea268c3d08c3480df01446428ad3007e013402f8b3d00de0b6c0468b45016e2fb461b85cd2b62012c00f8eff1646107a046c03f190a01bc5a9804d00be02340258dd6811b1d9433f804d00a220fc06b808d226a572a06bc05f167a014461b8b4b190a00fc03782db15762b4c0268b5312da44b499a8a84816f017c02694fb15d200fc5a98d43169501be59e8051009a017c01f8b53016e2c6c037857f17da2d2c96480fb2c4502de41f804b2af602342238771177a54d2037c2f1167a00fc5a9806f148620249ea8b4480df01440268b0f00be2ba441f89b313d2469461b8e3922c90146642804d161e017c574883f007e2d4c593858900de299c23e8051167a53ec1788e39168a55d484d880906f2290c5428707213901460288c8500de00fc026847d0cfa1eca028d28d007e02dc642806f009a11f402f8051107e0bc406b867d17e6203449c84472565035e01f8b1b16a601345878c85164e01bc299847d00be2ba42c4883f167a548c4d98a4310124cbc5a240b7807e3214026806f08fa299c0288b2715a62c3c02f8afd0ba632cc05b406f809a2c3c02f8ae9164e162401f8c8500a22d4c41f806f15763d7454388ad15fa04e433e928d01ae0c4c406842b04060cb47388b1b15ba10746c8817b9eea268c3d08c1d248d04e601f8aaf009a56c457e8b0f00be2ba45938589190a2b4c5a98b3d00964694669900d16362b744d889b307860f046628941139e2df42f1890b2106467a06bc83f0cfa2fcc6508b711c0e3fc2037c03f190a01440268b2715a62d4c587805f15d20c541df928d154201bc54290b12b622abc66a86e719a62afc5218455167a19a44ad92d90dd901be6428ad30692083c18a8051009a017c41f803f16a62a8416f806f167a19f47a4880d115a0c4c0ed86751b7e3bf458d8f87272a171c1778bd280df2a8416f8c8515a60d24107803f16a60efc18a804d00be20fc361805514f645043d0867f00de129c7be40c9a962491a02acb0f15d22c9c2c4881b169501460268b0f00be2ba45938589007e1ccc3908b4b10362cf2026c05f107e01443998055009a19f494680c9204e395c6c985ad14a50326028804d019219f4399883f01ae0cb42d68b670c5e2e4206bc0510e6620fc8778ad30192299c9468aa1164e2c6c06b849681c32b7494440d780a2013406487330cfa33cc41f85ad16ce495423c81f281930144026928d1542017c02a80210e6620fc01f8b530b761fa4b298c8f1cae2aec19f8ad305be032458d93f119fa36fc7e88a4303b6023c4a785772906202c7e381a915fe0c1a064c7e91b2620fc2dd8e570e6619f4679928d004243bc3179255082a4a848328e70809b015454280510e6620fc877805f15d200fc5a98b3d0e0e01342dd8b2d2ca621dc550833f06f62b4c55d82df1b7648ac5a28b1b0cfe1e44a1980c905de18bc1298036809b017c5748055150a2cf4383803f00a21ccc41f90ef164e299c026902711462ff455d8c471542079457e8aaf00962b7416f8933163614b40d48a091efa19cc5a2404d94ce0144399883f21de017c56981a3018201340649245189501360288733107e43bc593805f15d2168c02a8a85167a1c1c01f8b53009a16b49e48cb320f6023c08d88fd05f23074362404d80a21ccc41f90ef164e2c6c02a8a8506c2017c57480130b462bf456e852d1b3e47fc4e78aa105d201341b78ade80ab0144399883f21de2c9c02f8ae903362cfc5338ad30b46015406083791896) (ReplayFast.packedGroup 6 0x10fc350408d81162aec5a5804d16661c34107805114ce2c9c2c6803f16a601544208d8911062d14414882b0d0a00cc6cd8eb72b9626c49b189db0d421a7c215877d24460982045cb4b009a2ccc386805114ce2c9c2c6803f16a601544208375143e2ba4644808b011a02de6c48dd3168902366448b4b16661c345938a67148629144c58e311f92528c6b6842b08aa550450c8b508117163458d93f1248e14cc30a8e1f148e0adc15889d320b5015601f8b53009a02340458a8500aa2ccc5a58b3d0dea19ac7118ec5148627a46e28e9f25a22aea046c08b00aa0144420804d007e0234242896d0e9616b40bc92e0811b022c542803f009a2ccc5a98b3d00aa4fc456981e316960aec58d86f50cd6388c0288a67016e2724848808d161e4b2430a87a9102a416452484dd10d23dfc2c68517133a238c45980ff02ae050a05bc9eb148a3b12046c03f16a6013457485c300a2022c5428ad316960aecb0c801d00aa4fc45998b3d0dea388c4208455110629147188e9b100a55042838f0b11e9022e01f8055163601345998b4b167a1bd43358e2316a6022c569808d090a170ca27906d15760b6c11082df2552290c587895b13d2335c6178ca6811b022c02a80511082013401f896d0b5a05e429883948117083c01f805527e22c6c0268b3316962cf437a8e2300a2299c5a983f10712020c574896d02f22c9c6448ec51936290c52285fb0bf20a1a041c8410b86454a02ac841007e015457485c30106022c640874505b1022e0418b27007e013402a8ae90b862ccc5a58b3d0dea388c4208a8501162a849b1808d157602dc07283ab024d02de0198b3d007e014453388410a7a01345998b5320062dbc3458c852ad22b4c26980371f2e18ac4b5828b161d02363358ae51b89022e041803f009a015457485c300a22104045964d1e2a0e541758f13001e38ca045c083007e013402a8ae916662d2c59e86f51c9a170c74b4083807e2d4c026805515d2388cabd8083011a1e640458f71189a58641b78f40811b00fc711804d00aa2ba4041957b088610ac30588412196457c3b895148107014401f8b531e663a9ca278ad305b62aec30c95bf12b6290c9fa4055809a2ccc5a58b3d0dea19ac01f8e2300a2299c2428055164e05e4abd8b0f29f610ac2c88bb5150a3994abd85bf10821df4aa0808b184a446202ac485167a0144420804d007e18fc02a85ad010602343a58df0811b16b442084030a620234a2b808a811b16b41d98ff4810700fc2428b3d0c7e01540288a670b462d2c28a804d16662d4c6d785f515b611544dd95e313d90146420804d007e171c028820f2d5a42c44f291b315d21bcc3a0808d157602dc0418b27115a0fc42a88aa1018608c4789883d0fd64332061c2df009a2ccc59e866b007e388c5a58b1b27e23b145218a4513ba27a44778e3105da13643608e4b01ae040a05bc08d15760134599805123662cf4335803f21621d047118b4b13ca1bcc42096ad15d2083c16e80b7164e22b464483f101862c6c9f88ec5148629144f488ef1c6213643608e4b020609ac06bc9470579030e02890b10e822104b568ae92366013437980b7007e2cf402a8b2710762ccc3358e231696171c118862f0186329c22a957d144257743be8d6d141e0a544ee836881872cf43358b4b0de6279c4f489db141e0da46b6877d14f2572a05bc04d166601448d98b3d0cd600fc85887411c461bcc42096ad15d22d4c2028b0f1c82114cabd89f913cd0236178805123662cf4858874113ca2104b5685c7007e020c45680551d022dd428087e6810700fc02891b321621d04379838d10825ab40268b53080a39047b8957b0d5620f2028c04d007e01441bd8f69190a023404182f1016e030c4568e2319921df47b840c380a20dec0468f6905e202dc4208b6f25ae02c45878b3d150e171c01f8b530e7e228457494fb0fd62c9c2c4909b168a3c4c82687cc816f0134599808326c62a840468c8515a601447b4837b150e171c29e80b716ea02c47ce8501281a0ce205bc03f27e22c6c59e86f3150a01345998b53161e14cc05b8ae90e96228471d8b26816f0134599803f16a6121439f8b4b25920a2c5214083811a2cf401f8c8500a20dec2e38841009a1d1c174808323562c6c0ea81c7032a4d0c5f89109161e023c1dc85332846290c4d9857529f612540a293f90abd023664280511ed20dec54385c7007e1cb43938021115a198402fc04d28ba0392028ca850b8e21040268b33007e2d4c55d805f167a07940288f5f11462d2c74f89e713d6291476287471e762a82028c05f00a2013401f8b5300de030c39f961880df2b4c5428abb167a079401f8b53009a2ccc550820b26621cfc4618ae880bf2aec42e8aa105be2a141a1804d16664d8c8ac885d007e2d4c55d805f00a21c9c870872d15d232241f88aa105be2a141a18b4b0de6171c0628841109a25644c489cd141a29047b7806f0c2e198c9f888830f420424ae582b308f22bca037cb27161e41442c48dc10c9617d409d855d02ca10aca66405f957621745508a8500a21c9c5a5804d16664d8c01f8b5316ca2b4a028cabb150a171c420804d166600fc3ce8fdf05b60cfc1c28aa126c60144587805f167a3b245748713009a2ccc420805f167a0b7c01f8b5300de3fec8db86851c2101be420804d166637743348e1080bf))) (q (q (ReplayFast.packedGroup 6 0x2c9c93b8ad30346287c19f833106de2a849b182f101ae023402d85630856019c587858d25a615842fa86a30c8e272c4eb945d183a23245a28e2111064bd43c291a31a7d02363f98713161e163404682f101a6023c0619043139e272c4a789b3183a0c1c9188887052620cc1dc8c630ada3a6419e886908aa08142078fbb0a8600da061cb0f0b1a0234069809518220a4c05d864b1806273a046c8fd120230744e780fe811701540288841009a2cfc94687610115020e02a918b164e1c9c0288a6710820134599820f003a020c55d8951251a068c550902326c602342d68c4718964b4c1988ae90b46030c350842b0ac6016c64a8d0c81870144533805523162c9c0418abb011a16b43938c4b041e0074623833115d2168c009928d15420134599884112a22b4c17881a313c2278c482893702363434096808f00b6076c8998c190679023601f8b5301062aec02a805114ce462c59387271082254456982f101ae068c3f98b0f0b1a023424280c313b2278460e89d301ff0a4c71080fb8c96410c05d40d790822ea48db40c3809a2ccc0288a6700aa462c593820f003a1c9c420808315762544569803f16a6068c9468aa120464d8c587858d011a170c29e80c32602307424282f10fe6220c71080d7004e00947b68b450d0a2c5206bce21052602ec3258ee7139d02ee64380ba818712142c687f3105a20c44198c0101861a8434f842b09c244e49b785071cee41d2061c9d913c2307463189d30526192c82180bb91c6556a046c05114ce01548c58b27161e163401f8b5301062aec9468aa1009a2ccc393884112a22b4c10793632046068c574808d01224b4c05d882d10660b8406189d9183a33346318293210a21a2061c05114ce004c02a808315764a34550804d1666462c393884112a2083c9b190230346481435088b9087251745a28a3f11b6019c64b40bb9082020c55d8055251a2a840268b3300a2299c8c58b270e4e254456992d3161e068c107902326c62ba404680950176004c2c689e113c624144c789d3126e255468685092086420c9a391d317320abc5be40bb80a2299c587805523162c9c0418abb0e4e21044a88ad3007e2d4c0d1804d251a083c8118b3326c62a84574808d012a1634350842b28ba46dc5a28a3f0176343402d80670aca3db42fa8c9c8177456447f408d802616340268b3315e2419c47f88fd12022c6c4ed8ccd139e1ecc2b9864b0cd2121c350408380aa1c9c18a808b17fa020c550408b80aa462c3938051108200fc5b385ad08f9020e0268b3303720b7c0288a67069e015439388411146395c7068c470afe2ba45878013012e31ec4a981db03ba019c87891b7168a329404189e3106a1a8451f8d5f1aa9020e53382df069e37e202fcb3d1c4619ac320405580a2013401f805500be16b4041872f166a100c6238ae702f235745a68c092aa6194c996408380be16b402a8051009a00fc00e8083011a05e40458394811b210497d8dcd0e5a1952045cad3169601349f18a850b5a01445338841166600fc5748179164e22b449a8c8d26c5020e02f805501160dd4625808308f2524c36f8ff10669020e01f804d00a2015402f808b07660dd462585ad1082302c533801d01062ba40bc8b270b4632245a593e3166615f40a8808d0bc23ad434380bb006e18ec10285eb19d248f205dc687150a004ca868f2503b610ac633812c811b0f5c19990310fb62162045c04d00be0154028801d010616b4420808b06fe312c36c857d02a202ea045ca8500a2299c55d834f009a017c0bc8ae916964f8c2d6805510822ccc550936305be2b6c5338b270b46115423c94a32b9626243348ddc810721043f692fa80bf01545a5805114ce21040268b33007e2d4c58780830c7e022c54293e300be0fc43f6902120722ba455d8aa126c629340098591012e0b7c4a98c7b00b6019c0f090cb16364fc4299939320ce387c1e3904502d1017e026808b00aa0234766805e811b022c5428b4b15a60aec01f82db157601445338a8515a60d845878b532596259c1fb408b810616fc587805500a2299c01f8b530e5e49ec59a8c4d15422aec16d82df1c3625644ad8c7f148647dc8748e1c810700fc5a98b0f00aa2d2c0288a67108214f40268b33164e16340458a850e5e0234629838901062ba400f8ac50e16030c55d809707522a8411582df068a076c7698f0f26560c9422d89db12be256c48d89d314863cc42b790511f663a54149882f1e9a181c4ca8b7c81870e2439781110a3902360288841007e22b4947847c811700fc02a8b4b00a20134599820f011622b47b28f3e811700fc587805510822d4c426808b0f420424342808d0066572c2658a390ef60974130408d80aa213401f8b53161e022c0848b4b0f5e1ec40288a67164e16340268b331636023455d8375143e2ba46448b290e1a26d44d98e31139e416c3c59096811b2c3c01f8b1b0a664fc4342820f00a2299c593858d16a60134599834f012e3cc49c989b1078e31fc5be8b15178e0b74550936312e20c1c02e9004811701445338b270b1a00fc5a9808b1576025c0468b1b27e23dfa046c05114ce022c55d8097069e2d2c0268b330e1a083c593858d007e2d4c02a853d011a290c52289dd12b626cc71885730ade3f142b5882f106614dc29a81e103ba467445a88b31d6e2df44ba936308b6) (ReplayFast.packedGroup 6 0x4bfa06bc08300aa0e2c06b88a30e4e21d206bc03f00a20cb458d804d157601545998ae9041e0084a96809503720d0c16f82fb01062abc5a592b5168a035c0ed807307160b7c87a817700b603e4183808f1d71035e3428b4b16362ba4028804d1666035c039c07315f9035e1c5804d166606e4107802115d200fc0288aaf15fa2d4c87a817700b603e461583070b06252c5878c1d1bf90256028912115f901ce5938add25c601ca041c055157601340288afd21fe2ba45998b3d010616542c18b27161e02545428e6915424e9c64588a108090256574805115fa020c2c18b0f0b2a2c9c01f804b163614b40268b33167a19ac02a8b5315762abc1c68a811c4610149d382df11de290c11088a502ee1894310888b006e0ee4adb408380aa2aec57480d7150a03ec55093a7213e2d2c041809481f7014457e803f00962c6c296804d16662cf43358b5321fe2ba455782df010a25c4af688eb13ce2b742fe89d915021a6c5a581bb036626ec22c8b8e81af014457e804d00aa2aec87f820f2a2a00fc028804b1636013457e90ff16a6210c1c28c8b10e61d2c45188a115a62bbc59340c380a22bf403582df010902560288afd007e012c58d852d009a2ccc59e866b15a62d4c55d8aaf1696388c1108a431482291452489dd134e27a447791df1c6223240de90868117014457e803f16362b4c5748a670b3a46545a9405580aa54b2037c05106590156028832d009a2ba40288afd1576299c0358055007e0b6c2ce8b5321fe2abc58d852d0a92309c7fd405595d2014457e859d007e013487f8aaf166601545a5870b00de020c9d3806b05be02140d78079194a55048898b1a810b00fc0288aaf15fa01345998b3d009619ac58d852d21a9020e1c48051236221c445280d480df2ba40268b3300aa2d2c385805115fa167487f8a850026308c55091711912124c4c6808480ab014457e804d1666489472a8a8518462a82028c06f0116015402888410b86383439f8b6680df022c02a80511082013457480950b5a030c5b38741009a2ba404a80510b5a022c02a8083018621045b3928d00dd030e2d6884111462bac868886c812b022c55d804d1666020c59e866b00a2299c5878095150a2af47494095811601540288841007e2cfc3a08b670b7e11f2045c04d1666020c59e866b007e01543f9805114ce21045a9809501162c9c45092ab245a4a44550936315d23424542801301862c3ca7d859115ae10ac21784392af62c6c2999157134a44144c382e105c61ef424888b5238d030e420805501162c9c450804d010648b495585bf00a2208c7fa408b807e2d4c02a8083012a2cf40288a6710820134599863f011615fc2d1858d2afe14c45748b0f150a007439f86fb19664d8c0618b452aea202452189dd13d22b4472d8ca6812b21048db93ef05e21dc40198f132132507ca1a904d1dc2095cab4877709a602362648036811718fc0418b3d00aa01445338841009a2ccc01f808b161e16b4abf8ad3034614c454286fb06c2023457480950026076c06b89ed13de241449b80d9025a087c02d836f0352561a06bc05114ce21042d6863f007e0154abf8531150a0234574801315a6020c59e804d16661bec5a98ca325de1154aba857d011e046c48188c52a1204b2046c083167a013459988410b5a18fc01f80552afe14c454286fb00a200740d18b530e7e02340618b451e0e3afc64c40c385e216b439f8cb3108255fc298801d23aa2e4c7898771209a156475a935e811b210431f803f00aa55fc29880510346279c4f689db13a63b7c046409580a2299c420805501162c3c2d6957f15a618fc01f8531150a0d840d18083167a2d4c0618809110e02545a240c39486291c48089d3198e496204ac8410b5a020c02883b922120bc48018ff51e2642da045c63f009a2ccc0418b3d0cd600fc02a805114ce21045a985690116170c57494fb0df2394c04a8ad311462cfc1ba8a85154e004c8ab88fd130e358480d8a43110e0ee47ab808f0ae626d44f58ca303b605648848aa0812b020c59e804d1666022c2e18ae90df200fc5a9866b1ca615a4a7d8051003e01545338163012a2a143a080d703b62ae4061967713d9035e1bc8569029e090c12081d717e244241dc93448187020c59e804d1666022c2e18ae90df200fc335952f227e14cc3b88b1a812b058c37c83610026455c4e5892d11fa261c821811b01b23584048809521063e9c91b821e811700fc5a985690c7e01345998083167a19ac02a87f300a2299c420957f15a6068c2988a850df6078c1b0808b0186273c4e5893113d230748ab88151012388444194fb0d962d145be873f241e24ec6598aa1183a0bc4b578f130072093c0d5913681870144533884100aa55fc569863f007e14c4542836101062cf40268b330df6068c5a985690c8e192c2fa8507011a2ba4a7d801322ae23f44c380d91d964122046c051003a2a140418b3d00aa0134599873f227232cc2159363205d022e4ec89e1183a455c4e98e2108be03ea041c05500a2299c420804d166600fc5a9872723162c9c0458a85003a020c3898ae90b86383493b8a1f1eca2d9c56981a3067e0dbc1988aa126c62c3c2c682f101ae023402d8561018617d481589e081870144045801d009a2ccc54280830e262ba402a87271082170c7068b671eca00fc5a98a672316)) (q (ReplayFast.packedGroup 6 0x4dea042c03f16a62b4c587808b1486256c4d9805115fa00142c38a67018615fc4988b1b2b6201540268acf1542032c59a80851576329482940cb80aa2b3c550872d15a600fc5a98b4b009a2ccc54280e526c649441aa868515762e041bd82f103b64a92061c03f16a62c3c02895b100aa1e84711875b0e5a2b3c34280c70dd62a8422a846f03b64cc42ba8abb011e0dec9d98ff1066e0f8c683408b807e2c6c5a98055009a491c3d08e230eb61cb43428a1d018d00165698b0f169600fc0288aaf009a2d4c5218a41148a26cc4f98e311f1e00143d7846309d213b459e8d0b010a2a149f18f92810b0154028803f16a63e2406f96ad198500160268b3300a22bf4587803f1636290c4d38095155e56c404589b31f1e115452389d3148a38c44ee8ad316960154242808517321e2c15c80c3167a1cb4002846712fe26740638e9b10062a1428b863f0bee191c4568ec30345031e3d08cdd0eb5001601f89b31f1e269c4ee8b0f00a256c402a8aaf15fa01345998003000a10d433780c70aa902160268b3300a22bf4587803f1636290c4d38095155e56c404589b31f1e291471889dd169601542428981010a1e2c0618467086a19bc2a480c79b221a74a778add27c62a842e48c6a81872d2c5a9959b04222d0204ac43d0bfa3642045ca411282290c4d385ff0a8e04742f1408593022c3c01f8b1b16a6290c4d98f51011e3e3c52488c9148a2b4c02895b116962abc57e804d166634fc0458a67010a2aec16d809d013e45b492688ef062e0fda045cd3f134e3004048924d16fa45b43d883c111de06448a785490196031c1fd408593ba00fc02895b1169601542428aaf15fa0134599837b0b9e021459e8467166a2b3c21a866f26c64f8c350408596962d4c335959b0dea23bc16e91da810740a48b640739c420a4c5be4055a51a01541788aa100aa02141bd804d16660254010936300e6020c2dd80b11f3a2dd419c8a732759020e041806f009a014457e90ff15d22ccc587858301162b744de84bf167a1154757408b95d2014457e858300aa02141bd806f1636013487f85cd1142022c43a87270d3501ce0268b3315d22a14389802100aa02141bd805115fa01bc58d852d21fe2d2c03985cd01861fa458785830116429c35092051d7619c45c78c2b0a920d544d18ad3199a05dc4e38f50811714b44ec808b13c1030e042803f009a2ccc0288ae900de2c6c0398a850e2601541bd8afd167a388c3a5866b1c92590c1da8b0e812b0154042837b010600fc0378b1b15d2014457e804d166638b459e866b0df2025471180731c922c3c1da8404812b0214037805515d2014457e804d166600fc5408add137a2c3c14c819a810b020c0288afd007e01bc58d852d00aa013487f8ae916662d4c533801f0b3a4a345508eb3244e01ac2a489a3135226b45f48bb11192025459e80850d3619ac37c82dd05c20b8c0d481bb05fa030c0ed8e9f19461b3c5a584590f7e0fb445a8c7715a625140ab83c32695030e1bc83350476501c1dc82ad07ee2b4a04ace2d05e61472041c05115fa01bc58d852d009a020c04a928d1d6502560288afd009a329401f806f16362ccc5748083150a1c4c04a8b3d16a655d47248b0f00420154178837b0b7602c46f7896301ee04ac946931a812b020c0288afd00de2c6c2968055009a4a3475980950fd22c3a04acae900a22bf42c1805506f601345998083150a1c4c0108ca500de2c6c29690ff15424d8c8ad91c115ba27644f085cd011733346188f5107461522041c05505e201341bc928d010637b459a945b2a264f8428e408380aa0de4178804d194a00fc0378b1b15d201445578afd16662d4c59e95750df2392458780830162476a041cae9009a2ccc59e86f9007e2d4caba928d154201541bc8ca500a22bf40378b1b0a5a43fc533801f0b3a01ac3fa85492a82268c4d4874117d22ec497792010d350156028832d00aa022c2e6803f0b760144ad88b0f009a2ccc5748083150a1c4c55d8aaf15fa2c6c56e885b137a115459e8073251a1c9c55093631f760b7c07f408b809a2ccc574805115fa2aec0418a8514ce308ca96408395d201440268b33007e020c00f808b00de2c6c1ee824500e701cc5a5408b8116020c02a857f009a014457e90ff0b66443c5338abb161e025c3978051007e2d4c7a889b1184e574c62182db2725022e0418a6700aa15fc55d804d00a22bf487f8ae9166600fc59e804b018619ac37c8b1b274e14b404a85b3161e53ec0458e47167e566a04ac051009600fc1ee80d5167e2d2a041c05515d2014457e804d166617342dd8b0f01062cf402592cc810701542e685bb00a22c3c593857f009a2bf487f8ae91666020c6448f8d221d020e39780512b6200fc5a98abb155e4a3455082df01064de47dd84550dcd020e01f8051155e2bf40268079194a2b74ae04055807e2d4c55d804d00a22bf487f8ae9155e2ccc02a8083012a2a141c6912f24f646c455081af05be2d1403c8ca5163614b447589d91a6a2d2c91288a115a636dc5934095810600fc5a98abb009a014457e90ff15d22abc59987132a5a0b7c0dc8095065a2c6c06b8ad31b6e2c9c07f80fb24a22d2a07dc8a10e4e43c40ed80fa81ff329485991c081f7013459981b906860b7c01f8b5300a22abc8bd895912ba276c4b888c51f86329410e877d055a) (ReplayFast.packedGroup 6 0x15f206fc2df2205035e28985f90c85035639a84490b7a148c06584b7039a0072065c5bd27f24062019c03301023b846c79435005a09d4a8d40c7908a41da061c4bb0bfa177a060ca3113a6289c60e8dc8811b1bdc96091cd0c79022e2d59018810b073480f4079811a1dda037ce2126d6238a02fd2052155015627f8bb280a315f431092c4809b05b405680f8809704ec98b40499cf23d1a01ec03d1c2500fe45d8100800b00fc0288055000a0124946804b009a3eb445085c90aae49c459a806f0fa5013602f8a67009a012402a80511d9256c2026c05500be299c2e7804b007e2d4c5938ad3000a014402486c30e7e2abc57e804d161e0cb458d8add00f1013602f8a67009600fc5a98ad3000a0144024928d15420154557804d260a1fa46528abf157501e624285810116032c923829325be3354807898480bf012c5938ad300a24a345508afd065a038458d404b800a0144024928d1542015457e804d1666469c4518a6724e201ac587804b164e017c542936306b6362c55d837518ba303404789b126c1017e02a8049000a228c938804b164e2c3c8d38a6700a24a345508afd009a2cfc9bc8ded00f22aec56e8baa80973a9c2ab404980aa001439f805115fa01345998b3d0cd601247d6852311421724533922d10864e9c035804b244a47eca838a8526c62aec22a8bea809701240028055114248b49d385c90e7e21d47d68a6700a22bf401f804b163614b40268b33167a19ac55780ef06f2315455d404980a22bf401f804b163614b402a80050e7e2abc5a98b2715ba012458793d7010a2a845fe808b00be4d84443808f0772315c16d408580a22bf402493d7161e012c01f8b2715ba2c6c296804d16662cf43358055000a1cfc5578b5305f6021454293630df6277c21a80c1234e2b4c829808b00be2aec9b0888706f60bc48fa40c1964e2bf45338cbb00d628244d1887f17d23334231923921550216107805115fa01249eb8b0f009600fc5938add163614b40268b33167a19ac02a80050e7e1fcc2428aaf16a6022c02f9361110e023c0428abb20a64764a1640858772317a024c051009600fc5938add15fa2c6c296804d16662cf4335800500aa2d4c2db80850092489456991ff20a6299c55d82992d590126542808500a2012c01f8b2715ba2bf458d852d009a2ccc59e866b000a01545578b53009223bc5048f7b1486299c5a28887234e0b6c1bd8e0280930134599808503722cf437d8051009600fc56e8afd163614b45578b530092268c4d48c1d17d224745d88caf110e178c817813f086a42aa042c0550b6e001439f8aa1274e32cc72a8b2d0181012602a80050e7e014401f8cbb05be2aec14c82d6800b01540288afd009a2ccc01f8b53169600142db8085018e2cf40258ec501861bd458d8add14862a14946936313ba012481740c7a1be22b493840c380aa00142db8c6b1542030c55d82df007e01445578afd009a2ccc59e804b1d8a19ac58d8a430a5a23ba061c055000a16dc6358aa1007e02140288afd065a2cd43018b1b15ba3b1414c852d174a32ea042c005010a2a2c02a80050b6e02146358aa11d4e2b4c3a2805115fa00fc30c8b1b0a5a2abc0268b3316a62aec16d82df0682030c59e8475178a031c33493b0818719ac7aa8220810b014457e803f000a186458d852d16962abc0268b33150a4a349f18aa1010a2aec1a182df01862cf4711866b1879030e55d8055007e01445578b530e5a038c9388bc5114a0b6a042c00500aa01444b2805100aa00fc9468aa1009a2ccc9b18b4b150a2bf40028619163614b42db8aaf16a62cf47118f7913b6442c56882ed214e10d45c7920d15a637cc606835b14cd0016028832d0009017e52389d3148601540288afd0196191c2e78e6114cd001601f8b53161e0144ad88b4b00aa2abc57e804d16662c6c002805f0e8a3a9c1c48b2715ba4f5c7fb8b3d010a2aec0458f8f23b2115453380c70b9e032c441408b936226cc6138a4309de151a042c05500a22bf401f8b531f1201f4a2d908f1689017e002803f16a62c6c5878b4b00aa01445578afd009a2ccc542928d27c62a840428a670b0e01ac1ad80c3167a388c65c808b0b92017c55d837526e6476c04792f91ea1017e1ad809705be017a061c05100aa4a345508afd010a299c0358a85009a2ccc58795b10b0e0d6c8468455000a1cb40638b0f00a22bf42c3803f16a62c6c02a8aaf11063dfc62080970b9247ec55d408b914a3104441408580a2015401f800516a62c6c5878aaf15fa0e2c2e780850116030c39693752c1a20e45938add0196491c44387a10eb6031c1dc8a7d273211cc67d82068197290c8f98a4681872d2c026803f16a6030c599408b810a001401f8b4b009a2d4c58d8b330116030e5a08b3c811700fc5a98b0f00aa01445578afd0e5a4dd4b06883727ae1bb437584550f423e048374085800a0e2c0288055007e4a3458d8b53161e56c45a58aaf15fa013459981db010a229459393d7280e3fdc55d92b5167a2d1439686850dda1bac22a87a117760c7c7bf408583b60154002838b150a3c5c59e81e5280e2aea002c03f16a62c6c5878b4b00aa014457e804d16662b4c0458a43148200144ee89e90afe161c5338085167a2d044dd81db08aa030c542928d26c62a8481785412419030e3a28c6b00360e3412082432bf2))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac3b79009074d03ae94080eb1c4e526cab540eba01244aa06dc4cb0be603ac06d8005169e56cca0f8b270417165c57e40db8d162d22019c10d0bde00ccab4868b03f2036c7958eee81b700ccab4868b0bde044c06d8273006d036e00280332ad207e45a78113286a3b945a587a116661a2c2f7810d10521f6c2818b3d01b62864215802d264209ec13f877d0d3a27645d889db17d228bc50686cf10a21ffc0ed833f042a08f454240338bde097c5f28778801f03ac00795690bde2f2a007c135147a001402b80eb250217d44158b4f190a2b4c007862b161e186c5938da514ce00cc9e9808f2a0615bc0efcc39157500cea8d8032801f00146428ad301d600e402b800f250220b44148b4f006e0a0c12e84d3074e2aec5f28ba1251a324c14d834d244619fc5508ec70416214c7478b3d1c46036c5ab8b3303660c2c025861d18ee2ba2007c00500ae03ac09a8f2d1dc255a4642800f006e097491191e501b60a6c40f88210cbe22aa075c5ed050e2c3c265868b00ae2d4c4158c8515a603ac5f291cb0ee610a43d0845519a2077c55d40eb8d1600341408275144a56cc075863885032be4ad982811dad0a1e265868b10be09ce5f295dc83f30434265832e836f0014047956909961a2c086882b10522d3c89a877d1dc201645998ee5036e213c5148a2713b6333434e856f08562c3c2bd8428836f00140869569226a3b8402c877d09961a2c0898829169e15fc0db8afd04e62c3c67c93dd2a66163c94c861b089e2ba47b5825d0a5e07e400d83770ef60b343f74273800a2d3c30c857b164e28642d0844315d106de0028b4f0a7a165c7468619164d03ae3458057001e186c8f78059271900ce0028afd169e2c3c02d936d184e28a4746882b1a5a5554019807714ce0d949ff4033800a2d3c5508359068e2b4c7a78abb246609cc152400f800a4fc45a9951f105a20ac41487f3169e00d427287cb2866217c4f8803316662c3c2fa942f150a186c5939533109e28a45138a3113b6309c66689d30ade190c047800f21fa0e7c51281190efa2bf44c98d371d8206dc854400f800a2d3c41d868b27a6016c9b684a315fa003c5504033800a2d3c5a9951f27e200d442f861b2a6613dc5879433166620ac1398abb050e20ec3458685167a09bc6b48a27199a15bc782808f14ce4f4c019845101d50a1e5a9951f27e21f0c4f84273a7e2077ca1a81e7006e186c002882927e2077ca1a81e7006e13245e5827313e2217c5878b4f1b8e2cf4a198b330dee0bc4415953304de35a4a7d8a29144e147c4ed8ccd0ade023c143839f144a1df498180ea850f00149f882f11b021a2c8e293d3115604cc770881c84e70434af8956884df00145a78b0f2a6615b4124cd9d1ad1077e17883e303bd03ae0028d8108aa53ec50c918d09624f4c07585d483cf09741f08b6081232c9c0d1929a807700145a7820f0fe6299c5698365161e164c02b8b1b0a664d3c59381a310a636945138a31146617ec2fc85f7199a24144e988c927ce15bc74594e30c96024422a826f167a34bc23090a90a32353c4ce899f1342238c45988f111aa19dc0f3824911c20064170803a84df1f3c9924267a51a0e5a0e0c67f038109860b08b0484b7480c2fc85e484a72b6453a424ba22e53aa122c68504ba488ca0583fe848310cc5be423f882613544cc423ba5023764ae5423196f2356a115c053298106460ce8190844f242469f41438d1a050a112c2f11e26400c75a4221a6d601ca10fc35922fd08767d7878d230a05844ff83c30782409401742138c86102c7a68d3e840f1e4433f877529e21dcc279826e84031a3498f4185a26e0b8c0c24047808e3d620fbc20f0e0a0e5c12d8d66814b02946a941f397860296a0880a483c716ac06341dd905e1a5ca9540939b2a3974275809283af11c401b41d58d122c720e8cd1b087d073e3408a76839b00d412e8777084e1dd2041c2e31171009e01381bb0c0e0c1c5c180831381072e21d85a10cd61bdc9a685151afe0e045148a2f037206ec0d9898d1a22124c6998fb729b104ae2e2812a839322747a387d724d9071e2fa855d15b9071623d8a4e8383451c139400982520022091c59b06b2214451988c9145231fc0118fcd00da23b441982e105c654ac696843b085a048c45983fd123e0aec0df40f18b3610ec2a680f12a5638ac03284db046906f60ed94f28363050487241afabce01b498941abaa560c0435040638b0a4db490b854909be10d469f80631171069e422867d16dd04ae7d4812a810b1cf4042419f84ba19fc751419b903e196c410419985e2064602983a6830b14dc4b841818a461cd440e417ba43a1c440dc8d7882f3097412b8b19006e131c7f54177877a2df20b4c74f115d056698781ee8127460c049930c82af1ffc84488d8829f0f9417887d515f237a407fc14d01fd05165138ccd201e3a24146414385ee084a09fc7230cfa04fc1f49364827f0e741f4944282731c8c33e88450892343c84a827d21f104b6a4185768257158403d802c824f006c11f849f03ee00dca8d8f0882371c0c6f541118cd6328c14892ae82132d3c55d835314cd040e2e2936681ff531496a833c81f707ac1dd8320809728cc4648a27170a012a070c5b101c103de33e8a8d0f8e2b1a077c70510a103960b383fc81c70d9c7e540e188ea1ca46ba8ae71d6a) (q (ReplayFast.packedGroup 6 0x2bdc1f487a1067e01dc55d9309066e076c05680b925de299c58789eb0b2639fa03bc00501ea2d3a02cc0050f422d3c19b833d067e06f2015c005169e016403c8b3300ee1a2c3b9842300561bcc37b8f03167900ae002800f27e2016403b868b0eea09747a3874f169e54cc4278005145231fc00793f100b201dc345877504ba3d1c3a7877304ae00b4211807916662d3c4168a1b00562cf437483ad251a2b4c4578aa106b21cac049d363060500ae0028059001e4fc403b868b0eea09747a3874f143620ac58d8b4f2a662c3c5138ccd0ade2c9ca718b85145e27ac514877309fa18e41f4813704ae00b46f48247081e01e4599802b105a20a43618bf52cd253ec0498abb013a3c145db80f914ce4bbc542814905d62a841a38edb226e06cc0c94149800a052441e8131251a17c44254093800a0bc4632833d160622bc01d820880ef0014049800f00f22ccc02c802b169e4fc4415928123761d3c7a39533161e057c08b8b3d0dee35a45138ccd0ade01dc0478abb27a60f946a28c65066e0c348494077800a2c3c5a79533250220ac2b78f05011e299c9e9805b2a3601dc56e8aa1068e459a0afc00f244103e61a881ac8127003c02c802b27e203e434580930c6a3d1c12e815e812700ac02c80f90d16024a07cc77502f21dca049c005029a01e402c802b001e2d3c9f8882b009e024c31c8037269e441c32b875d07ce09749118ee50cb6194c2b087771bea55547468d27144e3334a9184af095a1d2411c822f0555024e02c84fd07421dda03fc005066e0cf410491c5257e08a441088ae80eb01d49e94079801e4fc402c867f0eea09747a3874f0ee613f431c83e92cce3214a96800516362c3c5a79533164e2b4c9f8882b06b234047478a270352333435d80eb0e6a411a02cc079228e0eb4002800f27e201e40088791169601fc02c83cb112d01fe0028b4f0de61c5438b824515d22a1409f80ea80b300140078b0f27e201e43c8801102d22aec8a38b4f15a601fc3618b4b023219fc3be802b27de1d4c4168851145e289c7188b8500b200d401883e704ba0e740ba8245288a067c6d48a850cba195c39182eb19f2024c010839101f2299a02cc00516362d3c4288a331192289c6668b8515762b4c9f88b4b105a03aca6f83b907d2115402c8323175e00dca7181db013e1394a688bd5150905a617883e502ab067c075407980f250fa07ac34d068e5562075c00502d2224a06dc00502d2487a03cc005001e2c6c599877d169e4fc4414807905e20f948f1934f01b62cf406681e71e8e54cc01d8d6906ee289c19b8ccd01a3023c06840cd800a03345a740db800a2d3c41486852432033203cc0050f26003c5998b4f27e22aec03c934f02961a145938ad3069a036c542926324e63eec22a80eb144e214c9be9533200e2ba2075c005001e2c6c5a793f1199a538c7a38b0e81b700143be8b4f1052083c066d28d1ed501e655d8b33167a01e4002800f169e1bdc77087f327de1d4c1d68ad3069a56a41dd83bd144e33340668e8329e613c40bf40cd801e4fc41dc934f1636076c18f80cd01a300145a780c9961e54cc7a84079800a003c5a78b3d0dee2aec77081190efa4fc4416882900f20eb4569834d2b5201645148a27146607ac0f489db170a3334464869f0d3a0c8c8e680c907ce0fa401b84e51e8e2c3c04f809d0481032600793f1269e0324066c049103229647a340c9800a2d3c587953320ea00145a7882b161e54cc5fa8bb680b320b402c4079800a003c55d8b4f27e220b40ed931515a601661a68b892b5100ae002800f169e4fc4416882904be1a340a3820114fa2aec3be83b907aa2b4c1a68ba1251a2a840158b331d623dac0ea8b3d0dee56a48d08a2703522e1467581428057003c006825f0d1a36a45e593f114fa0f54100928d15422b4c27d83e70772051c55d879100222d2c98880c926d1003e02b800f022600ac940956904be1a3402c877b1d4608045ce84c907a252641f74059801e044c0159569250204345cf868d23de00b49d58036806700145a7402b80ae2d4c002800f03f22ccc265868b022604344148b4f006644d43be8ee116963b940158a29145e276c4f5869d085610a47928455006e26ec12e83ff167900ae002800f03f22d3c0868033226a3b84772800d036e044c428802b067e09d42829009259e4a3419d8aa1068e2aea015d453001f036c00280eb25022d3c6428ad300560d941ac834d14ce2a8455d8059001e2a4a015cc85251a03ac940802b09a6016400793d30262424c36b839b07c601e2007c00501d601642698b4f2a0602cc75a8a67006e2c3c4f88593001d01665e590732a2d00ae0028ad315422d3c0758057250220a416d8abb03a6033451e820100561df402c879f1ed62ccc6c080d1035206548d086f721e22cf2068c0572a2e1a34aa48c68819b00140668b4f25024f4c0478cd712b2256c4b08c7f12d628cc9aa83f707f2214c42881a9043215fc06886f3150a299c0539117161e3a34a99858f0316182c30d8ae91dca157c58891311dd903360028b4f250220b498e8305129631fc5c2896914520c8411683f707f2214c0ed808f042e0554066857f150a299c07a80f30466050c9e941d3800a2a845a7882d00b604c413e9093263a00b436b8a3d07361bcc13c87750d0a19fcacf8d65167a0c2c0e940eba502) (ReplayFast.packedGroup 6 0x3fc5a7407987ca0bc402b822b03220c3c984400b800a014c027884b106e0024005934f011e0f94178805716362d3c5a28b33194a2a845938b3d0dee01e40638199113a0a7c12c8ad302ea0d6475a80b10af2214420794ed14ce068c07c8a29146216942fa85fb0bf2276c482855f147e034c2158d3f00ba52e495e4079800a2d3c0298b33009e20dc004800b167a1bdc9a7808f07ca0bc402b822b03224c2419f8851144e333403bc005169e015c58d8f470191002e9a783e505e2015c0a88f4502ea18e411581912a190026027883700a60f94178805716360cf419b81db067e002474c81fd040a530407e803300164d3c3e791e3298a3d1c01b9533046e4fcc42986f3145228bc5138941118a333407a8849166632945508b0f164e2a149b18ad315d253d4a71848b2579002e029800905e20f9419e8205006607f4aa08e99298a1d3c7a38af901d60ea47e9400985e20f9419e80570012002c17883e5067a530410491c500fe053403c80ea801700140298e6b05e20f9419b833f067a013c02b80350062031c0ff8a3b053e0e9c204830f02520e5c425800b2a3601dc0ba934f0ca6195caa08b591666157c215869d00662ec4517866480ef015c6ef85af0c4611fc8e486130932157a027c05307ca0bc402b804f006201dc19e81ff053e081405383a680ef013c063805307ca0bc402b8199053e096498480771d6a48240588b6f0af2188c2108e6b0066071c07f80f980a60bc45338b271b4a2b4c44e930b01f103fe1d4836b16662a145698a671e4e2c9a03bc005169e013c02b83e5033205d406386570ca60a7c984833f011e03fc1b68bdd00ed03fe027805707ca06640ba80c7113e195c329829f26120cfc04782f101fe55dc849856100ed03fe178804f00a62c940ba934f01f355047b540c7806200d41f282f100ae351494282a30331013e178805707ca013c1158059034a20f2027c05307ca0bc402b833d009e07f40fa94c1029a029e4b78129001501fe17883e500a60cdc1b591c5067a07d48fe8229257e4d3ca628f47029e01fc31c404f85e20f9419e8057009e00260ce8009029a0e9a027c053009e1e648a182f107ca0cf4104814b2095013e17883e5067a014c592883d0342530410486db0d0e1b8c2a1804f006e13dc053954101d6560405ecf6b0065029e0a592f680ff13dc4104059a77a0022029c00507ca0bc402b8b1b169e0164029800904b206743a78f47067a4c24a998b0f017a023c1b9836d06ee3d446ce80ec80a70f9417880a7067a014ca60829f074d014e00282f107ca029c19e81db066e014c6a28059169e2d1402b8b1b01fa01fc51d8205150a2cf4339870502521024005804f01f24d3c32b862316963e0c5878b970a6627ac95c8a2f15d2031caaa40f9800a2d3c1788a3b150a0f9419e8205167a1c1401a81db02ea03e422a847f0656078c4f3894101e903e600282f107ca0cdc19f8b4f0afa15fc42b8a29128203d46ef826681eb015c58d800f15fa2b74875407f85e20f94053833700a6351402c80370e9e140427b8129081203ac5988bd100fd029e1f282f100ae029c11540bf80d64582053c05707ca066414f9309067e094404780531a8a0bc471e80bf076e0c3472780a70d023ad40ba40bf800a0bc40298d4500ae0f9401a8199053e38f45699309067e09440478b4f026204d426880bf2a0602c4073901500ed02fe002808f169e015c53380a7164e05d46d28eb50af63dcc56e40a7800a2d3c32b862317ce01de5878d0315f9014e02c83e505e201dc03c8053235e5302029c05700a501e600287a1169e0f94178833d066e076c967833f0faa1f8c5a58b3d231e2aca03bc05907ca0bc402b8077001300241d34077a87201660a883e505e203fa015c6bb0d6e211c7df400fa36e0014414800f27e22d3c01587a115ee1f843ec87c907d22cf45a586fd00f201645998077001a029c1788e4f154203d419e833703b608241b886cf15a627ac3a640a7800a003c55d93f100561f8403b800d0fb2083402c8b33167a2d3c3e48b4b0dfa1e84414928d1542029c6429241145a468454281a90e7a0c2a053cc85000a003c9f8802b0fc21f6455d8b3d169e1f245a586fd0f4220a4569861d1e8e53ea03bc00f27e200ac3ec8af707d21f8407c9517014e02fc55d938500ed02fe940912b067a0cdc104836b06e20edc849810480ef00140078b0f27e200ac57b83e901f2545c01c92812256016459987d9167a2d3c3e48b4b0dfa04dc3d08077017e299c08389eb145e21547469533108a546ca38410790521b3c36686c103d644da05fc82d1052025c08340a7800a003c9f8802b15ee0fa407c951700f201645998b4f105a029c05a80b314ce02fc97888451542439c57e41078b2621545178a2713d62e1436686c1220644da07cc00f27e200ac57b80591666041c0e04079906e1a34345810f04750166642800500f2016400793f100561f243ec8b3d169e2d2c37e87a110522b4c30e800f27e200ac3ec8b3d270a2c3c23080f880b32aec178805880f301dc55d82f100f103e6002800f161e4fc401587d9167a2d3c3e48b4b0dfa2bdc3d0882b105218a4a99966b1c8e53cc5138463176e366202cc00f27e200ac3ec8b3d15ee0fa455d805901eb003c9f8802b02a22bda03cc005001e4fc401587d9167a2d3c3e48b4b0dfa))) (q (q (ReplayFast.packedGroup 6 0x17144228c7317a104d6550803306b22b4a097c503259e1fc4154833c82331a043418eb4821f1bf4367410990422074165807880eb445c03a4005800a07da083c005021104160028a9e81ff001424d40fd800a295a07cc00515f503d60028b2a81e7001464140dd800a3592069c0052b5903460028c20819b001478640c9800a0e5a053c005150502560028392811b00141c84079800a22aa03bc0051095016600288ae80af001459d4053800a1d4201dc00516b100e6710829311c5002e002800b269e014c03b8079007201645a7800516aa015c56e83f116362c9c5998b0f167a2bf4053803b1ad21d0c00d8cf480b300145a7800516aa015c58d9431109e28a45178a271462276c6138941118a27ac66689d3164e2ccc5878b3d15fa03d454282f51db22fdc04a925700860d8c2309234807301dc03c8059269e014c00587c90ea600e434583990ee612e421180330192015c587953307e22c6c3f98b33167a029c37b808d00761d0c25040c9aa66003c02b8b1b16662c3c59e853329ae35a201cc00500f201dc02c934f00a6002c3e487f3167a4a340648b4f001e015c58d87532a6650c40668a291462276c4a089d3040200e40688b2716662c3c9b193710cd614cc2ef85e30d42058411f40d1aa66015c58d8753011a2c3a064c00b269e014c03b8079167a0fc40648033000a28dc01d8b0e819300145a7928d00164d3c029807700f22cf4a9980cd144e333406440cd90a635a41ac8a968193015c58d800b269e01dc03c8b3d00b21f24053801b0b8a03343b988370d1a546c06440cd8e8613349cd91148193171400d805716361584309812f01a203ca053d4fb014d00ee02b8b1b0a662ccc01d8a671ad2464455d408d909e289c6668bf70a6628cc4648a2f13d6231451489db001e2c9c5998a850bf617e476c8f510cd60d8c230862d008a48d44ea814125823eba043c53b0a5a0b7c8d081b31c96251c144816102c623ca03cc0590f92015c0e68f4680ef01649118f47000a2d3c3e48059022e01e4861936924461a1402a872b03b61bcc25c934f00a6003c0058057163654cc5938b33161e2ba4542884f0a660d8c5148a2f144e28c44a088c5199a274c2ef85e9241e01dc28785fb027a010c113810080f301643e481170d0a015c9cd8f2880ab01543744059810e01244098ee100b218dc01981190efa4d3c029800b00ae1fcc5938b33157602340648079167903260078057163654b4063c34d0dee214451489db284219ac34f8a331192289c5c2894105be45dc0d981bb12e203ec29d8e4b121a251c46d82bf0bf213546a481010bc90236002808700922064770805900661df402983f1001619a441d868d0d161a143b4810b074e4a3409894152b3e3dac9e99459222e57da043c00500663b849a7805307e2003c02b8b1b2a66021c41d868d0d161a143b4810b074e4a341dc83e526fe2a7c2728853161e2aec59e83b11c2d021e019934f2a663b8408c877d00a6002c00780571636021c0638b2716662c3c55d8b3d070214cc1a6866b0dee35a418e863d0c5a289c5188a3308c2061c1738ccd13a623244598f511a360c6c0468d3e818f021c019934f0016015c58d80c900a60fc49a7877d006654cc3e4814702ea031c6a288171026002c5998b3d070219aca7d842b019a12c400d803a819354cc5938b33161e2cf412494e2818f0f94178849d067a0cdc10483770075021e019934f2a661df402983f100161f2402b8b1b02ea021c3748455018e4dfc01b815101920bc46e38337251a0cfc0768a29166650bc550936322390326a9981df1e6d031e3e48057269e05d404386e908aa00cc0058b1b27e6029e5938b0f15d2538c48d8a3126fa2cca043c7c90e56204c6a293371126054c27e8bcb287901e61228cf3006d01669838f4680a74c54569404f8e86006c2e5929680174d3c33f87c90f221dcc25c805716362204019800b2a6608040079315009e014c41c8845108e3a9456e805909fa37a42ef939b137e2cc46388b0316ba214a02cc05715ba2204752800f2a662c6c1f28b5d29ae214a029c7c90f22080433f805320be1afc39b928d1f7d014e3e487910cfe1dcc02b84fd2ccd013e00287c90f2219fca6a800b0ee6013c02994f10bae08c47a540538f9219fc3c887730016013c02b8add1102002c752800f006654cc33f87c90f221dcc25c8b1b09fa177cb3389bf20be31c4707404f801e12e402b8b1b110221144238ea515ba177c4df89a72b31002e005825d1e8d002e3c88e5080130014004805307ca0bc402b800f0016550403c822b032201649848247067e013c5a78b45166632945a58f6b16da346451480eb13e61e843af404f85e2015c1f2800900f208ac0c89309061e013a03cc009009e0f9402b8199053e4c241878005018e015c00483e503320a8c03c8175113e195c329829f26120964029800b2a82013c425807f0abe021ca818377083a54fc05e4087800a014c027884b018e015c00483e5033201e40ba86570ca60a7c44f807f0abe10ac984833f0062002caa0883727ba0e5c22680a7169e2ccc59e80870701029e398948e80ff0bc406e94ec80f3001402b800907ca066414f8259018e014c005954105e248243118e6b115e4c2c1d480bc80170014004804f00a60f9402b934f0016212456e807903320a7c0ba93090162) (ReplayFast.packedGroup 6 0x151c01e90ea82c7289c60e887b0432267444187b91462274c51489db0c96410c28c870f0625011671089710176011432581631cc502869758c5b008a0282197cd59065d0cee80e967286731c244ed8c7f03ea309c70a8e2118c214fc5be8fe7200259ca199ca27183a3622198c1b910fa14b43368855274a28a417082e313b6309c51f86a1065a453a077c36301dd061e0c390b8865f28fc69f432d8a5a17fcb3841cda43207f43d09483067a51bc04780d303990ca62cd94ac835f006c8b584b708de1142061c2f128260f8485c403f818606bc25e856f0bd2027401f41af87760ca40bb40c3a3ce28a463f82df1f9a25042c280c3035d0ca647388b513060274834857086470c8c3ee90b8864f11d480543238d0a11d482090b8863f11d466e41ed89c2138c6c8418d831a07b218ed28723cd0c6e23a8a3521710c663368b82861b086469f41b1886a16141718083229e239c0d8918680c71c24a0c8a2913b631fc0fa8a27183a309c29587b10f5e14fc71082e711ce238c031806d00ca36ca185c9db184e25c497e8be285f714ac8624251848200da11ac52d087a429204fc09f1a05077e0fe900a8387439c2168082835f21f44298a331192289c6668a2918fe0b7c4ab8fab239e18c20cbc1af046906260ef8251160d05d633f87d90eea045c18690c30e4a4da40cb828502ea3fc465f408385c2020a003c1891162001c45a82bb14022a243ff81c30f1d09ae33585a104d61eb428a82fb0616354432542658366099218bc5fb22f107460d992bc82b7214c5138ccd0ada118451988c91462274c51489db03a24b740ad8cc085f71e246b1425582c217ec9b8423388aa044205ccc0908ea3fbca4580b91aee350412a8eb5003a521a08fc23305f5000e0018417023d0c4e43d82931106086451f87b91a7e35442fd864685e7290c6388f66806b00d412a411385e6044ca1a430f861e1572098c13102520c3c2b24311a95e0c3e7e08246861b045c3ec805485a345541688f90861719ac3d58c14860b21ec7d24177877605da042d01117a2021401642fb88862d6a17cc8bd13890bde3b1875f0f721302179c10d05de3cb412242ef84661a2c3b9416b8d1238fa057c16b015d0886055822085d709743f0877485d3488c85c42e78f624b1a11cc6850fb608e2172cc1d27963a545be42d98eba3d1a057c0af0b721a3a16bc7e507390b569a68c17229908e611c8772859b19f467942cb908a00b404091be8593321408242c1821a091a15ec53310f6162c923829325be4a0c8078bf885730bec1ae807c856f0b7c0048aba8567003c0198b3d169604d463742b18c42211406585a92292157480a8cb7177a5572157c7370592207a156c3a51bc10aaea419219276600dc29082d510410aa632f881e854b19f438f8b90854708ec016429f8cf219ec5c7428ba50200dc20a948f0515042612182370c86520c2838108801b00341218b90853719f493942998d0639f214ac8450d02111c35b428d848a091a145c245074d0a1e3c187811a7d00e660e8c6300710a0e05894ff046d0816178927307c20814064833485031ca40fc4237848608dc01b41f783ee299a13fcb0f006611ac57e427d82fe036a130c87d1551084e2d0851504c2534a0cec5150b420a7413e840b02b606720e8c7ad0f561bdc54488e312ee0744a10878b0fee084a0cec8e31e5e35aa081cc850269035633991e10f6d032e065819d17a2040a065c0d501961e5c5a1426b8a2a1684402826b08ba09f2135c51504d6449c2d08491091a42248e1829c84c30984326427d8a2a192c287826084f7027445a4279813e306a096cc93025909d634482032549070e3ff84dd1009049e8b584730036148c58582cf024e09fc0e188212a363c24a4141fb83f6293a139c70f0ba1071639581fd0389099e7ca82c08423008c108425f85c2218a07bc71f01ed0966296933e842b054c10a41238e2a048a0fccfef03f1030e43e80c283bf1f8c0ef42578bb2184a12ac5d90c7509462ec84d08493176426642478be62c6a122d569163504360868b1a8227044c58d42438c5e2c6a120c61f163508fe30d8b1a847b186458d423b8c1a2c6a11cc4c9163508de3158b1a8467132c58d400d8d0e003423c9212845f137c26d422b8cfa2032114c179294503de3c880f680e721ec0394227801a199a110c5c51fd9086643c8bfe842f00d494a4215994a550a106c87b044101be43d806e8413298c7d141ff8b8a4ca20fcc0ab116d07de1be803283eb0d6472141eb956600ca0f3c73704a9030e29680c281c71c6c07141df806a4e020eac4111a41074e43d8e20839f1a149e241cd90f63dfa0e3d55500650706aab8032837b171458441b78e6229820d6c6872921069644e8e7483431f446d5419d8b8a183a08ac723022906663e893f2832b1a1477c41918e4636820c5c5c118d9061e3a184aa82ff1a14891414786ee051a0bcc4a5006505d642281ce82d31a245fd415faa6600ca0a9cee50065053e746803280af588402b414da85e00ca053cf39014d052620e844a80fb3d3c053404d8036172c026807c8153520c054407d83fa006c03e41478162051a03ec73100fa1acc886414783fa516c19d883b1fe24024a48407d83fa01f4672824323d63a720a0c703267902a639581fd264a53446508425107602a209ec1030892)) (q (ReplayFast.packedGroup 6 0x2cf4335859b109e35fc5148a2f037206cc4ed8c2701b22634419854d1f6a0094466899d23ba439c00a40e18f6a2bb4ad88ae921fe2cf433580d91452071a06cc00f0615034e03e8aa101a603e45a98b3d001e19ac37b816f10a228a45178a2713b614fc4f58c1d01b203844b840d9801e32bc16f80d9157647a456981d3047903e60698aa101f205be09a82b922aa2f9486940f9801e01f459e866b0dee2c3cad8814f16a6034c550966b145228bc51389db0a7e25c44f58c1d199a205496f80d985be0364107823322d503663358a8526c6347c85540d3890a2a8403e863f01a60364164800f14ce2cf455d859f00d619aca2f82df14520bd418c40d996a6299c007859f167a0d7cb358a27183a0c542b48485195e0384007859f06be59ac51789eb0dee28a429f8c7f184e19ac03583190a920b8c21a88b5124e26041348ca30522368c0c640d396a6003c0698a672b622cf4587835f00d61bdc335966b063233b45148a2f144e28c417082e3184e27ac60e8ccd120a574c40a9239086a42ac04188b5122e239c4678e0b0032432406c407d80664d3c57e807d01f2166c0bd814f01f32a840b7807d03420a0407c817f0a9e215451481af98fe276c5998ae926c63c8a0d0c00f154205bc07c807d018a01dc5878b332b62068455d82df035e2ba487f870f065256ac5148a2f13b6309c63f910b12e226342a4866f00da01941178b8f0376446a0d7c07701f22a840b78b5303422aec03e80c5090a1ca42e58523035e003c16f8b33029a2a149b188551452289c63f89711b6a45b480288cd002e30140f082e483432ccc6e3814d26c6215451489db18fe06847918ae883431f1c3428f2908de2d4207cc07d01f2166c0a7817b85022ba207cc07d154205bc07c800f168a2ccc652817b028e02ac55d8ae91dd608f20bdcb33029a2a14198823c81f32a8403e8b0f168a3294ad880f902df04d4164816f057103e60078b33012e03e487f8ae90e1e06fc19440f9801e29fc55d804d86ee013204bc00f16660534542936310aa05ec9d28a290f0e0b844ed8c2718fe4544a5086a0809b0d0c026407da69e00cc57e8aa1012e01f452e923b21cd01f603e80f91542025c9828abb14ce2ba46118a8502ff1cac0bf90b881f32ccc5508097059201f40078abb194a299c16f831901c314b411e409780fa038407c8aa115fa03845998a6715d20d7c03583291452309c12c823c80fb00cc57e8b33154201f40d087c701a62c3c55d8a672b62025c0d882db170e3d9a0d8ca6700d60b7c2518273150a28ac57441a195422bf4164800f15762ccc6528a672b620b7c18c407d80fa00cc57e81b11542371c069813510a628a463f81a0839f02cc9db41a183422cca0d8caa116a62bf400780d3026a214c5148b33146623245138ccd183a31fc6138b0f168a329453395b115a6574c9e5897100d6442c90b843d03620c341e091868343299c9b1920a80fb01f4019416f914e0b4c1b8816f015101f603e8dc723321f1c34288a70e52148c0cc8f2921e24ecc412903108de080c0e78ff10166101c19b407d80fa007c8cc82d30e56348a03ecaa115fa0d0c03e8b450686068459980d30cda05ec54241a18a46229c069877d03425464599814d150a00dc198824086871ca445382d303fa06dc1b88a2b02de1b8452743218bee370a18cc59f00d61a6210cd67304310c5e3dc8fa4842311ac8f38455144e361c37441578cd608440ab869c82df05bc1ec840c860f276c61389711ea659cc190405da00a2e6402e81bb060d09862de84b6814713144ed877f063206cc3848a3f128231fc16f8fab04c214cc29d83430145035e2d28fab01ae098429d8e4b1166236c4ba83170a2a10fa0ebc51505be1c2416a8d571db645fc46c40af81620d34057918103ad0d362dc8b74869714ac60e8e9521890d260dc8fc31a363a8218fc731063d01f6927807c86431524352806522d90bd663f91f8837f0c2c51441778a5a3b8a04fc2df013e1c2462d83c50a7e19bc4738983117241a404e919a82772e6446f817716fa248c19081e1037d037e170883117ee061447383cd0da624a47cf818c814722d4051813b0c8d028e47b8b7d0146037a01ec2df05ea17dc296887d1f56255c45c890d00790d164298a27170a28bc7188a29184e051411a8a90850f07b476e9252849f076c49e403f8a5a214c514895705be3eac4b88c27065a289c6668941049e1c5401f424f85be214c5148fab184e0cb42968a27170a28bc71883451166093c1438144868b0b7c032931c849f22e445988e7050e460a0c9c1e9049e064a0d5c8531452309c19689db03ba442c31682e3229e06aa1a1c82b0bba176c1a142359db64c320eec83110a628a463f8c27046a087c885866f171e0c1c34981dc842717dc0b882128687097c12d43418cd61bdc4298a27183a28a44ed8caf0a7e0d044738fe7010606ec68f43418cd61bdc4298a27183a28a4657853f0c5a40045be432f8c0242b2106c5f710f647dc10681d3121600f44e68a290c8e0fcc429403d8a5a309c01e43138f4240ca0c1c853146623245138b85183a28a463f8c2710f20efc8ef8d4b110a2a643dd82df24b646148e78f590862060c5ca4301946224145148c7f184e165c03582731c1108664ed832f147e309c336853f1f6a25c4171914f0a920c04a85403d9282) (ReplayFast.packedGroup 6 0x276c18b90371ba24a9a01cc00f183a220c3d08b2715a62a140a680150a7a1214033877d017a0d24417803912e9019e3948b27103a207c2839561058a190c325950f1a3a17d40d1883702550176550814d26c62144514911d001e2b4c0a68851144e30747108a33119228bc4628aa1002a43a43be80a90102203c3be814d10a228a44ed9363002a0bc402e8066810308e4911825080cf4d8c0a688511452276c1788a27183a31fc00a8ca5168a1a8421580670b824a7c2af4067801e2ba49b18a850192299c0fb8aa500ce076c7b69269066901760a6808108561a843348ca50f8e01743ba40818e5216f42918b0b0102157c00e80e904ea546a05ac00f194a2d1434f869d147e0c5c0d9842f08722df449d8973049a0bda057c72b24ea11d460489c303f608da049c1790e5216ac1048c091a7604242fa932c80c7318c3e0404d966601345a9401b802a0e1c0de90bf0036088416380ad03fe00da026c093154200545a5872b190a2b4c05a885110a61c3c57480af001e15fc3958063161e164c533804d0036049c55d8fd1011e062c01640b595a62d2c3958a27183a02d458780b70e1e2ba40fc8063260a068c0bc8b2702c62d1205bc72b19fa47dc1828abb07721e8417881fd297a05ac5cd40b5999a3074299924723ee1e841dc82db05e207f4992833d08aa4302001c003057902be0af81f902f1018e39585bd0a462c2c0b480630635024e0498b32813f008c0da82b523a60c241fe82e302ce2454038409396a6024c550814d26c64c644284093801e321455080150a7a2d2c0a68a8526c62b4c4288a29145e289c5188a3313b631fc4a088c5183a274c46481d3015e02a4049809f02c2374432486470526168405d40a995a64b0405482da815f003c27084e309ae1a8441785de81532b4c542814d0efa098c3c392c1241e07645a283b903b6050c34287c720164a4c068409f801e21445138c1d1452250463f80770126368c181811d1066178a049c30d1f5d01de6e880768113097c0f840818e52148c130407785f21822034c5bd21d21cac00d812722d600b40c58081093a4cb49394063981202d4a41405d8a461ca4563401580662bf4599800f002a018c550805d00762c9c5a581c1167a165c0e58a290cd62ba44ed8c2705da01a409a82c905720d7c53380af161e56c4b30910b12e20b8c8a780f880d32c9c5a5803b00ee497c034405d95fa2ccc550805d026a0ae41a3811280bb003c00a806302a607045138c1d14522c9c2cb8b4b154201dc92f8b5300ba0ce45694077801e14fc63f89db0b2e14b42fb91611c5237545c5911b14d90176007801502a6018c55081c1145214fc5138c1d18fe309c593859716962d4c630808900ee2aec16f8e95078a2df48008f532ce60c1c4b890ff00ba02a203bc089002a018c5508b270b2e054c03b80d90986024c6e9810c8113005403181530382289c59385971542027c0bf80b680c72bf45998015190a018c01d80f1154204d400788511452276c92f852d16962cf456982ed011103c609a806880c7321400a8063154204d4007925f0a5a054c5a58ad310a228a44ed8c7f03ea02260d58623029d018e0078c85154204d400a815316a621445138c1d0112003c00a8c85026a054c5a58ad310a20ccc5a28a2913b631fc0fa8a2f131a309c31f816f00c60c8c574859b024634dc2a681dd01e1018e0078b0f00c63e920b7c015190a04d40a988511452276c5698b4b18fe07d431f8d330f12299c0b78323028e06ba0b7c00f10a228a429f8c7f184e2c3c0a795b10356065c8a840e196ee0022034c00f007621445138c1d1c4601a206cc315016f005407f88511452044c0d740a9801e054c55d8a6710a20b7c0558a29144e23ac9b19348813f005442984850d8602a40078a29144e30745a58b53161e2aec9e5809e8153214c5138c1d002a01dc5a580b716a500560198afd166600540b782c9026a2a841af82b9067e299c054835f14ce47a407040a983fa02a41ec946e802b2ccc00a816f166e2a84642800f10a628bc4c68a2918fe309c4ed8ae921fe2c9c569870f067614fc2a682731ea60364418866f043e2e3a0bfc00f16a6307474a82fb161d05be0818afd166600540b78597164d05be0078aa110a628a40b7925f001614b4652817b856e25c20b7c015190a2a840b7800f10a6289c60e8a2918fe309c5a98b3d164e2b4c7058e2106760d020b7c6c3002a32144298a31120a28a463f8c27154212145938ad302f6024c0b7820f01563824533417b964e214c51889d31452309c51384850fe620c441982df1ea62aec0bd93051fde04345338711060105ee0078b2716a6333460e8b0f26c20a4c9e5804482df003c5938b5310a6289c6668c1d145256c4587936104fe0a4c885897106964f2c96f841910d22612049c853145231fc0494113a4662aea086c00f1066214c5148c27164e08645a240f990660bf417f8c2c802b00540194097801e1efc87b407d9ae2359c903828f226d005600a8afc805300a469f897d116610fc0e84015966601f400a80971542002c3da8e6b24be14b457490ff0b3603644d892e4812f005444d8049002a03e40058b450a4601f4735925f0a5a226c550814f161e025c79e874e81f32a8409a81a50571005600a8b3281a704347708112802b01f455080d30f6a18fc3f98ae921fe)))) (q (q (ReplayFast.packedGroup 6 0x289c666925f161e163c76c4077801e1f643428e5f24be1cc43118b2f04fa2c3c55d83b90a660b7c5e64069a4be329401a805d8a66188c5874035801e00d201cc68526d2570c0ed81fd01b6404c55d40278fe62a845429363218e2d1472f86850fb22b4c5c081db26d21bac029846f08e64a049bf939701b5006e00780031542497c5a587cf0016329400d934f004e1c3c5748ab1161e057c2998853006b05ec5144027801e2c9c1078b4b00162d1492f8851145228cc4ed8c7f119228fc0a5800915a62aec16f8fab010e25c200dc0031696002c5509363029a002478e400396a6003c00a800300721fcc55086c30a7a2ccc0a98b6d1452289c51989db183a2e14464808100362c9c6308035041e01745748c89004e2c3c6428ad31c2a3884017892b00d22aec16d82df22f60fdc44287f902b101a634281fd16de090c0ca9485006e0f849cc4027801e16845b68a27183a318451889d3199a28bc7188a2918fe276c44390510c860a74149908523da00bc47188e712923cbc0418807004e0fd4133405d801e1a144438fa50f422cbc64282da806b003c01c8b3316da289c60e801b164e31840018a2913b602043428a33119228c44e98a2f131a38c463f87f302a60054550853d150a4d8c01a8ae900a632242d08f6f00ba2c3c03185af24ca11549e6806915a60aec0fa8d5107f901a68f48f1c80c72ba454281f71dd208a202ec00f0b4231848288643053a47b446e88e3138a3cbc83e8606806b003c01c800316662db45138c1d01021a1400a811f006a2c3c60495cd046e37f43ee93ba806b003c01c800316662db45138c1d0102005408f9363150a006c51788c50ad2221cb578c8507a60ee456980d103b62e0200dc00f0072000c5998b6d144e30745508015003600d40318c6100b9018e11e8b0e80bb003c242820f21d22ccc5b68a2913b6289c60e80810d0a2e143f981530d8615a46428ad31c2a3884017892b04825214031877d02b24cc455d81fd05e2402c861877b055a091a01ac00f00360054001803916662db45138c1d145227cc4ed853d15d2318402e8b330fe62d1410a889119e1006e001803916662db451489db0fe6054c5508a8526c6431c1208b4500c61df488e4003801e006c01c87f3154200545998153164e2db41828b13145228bc5138a310f4258c43d88c7f128238c44c68c1d170a33344e98b45006a083c0018ae91b9e1e542d0819d0bf617e48f68ad311c63cbc91981d71575000e3618485063e000c5874035801e1a144a08b270fe61b0c54296af006a2ba46e78c890f2a06742fd91ed02ca01a42344035964e1b0c2428003161e302405c8151006a50f2001c00f23ee14cc00194e28037003c01c87f3003603fc4288a31120a289c60e8a2f131a28a463f89db16262a845998ae900ee02240488ad303ea38540e988e716fa23e40498cd5161e1a1455d81fd028e189453394850b4e1bc40528455279a2e62049cccd183a14cc2c7924723ee15b43d082db08aa077a048c0390fe6006c07f885115d202245998a27199a30745148b1315420244587943f05d102461f880698b1e42140344089944e3074040cd89168901de007801b15d22ccc01c87f301fe21445138ccd183a28bc4628a2918fe276c6388b1315421b0c00a8053150a4d8c8639205168a01dc56982bb1c2a074c5c0916311ce0efc494808880ef1a1431f83f100d22c3c267862124aa3c743428625290a39ea034c00f0a66163c92391f722164b741498f5105ce09ec1e4401b80d200e45998b6d144e30746c48b450d0a006c92391f70f422cbc16d401b802a00e45998b6d144e30746c48b450d0a333403487310b7a006c53381b7157638145878d130d6101a6599803927c6214451489db15424d8c4a08c7f002a14f488e800f090a18fc3c4878b060601dc418883326de1a8420985de80732d4c59980391695018e11c91bc80bb09045884055903a13cc3b9404d80aa0b0201cc0390e5632140268aa1002a2b4c02e8079164e018c574870f26fa289c60e8b8500d202046e390f11576076c9984081801e2b4c9be8a27183a388451489f313b61c3c5a28081016a0f047de4081801e2b4c3be880f0e56090ca4181c51a2a207a034c00f0e56221c1e98fa5077207f46e382f10f42378474e833d158a4c941bb93df2981018e0078b2715a612140578b0f02be34041e98a271462371c1788c1d13a62d14710888711060ee43dc91a31d3a26741bb809080bb01346428039002a43a4120948300c62ba43878851144e307411e805c80c701a40578a67161e164c4298a27170a019c6e3806280cf0b6cadf40638e5616f42918b0b21d20904a41921902d620dc122830e80bb003c569880f0e564864992816b0d0e430c146403996662d2c0268c85154205349b18851145200e488e814d10a228cc4648a3113a628bc462805d164e0054550877d0152018c040806716890206911823680cf2ba42d08ad326c6019c5424063964e0a040494039801e0134642805d15a605344288a27183a38843619533161e220c1498039017a20bc33680628073003c5508c85009a017403c814d10a2289c51489db1462274ca998b0f00722ba460e829311062c9c5698e211466232451788c526c62a1436180a900ce1f0410e84e31fc9019e0078851144e307414988831c4228c44e98a2918fe) (q (ReplayFast.packedGroup 6 0x6e00785e6802b003c44340019666000c59e800f00022a8492f801b0006005429e86f70cd6008c4288a29145e289c51889db1c6226344f58ccd13a62c9c5a582ed004e009402c8ad304d642d4587953304aa538c299846112e2056c1718fc50051009600780231696006c59386f70006214451489db144e333433580011542497c00a853d004a2c3ca99932329c659a42998bf7011e11844b8910b01360b7c3c48abb26de47149b140258a7a497c0138b4b004a00ea013c6f710a228a44ed8b4b145e38c44f9866b2a823e0c10a8b4522ea0b541324025801e497c37b88511452276c1768a3113a6250463f866b0ea6009c55d82df1bc625c458681b31c96265c98e800f0bf60094090811d0c92417412d403b87e21bdc4288a2913b62d2c51789eb1c6200ec5a586f713d638c433595411f0643b48bb8157021d00ee00783f113b60bb433586f724be1d4c0138abb05be13644b8853b0076144c3c491771b6656bc403403b85be19ac46d88df1c9624fc0d98192804f44f42048c5d05b20892011c00100161fcc33586f71542497c00d8851145228bc51989db18fe27ac4648b27168a00d451f883300462b4c013816101aa0c0c1fe81b90366014c15f4027801e497c37b88510cd6002c01a88331452276c5a28a3f145e27ac51387f300122aec063878511b6392c0d981e90d821d5c47040238002497c55086f70016214433580350a660724587400180062cf4007800116a6000c01d959b1f4900060018b3d190a006c00a8b531542003c37b8851144e307451789eb012e32bc6668a2918fe1fcc5938ad31c422df40118001161e009c29a853704be22d2011c00f0dee21445138c1d145e27ac04b8caf1c42238c4a18b7d136e239c51988c9145231fc4ed8023004a058414481b91bb640bc181878d010610446b84001801e1bdc4288a27183a28bc4f58097195e38845be88f1146623245148c7f0a7a00040dd917f242e4474171908b25e9000600786f710a2289c60e8a2f13d6025c3358caf1c422df44788a2918fe276c29e8b991e9a4bcc023800100e248c2023c00f14ce15a437b8851144e307451789eb012e19ac6578b7d11e2239c5c28a31145214f4024883319ee128c02e83bf110a011c116405d957641540884049801e2e644ed897105be0b8c0418abb1b6610cc6ef84d708aa106a021c6c51679009e007866b12e2442c171800f16a62c3ca99826f25be44da00dc00300362a8459e86f7004e010c4288a2913b628bc46280490c46003c37b8851145219ac92f8b0f0a6625c401a82dd05be2aec3a783e52aee46ea024cb4b15a619ac00a8a8526c602f45c08ad12a82076c0f2842b15762ddc1f282f1261201fc19e80c901ce194c2af40438036009c0018b3d1542227c0248b4b24be0174021404985be038455d4043801e19ac4b88a2916d9009e642801b1136000c5508b3d004e012444d800b0cd6497c5878533006a59ac2c78e7515d1009e44d925f004e003c5428ad3001619ac55080091fe62aea013c53300922c3a00dc00f00062cf437b8b53004e083c00d8c8500862b4c37b8851144e307451789eb145231fc550825f00c62c3c11e800f15a619ac37b8caf012e2a840e988e71c9625c416f805f1575018e00786f710a2289c60e8a2f13d632bc04b8e21001e1bdc4288a27170a28bc4f58a290cd60614741811105be0ebc4b8405f85e218943109435006e134c1f0825d1b723c4c094823d0492209a029ce4b128d009e0078003167a19ac5a99431002a199405e8a29145e289c51989db18fe23144f58c1d199a232400d80270087388c7d24027801e1d4c59e8a8526c640bc2708caf012e2a8431f853d0fe6009c5698e21117e28043c682b525ea485c04f80cf0445009e5508a85167a4d8c81784e108560c0c16f8abb079e009c2d491e9217236e49f584d2804f003c4198b3d195e2a148178b0f004e53ec57493a900bd009e16f8abb114e10ac29e84850b7a0b449b7801d081e3c8410d401b801e2d4caba8fa480072ccc00d8b6d145231fc51889d3144e2e14517898d0fe6000c550925f002a14f40138b2700a6083c0318685008601a415094031e8a01645748abb07e2168403b8455279a075c2fd8de680ef1a149fd40698fb21a141078b2716da28c44e98a27199a2e145148c7f0fe6497c587815f29c611549b48d41007207f45748abb07e2143c82881d680872db45138ccd14521df402192231e8d010e007877d022e12e4593925f161e010c29994e30d2a11544b8936905be07f455d406396da28c44e98a27170a28a44ed87090fe6497caa08ca5168a085434f8035147e06cc419853301ae2c3c53380ab028e2ba455d85a10145014e013801b0e122db451489db144e33345c28a2f131a1fcc0018aa124be005429e8a8526c6431c5a286850fb201a405e8fc3105e20c421584a300b601dc7a28abb010e014c0318f470eba5072043cc09049e0c9a03bcb271462274c5138ccd0fe61b0c587815f29c6051468d845503aa1ba4242805280d3276c5508a85218e2d143ec868526c61fcc92f877d022e1dd425c80431e8a0a14375832700a5010e0078b271282276c3848b0f02be14cca71910b0bbe17a42fd80431e5e45b486e88b2804f006c5b68a2913b6289c5c28a2f118a1fcc0018aa1004e01a472f803900ee188c040cae908aa) (ReplayFast.packedGroup 6 0x545e8879700f646fa00ac67d24e6211495840058066003c002802f000a3214007800d016a2a845a980cb02ee2cf45698b0f029e2bf418e805304fe00941e083c308c21b1c473808300bd0016006862516a62a8459e801500763214007800d0c7e02d402b964715a62ba45428097145228bc5138a33184e23144f58c1d1192595c0e9806f1226001457e859b02e20cb469f82b5036a0ff479a8166800b0bc402280472aea2d1401183b90009011e2d488450f2250d40238201237e00b4118807a808f19fca1a94d4808b0b2c76a884505e2377c05882b11c7204bc85c86510ca64f1a00acb3d00763214007800d016a2b4c574870310a228a45138a3318fe3074464936b2cae074c03788e7122601145338015008e2bf429681c316bd0116569863f018a030c02282db15762bf41fc82df1f9a059a023c5a9108a0ac430881e702320142022c5b50e6e211402480b70c22111c05c403b954200342d880b50e6a148c642800f008e2cf401d80c9003a12d4238846d006e025c27a903c8077011410780cb090a1a445698afd14ce2d146d8852d0b3e01ac3398a29145e289c566803b184e27ac60e85fd05c20b8c16f85492cae4dac0e98f63255e104463a4047967a02d4006800f190a011c54280970e0a0bc40588621006e0f8419e81db054e067ca97404781961cd4291818722d611c401b804d167a2bf416d8abb168a14b490382df0ce6011c521404d8f2251a2012d1e7183e0092022c7350a4619fc3c89435030220843108297006d00be59e8b0f15d21c0c00cc58f19ce4852007c0b5001e003412080450e3e520c00c823b05462f4411f804f006d006600c823f00990066291802f003a064400c402f847e00ba022c2410e3e520c022823f006e013411d82a317a2013e162881f0cbe2082026d4830cfa1c7c01b8c85047a013438f8bd103360b141db40458a46172c08a80198cfa066400c402f853600da00cc71f0cfa04b4145400f80662d4c550800f190a00640228b3d15a62bf458795b1029e2d148f380530ce628bc513807700be27ac60e82e105c6595c048807d226e00bc3828c7512560632022c23d0019006659e800d016a1e4411f867f22fa00dc09b8c85047a034c007863f0fe62b4c57e8b0f2b62053c8f38053145228bc5138a31184e263460e8b85120a595c46e88bf11c627144d088cd00322ba4a7d8703215e146c246842d1336013c55d401995a6003411f80d30032013c04b4019890a053c57e863f041e011400c8a672b32574c0ae84df0c09013e2698250808b148c027400f80662d4c00680b50196011411e800f145e27ac02a8b3d15d22c3caba811b1689015e382870314e1015612088450cfe1e44a1a82ef2b95011687480cb108a012411e80fd10a6289c60e8075008a04c45e840458e6e43a41208845008a0a5411f8245004a00dc18887a1055d01264228ed50086011639b829880872114665400f90a2214c12980570b1e3f72006c033164e3214006805516a62a845698afd1fc6165c8b085f71452289c51880a900da01944a08c1d13a601740248101121601ca006cb53008600340228853144e30740388c85016a1c7c33e8afd001e01e438f867d19e6027c53582db042e008c3d08524813f090c152400d80e2321405a8043108a19f40068b6f013d01c65a98055016a010c38f867d15fa01c4007c00f161d01c602180b50cfa49cc11b405596a602d40218139190a2b4c57485a1034e214c55d8a27183a009a022d3db166e0a0407a400d8e3e19f40068aac808700cc5a98b270fe6010c0388c8515fa165c4298a29144e28c460e8ccd13a62cf4569820d2cae011404b86c501a6015204bc2db01b901c60198b53164e1fcc0218c850416214c5148a27146231fc60e8ccd120a274c57e8aa1167a2b4c04b96570122237447d80450ad201c45a28673240e060c1dc82db05e2504c0f98a6680e31fcc4298a29144e30746668a3113a62b4cb2b8045041a034c0384045812e309c58795b126c2009c8378ef1004a0cbc363804480e3214c5138c1d15a6083402a801585b6005202ac4d3046d010e0198b53190a02d402a95330086214a02acb2700aa321405a804310a2214c03886f30b4a112405b8a4b14a203bc52f404380f2289c60e8043040e02163d0802480e3214442985a1014e1c14570405596a60154a998853144e307464280b5008601c404f40758e6e1e4405d8295250101c617880ba80ab2a8405a8c8500f2021439b8b53164e2cf45698ae90282289c60e807115760b6c6a580bd168a1e4402a407185e202ec0214055810a111c02a92810e6e211414c8ef3059e00b4085807500e203341794055a5021cdc422867f0f2201540f38299286a042c03d921a817b211482f80b7168a299c9038c1f205902ee4228e3881731cdc5e881e70532092a05bc8450b5e3d846398e44816b0004019400f801e0842057c00f01bd00fe007803e808b003c02240a1801e0282054c00f0181029600789568147003c630409f801e0f4a04dc00f1d29025e0078cae8127003c5bd4091801e3882044c00f1c29021e0078b0c80ff003c38e4077801e29fa038c00f1ffd01a60078fa480c7003ca0b405f801e316a02ec00f21d5014e007900c8093003c7f24047801e23ba01dc00f11d500a60078970804f003c66a4025801e220a011c00f1109))) (q (q (ReplayFast.packedGroup 6 0x31fc4c68c1d170a23247e691cf0136008c99887a105ce076c81a8b990de22ba421b851108aa166c246400b800a2d2c6428007026a000433e800d00160052006c7170e2a2a1477d8ae88017321409a800510a228a4613800b00222bf45138c1d15a6074c5a580891626238c4668315000e00040078a85057628bc46286c311ce24a47cd800d065a244c51988c91462274c1fe801d15d20c84b07400d8b36167c00b400b990a2b4c0028b4b000e04d40008851001e2a1415d82f1145e23140088afd0cfa002c41e8ae9001a299c064806b18f2336c071401180222c3c64281350002001c09c800516962ba438a8851144e30745c2802100562d4c92f853314522aec0168b45014a0b7c03f80930b1e2b4c8dc8a33119233345178e31128231fc36191a1263a006c0a2918311c62df44738913116a24a404e80612822007c9918024803714cc3c0826d0eb218c4092811d003500b60088b0f190a04d40008007027200145a58ae90e2a21445138c1d170a00840158b5324be14cc2c78ad3157646e416f8a2f1c622114361875302ea02043be8039028a08d46c1402b957632140138ad280230084642813500022114003802b16a6004492f402b800e008455d8c85026a00145a5800102722ba438a8851144e2e1460e884515a60efc9988023236a076c3d08b45035a3d2a010cc85026a00040d38006802b3d145a94011805e0624556400987ca00243ec802c801f21845b88e911a2d003614183e1046d002e003801d0001001e0198021190a002c0828001167a00145a5925f001a2bf4296954b15422dcc3488abb05be018c5148087005219dc5b98a2f1c620b7c37e91a100964c7403288b5000e2a245ed400daa963214005810500020084550925f000a2cf45a58abb16e60b7c0158b0f001e14cc00680110cfe00545749353150900ae642800b020a2aecaa58b3d15420b7c0028b4b16e6289c5c280fb145e27ac37e8001263a012c02d81e315d200c47c1927f00561b040208c7680630084017c623190a001402c90b4805b32140028154801700cc0028b4b2a9600845508b3d16e628a4613925f00162bf4016814f065a2c3c5138ccd17ee1bf4296802b190a04d400080110cfe1d4c51988c9145e27ac7188c7f0d220c5444083e505d603ac3d08af7026e2a4414388312cb602ba016c021190a00145a58b3d0dfa552c5508b7324be002c57e852d00564e1c3118058805728bc4f58b3d00422a840028f8324fe07ac3648034804b0aec072400b990a008409a8001108a002a010cc85000a2d4c71182b2803f0b7c03f867b116a07bcb5d401988ea1894a1d400382f2041c5138c1d16a60b2400c8002803b40d43d080688033021481a401583ca28a45138e1900522e143d582790649003637e801880174cbc0044005820600cc002934f000a497c05a800d0f9e2cc422a800b2a66214c5138ccd161e538c593400b816a0014006871f0cfa1f3c550925f273e52f400580cd10a628a46138b2714ce59b457e88451559002e05a800d0cfa00149cf8c851542002c92f8ad3168a2c9c57485a110a628a451889d300122aec00a8afd22c2019401e4015816a00143e78b310e3e4a84a5e867d273e21142d78f4700620b5c68e817d2a3603ca006c0051542002c006953310a6003e92f8b0f168a2cf429986730069003664280051542002c92f80b5001a2b4c5a28b27167a05e4533867310a600d451488330a5a14ec29c8c7f15fa2114004809515764d44007801f15d236942fa85f90bf6005400e8a8503ca405ca3c401d8e6e5a8200ac8450352420442284470d5a572a007c1e3011604cc12b400d800a3214550800b24be003400a8ad315762d1459e8a8505be19cc38281e501de00d45178a270a5a27ac5c28afd001e0caa00ac0051542002c92f80b5168a2c9c59e8673002a2bf429680351fc5005639b8845027a16bc05b84471a6202e2007c32508aa023c682400d800a002c004400596a600cc6428005004200540078b0f15fa0b6c18e400580420054002800f001a02d46428025161e00ac064801d005a0bc438f82750cfa148c8a58191039d00ae178871f0cfa32845b88e91039a2d4a012cc85000a008400a80b50e3e003c0068025005600b65a98033016a2bb40768a27183a3334587924706263b62015c71f004a19f429185cb01ee04548a580ad07c63a642a140258cfa32845b883771d223c02010c015016a00140068139190a00ac017808d005a04e40108024805f00ac64280b5000a04e442280150cfa00340f38611009200b601980fd1ece289c5c28066804b009438f867d290621142e0929d02e62f445e9802d058609dc2a982a9008500ae64280b5108a0054002871f0cfa003401582f1005e0f8c01b80c904ea0cdc7d08447016500de0fe8151067900be64280b5000a19f4006801500560814422871f02720bc407e800f290600dc37588611662148410184770aa600b4085807b27a6023c01980ed144e433c587402b8e3e04e4422867d0b823b5414a8fc7044e540c155951b02da5272012c0310272211438f8021004a4e541154025908a1c7c33e8bd302a2062a00ac0b5001a001400a8625016a1c7c166867d290600dc5b1935b082a52f4939950f291e4a040128bd102160e9a012c71f0cfa20840a4802a802b189438f85a915ce21141668037082a) (ReplayFast.packedGroup 4 0x28a4613814f2b622d2c5698001000e1b0c04880a30112239c46e8b7d11f224a448c800b150a0aec7cd800d0246004c0078b9903da144472e400fa3ce289c60e8091146623246668a2918fe06d41fe911b0142059a006cc85026a00040088003161e053c57e800523ce289c6668c1d16962b4c04480910146239c4bc88d11452309c348801704e2428c26f90750881002e178886103fa2dc4748845526b1000e0088afd000a2d2c64281350002001c0018b5324be002c38b8715150a2ba4055801914ce02fc593400b80222bf40018b5324be14b40058abb05be00145a58c8515a604d4000869110a228a45178a2718fe00a47188b851f9a00345748171001e474c69f80150cf2029414f88b3196a006c3d3850b224d006e69f813b0132447a00acb991406083c0028b4b190a2b4c00386c324a6460c6c18e5d09d61f12007c007190a04d4000800316a62a1416b925f00222bf4002800d15d205c42cd8ad300162aec16f8851145231fc7e68a3113a614b40148b4b234237ec85c8b270bee1434109400d990a04d40088afd00162aec003800113fa299c2cf894c8007002c0028b4b190a04d400080071102003438b8715150a2ba40558019000500360058abb190a2b4c1df82df000e004457e8005169604d4000867d10a228a45178a271466)) (q (ReplayFast.packedGroup 3 0x1bcc38b8715150a2ba40058b5324be003c09f8abb04fa46e401f8b44801700145a580090e2e2a140088afd190a04d40018b0f23ce289c6668b85183a053cad88ad30002002c55d800d00ed00260088afd190a04d40018b0f23ce289c60e8ad300122aec0138c85026a004457e8ad3000a000c58791e7145231fc0048abb05be3f345138b852372309c0a795b11696000434880070d862d4c92f803f050e0d12006d1b9000e1b0c05180892662063c4734009990a04d40008007001a2d4c1788008801f289c666814f161e56c4005c00b000d003618a801115fa321409a800500062c3c8f38a27199a307451788c51c62) (ReplayFast.packedGroup 1 0x4a340198aa1000e1b0c0028c85026a00045698b4b00222bf40018b0f029e479c5138b850012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h58 h59 h62 h64 h93 h94 h102 h105 h111 h123 h125 h126
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2882,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z937,Z3817,Z937,Z937⟩,Z1618,Z2340⟩,⟨⟨Z460,Z3211,Z460,Z460⟩,⟨(R u94 (R u70 Z1103 70) 94),Z4044,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,(R Z1797 u67 67),(R u121 Z2522 121)⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3434,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,⟨Z1277,Z4123,Z1277,Z1277⟩,(R u111 (R u71 Z2002 71) 111),Z2654⟩,⟨⟨Z792,Z3644,Z792,Z792⟩,Z1415,Z2224,Z2756⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2908,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z976,Z3840,Z976,Z976⟩,(R u65 Z1676 65),(R u111 Z2413 111)⟩,⟨⟨(R Z495 u3 3),Z3307,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u71 Z1150 71),(R (R Z4061 u62 62) u126 126),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1834,(R Z2565 u58 58)⟩,⟨⟨(R u6 Z644 6),Z3491,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1344 u59 59),Z4142,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2045,Z2675⟩,⟨⟨(R u65 Z834 65),Z3696,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u94 (R u93 Z1462 93) 94),Z2240,Z2806⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u121 Z2975 121),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1001,Z3882,Z1001,Z1001⟩,(R Z1716 u2 2),Z2450⟩,⟨⟨(R Z525 u67 67),Z3331,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R Z1189 u8 8),Z4091,(R Z1189 u8 8),(R Z1189 u8 8)⟩,(R Z1874 u5 5),Z2593⟩,⟨⟨(R u7 Z703 7),Z3540,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1376,Z4158,Z1376,Z1376⟩,Z2132,Z2691⟩,⟨⟨(R Z870 u2 2),Z3742,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1543,Z2262,Z2829⟩⟩,⟨⟨⟨Z427,Z3093,Z427,Z427⟩,⟨(R Z1053 u69 69),Z4027,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1760,Z2477⟩,⟨⟨Z558,Z3380,Z558,Z558⟩,⟨(R u57 Z1225 57),Z4107,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1924 6),Z2632⟩,⟨⟨Z755,Z3579,Z755,Z755⟩,Z1392,(R Z2166 u105 105),Z2723⟩,⟨⟨Z903,Z3782,Z903,Z903⟩,(R u93 Z1571 93),(R Z2298 u47 47),Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z947 u67 67),Z3825,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u94 Z1626 94),(R Z2355 u62 62)⟩,⟨⟨(R Z469 u66 66),(R (R (R Z3236 u47 47) u59 59) u64 64),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1118 7),Z4048,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1802,(R u121 Z2529 121)⟩,⟨⟨Z610,Z3441,Z610,Z610⟩,⟨(R (R Z1295 u30 30) u58 58),Z4127,(R (R Z1295 u30 30) u58 58),(R (R Z1295 u30 30) u58 58)⟩,Z2016,Z2658⟩,⟨⟨(R u1 Z802 1),Z3653,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1419,Z2228,Z2765⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u57 Z2923 57),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z982,Z3859,Z982,Z982⟩,(R Z1687 u105 105),(R u111 Z2418 111)⟩,⟨⟨Z503,(R Z3312 u126 126),Z503,Z503⟩,⟨(R u71 Z1156 71),Z4066,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1841,Z2570⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3501,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,⟨Z1350,Z4146,Z1350,Z1350⟩,(R (R Z2061 u72 72) u102 102),Z2679⟩,⟨⟨Z845,Z3712,Z845,Z845⟩,(R u94 (R u93 Z1508 93) 94),Z2250,Z2811⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u121 Z2982 121),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1005,Z3886,Z1005,Z1005⟩,Z1733,(R (R Z2459 u47 47) u64 64)⟩,⟨⟨Z529,Z3339,Z529,Z529⟩,⟨Z1196,Z4095,Z1196,Z1196⟩,Z1892,Z2610⟩,⟨⟨(R u111 (R u71 Z721 71) 111),Z3550,(R u111 (R u71 Z721 71) 111),(R u111 (R u71 Z721 71) 111)⟩,⟨Z1380,Z4162,Z1380,Z1380⟩,(R Z2141 u58 58),Z2695⟩,⟨⟨Z878,Z3756,Z878,Z878⟩,(R Z1555 u29 29),Z2266,Z2834⟩⟩,⟨⟨⟨Z434,Z3097,Z434,Z434⟩,⟨(R u6 Z1069 6),Z4031,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1772 u3 3),Z2488⟩,⟨⟨Z567,Z3386,Z567,Z567⟩,⟨(R u121 Z1246 121),(R (R Z4111 u62 62) u126 126),(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u7 Z1965 7),(R Z2641 u123 123)⟩,⟨⟨(R Z763 u8 8),Z3615,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1402,Z2170,Z2733⟩,⟨⟨Z913,Z3787,Z913,Z913⟩,(R u93 Z1576 93),(R Z2302 u47 47),Z2854⟩⟩⟩,⟨⟨⟨⟨Z141,Z2893,Z141,Z141⟩,⟨Z952,Z3829,Z952,Z952⟩,(R u1 Z1644 1),Z2368⟩,⟨⟨Z478,(R u111 Z3257 111),Z478,Z478⟩,⟨(R u7 Z1129 7),Z4053,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1824,Z2541⟩,⟨⟨Z619,Z3467,Z619,Z619⟩,⟨(R u94 Z1314 94),Z4131,(R u94 Z1314 94),(R u94 Z1314 94)⟩,Z2023,Z2662⟩,⟨⟨(R u1 Z809 1),Z3660,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1423,Z2232,Z2780⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z2927 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z988,Z3863,Z988,Z988⟩,Z1698,(R u111 Z2422 111)⟩,⟨⟨Z510,Z3317,Z510,Z510⟩,⟨Z1170,Z4070,Z1170,Z1170⟩,Z1848,Z2579⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3510,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,⟨Z1356,Z4150,Z1356,Z1356⟩,(R u57 Z2074 57),Z2683⟩,⟨⟨Z852,Z3718,Z852,Z852⟩,(R u94 (R u93 Z1513 93) 94),Z2254,Z2815⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u93 Z1032 93),Z4019,(R u93 Z1032 93),(R u93 Z1032 93)⟩,(R (R Z1744 u66 66) u102 102),(R u111 Z2463 111)⟩,⟨⟨Z540,Z3353,Z540,Z540⟩,⟨Z1204,Z4099,Z1204,Z1204⟩,(R (R Z1902 u69 69) u102 102),Z2617⟩,⟨⟨(R u111 (R u71 Z730 71) 111),Z3568,(R u111 (R u71 Z730 71) 111),(R u111 (R u71 Z730 71) 111)⟩,⟨Z1384,Z4166,Z1384,Z1384⟩,Z2157,Z2699⟩,⟨⟨Z889,Z3761,Z889,Z889⟩,(R u93 Z1562 93),Z2270,Z2838⟩⟩,⟨⟨⟨(R Z443 u2 2),(R Z3101 u123 123),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1089 70),Z4036,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1777,(R u57 Z2497 57)⟩,⟨⟨Z574,Z3413,Z574,Z574⟩,⟨(R u121 (R u93 Z1255 93) 121),Z4115,(R u121 (R u93 Z1255 93) 121),(R u121 (R u93 Z1255 93) 121)⟩,(R u7 Z1977 7),(R Z2646 u123 123)⟩,⟨⟨Z777,Z3620,Z777,Z777⟩,Z1406,(R Z2194 u59 59),Z2745⟩,⟨⟨(R Z924 u3 3),Z3799,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1587,(R u111 Z2317 111),Z2858⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2900,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z964,Z3833,Z964,Z964⟩,(R u1 Z1656 1),(R u111 Z2409 111)⟩,⟨⟨Z486,Z3297,Z486,Z486⟩,⟨(R u71 Z1142 71),Z4057,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1829,Z2557⟩,⟨⟨Z633,Z3472,Z633,Z633⟩,⟨Z1328,Z4136,Z1328,Z1328⟩,(R Z2034 u8 8),Z2666⟩,⟨⟨(R u65 Z826 65),Z3666,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u94 (R u93 Z1455 93) 94),Z2236,(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨⟨Z368,(R u121 Z2934 121),Z368,Z368⟩,⟨Z996,Z3872,Z996,Z996⟩,Z1705,(R u111 Z2430 111)⟩,⟨⟨Z519,Z3321,Z519,Z519⟩,⟨Z1178,Z4074,Z1178,Z1178⟩,Z1852,Z2589⟩,⟨⟨(R u7 Z691 7),Z3517,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1372 u123 123),Z4154,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u57 Z2081 57),Z2687⟩,⟨⟨Z860,Z3724,Z860,Z860⟩,Z1534,Z2258,Z2820⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3089,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u93 Z1041 93),Z4023,(R u93 Z1041 93),(R u93 Z1041 93)⟩,Z1749,(R u111 Z2468 111)⟩,⟨⟨Z553,Z3373,Z553,Z553⟩,⟨(R Z1213 u72 72),Z4103,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R u6 Z1918 6),Z2623⟩,⟨⟨Z746,Z3574,Z746,Z746⟩,Z1388,Z2161,Z2706⟩,⟨⟨(R Z897 u66 66),Z3775,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1566,Z2276,Z2843⟩⟩,⟨⟨⟨Z451,(R u57 Z3116 57),Z451,Z451⟩,⟨(R u94 (R u70 Z1097 70) 94),Z4040,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,Z1786,(R u57 Z2505 57)⟩,⟨⟨Z578,Z3425,Z578,Z578⟩,⟨(R u121 (R u93 Z1261 93) 121),Z4119,(R u121 (R u93 Z1261 93) 121),(R u121 (R u93 Z1261 93) 121)⟩,(R u71 Z1994 71),Z2650⟩,⟨⟨(R Z786 u72 72),Z3635,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1410,(R u111 Z2203 111),(R Z2751 u125 125)⟩,⟨⟨Z929,Z3810,Z929,Z929⟩,(R (R Z1610 u30 30) u64 64),Z2331,Z2863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2883 u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z939,Z3820,Z939,Z939⟩,Z1622,Z2342⟩,⟨⟨Z463,(R (R (R Z3232 u47 47) u59 59) u64 64),Z463,Z463⟩,⟨Z1110,Z4045,Z1110,Z1110⟩,(R Z1798 u67 67),(R u121 Z2523 121)⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z3436,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,⟨(R (R Z1291 u30 30) u58 58),Z4124,(R (R Z1291 u30 30) u58 58),(R (R Z1291 u30 30) u58 58)⟩,(R u71 Z2003 71),Z2655⟩,⟨⟨(R u1 Z795 1),Z3645,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1416,Z2225,Z2757⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2909,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z977,Z3841,Z977,Z977⟩,(R u65 Z1679 65),(R u111 Z2414 111)⟩,⟨⟨(R Z496 u3 3),Z3308,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1152 71),Z4062,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1835,(R Z2566 u58 58)⟩,⟨⟨(R u6 Z648 6),Z3495,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1345 u59 59),Z4143,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2054,Z2676⟩,⟨⟨(R u65 Z835 65),Z3707,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u93 Z1465 93),Z2241,Z2807⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u121 Z2976 121),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1002,Z3883,Z1002,Z1002⟩,Z1721,(R (R Z2456 u47 47) u64 64)⟩,⟨⟨(R Z526 u67 67),Z3333,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨Z1190,Z4092,Z1190,Z1190⟩,(R Z1875 u5 5),Z2594⟩,⟨⟨(R Z709 u47 47),Z3545,(R Z709 u47 47),(R Z709 u47 47)⟩,⟨Z1377,Z4159,Z1377,Z1377⟩,Z2135,Z2692⟩,⟨⟨Z872,Z3743,Z872,Z872⟩,Z1544,Z2263,Z2830⟩⟩,⟨⟨⟨Z428,Z3094,Z428,Z428⟩,⟨Z1057,Z4028,Z1057,Z1057⟩,Z1763,Z2480⟩,⟨⟨Z561,Z3382,Z561,Z561⟩,⟨(R u57 Z1226 57),Z4108,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1925 6),Z2633⟩,⟨⟨Z758,Z3610,Z758,Z758⟩,Z1393,(R Z2167 u105 105),Z2725⟩,⟨⟨Z905,Z3783,Z905,Z905⟩,(R u93 Z1572 93),(R Z2299 u47 47),Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2887,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z948 u67 67),Z3826,(R Z948 u67 67),(R Z948 u67 67)⟩,(R u94 Z1628 94),Z2356⟩,⟨⟨(R Z472 u66 66),(R (R Z3237 u47 47) u59 59),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1120 7),Z4050,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1803,(R u121 Z2531 121)⟩,⟨⟨(R u93 Z612 93),Z3443,(R u93 Z612 93),(R u93 Z612 93)⟩,⟨Z1298,Z4128,Z1298,Z1298⟩,Z2017,Z2659⟩,⟨⟨(R u1 Z804 1),Z3654,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1420,Z2229,Z2766⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z2924 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z985,Z3860,Z985,Z985⟩,Z1693,(R u111 Z2419 111)⟩,⟨⟨Z504,(R Z3313 u126 126),Z504,Z504⟩,⟨Z1158,Z4067,Z1158,Z1158⟩,Z1843,Z2573⟩,⟨⟨(R u70 Z670 70),Z3505,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1351,Z4147,Z1351,Z1351⟩,(R u57 Z2067 57),Z2680⟩,⟨⟨Z847,Z3713,Z847,Z847⟩,(R u94 (R u93 Z1509 93) 94),Z2251,Z2812⟩⟩,⟨⟨⟨Z391,(R Z2998 u126 126),Z391,Z391⟩,⟨Z1011,Z4015,Z1011,Z1011⟩,(R (R Z1741 u66 66) u102 102),(R (R Z2460 u47 47) u64 64)⟩,⟨⟨Z530,Z3341,Z530,Z530⟩,⟨Z1198,Z4096,Z1198,Z1198⟩,Z1895,Z2613⟩,⟨⟨(R u71 Z723 71),Z3563,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1381,(R (R Z4163 u62 62) u126 126),Z1381,Z1381⟩,(R Z2142 u58 58),Z2696⟩,⟨⟨Z880,Z3758,Z880,Z880⟩,(R Z1558 u29 29),Z2267,Z2835⟩⟩,⟨⟨⟨Z437,Z3098,Z437,Z437⟩,⟨(R u6 Z1073 6),Z4032,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1773,(R u57 Z2490 57)⟩,⟨⟨Z568,Z3388,Z568,Z568⟩,⟨(R u121 (R u93 Z1249 93) 121),Z4112,(R u121 (R u93 Z1249 93) 121),(R u121 (R u93 Z1249 93) 121)⟩,(R u7 Z1968 7),(R Z2642 u123 123)⟩,⟨⟨Z771,Z3616,Z771,Z771⟩,Z1403,Z2185,Z2736⟩,⟨⟨Z916,Z3789,Z916,Z916⟩,Z1578,(R u111 Z2304 111),Z2855⟩⟩⟩,⟨⟨⟨⟨Z161,Z2896,Z161,Z161⟩,⟨Z953,Z3830,Z953,Z953⟩,(R u1 Z1647 1),(R (R Z2379 u102 102) u126 126)⟩,⟨⟨Z480,(R (R Z3259 u123 123) u125 125),Z480,Z480⟩,⟨(R u7 Z1130 7),Z4054,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1825,Z2545⟩,⟨⟨(R u93 Z622 93),Z3469,(R u93 Z622 93),(R u93 Z622 93)⟩,⟨Z1319,Z4133,Z1319,Z1319⟩,Z2025,Z2663⟩,⟨⟨Z814,Z3661,Z814,Z814⟩,Z1424,Z2233,Z2783⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u57 Z2928 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z991,Z3864,Z991,Z991⟩,Z1699,(R u111 Z2424 111)⟩,⟨⟨Z512,Z3318,Z512,Z512⟩,⟨Z1172,Z4071,Z1172,Z1172⟩,Z1849,Z2581⟩,⟨⟨(R u70 Z677 70),Z3512,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1365,(R (R Z4151 u62 62) u126 126),Z1365,Z1365⟩,(R u57 Z2076 57),Z2684⟩,⟨⟨Z854,Z3719,Z854,Z854⟩,(R u94 Z1518 94),Z2255,Z2817⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1034,Z4020,Z1034,Z1034⟩,(R (R Z1745 u66 66) u102 102),(R u111 Z2464 111)⟩,⟨⟨Z550,Z3357,Z550,Z550⟩,⟨Z1207,(R (R Z4100 u62 62) u126 126),Z1207,Z1207⟩,(R u6 Z1909 6),(R Z2618 u59 59)⟩,⟨⟨(R u111 (R u71 Z732 71) 111),Z3569,(R u111 (R u71 Z732 71) 111),(R u111 (R u71 Z732 71) 111)⟩,⟨Z1385,(R (R Z4167 u62 62) u126 126),Z1385,Z1385⟩,Z2158,Z2700⟩,⟨⟨(R Z892 u66 66),Z3762,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u93 Z1563 93),Z2271,Z2839⟩⟩,⟨⟨⟨(R Z446 u2 2),(R Z3102 u123 123),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u94 (R u70 Z1091 70) 94),Z4037,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,Z1778,(R u57 Z2499 57)⟩,⟨⟨Z575,Z3417,Z575,Z575⟩,⟨(R u121 Z1257 121),Z4116,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u71 Z1988 71),Z2647⟩,⟨⟨Z778,Z3629,Z778,Z778⟩,Z1407,(R (R Z2195 u47 47) u59 59),(R Z2747 u125 125)⟩,⟨⟨Z925,Z3803,Z925,Z925⟩,Z1593,(R (R Z2327 u105 105) u125 125),Z2859⟩⟩⟩,⟨⟨⟨⟨Z187,Z2903,Z187,Z187⟩,⟨Z967,Z3835,Z967,Z967⟩,Z1661,(R u111 Z2410 111)⟩,⟨⟨Z487,Z3298,Z487,Z487⟩,⟨(R u71 Z1144 71),Z4058,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1830,Z2560⟩,⟨⟨(R u6 Z635 6),Z3477,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1334,(R (R Z4138 u62 62) u126 126),Z1334,Z1334⟩,(R Z2035 u8 8),Z2667⟩,⟨⟨(R u65 Z828 65),Z3670,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u94 (R u93 Z1456 93) 94),Z2237,(R (R Z2803 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u121 Z2943 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z998,Z3875,Z998,Z998⟩,Z1707,(R u111 Z2432 111)⟩,⟨⟨(R Z521 u67 67),Z3323,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨Z1181,(R (R Z4075 u62 62) u126 126),Z1181,Z1181⟩,Z1860,Z2590⟩,⟨⟨(R u7 Z694 7),Z3519,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1373 u123 123),Z4155,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u57 Z2083 57),Z2688⟩,⟨⟨Z863,Z3733,Z863,Z863⟩,Z1539,Z2259,Z2821⟩⟩,⟨⟨⟨Z421,Z3090,Z421,Z421⟩,⟨Z1043,Z4024,Z1043,Z1043⟩,Z1751,(R u111 Z2469 111)⟩,⟨⟨Z555,Z3375,Z555,Z555⟩,⟨(R Z1215 u72 72),Z4104,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R u6 Z1920 6),Z2624⟩,⟨⟨Z749,Z3575,Z749,Z749⟩,Z1389,Z2163,Z2712⟩,⟨⟨Z898,Z3776,Z898,Z898⟩,Z1567,Z2281,Z2844⟩⟩,⟨⟨⟨Z454,(R u57 Z3117 57),Z454,Z454⟩,⟨(R u70 Z1099 70),Z4041,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1789,(R u57 Z2506 57)⟩,⟨⟨Z579,Z3427,Z579,Z579⟩,⟨Z1269,Z4120,Z1269,Z1269⟩,(R u71 Z1997 71),Z2651⟩,⟨⟨(R Z787 u72 72),Z3639,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1411,(R u111 Z2214 111),(R Z2752 u125 125)⟩,⟨⟨Z931,Z3811,Z931,Z931⟩,(R Z1612 u64 64),Z2333,Z2869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z2884 u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,Z3823,Z942,Z942⟩,Z1623,(R Z2353 u62 62)⟩,⟨⟨Z466,(R (R Z3233 u59 59) u64 64),Z466,Z466⟩,⟨(R u7 Z1113 7),(R (R Z4046 u62 62) u126 126),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1799,(R u121 Z2525 121)⟩,⟨⟨Z607,Z3437,Z607,Z607⟩,⟨(R (R Z1292 u30 30) u58 58),Z4125,(R (R Z1292 u30 30) u58 58),(R (R Z1292 u30 30) u58 58)⟩,(R u111 (R u71 Z2004 71) 111),Z2656⟩,⟨⟨(R u1 Z798 1),Z3651,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1417,Z2226,Z2759⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2910,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z979,Z3854,Z979,Z979⟩,(R u65 Z1682 65),(R u111 Z2415 111)⟩,⟨⟨(R Z500 u3 3),Z3309,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u71 Z1153 71),Z4064,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1837,(R Z2567 u58 58)⟩,⟨⟨(R u6 Z651 6),Z3498,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1346 u59 59),Z4144,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R (R Z2059 u72 72) u102 102),Z2677⟩,⟨⟨(R u65 Z837 65),Z3708,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u93 Z1468 93),Z2242,Z2808⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u121 Z2980 121),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1003,Z3884,Z1003,Z1003⟩,Z1722,(R Z2457 u47 47)⟩,⟨⟨Z527,Z3335,Z527,Z527⟩,⟨Z1193,Z4093,Z1193,Z1193⟩,Z1889,Z2604⟩,⟨⟨(R u71 Z717 71),Z3546,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1378,(R (R Z4160 u62 62) u126 126),Z1378,Z1378⟩,(R Z2138 u58 58),Z2693⟩,⟨⟨Z875,Z3746,Z875,Z875⟩,Z1552,Z2264,Z2832⟩⟩,⟨⟨⟨Z431,Z3095,Z431,Z431⟩,⟨(R u6 Z1060 6),Z4029,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1768 u3 3),Z2481⟩,⟨⟨Z562,Z3384,Z562,Z562⟩,⟨(R u57 Z1231 57),Z4109,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1958,Z2636⟩,⟨⟨(R Z760 u8 8),Z3613,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1394,(R Z2168 u105 105),Z2729⟩,⟨⟨Z907,Z3784,Z907,Z907⟩,(R u93 Z1573 93),(R Z2300 u47 47),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2890,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z950 u67 67),Z3827,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1638,Z2359⟩,⟨⟨(R Z473 u66 66),(R u111 Z3245 111),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1122 7),Z4051,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1820,(R u121 Z2532 121)⟩,⟨⟨(R u93 Z616 93),Z3445,(R u93 Z616 93),(R u93 Z616 93)⟩,⟨(R u94 Z1307 94),Z4129,(R u94 Z1307 94),(R u94 Z1307 94)⟩,Z2019,Z2660⟩,⟨⟨(R u1 Z806 1),Z3656,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1421,Z2230,(R Z2777 u62 62)⟩⟩,⟨⟨⟨(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u102 102),(R u57 Z2925 57),(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u102 102),(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u102 102)⟩,⟨Z986,Z3861,Z986,Z986⟩,Z1695,(R u111 Z2420 111)⟩,⟨⟨Z506,(R Z3314 u126 126),Z506,Z506⟩,⟨Z1163,Z4068,Z1163,Z1163⟩,Z1846,Z2577⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3508,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,⟨Z1353,Z4148,Z1353,Z1353⟩,(R u57 Z2070 57),Z2681⟩,⟨⟨Z849,Z3715,Z849,Z849⟩,(R u94 (R u93 Z1510 93) 94),Z2252,Z2813⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3052,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R (R Z1025 u5 5) u29 29),Z4016,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,(R (R Z1742 u66 66) u102 102),(R Z2461 u64 64)⟩,⟨⟨Z534,Z3351,Z534,Z534⟩,⟨Z1200,Z4097,Z1200,Z1200⟩,(R (R Z1900 u69 69) u102 102),(R Z2615 u59 59)⟩,⟨⟨(R u111 (R u71 Z727 71) 111),Z3564,(R u111 (R u71 Z727 71) 111),(R u111 (R u71 Z727 71) 111)⟩,⟨Z1382,Z4164,Z1382,Z1382⟩,(R Z2143 u58 58),Z2697⟩,⟨⟨Z884,Z3759,Z884,Z884⟩,(R Z1560 u29 29),Z2268,Z2836⟩⟩,⟨⟨⟨Z440,(R Z3099 u123 123),Z440,Z440⟩,⟨(R u6 Z1076 6),Z4033,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1774,(R u57 Z2493 57)⟩,⟨⟨Z569,Z3390,Z569,Z569⟩,⟨(R u121 Z1251 121),Z4113,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1971 7),(R Z2644 u123 123)⟩,⟨⟨Z772,Z3618,Z772,Z772⟩,Z1404,(R (R Z2191 u47 47) u59 59),Z2739⟩,⟨⟨(R Z919 u3 3),Z3791,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1579,(R u111 Z2306 111),Z2856⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2897,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z956,Z3831,Z956,Z956⟩,(R u1 Z1650 1),(R (R Z2380 u102 102) u126 126)⟩,⟨⟨Z481,Z3295,Z481,Z481⟩,⟨Z1132,Z4055,Z1132,Z1132⟩,Z1826,Z2548⟩,⟨⟨(R u93 Z625 93),Z3470,(R u93 Z625 93),(R u93 Z625 93)⟩,⟨Z1322,Z4134,Z1322,Z1322⟩,Z2028,Z2664⟩,⟨⟨(R u65 Z821 65),Z3663,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1426,Z2234,Z2786⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z992,Z3866,Z992,Z992⟩,Z1701,(R u111 Z2425 111)⟩,⟨⟨Z513,Z3319,Z513,Z513⟩,⟨Z1174,Z4072,Z1174,Z1174⟩,Z1850,Z2582⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z3514,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,⟨(R Z1370 u123 123),Z4152,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u57 Z2078 57),Z2685⟩,⟨⟨Z856,Z3721,Z856,Z856⟩,(R u94 Z1519 94),Z2256,Z2818⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R Z3076 u58 58) u59 59),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u93 Z1035 93),Z4021,(R u93 Z1035 93),(R u93 Z1035 93)⟩,Z1746,(R u111 Z2466 111)⟩,⟨⟨Z551,Z3359,Z551,Z551⟩,⟨(R Z1210 u72 72),Z4101,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u6 Z1912 6),(R Z2619 u59 59)⟩,⟨⟨Z739,Z3570,Z739,Z739⟩,Z1386,Z2159,Z2703⟩,⟨⟨(R Z894 u66 66),Z3763,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u93 Z1564 93),Z2272,Z2840⟩⟩,⟨⟨⟨Z448,(R Z3103 u123 123),Z448,Z448⟩,⟨(R u70 Z1093 70),Z4038,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1780,(R u57 Z2502 57)⟩,⟨⟨Z576,Z3422,Z576,Z576⟩,⟨(R u121 Z1258 121),Z4117,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u71 Z1991 71),Z2648⟩,⟨⟨Z781,Z3632,Z781,Z781⟩,Z1408,(R (R Z2196 u47 47) u59 59),(R Z2748 u125 125)⟩,⟨⟨Z926,Z3805,Z926,Z926⟩,Z1595,Z2329,Z2860⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2906,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z973,Z3837,Z973,Z973⟩,(R u65 Z1670 65),(R u111 Z2411 111)⟩,⟨⟨Z490,Z3299,Z490,Z490⟩,⟨(R u71 Z1146 71),Z4059,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1832,(R Z2562 u58 58)⟩,⟨⟨(R u6 Z638 6),Z3479,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1336,Z4140,Z1336,Z1336⟩,Z2042,Z2673⟩,⟨⟨(R u65 Z830 65),Z3689,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u94 (R u93 Z1457 93) 94),Z2238,(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R (R u121 (R Z2945 u105 105) 121) u123 123) u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z999,Z3880,Z999,Z999⟩,Z1710,(R u111 Z2433 111)⟩,⟨⟨(R Z522 u67 67),Z3327,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R Z1184 u8 8),Z4076,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1866,Z2591⟩,⟨⟨(R u7 Z697 7),Z3521,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1374 u123 123),(R (R Z4156 u62 62) u126 126),(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z2117,Z2689⟩,⟨⟨(R Z866 u2 2),Z3735,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1540,Z2260,Z2823⟩⟩,⟨⟨⟨Z424,Z3091,Z424,Z424⟩,⟨(R u93 Z1045 93),Z4025,(R u93 Z1045 93),(R u93 Z1045 93)⟩,Z1752,(R u111 Z2471 111)⟩,⟨⟨Z556,Z3376,Z556,Z556⟩,⟨Z1216,Z4105,Z1216,Z1216⟩,(R u6 Z1921 6),Z2626⟩,⟨⟨Z751,Z3577,Z751,Z751⟩,Z1390,(R Z2164 u105 105),Z2721⟩,⟨⟨Z900,Z3778,Z900,Z900⟩,Z1569,Z2283,Z2845⟩⟩,⟨⟨⟨Z457,(R u57 Z3122 57),Z457,Z457⟩,⟨(R u94 (R u70 Z1100 70) 94),Z4042,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,(R Z1794 u67 67),(R u121 Z2516 121)⟩,⟨⟨Z580,Z3432,Z580,Z580⟩,⟨Z1271,(R (R Z4121 u62 62) u126 126),Z1271,Z1271⟩,(R u111 (R u71 Z1999 71) 111),Z2652⟩,⟨⟨(R Z789 u72 72),Z3641,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1413,(R (R Z2220 u105 105) u123 123),Z2753⟩,⟨⟨Z933,Z3813,Z933,Z933⟩,(R (R Z1613 u30 30) u64 64),Z2334,(R Z2880 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z2885 u64 64),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z945 u67 67),Z3824,(R Z945 u67 67),(R Z945 u67 67)⟩,(R u94 Z1624 94),(R Z2354 u62 62)⟩,⟨⟨(R Z468 u66 66),(R (R (R Z3234 u47 47) u59 59) u64 64),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1116 7),Z4047,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1800,(R u121 Z2528 121)⟩,⟨⟨(R u93 Z609 93),Z3439,(R u93 Z609 93),(R u93 Z609 93)⟩,⟨(R Z1293 u58 58),Z4126,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2011,Z2657⟩,⟨⟨(R u1 Z800 1),Z3652,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1418,Z2227,Z2760⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2911,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z980,Z3858,Z980,Z980⟩,(R u65 Z1685 65),(R u111 Z2416 111)⟩,⟨⟨Z501,Z3310,Z501,Z501⟩,⟨(R u71 Z1155 71),Z4065,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1839,Z2568⟩,⟨⟨(R u70 Z664 70),Z3500,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1347 u59 59),(R (R Z4145 u62 62) u126 126),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R (R Z2060 u72 72) u102 102),Z2678⟩,⟨⟨Z840,Z3710,Z840,Z840⟩,(R (R u93 Z1480 93) u125 125),Z2243,Z2809⟩⟩,⟨⟨⟨(R u1 Z383 1),(R u121 Z2981 121),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1004,Z3885,Z1004,Z1004⟩,Z1727,(R (R Z2458 u47 47) u64 64)⟩,⟨⟨Z528,Z3337,Z528,Z528⟩,⟨Z1194,Z4094,Z1194,Z1194⟩,Z1890,Z2606⟩,⟨⟨(R u71 Z720 71),Z3547,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1379,Z4161,Z1379,Z1379⟩,(R Z2140 u58 58),Z2694⟩,⟨⟨Z876,Z3749,Z876,Z876⟩,Z1553,Z2265,Z2833⟩⟩,⟨⟨⟨Z433,Z3096,Z433,Z433⟩,⟨(R u6 Z1063 6),(R (R Z4030 u62 62) u126 126),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1769 u3 3),Z2487⟩,⟨⟨Z563,Z3385,Z563,Z563⟩,⟨(R u57 Z1232 57),Z4110,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1962 7),Z2639⟩,⟨⟨(R Z761 u8 8),Z3614,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1395,Z2169,Z2730⟩,⟨⟨Z911,Z3786,Z911,Z911⟩,(R u93 Z1575 93),Z2301,Z2853⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2891,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z951,Z3828,Z951,Z951⟩,Z1640,Z2362⟩,⟨⟨Z474,(R u111 Z3247 111),Z474,Z474⟩,⟨(R u7 Z1127 7),Z4052,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1823,Z2537⟩,⟨⟨(R u93 Z618 93),Z3446,(R u93 Z618 93),(R u93 Z618 93)⟩,⟨(R u94 Z1308 94),(R (R Z4130 u62 62) u126 126),(R u94 Z1308 94),(R u94 Z1308 94)⟩,Z2022,Z2661⟩,⟨⟨(R u1 Z808 1),Z3658,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1422,Z2231,(R Z2778 u62 62)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u57 Z2926 57),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z987,Z3862,Z987,Z987⟩,Z1696,(R u111 Z2421 111)⟩,⟨⟨Z507,(R Z3316 u126 126),Z507,Z507⟩,⟨Z1168,Z4069,Z1168,Z1168⟩,Z1847,Z2578⟩,⟨⟨(R u70 Z674 70),Z3509,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1354,Z4149,Z1354,Z1354⟩,(R u57 Z2072 57),Z2682⟩,⟨⟨Z850,Z3716,Z850,Z850⟩,(R u94 (R u93 Z1512 93) 94),Z2253,Z2814⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R (R Z3073 u58 58) u59 59) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R (R Z1028 u5 5) u29 29),Z4017,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,(R Z1743 u66 66),(R u111 Z2462 111)⟩,⟨⟨Z538,Z3352,Z538,Z538⟩,⟨Z1202,Z4098,Z1202,Z1202⟩,(R (R Z1901 u69 69) u102 102),(R Z2616 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3566,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1383,(R (R Z4165 u62 62) u126 126),Z1383,Z1383⟩,Z2154,Z2698⟩,⟨⟨Z886,Z3760,Z886,Z886⟩,(R u93 Z1561 93),Z2269,Z2837⟩⟩,⟨⟨⟨(R Z442 u2 2),(R Z3100 u123 123),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1086 70),Z4035,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1775,(R u57 Z2496 57)⟩,⟨⟨Z570,Z3405,Z570,Z570⟩,⟨(R u121 Z1252 121),Z4114,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1974 7),(R Z2645 u123 123)⟩,⟨⟨Z775,Z3619,Z775,Z775⟩,Z1405,(R (R Z2193 u47 47) u59 59),Z2742⟩,⟨⟨(R Z921 u3 3),Z3792,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1585,Z2311,Z2857⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2899,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z958,Z3832,Z958,Z958⟩,(R u1 Z1653 1),(R (R Z2381 u102 102) u126 126)⟩,⟨⟨Z484,Z3296,Z484,Z484⟩,⟨(R u71 Z1139 71),Z4056,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1828,Z2551⟩,⟨⟨(R Z628 u69 69),Z3471,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1325,Z4135,Z1325,Z1325⟩,(R Z2033 u8 8),Z2665⟩,⟨⟨(R u65 Z824 65),Z3665,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1427,Z2235,Z2792⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u121 Z2932 121),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z994,Z3868,Z994,Z994⟩,Z1704,(R u111 Z2427 111)⟩,⟨⟨Z516,Z3320,Z516,Z516⟩,⟨Z1176,Z4073,Z1176,Z1176⟩,Z1851,Z2588⟩,⟨⟨Z686,Z3515,Z686,Z686⟩,⟨(R Z1371 u123 123),Z4153,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u57 Z2080 57),Z2686⟩,⟨⟨Z858,Z3722,Z858,Z858⟩,(R (R u94 Z1533 94) u126 126),Z2257,Z2819⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z3078 u58 58) u64 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u93 Z1039 93),Z4022,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1748,(R u111 Z2467 111)⟩,⟨⟨Z552,Z3372,Z552,Z552⟩,⟨(R Z1212 u72 72),Z4102,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u6 Z1915 6),(R Z2620 u59 59)⟩,⟨⟨Z745,Z3572,Z745,Z745⟩,Z1387,Z2160,Z2704⟩,⟨⟨(R Z896 u66 66),Z3764,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1565,Z2274,Z2841⟩⟩,⟨⟨⟨Z450,Z3104,Z450,Z450⟩,⟨(R u70 Z1095 70),Z4039,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1784,(R u57 Z2503 57)⟩,⟨⟨Z577,Z3424,Z577,Z577⟩,⟨(R u121 (R u93 Z1260 93) 121),Z4118,(R u121 (R u93 Z1260 93) 121),(R u121 (R u93 Z1260 93) 121)⟩,(R u111 (R u71 Z1993 71) 111),Z2649⟩,⟨⟨Z784,Z3633,Z784,Z784⟩,Z1409,(R u111 Z2201 111),(R Z2750 u125 125)⟩,⟨⟨Z928,Z3806,Z928,Z928⟩,(R (R Z1609 u30 30) u64 64),Z2330,Z2862⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2907,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z975,Z3839,Z975,Z975⟩,(R u65 Z1673 65),(R u111 Z2412 111)⟩,⟨⟨Z493,Z3300,Z493,Z493⟩,⟨(R u71 Z1148 71),Z4060,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1833,(R Z2563 u58 58)⟩,⟨⟨(R u6 Z642 6),Z3488,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1339,Z4141,Z1339,Z1339⟩,Z2043,Z2674⟩,⟨⟨(R u65 Z832 65),Z3690,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u94 (R u93 Z1460 93) 94),Z2239,(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u121 Z2974 121),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1000,Z3881,Z1000,Z1000⟩,(R Z1715 u2 2),Z2435⟩,⟨⟨(R Z524 u67 67),Z3328,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R Z1186 u8 8),Z4090,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1869,Z2592⟩,⟨⟨(R u7 Z700 7),Z3524,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1375,Z4157,Z1375,Z1375⟩,Z2126,Z2690⟩,⟨⟨(R Z868 u2 2),Z3737,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1541,Z2261,Z2824⟩⟩,⟨⟨⟨Z425,Z3092,Z425,Z425⟩,⟨(R u93 Z1048 93),Z4026,(R u93 Z1048 93),(R u93 Z1048 93)⟩,Z1754,Z2475⟩,⟨⟨Z557,Z3378,Z557,Z557⟩,⟨(R u57 Z1220 57),Z4106,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1923 6),Z2630⟩,⟨⟨Z752,Z3578,Z752,Z752⟩,Z1391,(R Z2165 u105 105),Z2722⟩,⟨⟨Z902,Z3780,Z902,Z902⟩,Z1570,(R Z2297 u47 47),Z2846⟩⟩,⟨⟨⟨Z459,(R (R Z3129 u29 29) u62 62),Z459,Z459⟩,⟨(R u70 Z1102 70),Z4043,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1795 u67 67),(R u121 Z2519 121)⟩,⟨⟨Z593,Z3433,Z593,Z593⟩,⟨Z1272,Z4122,Z1272,Z1272⟩,(R u71 Z2000 71),Z2653⟩,⟨⟨(R Z790 u72 72),Z3642,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1414,Z2223,Z2754⟩,⟨⟨Z935,Z3816,Z935,Z935⟩,(R u94 Z1617 94),Z2336,(R Z2881 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
