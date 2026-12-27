import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2105252 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3375461) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1035923583015338118) (lf 129206509478091) (lf 136904835899561)) (node (node (lf 663569) (lf 15704563818) (lf 663569) (lf 663569)) (lf 12819243183) (lf 121510330785989) (lf 9372026984762097385646)) (node (node (lf 101715094462613) (lf 16107044881) (lf 101715094462613) (lf 101715094462613)) (lf 105016045559963) (lf 120410684874907) (lf 140203706269886)) (node (node (lf 14966579351) (lf 139651399532616) (lf 14966579351) (lf 14966579351)) (lf 55530505183301) (lf 123709890961617) (lf 3309861))) (node (node (node (lf 1105927) (lf 3441009) (lf 1105927) (lf 1105927)) (lf 128105521225897) (lf 14832771277) (lf 131407411765419)) (node (node (lf 12013756563) (lf 12482723847) (lf 12013756563) (lf 12013756563)) (lf 97318524526761) (lf 1540282755446259734) (lf 1153054011328954544)) (node (node (lf 10404224882845128286226) (lf 131951596797976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4094124061) (lf 121510733455517) (lf 3227907)) (node (node (lf 11476967587) (lf 136353804124246) (lf 11476967587) (lf 11476967587)) (lf 47834058006599) (lf 15504007331) (lf 3473717))) (node (node (node (lf 237585) (lf 3359103) (lf 237585) (lf 237585)) (lf 102816082649251) (lf 14966972619) (lf 69826572574827)) (node (node (lf 117108525670547) (lf 15704342535) (lf 117108525670547) (lf 117108525670547)) (lf 169328817643540) (lf 123709622509769) (lf 140754200363192)) (node (node (lf 6241394717) (lf 102266661453876) (lf 6241394717) (lf 6241394717)) (lf 8523341883) (lf 69825364418639) (lf 3260685)) (node (node (lf 55528894308389) (lf 128658162139236) (lf 55528894308389) (lf 55528894308389)) (lf 1646665) (lf 196819964190790) (lf 3473729))) (node (node (node (lf 647185) (lf 12483338298) (lf 647185) (lf 647185)) (lf 11879686315) (lf 8855446076609906966672) (lf 140203907735783)) (node (node (lf 84023517438318590189256710) (lf 13422362641) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 20804059158) (lf 9150593986187843240136) (lf 17181671612)) (node (node (lf 2214846491) (lf 15033909306) (lf 2214846491) (lf 2214846491)) (lf 1144019321196232862) (lf 140202699612367) (lf 3375385)) (node (lf 1368103) (lf 119310502125705) (lf 1071984270166769830) (lf 3473749)))) (node (node (node (node (lf 1335431) (lf 3359079) (lf 1335431) (lf 1335431)) (lf 1333091880732508196) (lf 128656686547147) (lf 132506789159081)) (node (node (lf 1712273) (lf 16644087928) (lf 1712273) (lf 1712273)) (lf 16040452267) (lf 119311307415701) (lf 7584210993)) (node (node (lf 101715631349909) (lf 17046683665) (lf 101715631349909) (lf 101715631349909)) (lf 105015911276715) (lf 990912328639266970) (lf 141304358969585)) (node (node (lf 2214830105) (lf 125358553464916) (lf 2214830105) (lf 2214830105)) (lf 117111747322053) (lf 141302345441489) (lf 3408169))) (node (node (node (lf 581639) (lf 3375481) (lf 581639) (lf 581639)) (lf 8560081976655523119240) (lf 5436465223) (lf 130857655943338)) (node (node (lf 29138736029715) (lf 14227767303) (lf 29138736029715) (lf 29138736029715)) (lf 1080961229026328720) (lf 122610110881943) (lf 15168323762)) (node (node (lf 120407060603027) (lf 102265856147496) (lf 120407060603027) (lf 120407060603027)) (lf 103916399665325) (lf 15101305045) (lf 3416479)) (node (node (lf 12013854883) (lf 126458467762266) (lf 12013854883) (lf 12013854883)) (lf 56630151012419) (lf 6778560549) (lf 3408183))) (node (node (node (lf 1286289) (lf 1089543) (lf 1286289) (lf 1286289)) (lf 837765199746654370) (lf 16040845519) (lf 62129856897071)) (node (node (lf 117110136348821) (lf 16643981319) (lf 117110136348821) (lf 117110136348821)) (lf 101716973740197) (lf 119311441666201) (lf 1153058409375531192)) (node (node (lf 10805813403) (lf 119858847760436) (lf 10805813403) (lf 10805813403)) (lf 8523341871) (lf 123710025195735) (lf 3211535)) (node (node (lf 99517145063587) (lf 128658296356966) (lf 99517145063587) (lf 99517145063587)) (lf 44535120437257) (lf 131407277777123) (lf 3342661))) (node (node (node (lf 1695889) (lf 14228168788) (lf 1695889) (lf 1695889)) (lf 12685025453) (lf 14295916691) (lf 140203907735727)) (node (node (lf 711652314142883974) (lf 14362001425) (lf 711652314142883974) (lf 711652314142883974)) (lf 136901614280857) (lf 9150593986187708924056) (lf 8523735135)) (node (node (lf 2080595991) (lf 131953878499386) (lf 2080595991) (lf 2080595991)) (lf 1441185969645944864) (lf 9371954918371161194702) (lf 3162395)) (node (lf 56628003282983) (lf 128107668906181) (lf 128108608659657) (lf 3473751)))) (node (node (node (node (lf 73733) (lf 3506535) (lf 73733) (lf 73733)) (lf 128104447402149) (lf 663629) (lf 8855486620552901755048)) (node (node (lf 1812127763) (lf 1105937) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715651750) (lf 972894631594852500) (lf 141303419363561)) (node (node (lf 6789122479188201341064) (lf 102264782405656) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855787295844221098) (lf 51133398294557) (lf 17249018081)) (node (node (lf 725166411895472272) (lf 136353669906516) (lf 725166411895472272) (lf 725166411895472272)) (lf 954875284611965060) (lf 9445746397716005191840) (lf 3522857))) (node (node (node (lf 1630343) (lf 3473785) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 6375989319) (lf 7584178253)) (node (node (lf 46731190542357) (lf 14630469639) (lf 46731190542357) (lf 46731190542357)) (lf 12148170915) (lf 999917878962176150) (lf 3080313)) (node (node (lf 120409073901723) (lf 119858042454056) (lf 120409073901723) (lf 120409073901723)) (lf 12685107357) (lf 14832804045) (lf 3547567)) (node (node (lf 8338730055520019054755) (lf 139652607492186) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 118211393167559) (lf 128108474179749) (lf 3522871))) (node (node (node (lf 1417349) (lf 1187973) (lf 1417349) (lf 1417349)) (lf 1053944579064422562) (lf 62127843418185) (lf 61030076833839)) (node (node (lf 7822230220957885309060) (lf 10200743953) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 846777897163571364) (lf 123709622493337) (lf 876635)) (node (node (lf 10805813397) (lf 128654940913716) (lf 10805813397) (lf 10805813397)) (lf 8523341855) (lf 123710025162959) (lf 3326223)) (node (node (lf 99517413531813) (lf 131957099724906) (lf 99517413531813) (lf 99517413531813)) (lf 1477224663142137864) (lf 131407277777063) (lf 3457353))) (node (node (node (lf 1433759) (lf 14630821978) (lf 1433759) (lf 1433759)) (lf 3288719403) (lf 981902380739747986) (lf 140203773485263)) (node (node (lf 18143619768341) (lf 1835025) (lf 18143619768341) (lf 18143619768341)) (lf 136351858458776) (lf 122610379350219) (lf 141304358887647)) (node (node (lf 10805829787) (lf 117661166649416) (lf 10805829787) (lf 10805829787)) (lf 175925887369248) (lf 9371954918370892693662) (lf 3178785)) (node (lf 6912598055) (lf 8560262142083443769540) (lf 132506789404841) (lf 3391835)))) (node (node (node (node (lf 1122437) (lf 3342701) (lf 1122437) (lf 1122437)) (lf 101716705222821) (lf 14027432139) (lf 1925227)) (node (node (lf 12013707411) (lf 11274616839) (lf 12013707411) (lf 12013707411)) (lf 3288703017) (lf 52232641372183) (lf 1153054011731804336)) (node (node (lf 7969822190145161576584) (lf 15033630744) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855786745484361882) (lf 15101305051) (lf 3162371)) (node (node (lf 2617548835) (lf 125358687682646) (lf 2617548835) (lf 2617548835)) (lf 8412670172896167501956) (lf 15504023779) (lf 3178801))) (node (node (node (lf 110512261243017) (lf 3195259) (lf 110512261243017) (lf 110512261243017)) (lf 129204361732267) (lf 14027448519) (lf 1639371844128178220)) (node (node (lf 83418980732527781374738436) (lf 15301640199) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 837768498751226002) (lf 123709622509781) (lf 141303956185273)) (node (node (lf 1286173) (lf 128654135607336) (lf 1286173) (lf 1286173)) (lf 1564735) (lf 52232909938767) (lf 3227913)) (node (node (lf 29140078338083) (lf 16107962480) (lf 29140078338083) (lf 29140078338083)) (lf 963883583378350214) (lf 125909249589412) (lf 3350935))) (node (node (node (lf 1679533) (lf 11275378728) (lf 1679533) (lf 1679533)) (lf 401453) (lf 123709085556937) (lf 132507192090855)) (node (node (lf 5838675991) (lf 12080021521) (lf 5838675991) (lf 5838675991)) (lf 846777897163456660) (lf 136904298930377) (lf 17248788669)) (node (node (lf 14832345237) (lf 109963645616186) (lf 14832345237) (lf 14832345237)) (lf 139650796044462) (lf 140202833862815) (lf 3227925)) (node (node (lf 6641602578041397330052) (lf 139654083887216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 119311039013063) (lf 1071984270166999238) (lf 3211601))) (node (node (node (lf 1187857) (lf 15301910628) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 186923151433748) (lf 9372026984762366017742)) (node (node (lf 1261025489527685140) (lf 15435874321) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 4228341787) (lf 121510733373595) (lf 140754603065566)) (node (node (lf 10671579287) (lf 126457259802696) (lf 10671579287) (lf 10671579287)) (lf 55530236715075) (lf 123710025212065) (lf 3293473)) (node (lf 127005338443943) (lf 8560262142083443769480) (lf 136905372803301) (lf 3162463))))) (node (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 129207314784459) (lf 128108474212521)) (node (node (lf 1187977) (lf 16107044869) (lf 1187977) (lf 1187977)) (lf 16040468655) (lf 121510330785941) (lf 9372022478413690945710)) (node (node (lf 101715631349911) (lf 16107315312) (lf 101715631349911) (lf 101715631349911)) (lf 103916399648939) (lf 999920078253867210) (lf 17249067257)) (node (node (lf 14966841503) (lf 117661971955796) (lf 14966841503) (lf 14966841503)) (lf 55531042054213) (lf 141302345474265) (lf 3162407))) (node (node (node (lf 73735) (lf 3457393) (lf 73735) (lf 73735)) (lf 128105521160329) (lf 14832738501) (lf 129207851638955)) (node (node (lf 14161240211) (lf 12483354682) (lf 14161240211) (lf 14161240211)) (lf 132503030849705) (lf 122610110882003) (lf 1859795)) (node (node (lf 10404368998033204142098) (lf 136349643374616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33539064504349) (lf 14832853197) (lf 3260675)) (node (node (lf 12013838499) (lf 139652339056726) (lf 12013838499) (lf 12013838499)) (lf 56630151028807) (lf 15772442787) (lf 3506485))) (node (node (node (lf 368657) (lf 3383707) (lf 368657) (lf 368657)) (lf 129204361715875) (lf 16040714443) (lf 62129856929871)) (node (node (lf 117110136283283) (lf 15704580202) (lf 117110136283283) (lf 117110136283283)) (lf 169328347742228) (lf 136904298930391) (lf 140754200232120)) (node (node (lf 4093878293) (lf 109963242962996) (lf 4093878293) (lf 4093878293)) (lf 516143) (lf 69825364418591) (lf 3293453)) (node (node (lf 55528894341157) (lf 131956697071716) (lf 55528894341157) (lf 55528894341157)) (lf 44535120453701) (lf 196819964190758) (lf 3522881))) (node (node (node (lf 9961593105864873607174) (lf 13422362629) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11611234469) (lf 8855446076609906933904) (lf 132507192058063)) (node (node (lf 118207768879251) (lf 13422960712) (lf 118207768879251) (lf 118207768879251)) (lf 170428463366166) (lf 8265118743802991411352) (lf 1802428)) (node (node (lf 2214846487) (lf 125356808634426) (lf 2214846487) (lf 2214846487)) (lf 4228358193) (lf 140202699612319) (lf 3424537)) (node (lf 2751782947) (lf 128106595147913) (lf 1071983720075411622) (lf 3490133)))) (node (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (lf 1333088032240467976) (lf 1679437) (lf 136904835670185)) (node (node (lf 1204243) (lf 17046683653) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 121510330671253) (lf 62129856716849)) (node (node (lf 101715094446217) (lf 17046839422) (lf 101715094446217) (lf 101715094446217)) (lf 105015911276699) (lf 999919527894007962) (lf 141304358969569)) (node (node (lf 10625473221738958618640) (lf 126458065109076) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 125907840344261) (lf 141302345441441) (lf 3424553))) (node (node (node (lf 1122439) (lf 3408249) (lf 1122439) (lf 1122439)) (lf 8560118005452542083208) (lf 6376005711) (lf 129207784521898)) (node (node (lf 46730922074131) (lf 14228185172) (lf 46730922074131) (lf 46730922074131)) (lf 1080961229026295952) (lf 122609976533143) (lf 2039929)) (node (node (lf 120409073885339) (lf 109962437656616) (lf 120409073885339) (lf 120409073885339)) (lf 103916399665309) (lf 123709890928797) (lf 3449251)) (node (node (lf 15235080355) (lf 128657491050586) (lf 15235080355) (lf 15235080355)) (lf 56630687883331) (lf 195719848296484) (lf 3424567))) (node (node (node (lf 1417361) (lf 1106053) (lf 1417361) (lf 1417361)) (lf 1053937981860438178) (lf 8781650092566125297862) (lf 69826572574799)) (node (node (lf 6641530511650192507012) (lf 16644104312) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103915996995733) (lf 136903762043033) (lf 1040491)) (node (node (lf 10537361557) (lf 15033860148) (lf 10537361557) (lf 10537361557)) (lf 8523341855) (lf 123710025195727) (lf 3244303)) (node (node (lf 125905424130211) (lf 131956831289446) (lf 125905424130211) (lf 125905424130211)) (lf 1477224663142154308) (lf 128108608643271) (lf 3227975))) (node (node (node (lf 1302663) (lf 14362001413) (lf 1302663) (lf 1302663)) (lf 12684992677) (lf 14698602707) (lf 140203773485287)) (node (node (lf 963857191877664902) (lf 14362484822) (lf 963857191877664902) (lf 963857191877664902)) (lf 136901614182553) (lf 1794139) (lf 8523735103)) (node (node (lf 4228112407) (lf 136351925076026) (lf 4228112407) (lf 4228112407)) (lf 175926021685296) (lf 8265145767599913156766) (lf 3195163)) (node (lf 6912548903) (lf 119310502109321) (lf 128108608659625) (lf 3490135)))) (node (node (node (node (lf 172037) (lf 3539303) (lf 172037) (lf 172037)) (lf 101716168335497) (lf 6241755205) (lf 9150634525732254580904)) (node (node (lf 1234000593027235859) (lf 1187975) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1450033) (lf 990909030104334484) (lf 132507192074449)) (node (node (lf 7969714099905612644488) (lf 109961363914776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855787295844221082) (lf 1567303803656044572) (lf 17248952545)) (node (node (lf 1008894837821505680) (lf 139652204838996) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1026932878649892996) (lf 9445746397716005126304) (lf 3162411))) (node (node (node (lf 40134926082057) (lf 3506553) (lf 40134926082057) (lf 40134926082057)) (lf 10994736874783114616866) (lf 7449731143) (lf 7584178221)) (node (node (lf 46732801155093) (lf 14630838362) (lf 46732801155093) (lf 46732801155093)) (lf 12148170899) (lf 972895731106496662) (lf 3080313)) (node (node (lf 120409073868947) (lf 15033761832) (lf 120409073868947) (lf 120409073868947)) (lf 12685058221) (lf 14832803997) (lf 3383707)) (node (node (lf 1351717) (lf 15302656100) (lf 1351717) (lf 1351717)) (lf 127007486189767) (lf 127558718603460) (lf 3359035))) (node (node (node (lf 1679493) (lf 10200743941) (lf 1679493) (lf 1679493)) (lf 1417261) (lf 12396576851988690042896) (lf 69826438291535)) (node (node (lf 1237015) (lf 10201735192) (lf 1237015) (lf 1237015)) (lf 846777897163571348) (lf 136903762026697) (lf 876603)) (node (node (lf 12684894365) (lf 131953475846196) (lf 12684894365) (lf 12684894365)) (lf 140200551866543) (lf 140202833862871) (lf 3391763)) (node (node (lf 125905692598437) (lf 136355146301546) (lf 125905692598437) (lf 125905692598437)) (lf 119310502125765) (lf 128108608413863) (lf 3490121))) (node (node (node (lf 1695903) (lf 1835013) (lf 1695903) (lf 1695903)) (lf 3288719399) (lf 1744981) (lf 140203773485231)) (node (node (lf 13745439023113) (lf 1835153) (lf 13745439023113) (lf 13745439023113)) (lf 136351858360472) (lf 122610379350171) (lf 141304358887615)) (node (node (lf 10805829783) (lf 119860189937736) (lf 10805829783) (lf 10805829783)) (lf 1450199766641705027) (lf 123710025212121) (lf 3211553)) (node (lf 88859811084653856798556166) (lf 7969930299079227113608) (lf 136904835915977) (lf 3195229)))) (node (node (node (node (lf 1220741) (lf 3162479) (lf 1220741) (lf 1220741)) (lf 128104984289445) (lf 13758980293) (lf 909419)) (node (node (lf 10403111059) (lf 11275395112) (lf 10403111059) (lf 10403111059)) (lf 7583703085) (lf 188022797295686) (lf 1085498367650955440)) (node (node (lf 7969822190145161560200) (lf 125354526933016) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1548349) (lf 123709890977949) (lf 3187075)) (node (node (lf 2885984291) (lf 126458199326806) (lf 2885984291) (lf 2885984291)) (lf 1630279) (lf 15772459235) (lf 3211569))) (node (node (node (lf 6198790635083801870468) (lf 3219847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 102815948431523) (lf 14966989007) (lf 1639368545190641708)) (node (node (lf 86321931657363) (lf 15301927012) (lf 86321931657363) (lf 86321931657363)) (lf 1482805) (lf 119311441764553) (lf 141303956054201)) (node (node (lf 2214830107) (lf 131952670539816) (lf 2214830107) (lf 2214830107)) (lf 516155) (lf 69825364451415) (lf 3178765)) (node (node (lf 55528894275619) (lf 16644833400) (lf 55528894275619) (lf 55528894275619)) (lf 1035941177416278150) (lf 127558718357668) (lf 3375425))) (node (node (node (lf 918828892453732484) (lf 12080021509) (lf 918828892453732484) (lf 918828892453732484)) (lf 4094009381) (lf 132506252353737) (lf 140203907735787)) (node (node (lf 2080563219) (lf 12080783412) (lf 2080563219) (lf 2080563219)) (lf 4228177943) (lf 123709622395033) (lf 2097372)) (node (node (lf 14832607389) (lf 116560715481146) (lf 14832607389) (lf 14832607389)) (lf 139650796044446) (lf 122610245099727) (lf 3277077)) (node (node (lf 8412490009117514285188) (lf 139654620758136) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 128107132035271) (lf 1071984270166999206) (lf 3342673))) (node (node (node (lf 139273) (lf 15435874309) (lf 139273) (lf 139273)) (lf 7449600047) (lf 186922681532436) (lf 9372026984762366017710)) (node (node (lf 1261021641035644936) (lf 15436226662) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11584834534455803985946) (lf 122610245066955) (lf 140754603065534)) (node (node (lf 12819095707) (lf 128656283091016) (lf 12819095707) (lf 12819095707)) (lf 46734412128323) (lf 141302345490649) (lf 3359011)) (node (lf 127005338427555) (lf 8560262142083443753096) (lf 132506789388489) (lf 3318163))))) (node (node (node (node (node (lf 1335429) (lf 3457381) (lf 1335429) (lf 1335429)) (lf 26940786663461) (lf 129207314800843) (lf 136905372803273)) (node (node (lf 1319057) (lf 16107217008) (lf 1319057) (lf 1319057)) (lf 11745452199) (lf 121510599237829) (lf 1974385)) (node (node (lf 119307280507017) (lf 16643981329) (lf 119307280507017) (lf 119307280507017)) (lf 103916399648923) (lf 999920078253867162) (lf 17249067249)) (node (node (lf 1318945) (lf 119860995244116) (lf 1318945) (lf 1318945)) (lf 55531042086981) (lf 123709890961569) (lf 3227943))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (lf 6789194545579406164104) (lf 990906280989769924) (lf 130857656139978)) (node (node (lf 7748434236364146507923) (lf 13422362631) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833321) (lf 119311441748167) (lf 1859763)) (node (node (lf 120407194837147) (lf 139648178307096) (lf 120407194837147) (lf 120407194837147)) (lf 4094074925) (lf 14832853149) (lf 3293443)) (node (node (lf 15235063971) (lf 15034171482) (lf 15235063971) (lf 15235063971)) (lf 56630687899719) (lf 1053968771944571042) (lf 3522869))) (node (node (node (lf 630801) (lf 3441023) (lf 630801) (lf 630801)) (lf 129205167055019) (lf 14966972615) (lf 69826572574823)) (node (node (lf 117108525703317) (lf 16107044871) (lf 117108525703317) (lf 117108525703317)) (lf 1387141674136010772) (lf 123709622509721) (lf 136904768684216)) (node (node (lf 6241361941) (lf 116560312827956) (lf 6241361941) (lf 6241361941)) (lf 516127) (lf 12913148743045081579550) (lf 3326221)) (node (node (lf 88253503491431971867082756) (lf 136354743648356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 40136939708425) (lf 196819494158374) (lf 3547567))) (node (node (node (lf 1302673) (lf 13422862408) (lf 1302673) (lf 1302673)) (lf 12684992683) (lf 14430150867) (lf 132507192058031)) (node (node (lf 118208171548823) (lf 14227767313) (lf 118208171548823) (lf 118208171548823)) (lf 101716973658265) (lf 9150593986187843240088) (lf 17181671612)) (node (node (lf 4228128799) (lf 126456320278586) (lf 4228128799) (lf 4228128799)) (lf 4228358177) (lf 140202699579599) (lf 3490073)) (node (lf 56627600613411) (lf 119311039013061) (lf 132506789404901) (lf 3539285)))) (node (node (node (node (lf 89070240841860) (lf 3424615) (lf 89070240841860) (lf 89070240841860)) (lf 1333091880732508168) (lf 5436448837) (lf 9150666052579048063176)) (node (node (lf 1543675923) (lf 17046741118) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 990910679573217476) (lf 7583965233)) (node (node (lf 119307280490633) (lf 92369177608216) (lf 119307280490633) (lf 119307280490633)) (lf 105015911211163) (lf 1810525) (lf 141304358904033)) (node (node (lf 123705863954585) (lf 128657088397396) (lf 123705863954585) (lf 123705863954585)) (lf 125908377215173) (lf 9445746397716005191888) (lf 3457321))) (node (node (node (lf 1237127) (lf 3424633) (lf 1237127) (lf 1237127)) (lf 8560118009301034123400) (lf 7449747535) (lf 1071985919098699946)) (node (node (lf 46731190509587) (lf 14362001415) (lf 46731190509587) (lf 46731190509587)) (lf 1080961228892078224) (lf 999917878962176198) (lf 3080313)) (node (node (lf 102815008776339) (lf 116559507521576) (lf 102815008776339) (lf 102815008776339)) (lf 12685107381) (lf 15101305037) (lf 3482023)) (node (node (lf 12013887651) (lf 131956025983066) (lf 12013887651) (lf 12013887651)) (lf 56630687948871) (lf 128108474425541) (lf 3473719))) (node (node (node (lf 1679505) (lf 1187845) (lf 1679505) (lf 1679505)) (lf 1053944579064430763) (lf 1712209) (lf 69826572574767)) (node (node (lf 7822122132367603810436) (lf 17046683655) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103916265447573) (lf 123709622493385) (lf 1040475)) (node (node (lf 12684861595) (lf 125356405981236) (lf 12684861595) (lf 12684861595)) (lf 8523341883) (lf 140202833862875) (lf 3260687)) (node (node (lf 125905692565667) (lf 136354877866086) (lf 125905692565667) (lf 125905692565667)) (lf 1477220814650114056) (lf 128108608643239) (lf 3375433))) (node (node (node (lf 1433735) (lf 14362386518) (lf 1433735) (lf 1433735)) (lf 846773498580123812) (lf 14430134419) (lf 131407411994831)) (node (node (lf 963857191810515078) (lf 14630469649) (lf 963857191810515078) (lf 963857191810515078)) (lf 101716906541208) (lf 12765570287955624935450) (lf 8523604031)) (node (node (lf 6375596055) (lf 139650460008506) (lf 6375596055) (lf 6375596055)) (lf 175926021685280) (lf 9371954918371161194654) (lf 3244315)) (node (lf 56628003266595) (lf 128106595131529) (lf 136905372803303) (lf 3539287)))) (node (node (node (node (lf 303109) (lf 3178861) (lf 303109) (lf 303109)) (lf 128105521160359) (lf 630853) (lf 9150666052579047833768)) (node (node (lf 10134659219) (lf 10200743943) (lf 10134659219) (lf 10134659219)) (lf 3288719401) (lf 990910679573102740) (lf 141303419314353)) (node (node (lf 7969822190145161576596) (lf 116558433779736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855787295844155546) (lf 123709890978005) (lf 141303956250849)) (node (node (lf 1008894837687255184) (lf 119861129461846) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1026937276696404100) (lf 9445746397715736690848) (lf 3244331))) (node (node (node (lf 79790579942186610048679940) (lf 3539321) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 96218878664867) (lf 7449862223) (lf 7584129101)) (node (node (lf 46732801187861) (lf 1835015) (lf 46732801187861) (lf 46732801187861)) (lf 12550824099) (lf 999917878962077846) (lf 3080313)) (node (node (lf 837756402579759250) (lf 125355600674856) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685058205) (lf 8265136760400524181660) (lf 3178761)) (node (node (lf 29139809902627) (lf 15436873830) (lf 29139809902627) (lf 29139809902627)) (lf 127008023060679) (lf 127558718603428) (lf 3391803))) (node (node (node (lf 1417373) (lf 10201636888) (lf 1417373) (lf 1417373)) (lf 3020251173) (lf 12396716465226540220432) (lf 69826438291503)) (node (node (lf 1677910035) (lf 11274616849) (lf 1677910035) (lf 1677910035)) (lf 828761849185206420) (lf 119311307448473) (lf 745531)) (node (node (lf 14832378013) (lf 136351522422836) (lf 14832378013) (lf 14832378013)) (lf 140200551866527) (lf 123710025162911) (lf 3178773)) (node (node (lf 125906229469349) (lf 139653681234026) (lf 125906229469349) (lf 125906229469349)) (lf 128106595147973) (lf 131407143526599) (lf 3539273))) (node (node (node (lf 1695919) (lf 1835141) (lf 1695919) (lf 1695919)) (lf 4228259887) (lf 51132995510293) (lf 140203773452495)) (node (node (lf 18143619768329) (lf 15301640209) (lf 18143619768329) (lf 18143619768329)) (lf 1531963) (lf 121510733439179) (lf 141304358756543)) (node (node (lf 12819112095) (lf 15034024008) (lf 12819112095) (lf 12819112095)) (lf 1613893) (lf 123710025212113) (lf 3244321)) (node (lf 96218610196643) (lf 8560226109437932765320) (lf 136904835915945) (lf 3277149)))) (node (node (node (node (lf 1351813) (lf 3285391) (lf 1351813) (lf 1351813)) (lf 128105521160357) (lf 14832738507) (lf 131407411962059)) (node (node (lf 12013723795) (lf 12080021511) (lf 12013723795) (lf 12013723795)) (lf 7583703081) (lf 188022797295638) (lf 1153054011731607728)) (node (node (lf 1269787) (lf 126454038577176) (lf 1269787) (lf 1269787)) (lf 4094124085) (lf 121510733455565) (lf 3195139)) (node (node (lf 1306066984232058915) (lf 128657222615126) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 47833655337027) (lf 15369789603) (lf 3375413))) (node (node (node (lf 7379382255801213173892) (lf 3309947) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129204227498147) (lf 16040730831) (lf 1957999)) (node (node (lf 99516071190675) (lf 15435874311) (lf 99516071190675) (lf 99516071190675)) (lf 33538661720085) (lf 136903762043093) (lf 136904835801273)) (node (node (lf 2214830101) (lf 136350717116456) (lf 2214830101) (lf 2214830101)) (lf 4228341807) (lf 52232909938719) (lf 3195149)) (node (node (lf 29140078370853) (lf 17047486590) (lf 29140078370853) (lf 29140078370853)) (lf 1035945575462789254) (lf 1892455) (lf 3408193))) (node (node (node (lf 253969) (lf 12080685108) (lf 253969) (lf 253969)) (lf 368677) (lf 8265082710607389065360) (lf 132507192090831)) (node (node (lf 5838659603) (lf 12482723857) (lf 5838659603) (lf 5838659603)) (lf 20804255782) (lf 136904298930329) (lf 2097340)) (node (node (lf 8117414157133615939732) (lf 117660227125306) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1144019321196232862) (lf 140202699612375) (lf 3162391)) (node (lf 8412526040113556504708) (lf 114912455614601) (lf 8781695141208057757862) (lf 3375445))) (node (node (node (lf 270353) (lf 15436128358) (lf 270353) (lf 270353)) (lf 11879702699) (lf 1531274456545656852) (lf 8855513644349823500462)) (node (node (lf 1261025489527685128) (lf 15704342545) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 105016045559987) (lf 122610245066907) (lf 140754602934462)) (node (node (lf 14966579355) (lf 131954818023496) (lf 14966579355) (lf 14966579355)) (lf 55531042021443) (lf 123710025179297) (lf 3178789)) (node (lf 783718705347707014) (lf 1663051) (lf 132506789388457) (lf 3342687))))) (node (node (node (node (node (lf 1204359) (lf 3539301) (lf 1204359) (lf 1204359)) (lf 26940786663433) (lf 119860593524939) (lf 136905372803241)) (node (node (lf 1450129) (lf 16643981317) (lf 1450129) (lf 1450129)) (lf 12819226795) (lf 121510599237781) (lf 7584211025)) (node (node (lf 119309428007063) (lf 16644186232) (lf 119309428007063) (lf 119309428007063)) (lf 103916399583387) (lf 999920078253801626) (lf 17249067233)) (node (node (lf 2214846489) (lf 15034122324) (lf 2214846489) (lf 2214846489)) (lf 97926090784102505085681668) (lf 141302345474209) (lf 3375401))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (lf 8560118009301034123428) (lf 1695823) (lf 130857656139946)) (node (node (lf 1220629) (lf 13422878792) (lf 1220629) (lf 1220629)) (lf 797232803100295312) (lf 122610110881991) (lf 1728691)) (node (node (lf 102814874558611) (lf 98967321215016) (lf 102814874558611) (lf 102814874558611)) (lf 4094074909) (lf 123709890928845) (lf 3350935)) (node (node (lf 11476983971) (lf 125358956118106) (lf 11476983971) (lf 11476983971)) (lf 47834057990211) (lf 1876069) (lf 3359031))) (node (node (node (lf 9887797121271134814212) (lf 1105925) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129205167022243) (lf 16040714439) (lf 62129856897103)) (node (node (lf 117110136316053) (lf 16107233392) (lf 117110136316053) (lf 117110136316053)) (lf 103916265447603) (lf 136903762043081) (lf 1153058409375531192)) (node (node (lf 6241624093) (lf 117659824472116) (lf 6241624093) (lf 6241624093)) (lf 1040447) (lf 12913288357382577569822) (lf 3162383)) (node (node (lf 88255274378863047984037892) (lf 139653278580836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 44535120453641) (lf 1612349146650951718) (lf 3359043))) (node (node (node (lf 1433745) (lf 14227767301) (lf 1433745) (lf 1433745)) (lf 11879686309) (lf 14698586323) (lf 140203907735759)) (node (node (lf 118208171532435) (lf 14228267092) (lf 118208171532435) (lf 118208171532435)) (lf 136901614280873) (lf 9150593986187843141784) (lf 2089087)) (node (node (lf 6375612447) (lf 128655343566906) (lf 6375612447) (lf 6375612447)) (lf 4228259873) (lf 140202699579551) (lf 3522841)) (node (lf 3154452519) (lf 128107132035269) (lf 136904835916005) (lf 3359063)))) (node (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (lf 1333091880732491784) (lf 6241787981) (lf 9150666052579048063144)) (node (node (lf 1812111379) (lf 1187847) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 990910679573217428) (lf 1657386792661942320)) (node (node (lf 119309428007061) (lf 98966247473176) (lf 119309428007061) (lf 119309428007061)) (lf 102816351084699) (lf 51133398294605) (lf 17249018097)) (node (node (lf 123705863938201) (lf 131955623329876) (lf 123705863938201) (lf 123705863938201)) (lf 125908377247941) (lf 8302034753247350751392) (lf 3506473))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (lf 8560118009301034107016) (lf 5302214727) (lf 7584178277)) (node (node (lf 46732801122323) (lf 14362402902) (lf 46732801122323) (lf 46732801122323)) (lf 12550840499) (lf 8191327264458147414166) (lf 3080313)) (node (node (lf 120407194820755) (lf 117659019165736) (lf 120407194820755) (lf 120407194820755)) (lf 12685107373) (lf 15101304989) (lf 3514795)) (node (node (lf 15235113123) (lf 136354072559706) (lf 15235113123) (lf 15235113123)) (lf 98531217785703672605851654) (lf 128108474425509) (lf 3506487))) (node (node (node (lf 1286277) (lf 1089553) (lf 1286277) (lf 1286277)) (lf 1053944578930204834) (lf 62127843434569) (lf 69826438324327)) (node (node (lf 7822230220957683957892) (lf 17046757502) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103915996881045) (lf 136904298930389) (lf 1040443)) (node (node (lf 14832345243) (lf 126455917625396) (lf 14832345243) (lf 14832345243)) (lf 8523341871) (lf 123710025195679) (lf 3293455)) (node (node (lf 125906229436579) (lf 139653412798566) (lf 125906229436579) (lf 125906229436579)) (lf 1477224663142154248) (lf 131407277777095) (lf 3408201))) (node (node (node (lf 1695879) (lf 14630469637) (lf 1695879) (lf 1695879)) (lf 1433647) (lf 14698569875) (lf 131407411994799)) (node (node (lf 1253401) (lf 14630920282) (lf 1253401) (lf 1253401)) (lf 136351858458792) (lf 122610379350227) (lf 1720444884026638398)) (node (node (lf 6375858207) (lf 116561655005256) (lf 6375858207) (lf 6375858207)) (lf 175926021586976) (lf 9371954918371161129118) (lf 3277083)) (node (lf 6912532515) (lf 128107668906121) (lf 132506789404873) (lf 3359067)))) (node (node (node (node (lf 565253) (lf 3309933) (lf 565253) (lf 565253)) (lf 128104447402121) (lf 761933) (lf 9150666052578913616040)) (node (node (lf 10403094675) (lf 10201653272) (lf 10403094675) (lf 10403094675)) (lf 7583703087) (lf 1761367) (lf 1153054011731804368)) (node (node (lf 7969822186296669536392) (lf 119856968712216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846779546229620890) (lf 123709890977997) (lf 1157564758855909600)) (node (node (lf 1335331) (lf 15034138710) (lf 1335331) (lf 1335331)) (lf 1026937276964839556) (lf 9445746396616225063072) (lf 3309867))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102816082665643) (lf 14027448523) (lf 7584129069)) (node (node (lf 83417800140907063963435012) (lf 1835143) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12550824083) (lf 999917328870719638) (lf 141303956185305)) (node (node (lf 981871590655615122) (lf 126455112319016) (lf 981871590655615122) (lf 981871590655615122)) (lf 851282596235411612) (lf 1826911) (lf 3211529)) (node (node (lf 55528088969251) (lf 15705309290) (lf 55528088969251) (lf 55528088969251)) (lf 127008023109831) (lf 1044961022799544484) (lf 3440955))) (node (node (node (lf 1679517) (lf 11274616837) (lf 1679517) (lf 1679517)) (lf 3288703013) (lf 132506252353743) (lf 110621361574202983892762670)) (node (node (lf 2080579607) (lf 11275477032) (lf 2080579607) (lf 2080579607)) (lf 846776247694688404) (lf 136903762026649) (lf 1702429935492874298)) (node (node (lf 12684861589) (lf 139650057355316) (lf 12684861589) (lf 12684861589)) (lf 105015844126878) (lf 140202833862863) (lf 3195157)) (node (node (lf 125906229502117) (lf 136355548954736) (lf 125906229502117) (lf 125906229502117)) (lf 110514274869385) (lf 127008828350631) (lf 3178833))) (node (node (node (lf 927837191354318982) (lf 15301640197) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 186923151433796) (lf 140203773452463)) (node (node (lf 18143619751945) (lf 15302008932) (lf 18143619751945) (lf 18143619751945)) (lf 4228358203) (lf 121510733439131) (lf 140203773386943)) (node (node (lf 14966595743) (lf 125357748158536) (lf 14966595743) (lf 14966595743)) (lf 46734143692867) (lf 141302345490653) (lf 3277089)) (node (lf 127004935774371) (lf 8560262138234951729288) (lf 128108608430249) (lf 3342685)))) (node (node (node (node (lf 1613957) (lf 3342703) (lf 1613957) (lf 1613957)) (lf 128104447385737) (lf 14027432133) (lf 131407411962027)) (node (node (lf 14161207443) (lf 12080701492) (lf 14161207443) (lf 14161207443)) (lf 91882494582086001678942224) (lf 188022327394326) (lf 9445818464106941382832)) (node (node (lf 50029725442067) (lf 128653061865496) (lf 50029725442067) (lf 50029725442067)) (lf 4094124077) (lf 14832853205) (lf 3219847)) (node (node (lf 11208532131) (lf 131955757547606) (lf 11208532131) (lf 11208532131)) (lf 56629748359235) (lf 15772475619) (lf 3391797))) (node (node (node (lf 7379454313395251101828) (lf 3416479) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129205167038635) (lf 13893198023) (lf 62129856929895)) (node (node (lf 117108257235091) (lf 15436144742) (lf 117108257235091) (lf 117108257235091)) (lf 169328817643556) (lf 119311441764505) (lf 140754200363224)) (node (node (lf 4093911069) (lf 139649252048936) (lf 4093911069) (lf 4093911069)) (lf 4228341791) (lf 69825364451407) (lf 3244301)) (node (node (lf 55528357437477) (lf 126459138850916) (lf 55528357437477) (lf 55528357437477)) (lf 1035945575865442438) (lf 61029808136231) (lf 3440961))) (node (node (node (lf 385041) (lf 12482723845) (lf 385041) (lf 385041)) (lf 499757) (lf 8855378520966094717072) (lf 132507192090799)) (node (node (lf 5838725143) (lf 12483436602) (lf 5838725143) (lf 5838725143)) (lf 20804255766) (lf 136903761928345) (lf 17181671612)) (node (node (lf 1302559) (lf 119859250413626) (lf 1302559) (lf 1302559)) (lf 139650795946142) (lf 122610245099679) (lf 3277079)) (node (lf 8412526040113757855876) (lf 128107668906183) (lf 1044962122311188646) (lf 3391829))) (node (node (node (lf 401425) (lf 15704342533) (lf 401425) (lf 401425)) (lf 11879702695) (lf 119311307530389) (lf 9372026984762365821102)) (node (node (lf 1261025489527668744) (lf 15704662122) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 105016045559979) (lf 122610245001371) (lf 1153061708313116862)) (node (node (lf 12819095703) (lf 136352864600136) (lf 12819095703) (lf 12819095703)) (lf 46734412161093) (lf 141302345490593) (lf 3227941)) (node (lf 1035923583082487942) (lf 120410416455883) (lf 136904835899593) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p2105252 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26e44a5807708f211dc358815f015e0e1441487330fde13b409087690e36187e39d861e8e930dcc1878621048a08fc47988b710ea107402d8525134a1b344de8a370df61be41aa8748946f1f7c394882b0d621c0c4dd4a318626060c2824a2f82661412515c373061e188437082ff0f8e1bec4de4749888201da187c30f0d461d243124a218e5a201250dc0d905bd285e1c18476941b07ac16e4a01893a11e44f5ca310fcd1d2643a88b706e6091c1878a19134a1b344de86a70e9223cc50b83550626028c006461f8c6e011a187c373048a08fc47988b710ea283418789bd0d9a26940988133025601dc500805b0c4a148c2248502861f0dcc506830f13d6187c35449eb86e623cc43a830d0e92091445b862514021b74380812d0e0601dc4f589ba941b283445b88f306e61d2450d850b134a1b344de86e30a1a08fc43a86250dba1a9450087030e0226ec19c86ad105220ac39987290f4e1f7c16f80d3014a029c0ac805b0a6211e44c34a0d916e23cc1b987491436142c4d286cd137a091c43a8a1706aa28341894a1b8e920dcc123823f1436269436689bd1442189437886dc94431a9436e86f50625286e47988b710ea142450d852500b527be2b1856100ed1d2651089bd06e60bfc183830306360914123823f11e621d4198832d00b6252c3a489ee94531ca43cf82c093df27bc38186a90c3e1bea513c59f0d5127be4dd831b0d5e20a441587330e521f9c3cf82c1014e23cc45b88750d52187c5008701014a14dc069818100ee159424e89968e93102c4a588f3116e21d435189e70c4a265c31e8a170cd6057c4da8a270db61bf42868531084614dc4c3874913761ac44f7882b015e1ca43ef84788e93252c43a88b510e628bc4d98a3312ea28a43ce87a30e661cbc4048a2b0fc6170c1d581ef03e21d240008a35815e11e2519c3a5070628ac23b8a318e661f72517c5b90b6618040ec4a29857e0b040d980b30b7224644d984df03821b0c17589328e9323c445a87190e3a1c6c38f873b0e92018c1d68a29057e1e74516c73314571f9c24d4a2991e221cc0d985b91366070c2e08047101202d4399879d058127be4cb88f1116a21cc358882910561ccc39487e710121e7c24d85c3057e0eb41d5819913dd289e43a88b713ce265c47888b510e61c0c4dd86b1105220ac399872910121e7c2e185c1057e0eb41d58199001a022c4f749fd8002070c4fe4a2186e60c1c123823f11e622dc43a86cd134a0cc402d8a1b8a46142450cc46f00190dce479887506e6286c35186a5062e288450c89bd0d9a2694198832f0a12288e291805a943328841b98a1b0d4a0c6447988b706aa2862510c37314361a9418b831911e622dc43a87c7137a0d541a980770802288250dc8b711e6286c4de8a23142e189a511ca1b137a0dcc45b887506aa285418c4a2186620cbc02d4a1b86e622dc43a862b0f8e0c5c50ac2b5141b0adc00647c78662286a1b9c8f3116e21d41b9814d0f8e04c40998a010c4e285c4de8a1b14291f1e5068373823a23cc45b88f1116a21cc511808b0266026c15b80a3024e025c09689a506221b3419c8a21137a0d4c03b8a150c4e109c200843f08820ff42cd859f096e1b8c36e89b3136a265c28685350e0626ec35888290e661e9c3e387ef05ba0b7c27681ef03e2037c06c849900c624643a4871f0e3a00041b9837906ea25d426a8490944721d445b8a23144b0ad40064a2390ea22dc50083110c4e28860bd88f3116e0a3c03b8443142928364d286cd137a285447988b710ea0c6c180814d060a0cbc196805b129610742008a0d025a05f400685a30c4e18f433589b5143a26ec50fc7030df92876357882910561ccc39488090f3e170c15f81e1036606c2506c9a50d9a26f447988b700ee04dc33980a30c4e166c36d89b30e0a1c0c4dc89bb0d5e20a4415882d0e661ca439587a710121e7c3df82bf058207040e18a0d1265286e47988750d9a2694197840300b5285647988b710ea18ac31485a3001a04cc09689a50d9a285c4de4a0d91e6269436889b70d9a26f445b8a0d142a28663148a178ce619c403b4a15814e102c47988b711e221cc20e8401083601dc33982910526124c1b58371130e0d1409e80b3008e062c39e8a1390761dca506c0a7081623cc45b88f1116a21cc0f08a0d083a100420d807704de07e44da85c305ba124c3238345130e018c05a8a118e92283e023871f0e79283631586290b3e18f42e189b4940f0c1c0988133116e21d400688f3116e281c0d88a0d136e189c3158443051a01da506c1e106360cb44a586af105220ac399872910121e7c15f81c1126607dc505c9b5141318fc2e14a078b46281631789b694071c640004a018b4600324ffc00113fb011c38c88370e7527ee41489f990861e9a4fbc32f0dc527d620285610a0527ce1da84ac93d7109c31288b710ea168c006859f136a18a4118859b0d4a14dc2b28561132e26944d9808b11e222d443986ad10521ccc3bd87a70fce202424e849b01b2037c1d589190daa25844f589f183de27be0f889ed8002018c38e883b0e9127ae04588f1116a21cc16e85c304f6018c3a4871f0e3a00040ce81b30376252c19680bd05ad27a63a4806293cf11b400649e583ee177a4f1c2bf13c306cc2dc49df8d4e11a4063800d03920b524eec01b012e052c09a806500b5) (ReplayFast.packedGroup 6 0xf6c1dd4ab5802e004c23d4ab3897a2ac623284b2955f27e43ce4aad8abe12da555c32d0db92aa616e8aa794ae1e9a552c1d50b692a8e31e85da9543278c15f47a58e621e9254fc5670cd201da54eca990fbd2a6e54b885a95331ca441586b0952f1acc415883f0f3e0b0a54ac72f0fc52a4e38886c295230e6c2594a8f88f6201640288250fc12a363ff87a2951720fc3ef4a8985ce1b12543ca210f412a164398465097212c42a9854911161b344374a838e0e1b72540c8291083210c4204a7994f221da53fc6b514fb170453dca4f105129e600b801514ef16ac515ca2b0d6529d62ae84b694e70e8c2e04a7194ae21023c2c8270f091ece39987b294df005400982c294db0ed452d4a59841e29643c64a6b871a0fea534c5e70d7d1f4e39787d294cf14a436d4a65875a126c21a85c094c70ed42ef47cb904e1f2a530c3a50799297e29c83ad093529761cd85c094b7119425d84b294b31cb441886b294af1ccc52ac8290d65278e35989e30f3d294e38a86be94a31e74527c84310112936211805a94970e0c2d54a3d8e1613743614a19883a1b6a50ac465097a12c21fec44707f9281e33b844700ed18b6123862c93df07dc2fa85de87fb0a3c03b430f8e121be204fc30f0dc627bc1fe830f013e26dc36589bd0da2269447988b710ea0cc4197805b140e141c1ff8a250e01281e04f89b713de0ff436589bd06021c024f7c9ef140e0c1451e4a07861e1b6c04f89b7147a0cb44a5831b0da226944f784fd02661b2c4de88b710ea1c0c38289bb13721aa4358882b0e521e7c15f81b3140d27be04f89b70d9626f445b88f30da226944f7835310ea28543538a191493090418c4a15813e26dc36589bd10ea23cc36889a5061e22dc4f783530db61c0c2ae899713761ac441587290f3e20a439987e70a6e1b8c18d832d12960b04053849d01a6285418c80a5048200321fec30f013e26dc36589bd07fa291e37886da948b0a740f581c11487170c10488091483210c3c343fd861e027c4db86cb137a1b444d288f3116e0ff43798a250886141c50ec3010dbd0ff631e830f013e26dc36589bd0da2269445b887507fa19d422189b50a06141c35186a714321bf438189bb0dc60c6c1968307143a252a1fec30f013e26dc36889a5147a0ff451fc6a7060a14121fec09f136e1b2c4de86fd0e0626ec51e8705137228fc47988750662016c18786d1134a22dc52085050632141c3518a19083606841fe4a41813e26dc196894b063618f436589bd0da2269447988b710ea0c1c09880770cee26d4356882b0e521e7c15f81b314821a8c50e8a189483027c4db86d1134a04cc45b88750d52281e50389b30b3a003251fc32f147b0c3c3714a39846e0c52512c35506a601da1fec5b907f90c3e1878373856e22dc43a8a24861f027c4db86d1134a148c47988750a4a016c19788b7061e0c44189823b02660032187c30f013e26dc36889a50a4623cc43a852500b60cbc36589bd116e0d541a9807713de0dcc18b84f7026622dc43a800d147628e44d94a3b8b3a1aa251cc6cb137a28dc31789b8946f199c38286f89457200c4f1c83f10551fbe06f80dd13e11f1e16e85c30e931eb438fc825101d1c663a3806287fb18bc4d9437384760c3450c850a861f027c4db86d1134a148c47988750a4a016c197851f130e143436589bd116e13d427884f9062e0c4c11b823b06720d5403b84430df200343818a3713761abc41487330f4e0b7c06980a5043f029c23c409f8e3226f447988b706e6091404f807706aa1c7c4c3830f0f8e265c1fe89b30c42188c38086fb13de1c0c4dd86b110561ca43cf821f0dc60c6c19684071296106c4f1421f8e3226f447988b706e6091404f807706aa0c3c31087010a6e1c7c3e386fb0e06265c4dd86b110521ccc3f3849d146e06040bb817d130e0ff44d98623048e08fc43a850d0db211dc23c831306ea029c15785b90b66076406c821d043e044448c409f8e3e261c38c89bd06e60c3c3e3899707fa26cc3108623048e08fc47988b710ea100421f805b001a0cc409382b70dc61b7418986a90a1a1d240aa81590e060ce404f89bb08ee1ac41ba88290b7216cc39987a705be0b7406c81e11232178c4da81eb1266087410f81108f8f18843118245048e23cc45b887513ce1cf403b843f088212dc006809d0d511cf61aa85670e011c7e1878373047e23cc43a871f083a14cc02d471f86e60c3c3118247116e21d43718303001a11a43544719861e0dcc1228247047e23cc45b88750d9a1f1c4d2840508062864006807700b604cc15b852514610ff647988b706e60914187823f10ea0ff4198805b080201dc0af841d0816091c006808b065a252c17f831b0c4223c445a887314561c04381853713761ac4414882b105a1ccc394872b0fce1e7c3df849b05820afc05a80b30376070c023873b0e7a1c6c38f87190e8e1dcc000818b074e0db41a1806287fb1b8c1b9830f0c42188c1228247047e23cc45b887511e222d4439850d083a1d2402d813907fa0ce41aa8077087e110400686f901161c0c38289bb137211dc358837d070a20a439986370f4e011c16e873b03c21c6c2f18719136a07bc00043fd86e60c3c11f88f310ea107402d814f0a4a269409c87490a1a18841fe824505ea22dc47888730df60c4c38087030e0a0abc29b84411376)) (q (ReplayFast.packedGroup 6 0x25404d809d02360bac46b8ba30f5e1cbc3f5849c9747019c02582e105be07ac19c8347067623ec48588df0df60c64335824a973b0214041806511262e745d0890701d60ba408d4ba181a623ac5cfcb2709392e7606988eb014e28025cdcb1910512e6636888fe964f2c9c3f54b97816611e45cac7dd01b21ccc3f3849c97172e2c1604b9389e2101a5c8c06700ca2e3e1968356971b1b2c47f4b8b96321e725c3c46f02692bee06c849c890f18f437c447f9532029c23f88d3090e239c5c384df11c60e0c57d4b899456292a5c3c90711fe2a6423f88d3090e029c47386ad10561ca43ef84790a1a18bc5c2c9030f3f2da45b14487814e135c0638487120e236c356882b0e521e7c5c1c2c517030c6c3714b7f85ce1b0223fc8ff0c5e240c23f871311e52df6204850a88ff11fc36e4b798e0a1b7223fc0ef08fd2da638286da8f87278c16247318e621f0a23fc8ff00d2013402488510da61b4446f88ef065a0344065848708fe025c5adc4090a112d2e32785c0953323fc0d98b5b0e52202c54c890716962de446b81c111b62da4157832d05a12d2e54c8b4b120d2dee06c88d296f3021c0418225045e078430385f51206282447d4a9995322d6a102c2dd040a0daa5bbc0d916eb0cec16f4b738b5211da5b8c1eb0b8927ee35989fb05bd2dbe1c1847a96db0b2c3714b6b8f4e210c3b04b4b91fe1aec35e8b4a96d31b4c46f4b678e061b6a5b2c51f0db52d2e5a58b4896c71b2c4854b61893e0f1407d471d90761c72508ca1100c52d7e06c849e96b723fc5a48b5b11fe1b2c382890a96b723fc2d48b5b0db52d762e18a5794ae20225adc7df16b6147c36888ee96b714345acc47711cd2d5e059847a96ab0c741b64b53863a0afa5a8c73b008d2d3e29b8592969b07045254b4b8112021c3504b498c5e240a5a3c0b308f1280e38d8a02968b0e9424d4b438d5a02cc5a0c833167f2a5423c4b3d81660b0255fc46b157d2cbe20d8396963f119c2824b0b813a03a2582c1fb0bb52b3e50c8406958f108c1c84ab1956225d426189709563131c26c89969537108c1cb4a798cca1a7a530c085011223ac47984c30b29288e0168031096e22ba4efc5990b6d215e2928a2290070ecc2ec478d959e277c53c88571006218c558886b002a004435988310e5a1e34107829d1106005c3e883d1089a298443d829315361a72558cacf1006218c542885301a6005c00980110d6a20ac41887290e5a1f7c3e883cd07362b1c25f8ab090072b3c4ef880310b600540098b0b0d61200e5678a7910ae2a14429801500222cbc43384d5018e1acc41588310e521cb4401878d0416083c0f5829d10f6220c2f78b049537198454d888a94f32b3c53c8a8510a60b945678b2f10ce031c00b80150d6220ac3948803163e211c00781d505aa0acc158800c961720ac394879f16152cee0e58b398b3a16d259bcb2f10cd2cd635185b496672a7423d4b2d8e561ab2595c8250fa1277e56789df14f32a5c42d4a598b3216ca4efcacf150a214c00b801313be1ac441587290fbe11ec43384d110e5277e5678a8510a6034c4268847002e004c00786b110561ca43ef847b10ce031c54d888b14b2045c08a8b2d14f200fc4ef8b2b091d29e6567838d14f1296652c870511052cc61578a2694b32b3c542885305ca296442b4b2f953a2ad2596c4951657161c4394b2983c20b72530c01700222982593c6af0e5e20ca590c26b00b52c1600b8015160a2c7e2d58876960b211c0078599071a16dc24881cf08d2003252cc01500220a7452c4acf910e2a144298b05002a004c5908b1f164a216c161879f0e521b0c3c482eb159e215a592c2e90d852c8600b801500262c8c42d82c30f461cbc35f87e316412c8e17486c0960b2c144434b2189ae2b1a58fc4dd10e52c7632d830e959f00540088ace96370a741a3836a93d727ac24d4b1990861f9a567cacf04152c3e14e820e950b03645424a9b802a004c36786cd10be21bc54d832d0d6220ac39487df156a2c3c4334a1394261fca58bc3330db92c561d285c09603166c3544a8590d6034c5808a85110d2c4e28c86e096230cb4587c51f0dc52a163588017002620ac39487df08f62a144334a97802a004c54b4b0d8b3616d23fcc8370ff11d463fe872780c61c9c3a84b0181b22c02585c2c516130c6c36e4b0181a62c044354b078266142a580cb0510e6130c580888b0d9a21bc570c46b15c12c1638888729607143436d4b01909a211c2a984b50d7e1bf437c83fd0b9e05d41ed4aff865a1b8a57ec13306311e4639887908f1720bc3c54afb951e292a57cc05b071e16e257bc017002a16aa57ac6450b812bce1d285c48d1b1a341e84af18c8a170a577c56515db19d437c4aeb876a176254fc6fb153e1bf2574c28b00ed2b9e2f686be95cb1ef4571c83f0f3d2b862a484b095bf20fc4014add93f21e1a3b2c7ff0ec92b6e56b86ae95b3181435f482d871212323ddc7a710861eea395c72b10591da641b876895af20b441787be95ab1a241b74ad386361b7a568c2af06251dae41d876a959f005400881eb041e21ec14e85ed11052b36196831295970b3c2dc4ac98e261b6a563c47b10cd2b16396878c958714a4560c7070db52afe2ad84050a152af633086fa957714c436d4ab990821e7255bc4bd0d890f6e261870b0aa6165425a84390d7e) (ReplayFast.packedGroup 6 0x289419c8a23131624b43e3c1eb0f8d288e611870915b2129c5118c3500ee159c58e8b69187607fc35386a316f2056c29a805300b2279c12681b1036620141c1897b0da6256261ec6c105da2de43508333054d30ee2868b68983b1c242b3817f186a129c56c8c1c985307ac60b85c0944730d46118709092e157423586fd0df22c74511866900ee05ec610c5050a16148c2044ab3894e30d43848ad91846125c559855d08d61bf437c8a230cd201dc0bf8c1c9567308455944a7986a308c384866117d22b9c2f686fb0ace129c2f08ae9805e2ba2610cc350e12196c5bc86fb18520bfc5678628956730d43848ad918462de45598c39184222cc36888c2987319a461bc3530df530d62b28a3698670a8c334869e9863006c00f849095b3131c56c4ab3985219a4333865b18461c2424b8b691566157423585230dfa288c03b8c2d82f62df2559cb6902b630b43848c231852199c3348661063630c402c805104d630cc55988bb0bf230bc35f8485158d30ce03b85670dfa05d40bf83db142a14d2559c02d0062229c559889a98632da40ad82bb066d30be2fc85ba985b1c246118c290cce0aec30386bf098e130c61286db0d42056c134833698531c2437c86fb0ace30a41ab8c2b85021a62614c70918461bec37c85650ace154c3028c2518512ace5438ab3115530a61ab82810d39309e23284bd091d309622e84210db5308e5f98b68984301dc51285670df9307e4658076983b0eec25b4c1b8812141a3a3c8370e8d206e41b881a983306f439dc325057d1c6602387190e75201623b88050b552f9e5f3849a982f1d2416e4c158c8a2eba609c7030df1304638486be981f0a743474c0d89ea1aa2605c2470c55302628c8048905f2d2447b4763905e1d8a603c36d0f760b7a311c6230a152f2625d8bc8980b1a443124c0386722f12600c64f174d2ffe36788de8f631f143d84bfd8b3616ca5fdc09b16f92fe604682de97ef188c18c4bf58c8a190447d859f11fd2fce0248bf18a3223ca5f7c0a102692fb623586a897d718f43134bcb870611f25ccc33905bd0f0e04d8312809303ac04480850092013447783c317a614d45cc8bca97d31c1433086f897cf1c7c3f44be58226234a5f1c34705bd1f464188033104a1f441e64be186ea1f9a5efc1a30b7129ae044808314d52f761f9839b0935208e412882297b71c442ca4bd7855e1aa25ccc7070b292e4615986a8951b101c3154a6188ca12b21e1c8ef01d623cc2c183c311d6298448385830a1a03ac5e58a8d0df916de2cc81d50bd616da546c4c511a612e44738b911686236a3f1c7e3151a0b0254ec3830fcf2a7423b47df81b22bec1a387a78e5a0b7a1e1c8ef179623cc2c183c3120e133c07586fd0672137446988e70a1a1e9c46f87df1556236a3efc0d9016611e416f89f90fb91e9e07586fd00ce019417a8356878723cc2c180eb0a1a0f0c5e988e711de14ec485853d0a721ac44158831105220fc41288430fbe203c3d387e708f211dc5eb88fb0df219ac5cc88ee97b317ac2d94bd797ae0ce437f863d17b2126416d85c697b3223c03c884d093e0e941d588e309b6234c05589f105c12f5e16f888f00f2213424c80d911a6136c47183770fde17125eac2df0fde0b723a5c74b00c52f4e29488f297a30e9424f4b41874a2d7a1e1c8ef179623cc2c180eb0a1a1ac44158831105220fc41288430fbe208c3f3849b0a52239c23b83751682136c4718383074a0f0c47b88fb0b321be431e8bd112061a3c2d985eb17a52d0641488430fce2d025e9c29d11ad2f4631e866111f62f3e1d28bcd89361fa4412880f0b812f2e366890a979311944f94bc782662df25e2c0d305bd1c6e2cc85b481d71c6c075806900ca147c294856a977f18f434e471b8e362efa5e1c6810c492f0647b862f11fd2efe075806900ca147c294856e952318fc2e0471b8aa623ca38cc71b03e21c62316c5a30c5929060698a909013070414e81eb041229044044b9197221b725dec3390df52eee0e08bb996120afa404c7a710120b742e18bb7867218f437d4bb585e60b525d2c7290d5103ae026804901d62e942a9855d0a692e965d288f29767132c5924bb194e22ebe1a386ee975b11dc52787dc9757131c3624ba981660b0a5d3c1eb0b852e9648580eb0a921b344774ba385ba21143d5c82f0f552036417880c950f070415f8a8714952e5e2cf86248e670e6c516472d8fd61ffc3d740eb81d623ca394c00b0b4903ae47388eb0a6e143404280830ae603ac39689070d6220a441587330e521f9c3ef8479014e044c5a0cafb11a52cfe05389eb96821ac2396c06900ca1cb42bb87030ae11cb636180eb11d6239c29b850d010a020c47985770e5a236c5cb88d302260bac05388d70d7e239c47589eb11ee07041618b3f0f4527ae2ff85e711c623ec1d289eb08f12e5e3968b9711b52e760e085aa8e5b0ba417388d311ae036424e87e70fd21ccc39687870fba203c35f8b9d11c600cc5d18a1711ed2e8e2f385f911f6240c0f58ba1853a08325cec089010617cc47d81eb08ee17141ba839b07e51cbe3f1872f0f46280658482c081d714dc0348065112628042b88ba1120e1c0c5d180ea9403034c475853714022e7c4834a0191ce143429b8577173a236c06988eb1746234c0598a009747034c47580850106019444980ed0016))) (q (q (ReplayFast.packedGroup 6 0x32e60ad8534996f0a741b54cb5888e0ee2659c5990bce1762658c5e90b6532be4f188a6995b105c5a84cab8be61afa654cae3177123be477800700121faa449c29d1125329e35889ae994b1b3c651c6d5136132861c28476993f2674335899a914f0c744534c9d8d9e1b344af4c9b937a269429d8996993308e4314443b887611141fc4c9782fa04da64ac289051a06c2649c1fb0bc532461238626991f11043124c8d806200b42594c8b8876118a644c445077d321e039844501d212ca642c17d026915a62b484490ade01c40c086810b9e12ca641c4490d0201c42b8456d8b460ac435445698ada01cc2b44c8180de01ac2b84c7f830203b263ec2b10d520694168403f810600fa639c467091e12340648c79026a1422625c003000a0ae2467c0d9122d232e2488159091909861308626916f002c15988b6918f015c09a48c3803a006c16c48bf806200bc2f148978342225a45dc4f10c4922de06188b385aa0b4c13581da915f119c20184f111570e4c24648a783820afa451c33b06d5227e269889b8bfe1b1244bc26303b1224e19d81eb10e30b743ddc7bb06d50036442800c908f21b4423484390d2210a41fc875107d20f6444883c9077223441d4839910220e241bc865106d209e42e8826903b215440e47ff90fa1ffa3fdc8790ff51fce42c87f28fe321843f847eb90e21faa03bc85100ed1f1642887c48f73213c3dc402b803200aa010c84900411ed600787b491230074625484b84fa31ca01fc019007d00ee00c803a807b006401e403780f600da01ac07b006900de0118036806b008c01a4077909601da004c00900ed001e0038076801b231c0064847915e0032421c8ab001920fe45b800c907b232c006483b919e003241cc8c3001920de453800c904f227c006481d912e00323ffc8bf00191fee45d800c8fe7226c00647f1914600323f5c8b300191f16449800c8f732244006406d80da0032035c06b001900c6018800c805f00bc006402b80560032010c02100191ed6423800c80df01bc006402d805a0032023c7b9008d018e3fd806280031fec00047798ff61de23a0c81d0e811c9640e87248e4720743914721904e1c823bfc8270efd1d6641387588e73209c39c46d790761b5a3c9c83b0fe51d5e41d87568f0720dc3c9477b906e1e0a3aec8370eb9024e41f80928ecf20fc3f84753907e1ed20cec84303391d3e3e287668e9b1ffc3f546d790721b5a3a2c83d0dad06763bd819c81271d4c04940638e9e018a3a0c74d00c5011e3a280468e7f1cfc02347258e82011a000c72500011c8e39180008e431c8400047ef804a1fba4f8c02713e1028e05080a297f711bc5fd4bc788de2f1a62dc59b18b531ee31f8b148d8f0bac3634acd855e2b32503c031140d038601280e0853f01fc14f418b80fa062a05cc0130171071600a81c4838f00540e341f3804e07ca1d7c029075d0e1e00b838688a7020422949ef8b4227ba01bc011006d00d6008803488ab020422a40b7802602da5d5c5ff1755312e1318c4a98e7021c6394ac7803e2b1a54dc01f15352c2e0168b0a88c7022423143bf80620efa1dcc03107710ef601883bc877700c41dd4395803e0e5201fc02b007d1176044845c88c30224230445f8112117a065c01b0195033600d80cc819f006c06742a7810e0a9a155c08705550ab604382ac832302140c8403b805600ea0cac085032900f6015803c87fb00c41fe40e9805a03a20ffc02f03fd07f601781fc81db00b40764391803e0e42068c01b01a10aa604382a883bf00740ef4193810a064a100c02f04010e5e00f83968727007c1c94399803e0e620eec01d03b9076e00e81da83b300740ec4c4d8036313263cc41b08112cbe00f8b2e98ef18043624c7581b227ea639c261055131c6202850298df10143154c6d876e178a635c4050c4931a634c843d0d41319e202859f0cda1892632c46b0959318e29b858e98c300e408d4c5f83c20e6c2ef4c5d83a616d262dc62518b3106c2d94c5782fa0c4a62ac23f06211d1e3a3806298a7154c37e4c518b7e0b723a1c27b04f20b72396c0470ff61d0a250c0d905c21cb4250471d8e3a000213ac27504e60b72627c24506211b1e30584df0d8d313604b814b019d312e0d081dc989306a40d38310988f0f4c2d94c4581b22452621c263062131060f785c2987f091c1884c3d855e0c4261dc1b3057d0f0e15b83c2986b15743804c258c5e2632611c6010d8130761c585b2974b167c3134b8f850a189a051c0a317491e9e3d38b5e86b705fc0c18a1486b30d6c038835895670e943568b9b09412a7e299853100b514be296852f00b52096214849a901f015c02c8336894f0b54168815701990f6e55983db00d601b444f84a7171e2de2253c4a707b622fc559889f0e12279c44d81eb0df618f42e1880f104a1eb45bc832d1146288e19d82dc93cf181c5bf43db986a308c3848a9f07b60a04334870918461be42a98c3515b2309434e43db984630d419c8ab3094e1c2456c80770ace05d40bf86f907b618f46128c1d077612d42658a2313ce30ec2fc89bf0f8e24d261dc7091566279c6118c3c93cf1a8c30386c105ce21744a689e7144b072c2da4a23986a308c03b85670e122c745128ab31446181c36082e712a21b4c4a04a23986a308c03b8567094e05fc3848c1d0df218f450a817507b6) (ReplayFast.packedGroup 6 0x15d436d4a4f81662e2c57d457590ea1c444368005000614643f58dab149e20dc26c8cab1afa007c00c857519120fca6becd7d1b7e3716366888c9b7f1bf46e28339189636b417488549afb14ec4468dc5172b1b544304a4f90ea14a4434886d0e22000c00285190fd636fc43c850d070611dc3ee89f91632293c35f84dd0ae6207457d853b111a1bf419c8a1a949f21b443a852910d2000c6d58dbf10f2143400d80190d7a293c29b8579172a35f442a4a4f9b56143443688750a5221a43888003000a14643f58dbf10f20e0c527887d0bea1fcc40281c10dba0b1c42e4a4f870611dc3ee8a4f074a28cc2e0853b0c7a1be44464dab90da21d429488690006001428c87eb0a1a1c443528053003a1b0c26e84d90ae620744328dcd172a14ec4468dc51b552e561c18b9508ed373e317800c9b9b34ec43c4dcb8cd61bea6e4c07506ad371e2f983b89b8b1c0c37e82fd0db9370e51a81c3037602d46e0c38506fa27fa6dfc6a500a6007469d4dbd8b7221e26ddc2af1b731b3c4304db7888214226d2c04f000a000c62582c71b4a36ac40e4db582f60d5a6d9c85d055e1fc229ac703009e014c2ae85531b6214d436d4db18d4e12f46184dab90c20014001833b1b5614dc6d688471b5f154c43a4dad81b20b7c3d7874d15f536ae430833b0e061b0c609887509861364436886501b20b7c3d7874d16be0e9443e866b1b531b4c4404195832a06442be8da782ea1bf26d2c7030d86006c00c8003147a36942658c7f022205de0bb81929b4b304c37e828f06ae05fc0ba81109ab312e46ac4da386360b5a1b3c1eb01b20e940198b5f0fd21fb4562874f0f62083407e836705c536861d583ad13d9367e199833500b5293636e86db06660cd45264b218dba1b6c2da815b16411f9636889d486cb1f743f289f90e9e0b7c1b280f8997f0cbc65f4d9d9612366e05987e308f5366622d83f8945328a43d44d97867625b26cac31304ca0c626c9c1710b1d22be2338d690a2a346c28288af0a1136460bb81909b1f027c36a89609b1b027c4b04d8b91e60024003883e93fb06ec4fe4ccd8b3e33326c4c17901d1361e2d088389b0b10c40b789e89b070b7c13b82e09b030e7424f40a981520b026bfc009005935f663f81129af7006c00f84949af312cc6bbc445077535d622383ba9ae7020403d83d111c135c63898d569adf02cc6884255833609541194d6d984e12442938d6b87aa0e4a6b4c4670a2a123a3c0c62f13391d463a885448ef3071c0c587790f01359e22685949acb07041054d63810201fc3474d61810a02245f985929abf33c40e088f49aab0dfc1e540eb81d635526aec01b003e21a4294849481d7021404480eb0b2d356e2948d5988ca123a6abc5190db5355604280890b29354e0148025093d354628c85490b21353e22980470fb532c62cc8cb09a2f166468b4d4d8a321b8a4f9c4c113e500de01b8d0099ef106c1c942058a0a346c24940378d9e24fc01b82050e1e276418e829d1a9e24fc38789d9053a0c746a6893f063a0afc0d986d313aa166c67b48a3853a228a6a7c9c7114e353657187bd114534e669c83ca9a9704742854d498bf60e42102c6cf127e276c18e86b110562b8c5a9833b0409351e1ce849a9a8b18bc4ea4d4388ce147c2474d419a3a062a69fc41b0a1134f603f88a29a7716d42dc85ff072134e658c87cc9a6f132c3624d35898e27ca699c31d196d34c664285089a5f309c68d8b1e9a3f347c2814d2d8b7234ae44b862a9a53058c16f4817902e18ea693c62f13a534962d186a89a4700cc1e64d219a36142268fc17d0a1134763a087769a37052c04b80ca9a332e041604d178bd22baa554c1eb155134561bf83d09a27236c0038009104d05a62328490812305a404881229a23278c1604d0f80121fca686c00910792a16046849c8023004c0088a8501f5342e2cf85da9a130e342464d07836a27fa682c76916a1340e219849a99fb1d1c67e89e8806f00dc680c6cf12ad33fe4a98645129d33f65a8837b0e3933ee28686e099a31b3c4de4be182da0b7a500c1a7049100de6688ca50d9e00dc49280b314021e8c54a8b03168d00de36786d313aa24fc5f089db111a242c18e80ef1212233444582f519f60f0426f8cab139e33f44e381c1114e1e843d18a21158a2a5436d85ab0a1a215c1c2837d04a611e405a80af16a21cfc501873903ca00dc1054cfd8dba166c2ff86db0b6a09ac42b4cfb911a242c2398981150e271c36e859b101e1b6c42b8cf984d60e442dc4be18d9e1b4c4ea893f0d6220ac57188a716a6271c0d9859b0db616e42868be099ef16d42fc85e713b2224c4e74cf589be33aa679c7e308f133c603d807f041d33be05789ea86f70dec23b4205905220d44fc8731040933b62638caa99d717fc35f4ce997e61b6a673c4c707f533962d1823d0c4d338e0e38635053d0c8e1918ce1816a0b02668cca50d9e334266fc007005d337644b862699b7166c2dc4cd980660f4266bc5990bca16d266ac62f13ad334e0e08aa099a32d944c94ccf888231e2650c50f1941333632c85d899970dd44f04aaf955e229a664c639008e2062663c4bd0d7d331647c88bd1421330e0d98b5299831abc4e64cbd997a32fe54f86da997b166c36e82650c4e18ac2218ace8e671ccc3584a2d945a20a2399c733105132ee1ba81b313bd)) (q (ReplayFast.packedGroup 6 0x21d461480050006290441a87311062208c2b9800d0d1e0dac325831b150622320a3c2970e861a3a058c005000621d46d28869148220a44fc8c2905ba20d4398882b151615cc00686a5003e007405882971b660dac432831b0b721b8c43c850d142d02c65c980050006290441489f918520b7c43a8c4b1b4a21a46d380d3106a1cc4419876510562a2c2b9800d0d4e213c424800f104a211c2588bb9098220744328451089e27a4507818901620db407f8147079211f2412cb93148220a44fc8c2905be21d46258da510d2369c41a8731163220ac545884f1092003c6e68dd116a21d1c21588249ba3103420784769b9b37141b68141027a11e26e2c147028611e25dcc6a71771312e06986a7000a000c06f80d7189536ee26484b09b6707840288019003a09bc0f381f10552216443e85f7045136be5c0836a9b532e041b64da7985200140018a41106a1cc42b9800d0536369c1b54c2997260ce41a3888d1b5e1bf25c9cb931b52223429b8005000614d4520882913f215cc00d8019068e1c5c36682df0afe15ec3f580d31852046c570881d0fbe21b25c9c005000614dc5208829108236a444686cb10721a9436d8b930c4a0d1c31e86ee9b5300140018573001a1a94028801f003a16e443c862f107236a46d786db1726189431586731b630c0c1244b9380a62e4a6d7c70710e936a635280530dba1b8c3788625172711045c94da7800a000c18f83251b6531d62a686fc9187230c06a88550006001406e884701a6001400186a710ea13142588ae10aa637143f548c390ea31d45208005000620a44fc82df06722c644158ae3151621d46d28869118622341a687f1055e209c05782c1063633ec51a48c38dfa314c29b88c29b4b1a9c00f801b0a52124a63acc750e0e223263ac875068e369463a82de9b4b1a9c00d8019000a000c06980dd01aa211c42a84c5096215fc0894c758f6220d45204c4b908e21545dcc4c509612e66507816d13d1230e24e886c8ae715cc38988748e77070c39d45bf848a189a2b9ca4110522e642b9888d0df236bc5cc8573111a1bec19c89f905ba078416f8b190df214dc00280030d4a213c424800f10da037406f849b0736178c3ff81f103de36822b9c6a5003e00746de8a41105227e44188b2b18960d1c16e8dbb173215cc00280030a6a0bbc46182210c1217c443488650ffe0e0c34e844d079616fc5dc4c4b800600145cc86a5148220a44fc8c070bb61ffc41a8731003200741a382dd03d62164114829316120daa614c0d30a6a006c00c81131b760bc2603c1e1177f0d1c16e4b9994822e64446863d106220a438f8bb9177e1b2c4404bbf8c7a001400186590b821ffa5dcc39b13f2210400280030d4e0d1c16f86ef01a614dc24c84b7108d2e6631e8005000614d441e86a7109e212400786610cd2199c32d87ff00ee22040af86af106220a438f89f90b8617041cd8b990dfa0ce40bf84b7188207c416f886d01ba36825ccc0050006158c5c5c6d10fd52b6e23a82c29483001400185350afb1ac441e4573800a000c2be88430ae62234461c0050006007c00d86a70926147c2bac6cd0fd515ce2ba8a4111862b6c00f801b0d4e000c002857d1086124c61886670df215cc43a4a41948221d22becb090af92b6e03b8c391895290637d86fd0cd2199c2ac807691870d54625457d800a000c2ba88270a6a20f42be8d6f103915f600280030aea209c520888d009e006c00c88c30afa211c2628adb022205dc6d3819295b712a40728b8b0df115f64618005000614d441e804f003600643588829106a27e458c87310afa0444069849d0a6e2e6437e457d830a0db419c857d0df9230e001804f0036006408d811702e6064c0768c530672230a520c005000614d441e8d6f10aa00140018535107a006c00c83470d6220a441a89f90e620b7c1b680d3030a0442461c01b003229022bac2af118615d2520c11b022e06140698c069187230c6d78a4094d32b6c1b64a419186290400280030d4e006400e86fd0df218f433086690cce1ffc100807702fe12c425b839b07760f7c1158c290fe5230e157886114d2230c37c4a6990da2904027801b0032000c63f8a6910aa045c088857d8afa05da5c5c6690cce01da534c005000614d463a883c94830abc4308339069a223437d88c38cb636a229acbb910ba14d446182af1b4a15d66dc888c8a6b15d46be85348ccb177c33281fc8fc307ac16e87ad158a2cac38f820d07a2170c149844d177d14d643a8dcd0d722ee442e82af10c20cec002800305ce1fcc174881d058e15d46d888690d4e2e2c006853510fa29a42f9887910ca00cc1c186df0a1a11dc3ee87e113f22cac16f8a41079914d65dc885d000a000c17387f31b9a1ae41578861067615d40f582dd0f5a1c7c57885c3111a18f429a86f8971715d43538ad90bda2e2a6e6cdcd0d7d2ee65dc8dcd8e2221d25dcc57517721afc6bec4c310e92ee62ba8db10d4a014c00e8dcd1afa21942ba8db110d20e0c0018005177236fc6ce881c9b7f132c6d5c2eb0d852ee66be88650aea36c44348003000a1fcc0e08b4d100e1e945dc4d7d800600142ff860b0be6181443c87f30ffe00340e086dd06360afc3d081eb158a322614e8208990f07ac1044b8b971612c42568b0b00e60eea5c5c6a70006321c2aa83bb161612ca2bac8750e22) (q (ReplayFast.packedGroup 6 0x15d2029c28f06bd013e07c88550006001401a8847098a154c38386f90dfa013c1478053107a06f40c6810301ca11f42ca418d898a214400d8019022612d40c683fc837b03e442a8003000a00d442384c50036006408b80d313f5014e0028003147a0bac02987f2806b03e442a80050006125c01a84dd0ae60bac3f981bd111a1c2c027805301f2215401a8003092e13740de888d0e16006c00c8c7f022615e436d404f8162013c002800306720cec37e86fb0fe2155c2ac854d06c901de12283530631014e26e870b00a61be437e863d051e1f1c43e8ae70cea32ac03b845f031a2f6a0dec005000615d401a80518e22355a01ac59310d203e442a8005000620f402884db10ca1d2c44686b3105620a441a8ae313f21cc419381b9006a0d0c13a836f03161dcc3ba873906a106e61a280df05bd00d62c98869000a000c41e80f910aa014426d86b310562b8c1938829163220c459588650576213c424801b003206e439b89e90742126c24f842b01a603741e583cf06fe0ddc01a820305de04442c58585037a2b4c15f41bd909e212400781bd1a0d06e62c98869000a000c41e80f910aa014426d874b111a1acc4158ae3064e20a458c8831165621944278849001e0d4439a87390e8e0e8424d849f085603741e5837f06ee1cfc38e832503720afa193c32719c10d46359882b1516213c007835106360c94507870716250d46359882b10622b8c59582c1057e02bc4278849001e0d4438e81b5037200d43704351909e003c1bb839d08ee0f2c1e6840f06a200d23a5c0f910aa014426d88650b2621a40028003107a213c42483470d6220ac4148835151627e458c873105be373406f874b0f0a2c241b6836b031609d468e4b1386fe33ec23b47858a820e8424d474b85760d1c2c98869000a000c41e86b1105227e416f80d3003603e442a801900a2162c08882ef0406160c06f88350e6221044188b2b10562a2c26d88650e2600340a3874b052e36ba3a5cdcd109e212400789e90e8e1cd43b8803503160db419286e1941e374468a40518b260014001883d092e03e442a801b0032014423886e1111a0d1c3588829106a27e439882df01a6044c0c2836d06363532370c54d0dc20ce438386fc8dc31c1c07c8855003600643588829106a27e439882df01a6044c0c2836d06362c4a028c2bb01f2215424b857305de0014001883d0406164c434849701f2215442788490036006400780030d6220ac414883515162b8c4fc8b190e62014408980d301da1b846c182e1093a127c0af831b08620b0415f874b015e06643c28da103e501460028003030a1f2c02887f08f970cec5aa405181f221540c6818501620144027800500061f2c18d836d06720d1c4468707110204dc18c8b470dfe0a2403b867104952d1e2ab807705121bea440c7071aad1f2e07c8855031a06142c988690162013c00187cb06da0b7c16e8dcd06de0c9406e80df04ea22045b08b4706252d86058804f00060d7c1438317168f353409b48818162213c4248051009e001400780030e0e1b7c589850d026e0c4c18b835300ee092c2138a2719fa07bc3ff47cb8162013c0018339068e0c4c44681370e0e2c4a370c4970162001400180d301da05e416f817f06760c4c3f8459381f2215423987ca8ae7006c00c8003022e046c29fc17301d906562fa86c481f3000c00280f9107a21d40ca850d1702213c424801b000a003c0018d6f108635ec6ac84cd10da1ac443280d9105620a457189f9163202a415f82df1b060b8424f8d8115f6066438e8d84832b001400180f9107a06545a18868832b21d40028003003e006c0ca87eb08ce145424941958a7e0d1c4468003000a0cec3f8833910ea03bc15d819509d621d400180b1009e155c2ac8c9700ee0c6412286d1110114fe43a85730d9a223429f85531b5a21b22b9c875000a000c29b853f111a14ec42384b90ae514fe43a80ef057606562398051009e14a46ae87070dbe1be419b81950dfa164c1a9835508fb10f403b4365992e01dc144831881f321d4002800308fa21b406c87110a7e02cc1b28a4f0fc60b045a385370a1a1e8c41b876509b203e40c2859086cb11f4436853f016603643708365058d2d1e0598d9b05821e743d18b190eca2d823f1c0b30fc62d1a370c31b0e221b8223ec47d0a1a1cbe38886da88fb130c07782bb0e2214fc36186bf01660bb4300860b10f221941c1872f08f92dae07d8b6b05c10d460de8a0e81af0d4406b82de97730e0420783ca97371ac45cd849e9727007c00e85fd0b75290628f88c388ce124a3e5c003000a210c2688d5c8ebf12f42b9c465186114fe00280031086133c6ae43af8f960eba29ac0df093911464fc82e085fb07ac5ae42c78a1a11e20a3c64b0a821bba058ca41185220d4398882b151621d46d28869028e3734058413f86de04fc1b54147800a000c2b9800d0d4a007c00e86351b7902c600280030ae600345208831104620a44fc80b1028e2e4c61482df10ea312c6d382dd03c2213c4248019001e00743928b510ebe1fd43a3845105260a7442c82250a6a223438386fd0dba0bf416382b88a6b2e4c43a8bb9000a000c29a883d148220a44fc8c2905be312c6d288691082230c37786cf0a8214fc3f880e10a260abc5a18826977300140018573001a18f4325888d104b1c1c37c44518162) (ReplayFast.packedGroup 6 0x1c5620d84068dc309946d845dd84d20aa22dfc9e30e2915ce00186db0dc6177400686a500d616fc29b86e1158215ec41d8d690ae60d1c38a8ab90ddd1b86001806b0dc616fc36d85dd0d4e1f143708703107a1ab44158ae30e2a124c39a82b91b3e0cd420d8d308e6b000c353832f060a0cc4284841b00b51c5618d80a705960b0441346e180061a9c035806f0e2e15c4346c4bd191917762c2883e8b7f1a9c2828a3f0b6f053409a45938d9a20ea2c3c6d50fe116162948ac88afb098c1244573800615ca2bcc14f026d15d62cf866b0bc515ce31e8645117e1ffa23ec59f0bc511562a1834b0ddd10a61c2837d13f90e762cf86590bb906fe24f8431093906de0df81b713fd0e060dd82c286f3371412f8b50853f181414f436589b232aa162c0b305890d462cf866f0b7d0b8e38286fa858b0e0c5478b4c853f136435f4273864a070c1624257877612da103c45b0d3905061bc85aa81ab14ec24e40b184b2083a01acb031795007e38286fc803b140c2248624803719c42b0870080331c0434886fc800b09dc002400f83320afa002c27306d5000e23e8885001e21e40018b9310b1000e001800500321ffc1b2839d155220f200cc00f10f211f4442801f003a17944ef400f800a000c1ce883d08fa22141b2803510ba006400e86b1105220d44fc87310ae60dac1498141106e0a7c436800f0c12081c11781e105ca0d42007c365000a000c1ce883d04ae1ac441a87310ae60db40a08837053e21b441489f901aa0dac12c8b1910562a2c3f9801b052a21a4058800f10aa136c43a400f86ca213c424800f01b2061c57d82e3093e10c40f18747195a33f214fc257098221d206ac365000a000c12b82df01aa037442a84c9108d02c60028003073a20f435888350e6220ac54583651b99006e1ce8257006a2174058801b003a13545da420780320074304822882830014001839d107a0d94358882913f20b744278381082e003c1b2800500060e7441e86b1106a1cc42b9836b04b20db40a08a0f0fb21e6c4188b2b08fa09cc2bc829f10d2081c1c183d1079a10a422a438186ca0014001839d107a1ac441a87310ae60dac12c836d105227e44188b2b006a2174058801b003a15f42ba838108220f44103885905aa0b9440e80f505bd15d60028003073a20f42b9857d06ca1ac441a873106da0dac2ba8579108515f60028003073a20f4358882913f20d9416e4579909e003c2bc8a0f0f3602c400d801d006a217416a847d073a095c139829f04060bcc26888748af3095c0c4887509a221522bac00500060e7454e883c8ae700d442e80b1003600746d1447d90ea0014001839d107a0d9412b803510ba02c400f801b003a0b5416b86b5063620c44148835165627e439882df06d60db414e885905ca207406c80f5108e12e4260886910ca11f443e85b710f20e0c346447d84ae0014001839d107a1ad44158a8b10ea00d442e8365105227e416f80b10036007416a82d7063620d4398836b053a2164172881d01b2211c25c886906da03c4260886501aa062414d82dd03de0014001839d107a213c424800f13d611ec209837713fd0d960028003006a0d9442e439d806a21740028003073a0d9619d83650fe10e76002800304ae0e746be8846873b0014001803510ba02c400d801d05aa0b9c3f9839d001a0a74174881d05ae0c6c06c87bb05bd0e761ce888d006a2174058801b003a0b5c1968db8873b000c002839d07b6211a1cec003000a0e743ff803510ba02c400d801d05aa0ba440e82e70fe6095c43a84d906ce21921cec003000a00d442e80b10036007416a82e9103a0b9c3f982570d7a1aec00f89df0cc221e41ed886d01b20e7443a84cf09b221a4432838308fa0b8c0f085e10772155c37c447d80661ea43d687af15162cac3b2874d08ee336407e849d0a1a11340c28b4e873b0ce455e43658162006c00e829886a3207406c82e284af00d442e80b100360014001801d04ae0cec3f88299865a0b5a12bc03510ba02c400d8005000600741a887a90f5a1eac3d88a8b0e3e1efc41a86b111120b5416b82e705d20c6c3f9881d06da0dac14a829d0532061c0c4888510ea095c38a8ae70ffe0e7443c85c508fa0d94421447d909e212400785c50b8610cc4f48a0f070a103e20b8476873b17e435f43658006001457387ff0ebe21b41d286bf0c0a20da1a8c00500060d443df872b0afa0b7c069803510ba02c400d80050006007416a82e9103a0364423887515c21fac01a885d0162006c00e82d7065a2e521a8c2df01a600d442e80b1003600640028003003a0b5c18d836d030a044c40e80d9108e21d41968861000a000c57086d50fd5095e01a885d0162006c0028003003a0b5416b82e706361fcc1b581eb053a21f444281bd8e2a2b9a0c6c325057e05a612b836a81f307e42f0404f897e05a201ac8750006001401a8847009e223407c85490ae903e6027888d068e03e442a8003000a00d442384c5003600640c68711107a1abc414883513f21cc416f80d3022606142c38da8831b013c446834701f221540018005006a211c262818d01a60b7c3d687b10e3e20d40de84ad07360d443ff857d000a000c36182eb16e21fca1a8c0b10d62222435f85cb0d5106f6027888d0006001401a884708d615d20c6c04f111a03e442a8003000a00d442384c515c2))))) (q (q (q (ReplayFast.packedGroup 6 0x241c35688291082020c5f986db15821c4c34140838a6e020c1fd88f715f2241c2de808711ce2fcc35180690d5a20ac418883515be1c7c398827911c6292c371831b077612dc2568a991032168c31c87c50b82170c1cf83a3030d206604185bd010e0fec47b8af900d22a6427485a3164e1f1231ccbf30db61c4c560890317ea242a13cc08317e62b4c26088f281070fec47b8af9120e021c473888f00f2213447586ad105620c44148adf15162cac38f8b1914ca020c4718a4b07060e945a2825d08ee11ec2e085c5093e2ee40a282791731020e03485bd077e0fec043804d072e022404183f307f623dc57c8907010e239c35688350e6220c438f882b15162fcc03c884d0dc60c6c41788db065a237c19d8dcd06d60964515847714ee105c54c873f008e18643bf88190c721a2414e85c303320712515c3fb17e61b8c47b8af9120e021c47388eb0d5a0cb446f833b10621c7c4148b1914ca27e44478079109a0df45ea482f97e61b8c18d8af9120e20bc55048d784b20daa417c3fb11ee2be4483808711ce1ab44158a8b0b5211ec05988d309b623ca344c6891b5d021e57c890717e61a8c033806500d22d0424780a7010e168c3e280c31a2611fe357882b15c63462043c8ff07f623dc5a688eb105e2d241fd8af9120e013423f83931682022404183f9076a23ec1cd8a570112021c5a585c1121618f4382869e905f2d3447588ff0d460fec5f98b41091e013423f839315f2241c1ea8a5b095a0254417860911ae28ac5a0847f06ea0fec47b8bf300ca01a42d581c10db61b8c5b488db0e2615bc1968c72969b23fc5a08af9120e2fcc024890b16d220be1fd882e968301341fd847f07261334479447f91e60fec47b8af9120e1a8c5f9848d092611fc2cf88fb0d5a20a458c85a30f8a02fc46984cd0972238c5a088ea87f70fec28686db16c623ca455c7ef09391e7e52b8c7a8d0722ac48143fb969a21142cc859b0f3e1a0c4818b5911e6166c47f8b6117e635841fd8b4e96c7166c47f8b618e0e2d8a5acc59900d2125c1df859b0f3e1a0c4818af9120e23ec47f808901061ab4415883115161c7c63d88e307ea0dd41c68b588d070224043806700d21a6c35087050d051e7e5b0890317e6166c3cf88fe96c32fcc2cc88fb15f2241c5a686ad10621c7c2cd88ff0c7e170c2e0839b0f7e16743e286a30db61b8c18d8b6111ae180c47183a5073e0e8c4758187096612dc2bd88f2830f022c03c884d01c6234c4f88345030e0db25b0c59911f62be4483859b11fe2d5631f82fc969f14dc455c8ab12152d363958af90d5a241a5a3c133062d2c9e35184c901c6095a590c0bf09cd2c4e47d859f0b322f02455cbf50d9623fc36788ab11bd2be6674871111e522ae2d187c50d4a1a8c033806500d21bbc366833911de04cc5fb85088f0b04cc2844733904220345d343fb91d6154c6b040eb989207f206ac4670d51012607588fb00921ccc2f289030bd6235c06a83fb11c6223c03c884d01be037435a8829108227e458c88ab15f2351c3c2834f13d92be635a882b151603540698083010a03644698113014e2b4c2868bd308f2239a1a7c34f0c9a1bba455c1e3177d1e1658c87848e6703541fd88e311ee2fcc356882b15161cca024c0eb11f601242cf8b8c80930fec47180d50d6220ac545804911ee2fcc399c73311ce019c0328069009a1b34477846711552b8618386e28e67034c042808307061cca024c0d501a61ac44158ae31516019c03280690b6616d41ba81b30092344c57088e715f2029c2458b8295f3019c03280691a862ae2570c085010611ec05380b317c901262da85b306ea034c0428083039e0124473873388f6029c0898b7a80931f1423480c3091e350c02440d580ce019403486ad10522c6424e80d515a62fc447743fb97e62b4c35688291632127407583fb0e661ab44148b1910562a2c56f80d311f617dc46b8bf315a623dc044808501060364469811315c20dd45ee4ae1814e019c032806908f6239c0638b9d1a251cce5f98ad30112020c39983f8945b28b43584ad38112021429b858f11e529ae08c811b012a03b21fdc0eb11f6022404185e914d60fe41fd88e707360dd45938089010a126c29b88f30b1e2a3e28687e693bb2c645a240eb91e62a3c075404b809601343718b1f13ba0cb468d4ab98d9a23ba54fc0c7091d2a3e3568829108202240428bf30e26163c4818537182929361968c3c93ff25b4600896693fb0abc168832b86520cac02d481f8e4e207a444c465111122fe2ce85b8911b11bc2af812f0a09222625e848c910b1b6c297887d865e1b7243ccbc914da21d60c080e890db119c6db8b1e90d3234c0048007103921960ab80ca90c3249c4a789531126250242eca0d1335216614d8a108007000c5264857800632fa42ac0031b3d21460018d7e909f000c59048498006337a3ecc00315f11eee0018cbc80db000c036479b80063202035c00300d500b6001802c80df000c037402f800600ba3bac003191900c600180308ebf000c45f474b80062a7a297c0030a5d129e00184a68e73000c42b405b8006016a39bcdc308f11cd61c984928d1b18fc5e745bf89aa032a2b9c5730a5220fa2c9c0030d4e1a322b9c6db0ae61fac2df87030b2516fe001883d0dc61a9c2df849300da1b84352806f0ae61c543158b8b1071) (ReplayFast.packedGroup 6 0x16e26c4c3b10969162e01f81170222162c2704d87822e04440a481930b161be25eec54f17b906be3148625035e09226aacdd11aa93616155826c9afb35f42824d7f88ce2c7c6bec5030256100c02d4d7b88de1ffa6b0c36b15ca0afa6aec4bd14c131561978c549ab71c1c6294d598b2e36442c64d4d8da61b444af4d418dba1b6c2988854996b176c65a85de807700ec1f94243848600224f1c9e316a534e619982d69a3b069c1268075192a178c2ed85e90771345633b86fa91cf1194473895d08ce1b544ca4d0f8d6a20a44fc8a228fb3343c19983350fb1343e35382d709061b8a473c46511ce2664358882b15c611a44238481036607340e7874b11ee251a240c6a30b720e3c2408d0d8dc6341e198832f00b5340e365899c8fb31a8c3ec48e788ca119c4ca88e70d9a268a473c8e70e0a2da464fc6dd065e1d2a473c4651a061ac4418871f08d2211c23386a70d46267c317899d0c4e2a8c31e8671193e2b3c2e186f303c20c4452681b10636239c4a34d0388ca11a44238247133a119c368899491af1c4c442425f8d4619d438084450bc5096e12f88d682d3096c0b44ce9929613546744cfb865e08ec1884ce98a52123424783890cf627dc4a086db0e0e3402670c65d0cbe001a66fccdf0b461fca66fc6250c560a2432e8c9293fb02fc40c4049809227f2442c0491109000e024800290af012442b485580922152427c049109d1f6602487d88f7701243dd400980920022003c049000d1d2e024874a8a5f0124297473980921ce2503c049140d00ee024803a807b012401e43fd80920ff202dc04900b515e618b831102f615e266cc0491092001c00480310bc1148602485210a3a016a66ac26b03b933162ce883c997f01246864c1f809215842b18c1e997b0d1c4ec45918b221654210845e995b01242a98c530df20d541fe84ad096a11b4074432b80920caa3abc7570ee5325e0248331065e0c0402d87390806141a649c0491a1d32362218c5788d6142c3e38503100f053c5a54801812a03a23d2c18318ad0d8e0f581c10b56200440389f90f221e9416e820906c60afa640c28d03f931fe69c849e98e7123c24984cd0725312e02485270a56016a61ec51d0a1130c631586250512092260ac049182a1b7419686db066614bc4b04c298092002400387f0982b012436d8bf10daa1b74199852f13492ffe3128bff0c51302619d8bd497ff168c5fac28704912fce4b486d513592fc6024852310aa1b725f2c43f080d2f76024840300b6146c092850494c717dc5314bdb856e0ad44134bd38cee1c025a5c17916952e560c18b94979717942ed4bc187060f2a5dcc5e90bb52ed611f862697330ec42564b9582f614125c9ca6517a92e165c28952971b18bc4a641c583d607bc0e24b8b8cce1be25c2c62f12a12e0e06c890e96f7117c2c64b63898612b25b0c64f0e692d664b181c112512d3e0bf8356969b142c281814f02692d2e04d813490a301240038850883310dc20c846096930a1c3134b418aca2ca633886f8964f0a3c33e4a299452286a589c03904592c3e14688498092212257cc20315f119ee024814b00b519e633c80750cf52be63738036836f00540db4429802a10a2574c0291b412b7643d8cc495a716846494aa38b46302a54cc4b91ab528061428a0094eb10fc1dd46e1835a1b822bec1a10af9297604d8d8894af167c6c34a4b8092002400387fe9007200c5154a2f99aa274a515c049000e00243af49dd80922ba2424c0091091242e475882a920f07642dc4903836623da253c00b039e129a47fc347141923ee232839091ef2e0415f48f3856a1aa2475ca8b08ed239e0d98aa0894b129435f48e38d6a277441448df8016032a46dc7170db5234e06382e505a9223e6138095142921660d481fc909b0784551482f8bce1b120edc1a103b5207e52e83f29033135424747fd81a61f1e2358a748f8b207c32b420b85c22b741054385870a1f9a3bcc1df0361012602488f28e6b0d1c3e3468397022a8231cc46d0d51151e06580990d510fee340862687470a5c42c4089816e062c0b38a84810b2ca42ed408386be069c18c40798e4e1ff42a34069886a340a033c46f145d01960198b0e8097011c3fe404987f61c444838707121602146048089009214dc2c7804b11d6131446984b911ce0e8c18d8d6f11b60cb45ff404b810a302404483fb0e22241c3838713009214dc2c7890b00ce0194034853b11de020c03c88e709a2012a03cc3fb0e22241c38387130092242c48186ad106a1cc44158a8b0a82150c1d1831b0c7203bc1a380788c730fec388890700d2019c032870712160e8c36788df065a344c18d8d6f11a50fee60486da8747302437142798d5a20d4026c7310d11012e0428c090112163c02684cd08ce012c39a4083810a302404480490a6e163c04188e709a212e4358882913f2234c475890b030f0d1c50d40838092240c604890b0dc60c6c1a386b1105620a441a8ae313f21cc41b5836d05360a740b3831b0b4e019c03280690d9e237c1968bbf1a26003c6b78aa1064e1de203cc88f00f20dac1b68dcd052e3502024c90b068e242c538808300ce019403486cb0dde23fc36786cd0c7a237c47786270a32091c37187c5060e11bc282857b0a920124475408793f2286a041c08311f6167c47f8bf3170a2c4c041c8f315f2)) (q (ReplayFast.packedGroup 6 0x3a2e0bd806b08de141273bce951d160e425ffcdc903fe2ffc7348e770db6391c1aec6f506b9391e23385030a0a33dc7248e469cef07fc6e48bff1cd2119c7098cf707d2123c7248e77163d3aa672686af10562b8c36782c112813936688895697ff2cbc7268e131d4239ec2818449072e01645ff4ea1965e231c28483970d463a2e02c8c309c270a3c64c8bfe9b9307fc7458dc91d421b6c371832f0662016c20d8e130dea0d7a753c83b1d4b1b2c41c4ea380ce3a1c2814ea180ea31e43c2806c9d3f001c220878588de1e1274ec9d5130227644e7879f13451f464ed8981127e273c4d18925074a1f443594d2392f624e44e4899d1a46247a74dc6cf12c93a6625b84ad099629724ffc96513fe24a274bc67f14553a5620d83909d2725ac748c6cf13b5217642e892e9b9337241ac4e8f8d9e2572691c3a51a45214e71a89da802300444294dc99ca23722746c95d15f62442745c07318f23932744c03712d937260ff8dc908de39ac03583569b931414281817b1b9231e2743c06f18f12d665ac89409ca70f541dc42d385ca0b4a1b0c361165e384c36d86f51ca639341af4e8596321b2c71dc97b1c762722741c00700193a060038dbc9cf3373c3fd4e6783d62822729c361165e07fc7358e6686c32cbc72681ff1cf2394c1b04e7f92ce39f64b1862f12d1394e5978e4d1cfa231c7294e7d8ac2140c73dc46f00dd231e00388c7072d39e659781ff1cd6140c73bce5106b139d60518e738b6e1b8a738c14d169539be73786cf0d96259a737c96d0da62752736ce5b1695392604b8e489cd711bc0364e4b896615c270ac3e7083e0e623bcc3d5072907fe70a81ff1cd20024732877903fe38446fa47799c2a07fc7348009050e0a3c3bc859d0b62189c63c8df51cb6392a734c18302f62c7a3bcc7791ccb168c72e477980e207fc233800b1bea04d472480571c8e0e4a0ffce1503fe1de42ce85b1143a399400481310306141c63c8403048e0e4431385e90bf61a02732c2b5051638de12081b0943b0d4c1aa80088ef307fc15a8e1506ea0e5c597839500ae01641f483ed1c26060c00489dd0482399450e860b15fe39a43bc4a1d830600241a9824113ba14dc55182b500160ce457f80cf1cd206c40d981df043a182450e80ed022e36bc71b86af0fbf26843ef89229c6f20ac4148adf108216ac71b86ee943b11ac2a485090e2e2872734c6a31ccf1b8c18085089ccb090415a85a10bee06c457f81de9caf275c72acd271389393e36589c09c0b1b2c4e84d319c4e272a0ffc00b03fe1a8c2d68397165e015c698850283ff385472783e707aa0fb41f483751caa16c42f48603071617fc2fd8e5718f239740048e0503063974004817b02fe12d40ff85049cc700dc35a896a83ff1a9c72e800902ea05fc19c81ff036208f402d86e310aa0c6c0ab8861022639867068a8b15c639844c88b571245398616089b51cc202cc554892c9cc32aa44864e5f92d6256c6b789109cbb0a3c5a44e579c96395c0c1800913ba0a1c0d886a70a12396e0a686e29cb324fc4e78aa913b5395e28381250012277414381b10d4e140a72ac397165e393402b8359001604d4729c5071ca31bd436d4e4f872a0e442ce85b100ae106c725ce4b1c9b060c0bd85069c97002c00489dd026a0a1c28486a7036139260a5813495e7268c4e78af31301391e1f4848e9c8b253c4a3895118f6250a70ace151c8701d403983569c8324dc4b28d33129d054608b811902a2033a71fc98f12a62d5c4904e3d87d20f542564e3b968a267271cc5610a0d38de4e0864f137d38d636589d29c6338c44ab4e338d5a2712718c9db127e271c717c1c114ed385670a8e248d1b1a344d14e2d939e38ae36589c89c53272c1d2897c8d1b26044ec89d50d1a273a713c62f1391389603a807306bd388e0ff81b09c4316843544e1f8a96236a70ec2d105ae0b940664e1b938629dc4eb4e1993122634317898e8f0326643c0899e9c2f247c317891a9c2b158470983ff1a19384e2838e1186021b8a06ac60d072a168406a4e0f8ba606c2706c7a910561ab44918a1b1341382e4a98e09971a2542703c33100b538162a781750b1d380e1f2841f072138061578d1a93e327c416e4dff880618926fec28b06bd37ee0bc809b01d937e608d8c77007d35de3518599096635dc25841e983d219442e14df78aaa15446d8c0091b610a6615782989beb119c4368c790a1137ce5b289db0d0a0c6c59687bf0e2e1f2c357882b10522b8c4fc82c116ea029c0788d691be313444924def8926029c6884ded847a18aa6f5c66b0e0137a635482b1056600c26f3c6a505a936ce2cc81f71b6537962cc85d90bc617ac0fe4de388da039c25b4a258b3217ac5124de183aa17ac2da4ddf91ce12fc54f404f897e013c063848f08461d2c42a82d983a20b626eec4ad09620edc0728850809f031c0274ddb8b3217ac2ed4da3876a368a6ecc5670aca2122171c66905c52e6625d8b989baf124446580ca9bab15ec2bb848c9ba7155c4124dc38c5e26626dec7fb1b73373c41c4db7961e177a6d9c5eb0bbd36be6d789d89b63001c41d40b182d202c26d7c9d50c5e271a6d6c66f0cda21426d4c0070012211a6d3ccd91456172c35184b684cf08b411582670551369602d838f0919368e2fb85e09b4310e41dc4d9f8cea19dc4284d9183ae) (ReplayFast.packedGroup 6 0x309437183891a861b6c723831b10aa029c72481570e2e0cdc436855d0de209a41328ef5170625ac4aa883d13fa0cec1608ae31c192e0e64189fd000e0a4435a81e1105620a457189f905820b845c18946990734444134c3d812a00b2612cead072e2cbc02b85030a122e5c09a8b4b0a6e320c08e800b0ac2157475086730c521b8c118831b0326044c4dd86ad10522c6441587531d1a0cec17d40d581463ab430981ff18ce3bf461e86171c8e0fa41ea8dad1dfe15c2051cead1dce03542a58c790a122e5c7748397184a015c0514ee99dd215ec36d4c25872e0e5402b805907d20fb42fb8bef026a2d2c00586db0dc615fc19b811305e622ca06acead1dce184c06a860d07d23ba41cb8b2f00ae1424051c0a30269231e52789228b9b30944c4424f8da6247a06ac0d51d5a184c46d40d59d5a3b9c30981ff0ac2157463c8509172e17343718d430db605341f484e70de22fbc73983930c2e035435481f900b2203c12782e50522086c6f345cd9ca60e5c1ca88c700ae01642fb867717de0ab456985cc9d63153c7584f11826a090c22485069e1f1894144862a9e1b1b3c4b14dc99b92153477285030a0a0fa41f38b2f0b1e05c47234f0b9d361914642c6cf12d1320e54d8397165e015c02c85091a3e2d2c642800b0966320c2b8862900ea092264cc67319313c260fa81b09e0f3bd40364f0580e21a047784f0380e21a0211cc6730472189a780c12f00d530f62fb8c670b3e3bf467b83931dca189461e80570cde05f47394eff9bd6167c6338dcb0ac61bc42ba8627050a28aa6d6c59f18ce12b4536855f10a236b431385e30472280277ec59f18ce2a6c1cb8b2f00b218ac68f824318613ac6283858f02e204d2725c1d105a134fe69f8df5116e123a670c44318f1184e7588ead16d2392c3098edd0c12015c20d83951dca14245cb8d1f0dc604746428d430db60c6c670857b0c5208c477c8efb8d9e258277cc96d13b6398e356833b10561d4c17d4e4b8d46119c36d8b2f1809184e758861307aa0fa47568b6906ea1b6c37186910e26392c1c48d4310aa3bcc0ab833719ca3bdc3cd80bf1c620d1c7314e4b9d5a0e5c597805700b2140c2848d1f035e321404d80751c953bde25980950ee93bd62d182430c4d37b62d18dec9de304940978ef100b52e5e28188b70a11184e67b86130cb22e5a779c5051c8e19ec04b8ef199ca01aa777ce4905ad3bb619d8aa89dd725644ae8b4512c93ac67588e6e9dd337d46a188b782fa392229fc11b116e14fc08b4ee78a0634fc5974ee599ee0e4c21185029d633ab45b44e73800e04d26e4c515153534fe2818e4700e631e22e6c24f0522173435446f38de6191432089c88de7272c32789d08557152c22541ff9d621bcc0ff84231dca34fc6e485ad0b62179c3008d3b08ce14841558ed2960f2c1c0374d3f83fe108c7588ee50de637242d685b10c0234ec23385211ce60aac1af8eb103fe108c6e485ad0b6234ec2338d3f0a410aae1a982aa9d5b108c7564ee58bf218141c94ee3850e0a041364ecd8a323b32698ce191a621f9c5174ee1847e18aa76fc9d3127a2d844e64eb183fe147c7584d3f8b6216b437982811a7d3b762fe860907253b6e1af8e73830639ca76cc6a91daf0adc15a87749a47214c356883116561b2c6914eaf8d4a168c7574c71800e31c2155c2ab1a7d31962ae8c6486c30abc1b04eb183fe1bcc54d8ac70bf63ac476ac5191d9d3b4e72e823f0c4e18ac2028680861b0c342854ed182fe2142767c739065e3b3638b86dc9d971c5c0014ec990fa1ce2758c1ff15362b1c2fd86030b6216b4379851906a60aac28683751d9211bc39c8eb1065e09b411d883c9d930d4c15587391a7f0cbc69f826c9d8f2aa449c4eb9806e2582733c4f10c4a112434046f386b237242d685b103fe108c379851f1a751bce0ff85190de52ffe42187e710791bce0ff851f0de51cae2d68c670bd6289c3358e5310b2178a379ce671b9216b42d881ff08462b1c2f486030bf61bcc395490b8fce210a395c50d06720dd439587bf1216256c496898f1a662512485c72b0f7e26e448586b512d63ae449e46f386722ffc35384f502b21894315805b0de6099436e4bff8d5215b415987ff17fe20f2762c6a90ada0acc0354ec38a36016a760c98d0d96264a0acc15902b60b5a733ce670a3e07fa722ce4512a53afe14786f89ccf37242d885ad03fe2b1c2f486030bf6399a75ece93006e3aee3f3895a9d7334cc4aa4eb792b61b3c4c94e67884634ec28683751cce3ad64b58eb38da6274a733c6b10fce20c44c6898f131624b438f8e669d631f9c4c34c6f847a00242d18c6e9cc700dc731895d1222021c4144eaf814a01aa756c51f072d1cae3d5872b0d5e24f450689cc9b9307fc28f8dc89d57044c1764e7380e605ec63c850a9b932a6c0ff4d3193121f9c4e243019a6226fa0a7c14f02f604d20ffcdc903fe0c042d682fe9a7f0c2435442ff8dc60cbc19882ff00b6106c3154c71949632fc5ffcaa90fe50d8619582d6860307fc1b084670dc60cbc19883011a7e016a1aec6050be61a020ffcdc917fe16b472e81ff1cd20d7472e8b1f18e239ca0ffcdc917fe16b472e81ff03060d761ae86da83ff37245ff85ad1cba07fc19c8e770c0617fc2fd8e8b18e21fcc41e800d0dc60c6c35a8ad7196d31c62378c71000d))) (q (q (ReplayFast.packedGroup 6 0x347431e85370d9e24a44b281eb175e0d1c5d14d85814617fc30085e70bf229f456386db0dc61c4418d8efb1a3b25b44e789d9112624fa63acba7124d318e2338b971bea31e4602c0731c912fbe4a7833f124d2f0e4e4889312712c6e787801d178529f6051870316ca1b6c36e842315361ce413585ad1a75284e4df8937114e253a0d2c1a5116523ae278870119c219cc3108d84900b1e744fc833e8eab070440240cd85ae0b4417480cc8d171a9c2848d1f17dd09363858c748147028c126851f158e180c2f4850d06ea1a2c4b589cd127a264419f88eb0f511a2e28f850d1d761f9c4c58eed125913ee1dd84b4867f07ac511433d92520bf44b2424d89f639bc27d8e93067e028c2f585e509f61b6c371833d0b5a1c5c371831b049a0e3c42a834112da27646f98956849b319c74a824d0c56153c1188507023a3be41a0c6ad106a1cc43678929163625a219fc0a309f61b6c371833d0b5a0dd419f85fd1a3a0e3c74984670db61b8c38b801d07761d5442a831b06820f9e367895912ca25a44ae864514fa1ab21a0c9d9139e26044d18957074a1abc5968d1110621efc0538b2b0e3e350c1e683cb09a2249407b83710d16170219fc6db0dc60cf42d686150e26301420d88551d710cf618d837509d60fa41ea83e7071a17a4301838b0bf6215438b8c831d263adc35788350e620cf4642833f0c8a0d04720433f990a1abc41a873110522104418882310562a2c367892912ba25043f38b570fbe0a7422a8c0f06e237440c58a130a250cf635788350e6220a458c882b15c63adc484888b12da27644e7893f1346255c6998b33057e0a7419f833d015e06d41b88ae9030a318c24d49ff806e27fc35a4efd8d9e25aa327c64f179d3bce4ec89db13aa273c5aa893e94f7026c01649ff94f627fa556c46b15590d061a089649cef060473b4ee982f212da74ece9d13b539de0bc85069ce305245f7401d880a0072730cf051c911d562a484b90ea9347674a83911cee18943158f0f00ae002c78880730d01320e2a4875588d6141473884b489f7028c2d681ff0dc62da427d87551a3a38f40a68c829cbf25a436989d09c7b1414284856118f11d5627d80a30dc60c6c36d8ac116d216c42d681ff06ea27d471e85370ac615743788e530d523bd431286271dfe106c42582650dc2215402d8a0104de01b409c815702a6022c04e8e5f072218542398e6101de26ec4cb86b510622cac6b988291632252c6a9849d0936344406f80b90eaa1d1c1d683a112f1397e1ba83e907da0e343018e5e9c7b13ec4fa80a30dc60c6c5608b690b5a07fc2828deb0a06053420d8b4b00b6215411c82651ce6189c0b8863d1c7a0eec3e389bb0d6a265c418871f1dd1018e6a985c314ca07c40314ee9936a2c544ba4e61807a0bc41124e3d86ea0fa41f6838d0c0638f46268e5f90c2044c72f833b1cc1388e49e8893139913ee5608b690dc6388c27d8ea89dcf266c57d891c9d6325ac49e89cd1126275a754c9611d431b4c4db4d938e02338428344fb88ce0c6c05185b10b5a07fc00d824d0bd2180c6c9862509f61c026c9c46f0c2600246148a4b1b26324a711c0a31582119c23786e306362da42d681ff0ac6347403587011bd6388c74a862b0a0e08c408e8b831375388e03886a70b6216b4711425984b21a3a72ac98712962d5c48c4e238c060e2c7118621047a141c092805a9a3b158c03880730b6216b463c85030d4e119c235846f0e0201ac33e85e90ba20e440d880591a39386e00381290472016a537ca6f10b529f61d28a7c9c1b1c7c5b84dc985de04426d6c3a516e121764ae833b10b9364e449800c99072fbc3544c259316260c5a2896e9417282c4db46138d4e3254735424f81662cca126ce951cee3c3c00440a38c263ab4051846708de1b6c1cb83951c2a2cbc02b83e9049e3ac412687168bbb397c4a0424d849e01c405186a308ce2cbc126862b0afa11bc03581a704623ab470a839700ae0e541f48eb107da1b8c18d877908d6184c0ff85631dfe141c307880f0bba047411282e5170625ac4d0892306760bec50d87ab0f6d2e0e73189608fbf2ccc0a287e6849b3ab4051846f08ce3854597839700ae0e541f4824f1d6201ac35386a30c26236c0388059049a01cc0ff83750ac61c0433e85d1036206cc70d8e551cfe29dc166c6d31381093e0518467072e016402b8b2f08de1a8c756824f0c4a18ac7888c30849f028c2338b2f1d5a11bc1cb8057026a141c127854d1cdd093e0518467165e3ab4237839700ae04d42838537072a0fb41f486e308d6184c0c9880f1cae093c06682cd14d5093e356882916321e0424e80d302263a3457d824e81ab28ac569875e81473ab430980a31a3e33dc1f483e70db6035438b854f1b26141206acead0146347c5978cf707d2350c053807318f2100c371831b10aa35ac0af81ff0ac63bfc63285051de604bc68d863d00d633a40cb8d11110e24144b589cd13420b043d0879d0e3e27e42e185c116ea07c406e8ae881473ab405180d51b921f7c37186db1c8e0c6c2bd8d69014e2e5c20188551d523a4a52acd13197e324c436ccd30ff51f7e06a8dc91d5a0e5c1ca8b2f00ae0fa41f685030a122e5c5a585370a921b6c2bf811310da1f7c4ed486d94aa2c6474686cf13462bec49240d581463ab430981ff01aa18341f483ed07aa) (ReplayFast.packedGroup 6 0x18341f483ed07aa31943ff85370ac21534004824106220c6c197805b03260e24067881d9bf6382c089881d1322231c4d0481d8d5e20ac5458e3f0b9a35bc70b47ff856a1f4667d87d08ef3046c0518ea3199e1e1441c87790146046c10d8b691d46333c3c28dbc8437028c08d85ad11e6086a3e8c5030a0a106c095805a8437046c0518ea3199e1e1441c821b16d21de210dc0a302363a8c66787851072086c3bcc6cb1075086e08d80a31d46084471e855d026604ac423883d001a1ffc41c879f106e0e2c4fb805a8423028c0ff821118ce0d4410d82b5048e0024395c1310631086e108821b0b3e046c05181a50afe1cac2fb83950ae61aa2395c3750afe112a2e8c11b014627dc6be457f856e1aa210dc2110236028c10d82b51601086e08d821101460d4410d85e90bd600fc2f28c67034a1b8c36d88db06360cbc19882ef1afa016c29b857b0afe15242a7838f1d3e344c6d48a6b1086293c40e421b83fe19ac61a872a8423046c05181a5043608442f785f119ee1e1412f85d08ba7274c4e0895119a624e22e8c3750895084610d811b014608446fa813304be36f2155c4450892178a12fc5a111e5084610d811b014606941cb8395165e1de402c85f70f0a142468f850303be08446de8e1f056a16846f381fb001108462b0825f0d4a084212fcdbd0b42379c2e880d48437046c05185ad043608446fa421b8bd2028c08d85ad1d2a08442844215856a0ef2108c6a9060a1b8a08dc0a3034a0dd4233846f0236084410a8395165e182c10d8aa3104e1fec6bd83630fe5086e10a8467034a046c1ca860b04220dd410d8e2d049a393c365895106c624e2126c9c7127e0d8c4ab421b96ce046a10ac4670236084423786a3014607fc2fc85ff1d2a08545518a7d049a20fa10ac6a30236119c2d88d3b00ae11ac10885ff1d2a180423781a50db61c0c35b86b90e2226dc067803f043639dc0a882148437064c6fc82158d96273c49f898113460d9c49242118bce17cc1ca411b8146046c46b809e8237028c37186db04be119c08d8b2f08de1a8c10886250c5629f437885d28423097c08d860f0146119c3bc8b2f1c2a11bc0d281ff1b7a085446d86791c720aac10b80091122086c1088290842b0dd40d286a708de046c12f80a31b7a183c371831b08ce0e5c02b80cf072a0fa459786a303fe2b045aa8d9303260c6427e87010c7a08540d881b3043a31847058aa114a9085630781e1042a318470587d114ab26446cd89228fa31ab4415883115161c7c71f85c31c4e26fa225c83d104e1fec71787f284bf119c08d839700b21de45978e15072a11bc05181a50bde17dc0ef86e30636097c46d8e390896319c551835114a9112e71c846f0d460ef45d1854b0895097e233839700b206941ca85f703be17bc3bc8b2f08de028c0ff8eff04be36f22c5c62f10710ef6036806f00d63a5a08dc58b0146119c08d83e91d2a11ac2708e030b6211ac1de8e3908de1a8c46b8ac10fa1046e2c5811a8897330435386a30a0e112c1838e0e99831a9c35185d1089206c42e9c3070a0d097e35386a31b263304624825f1bcd162e23381a508de17a41c88057019e17ac23583750db6174c41e8843104e00b459982ef0166162c40e45d381461b8c23385e90722107c74a85e50b6211bc35386a303fe2a8c66088db1c7238dc2a58507060e06c42e985d10555330635386a316aa0c640d884fd0ba21c0208dc4671d720e4420f846b077a3a542d8846f0d46028c08d88d7158238e43e8c61514fa19e41558217107a20dc75b8d7a8c9f398400642178d4e1a8c729411b88ce06942378eb90722015c0678375023620f40158843104e00b40358b330166064c089881c823711ac23380a3034a11bc75c839100ae033c74a85b106ea2a8c08d8b690bfa00fc10b853702ee1f4408980d31a4620a435a8cc112fe26844ed864f13a5348e29b8b19093a267436589a28fa3348c3e84217807e11ac233846f019e141c098819301da044c23388530d6a20ac5458e548237119c74a80a3154611ac371831b034a11bc1c88057019e1a9c35181ff0c2a236c6c98b5503260c640d884fd03c2085410b8701023618f44dd86ad10621c7c72285c3131635bc48e4eb98146310e1c58d0c8657091c18c41a5814607fc15781a51d72108c24585210656310c1b04e799cf2295a77cc5ad0d513aee15785a1039207dc6f341a5814607fc75c842315362b1c19585e90bfe17ec568813303493ae657f80a29d6f00344238e618f3e20e2729c00903ea379a6c9c1310ac6364a71cc1310a9e141a5aac3070482364c71c8b549c6f11ac2d885ad1ca62e8a6f3ce3700112e8e06a86131d2d2d562b1800894fb2a8c037867b8c4a3c3c34041a58b620abc301838b06560d841888ad10cf608fc11d883d0fe620e43ff8b550019028e1ba80a314fa007475686db0dc61c3c18d81a5101e0e4c30585f310c200dc345c96312520d8c4b241a58146007475686db0d6e1b8c42a841b1be6007475680a30dc60cd442a841b0d160ccc36d86b914fa0e543058ba30d522e5c0d28de697471a8c5d18e6e9be7119c5cb848e9b0b191439a4ba38be618147878b1b0c4a30c4315846f06ba01cc788401d94fa028c2d685f90bce18046c284670a3e2d94371838f0d521adc18d848f18c6055c04c801d00b615cc7308ce50a0a)) (q (ReplayFast.packedGroup 6 0x2e1c283457f8e5215fa691c32f047e3b8435283169a3f256450b895a99f70c741b545c58fde171266ec08100f623a41d283ce886710cc2168bc099a707c42e14cc188ce1232194c32903a20abc1684cbf88062a8a186c30d0c5132462d18c909927194c1d685c098cb14846bf4c6180fa01fc1b74c4f800e324a61fcb5518aa381a60bc8550dc52d56189831102562d52600cd71173b1b3c6c64b8b83d608325aac23f00b527fe01480270b89278e39c8d7c869b100c21241ff88ce13340ff41db84c6076a156c8c309aa346a08dc2ad13b600741a6859b023616e44b681b30682278c4ab43e78186230a1a0cb8b13fd0ab608d8efd003a0d342cd85b903660ab408d83410c0607540e581d318621ce437186db0e2e100c02d814d06361ce45aa846f0a0a15241f34341855a046c0f4831b06812e2e135859b039e21542018c3093ff075c39c86e293db1b3c4ad47798d9e2502156c01d02360ab41a6859b0b72075c0e7873918621a46371840310a90d3608d8e6e855b046c2fe801d069a166c2dc82ad0db61b741358738869b27fc1a644af88d6152426084ae8d1b12dc1ef84b083130624508434d939a274c49e896b180207ac1a68c1686bb3a7c03343038ac22e2a08dc0a30236166c2dc8ba3033a0ab418187390dc60cc402d84030f0a29f2181c59b04d63b4c18186e2855b166c2fe869119b9067676486da8237067408d835d0b3a20ec15686031daa236c03385370a921a321aec11b13b6028c2dc81b31746255c15681d3189d0ab608d819d1de5046e71a819d0ef2046c156819d0a32180c37989ed00ce14dc2a4835c93db167475247799d9e236a156c19d0de6028c2dc82ad139a27b430181cb03a625fc39c88db107a019c29b85490ef127b676f82ad814616e45d181b3055a072c0e987390dc60c6c5aa8679856e11bc35442ad814616e45d1819d0cf2185444b89ed039a067c39c88db0dc60c6c19882ad00b61abc22c8835084a1cc41ff8bcf06721b2c579c9d1196e24e24f6c5b91746076413581e99d9a1b8a0cec5fd0bf630fc352859d0b5e2e744ed819d15fe0a64286851f014e27ac4c9419d93b6260435a88310e3e20a441d813315e6255c49f89d5139e07a441d808b119a222c48483190462067472c81eb16e20d142e18433073e27b261fc0a30b7206cc5d18b9d12ae276c61f81cd189f1ce43414c3f8bfa028c2dc8ba3112e07641358b4710752e762fe8b9d1dbd2ffe36589b6979f0ad418c8291026200225a3c2b7168d2e8e57f81d70e712e762fe811b9c560d1c08d428d851a1a025aacaa1104d2cbe05185b895e70ce472c4a9b800e32fa52ac6a7063123ae72e8c4e8733145c761439794ea12da12bc85104ad07fe28a848c83cb123424980c709cd06760da81e50339046e3658ec68147046c211801d0146147c59740a3803a028c08d850d03fe0dd41cb8deb0032147c698801d0236147c2f48ac6872f007408d851f084623ac1cc85f70bde14641cb850d06ea2952475c11b0a3e146400e83970a1a0dd42f285eb14a90e5e08d851f08462e8c1cb44ef9c9e271a00ec4ef003a2a6c08d45ad8fce262a0b9c07302e6164200ec5ad003916c601f8dc88b5b2f3c5ce85b10b5a046c0ff8739065e2bcc3018b5511d63b825aac1ff02361ce427b80a316aa13e45ff44f78d4e13dc6ca4bff979e2e7405181ff0a1604cc77c82b50e0201bc5fbc06d0cf92f3e2d885ad09de046c2118d3b17472e7476a811a921732fc004890a973b13bc08d84231a91231e0f5892c86073b8411f84f9080a231c6ca830306292d5628588c71b2a0adc7434b2f8bce17cc1cc40a38146046c21184ef15e617fc1cb4af389de2b1c08d4ab384ca0a42502c9b3140a26e251cc32f147129567658ebc89df147c08d40a3823613cc277850d03fe0dd40518ead0e72147c77c88c7056e2ffa463c2b504760c62436c4490cfd214e4bd893912a22634162891e903b16dc77747d18676258a3bccbcf13410fb64a281c112590d7642986af10522c6471d86cb1302273c5e789a28237046c05186db04371c4404f42118e1230e20d2c68106ba179c67b411b8436084408d80a303fe0fb443681a50dc61de43ff87850a1201b403783070c52291c34041a58146086c08d86e3034a3b7420d8509060e18a434886da834b1b8c0ff80a304360fb443687d10236069440e486d954613fc195481d86361de43ff8785107a209c43687f28fff1a9427f8bf687f70ad461f4303856e0c0c03683fa8fa31b8c2d6821b0236028c3bcc7790836341a3bcc5090d2b0c1c31545d18716341a195c2b50655109e2b182b7026601dc74f43ed8ba2086e1f68211118e1de410d811b014607fc3e88537199e142468f87ff0c120e543718857060e235c3488695103a00242ad842710a61ab47428828884f109c4ed481d83ea0a42213c6af10522c64418871f1302273c44589090a6e15c44d18af3084e2acc6a387ee8fff231c10d81a506ea38c471a86b510562b7c36589c112a22e7449c47d181461de415a811b03fe1f421f6c6e30146046c0ff81a50422086c3bc88c70ffe333c284812b0c1a347c197805b07120c1c18d83ed07d219e4307837511b6002c06785370a96152400481f51bf60a44110815103222072463cb690146046c71e812b02621de415a800b043608440d281ff06ea) (q (ReplayFast.packedGroup 6 0x30d42b68b4f005a026c28287390db20744771408b905227e408d8b1f0c361834601808a8f2b0cec391c31d19f61e5413882fa85ef001c5258d131b521fec3dc802110860bdc485408b90562b8c275861912c220d43988829163227e4418871f0ea61be438083390f320d5c0af8b950a1a1ce460086d900d6022c4158ae314de20d43988829163227e4418871f151628bc0d98723129a2dcc4a24723906a1cc4630825310561d4c67d831d05260db4688826d027a08c417d81230ede1c944da837b905227e4418871f10562a2c4ff898706f61c8c0f782dc8f330ce4537826f1cee141408e879594de28bc4a5816918c233ec18e836d1a220bec09e819b04661e5c3ca87830e5a1dfc3cc8ce29cef0ce439c86d91dc606cc51742f794ca0bda517cc6116a625344a7889d128a251c5178a7698071a346018c348d231a4428147378e6e210a739c31d12a52c7e233851f163d207623786a7088639ec28381cf1039398603980710cf91e7e4b2896912b225743cf89669cb31dcc0c54bdd8a1637b4780439987322f742814c8d888e32325fdc09b17f6142c20e850489cb0eec2048c568077139401d4c87990e24a272ac1d319b50cf619e896512d218fc4b345af8d4a16bc1684e1b9dea386c036425199b616e4128826c9c7f38fc37e4e53875a0eac6044e4d863a3442723c67118d5136e1d684da9c7f0a3c2358d7d0d1a0ff464688509a3f11ac28281790d190bde1be873715420bdc5ea4c2d8d1a2d2c5be4b1f8a06100c58f8ef1170b391c638461b8236347c616896b0c3617ec4bf85fd127a273408d8705170938563828b64970b2e144d083a51bf30cfc3a48b70985b046c68f861b0bf6046c61685610ac615742a6870516d22de439c852304d21174356869d106235c638f8e16985b186c2fd801d023635c43828c0d16d22de470a87390a461494134826b08ba16e434e86a30cd200646168df89c7305c40a48e729c6f05b403c4e3582ea0d5a718c41d0a15337658f88c302f63922128c59d04a11bde2cd8e5d0c4e15f42dc461b8236347c30d811b12d61bdc66e82e3183d33766068eb28def186c08d870512d6337460f86f71d6638be143862909e21b6a66ec11b1d6a30363828c0c91f323e466e88e09c5b1ce457f4e2780121fea6bfc7df0fed186e08d861b1a3f2da439c832f16f12e162ae8b851afd2e4e7138976923f14645b4461b9a3e182408d8b930d5a20c438f891f16d21ce458b8b790636174c36989651252186c5d34b8588d62e143468303003219a47684e27937e2d144cc4e1f8da63baa70bc63d0cd2292c00480071b522c5441b4d1f82362e4c5b286ad10562a2c48f8b690a1a347a70ac07300ea199c1ab86fe9bf339cc5be4d1f9a3e1b4c4e0898d142e25ea68fcd1f12c535fe235855d170a0c0c00c866904ae35f62ae817f02f6349c2854d6f88ea16aa6a2c31d1bdd349e346839699bf32440364c7188ce14147248492923f247c304811b0cb62e4c6ab830316d21ce429182a508ba1a72606c65b0df12e4e382811a8c471a8c0998623168d247e48f811b0d6a20ac5718b930e722da2600c5a30c4e18940d68c0c9727046c32d8ce517261c1418186f90df6158c60084f116d130067098d13000e30a466f88a70ff52e4e08d865b19ca08fc3138629080a2e4c19c835306aa31c25c9c7ff00312e162ae86f8945f0df45c9491f82361cee3828d7a8853038c01643f389ca0fca191c2c303d316a423d411b83d2046c4de41ff815e10a208dc11b03d2271c60089d91a8a07a408d8c0113b6183428c80a303fe35fc4c98c1712ae0c8c492891f016625b418e8e4c8647276428c80a31afe305c4ab86ad106a1cc441489f910562b8c0ff8993138e222c48480ef123e25b4191873b0c6a283c3b987cb16ea236e0b1818a83d3046c60081e90c1a28bc38b86cf12c63b2446d4a2f9c9e1b3c4b1891f8a32028c6bf8d0c83d330040f489d7145e349a0f4c1e91afa046c600860d014628bc6fc88db03fe2e14371831b123e35bc578c6cb1319247e365891e945f046c600860d1afa07a40518af1145e35fc46d4a2f91b607fc371831b1a0e28ba6fdc23f168d2bc66008d7d0a3e146438b8ec903d21b7418d8a2f8d9e177226dc3ab0fdd07a66008af1145e300426d871703d22bc470286cf0db6148c683862f12cd207e26a848c89b730045788e051c4e046c600860d09b607a43078af11c0a00e431786ad10621c7c40f86cf08b2341c4b34af1823630043068af103d237ec38b8efd1a0e381e29186da9bf714640518d7f1a0e3bf20f4cc0103d12066233881895e3300457887171bf21b6a641c26b04d20892578c11b1802183426d8e071bf637e40518d7f1a0e3a6c3568645105620c44148adf10461c7c4fc8af71ac62bc457a839b19061b3c4ae8c9307560d1c3f782de9c0f37ec6fc811b1802183400e8e0711b5383e2018d069c0f35fc6838c84903f191400e881e9bf71b8c6fcc7390a3237e41978efa9bf330047664dc990960a84313862b08861a026becc011afa14646e486e3065a39ba6e4c11b180237243064de780ae305a6e4c5190146364e371851910aa35fe22c834c9afb1c5c6bdcbf10db51fde02387f70a25352612381b0978b2f1425a4a9f89aa2a7a600cc011ae226f210fc21f06c1351e15a8316970f0a1c18947298a06) (ReplayFast.packedGroup 6 0xe0c4c041ff87062c5440586370c6a07fa1ccc05700b2100c28b83990e5114fe0038e2689eb3a6c4e744e5818e0ba426b853e867b24bc543894685ef067c017422188d6088425842ad81461232124c31d150d07fe545847703fe11ea110c4ad14ea066a0e3c6f9038e1bf20ffc1450fed071e6468b268337140c403850a82371ce427a8dec81173c042824063816a07fa01dc03b023622044dd403b8c36046c03188810492007401d86a30116398415681390e72066c40e81cf0c2619f20cdc11b0c36018c4408249003a00ec351808b055a04e439c825100ae088c72d8506827307342dc408b80761a8c08d888104920074380808b017a1a8c2dc81cf1d1639ac1ab40bd9b221ce2045c11b00761c0419c861b00c62204124801d0d5a20ac41a8ae30e6202f40e3846f0d461ce42dc81b3039a39ec735806b011502f601d811b0c36018c440846b0e020ce43518249003a169c1018603044202f4128811d00ae390c60d403b8c3600ec031833d0d6a20a44fc86d304e1045614e81388077046c30d806311020924301803b05ee053a01dc11b0c36018c44082490c06080c00e803b1cc2169c39c852303a616e4352819b0446142c08e8e491a720452111c4430811066e64684e48077046c30d80630076066c11143ef91862b2c371437b93960be619f893a84e3272419f893884471ad441a87310445094637185b904d60cda111c7010672071e371831b15e61b4c4b48cb71251066e08d861b00c6220412482230c06186c0a7c6b510621c7c750896512d225644b38c7b12b904563cf833b017b1ab4596882b10621e7c3db87bf15c61c7c722831d16a633ec0b482fb0da6066c13881c704661e0c3be403b8c36018c08d88810492088c00e8739044200ec19981d70b721a942ce85af0e020b5c1798799017a01aa01dc11b0c36018c44082490446088428f85250a460bbc30a801d02361c0472184610076053c5be403b82361c045fd8409077e142c01d8c4d02f6361c0c983ef0229088639c801d0c06074c2dc86f90e021b6419c8ee304a20a4c11085af0d5a2cb4418879f0f7e1c7c67d8e448447088c17bc5050a0639b46934223823630d42918525044618547218c2c84471be436c873903a6088a168c51f18e10ab62378e7b17ed092630d806304873a8473f42238e7230d43cc8d7d186904e667d894a81231b8c282826b029a016a031c61b00c6183c2cd801d0b7206cc1a086b510622b14048882913f220ac5718b5317dd02464b2896912520a74643408b9a262d4c614406380c600742cd8e550b721ce40d981d503961b8c356833710560534571850508de1fc45a9882680c7046c440811b011619cc338861909d604e435186a708ce11ac23786ad106220a438f8b1904920244031822300d607246f38e1d182e0c6c20185070c5604741188e6284471b8c60b833508061ca2031c63d0dce259446e8c2912ba057c03187448123046c04586710ce604e4233846b049211bc30d82030c3213ac4b0809100d61b8c0cb815f0c7a1864275831b0d5a20d439882ad05f2090c09d836c81231ab44158ae314de20d4398882913f2344c004833b04461ee400687fb10860c9c31a818d16ea3414048424988ce1ab44158ae308de1a9c351850d0e72149427a862b1bda15f413287f100d61ed470e8d1304922d4a111c6af106a1cc44148b1913f220c438f882b0ea62b8c3ca8d128273022c31e861b0c1a080c09c85050a06047430e84030d52028c3718c17014216dc68f822312c21864156c6af10562b8c5378829163227e4418871f055a253c46c89470b86170419d82df07560b42156c6af10562b8c41a873110522c644fc88310e3e1d4c3ca4223855a330209cc08b0a1a147c39c813912c21ab44148b1913f220c438f861b0c1a046c33886730ada088c31e837b05ed0fce5bb891c86f73b1430e8bdc85ef001c525833b121636a43fd88430f721ed42e182df06fa0b4653287ee84471a3411180e710a104e639c851f0a1a046c04586730ce218f430d860d040604e471f86dd06362584356882b15c629bc30c84eb05ee057c4a586ad10562b8c418871f16a60b4419d8d110d5a20d43988829163227e4418871f10561d4c571836d06f61c8a17bc6ad10522c644fc88310e3e20ac5458c6f05ed0dee09e824285a3003c0dd85c3137d088e016868c82731b6439c851f0236022c33986710c3604e44b0833b0d5a20ac5718a6f106a1cc44148b1910621c7c3a98a8b04a618f41118c61129a253c4a9889d128a251c68985c30c6a29946e6815f0e310926356882b1516242c3fd87b900421cda111ccfb063a2d4c14981b304da08c43108d4b05f504e630d860d0d1a026e06986af105225844fc8b748117046c58f808b0d461c0404d81391bfe305a09cc203013611ac35184eb0d5a20ac4b0875306721b8c3138e5d04460c6c407823104ca2fd40af82fb00b6065c09c82438d5a20ac5718a6f106a1cc44148b1913f220c438f8a2f12961ab441a873102d23184688808f02461db43b7877f0e4a071c20b837b117a262c0ff85ac84471b8c3138e4704860994124409b8d4613d4312408b8d5a046c58f861b0c1a080c045809b0d2235ec08d87390a461b640e880a319ca2dcc0398461077e01ac15982d705a202f411183f296e7074438087999dc60d5a04dcd7b0d1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x157c1af46bb8db2341c2018784869b2f0c53e828d0b4611ac01e839510961aec3ba8133157e118c1dd834d096612b45a38181048a2142425c5a30d4a11ac6418133157e118c1a68b470c460c4c448884b0abe37f4112434d8db20d346834c838eea00bc03686b704cd0a3623586a9056a313435b86bb098e00f4115889103ba3b846e48627080a0a341164c7d85d6132c23586c50c1631345f685a30eea038c09984b3157e0eea626c46b1dad29f653e859b1a0e31343714c7b862a3b8253eccbf0b36100c53e8e7b0cf51dfe4da877f137131be37986ee97470abc1968e2d1bf631540368ba298d339ac5d1c06b06bd2c6e0eb85b490771e1441d4a7d8b36100c7878b1b1cce142c0998a7c80930abc6bd832d1596318c57f85230a4a1ce45d180cd009211bc0998b470d722b3411b8edb0b75318e2cd8ba318af16e405185b4989b1ce411f8ee11da60c5627c8314849736541254c4586860a5c1b74c2d875617025fec5f917f9308e2b183550df9300e4638bbe97871aac04f804c9733357c46a49f1868e27c2565c703033901de5cc82b7026601da186c01b080a19c43168e7b06192a96387819c949f018c15f4a3389b2226a517c6011549247e0ea8a2f045508be39c8504845708bc115827f0401013602689ba907b3bd441e44f189e2326439c404d92c2013466887031af6252a3f7c7ef141101360268acb123e153474949cb93f22c640dc82dd093607bc574491f809a26ea489ce2f05c520de26c8cea809b0144026481d81b2244a026c04d13692016003891e8e531c2433486fa809b01344b047198fd20e9470646d781be1b5c4f444df900a229a026ccd11596137c4c385370ac6293c4cb84eb009a0c743818cf518061c6440e83a5179a18f431f86fb17861ca41ab481d912624aa363c007001220da026c31d0e06308c4e586c7136625d440e833b168a28cc3f6850d0099308e15d89c305f21b1c3a2897c949f2b2c4c38537132e246418e8a4e98070bac611491f8012210a26fc4df12c11d165818a328e53166c72e44df89be0aec01b86070e51137e48f8acb130e0aec3a284df0fc6300c4cc833d92e20c7419e4c038a6e261c2b0856313661c2436d850d0a461ce4519845d12562de445382690f4235c434e47458e120c7436d850d0e892fbe18e8b3d114e243248fc70f0bf2247c35f47e38e1e181c3f144df8c0a137c6084acb959614640e3896b15823a421f7c46717dd02f605e83ee842b0adc10a404f85ca013a346c6850d191eee5b287ba97e319ac2cf8dcb15de1be42b38bf098031c4c58bcb1717ef14bc36d4bf58cd61c2c37c859f0aae1bec0c18bf19cba28aa4f8c2df01be03744f84bef9a7e123254fca9f19d11c8e28c8722842b1a9410a41a5888606925eec8511b4d2be615d8af897b7122c6314bb98d463aba027c465009d2eb62ae8c56973319cc66f468d8b7a1a32213c42700cd27f623489fc96fb11945cc4b738b322ee25b3c4971bbd04e62ce81389683147c66046138d46184a596c5531bed2c9e2458ac6963f05c47384af3855e2f6a0f6ca0f16a227a40f68a0295cb01f403f83709597071c4dd41ed8c9207b42e140058c9200142e146558c8e27a21a4c3490caa1bba328c65119a5071e0288efb038e26f2557c59b068216d2509c6e3029a0cda394c70f0db61464391872909be1afa394c70f0db61b743b68519063614344b08d010d9e1ca248fc70f0dba1b6c39c826b04d230bc70186a08e47148c39c86dd04d216da30ec2a50b6f1a84634845c838f1c0c6bd801d0e061afc48f81c70d82304c37e828f067216dc1ab8b670a461ce428c86dd06360994391861d109e2abc17582f914262582557c997130e252c51489188b6f1c0c2db891f923e30347544a879c0e213a12bcc451305071e37c81c70dfa2d04339825694a30cfc4994a2f839e2ce2209c4130fed28a60598a28921731e42d946c985d61b2245fc59b0b6a16cc74a88739e1e15f431547e385d61b023d3ce430e010e5e74385b2855b0cec06c83a50f4d095e23584c704ae05ec0bf83970a15088e574849a84432ffc4de403b88421a8200ec03b003a119c5b2851f0d6e0ab200ec03b117e2d9c01d82210bf222fc38186dd003a1ce41358cdb0b6d088645f8881007622fc609863d09d6088c305860704422d9c28689b50fc621cc4d947e3933e25f44c789c307062eb458a47458fc62462111c03b117e1c0c485822305f21bf419c86dd06362184517892916b21d12517c2f91427272c7208ae51425272e4498932923b294415f472397ba1a8c31542f9927625a44e589c312a62abc17c46bd92d2254c73987228447242c01d88bf18261c0c37e828f0c0a0f6c606803f16d2148c2928357169e05d40bd8223019e247435e8eaa923b1b0c08884e2844711bc111850a921700ec45f870317e22d9a45fc03b00a21eda439c987103b21cc478897503fe265a403c6cf12b11ede77d89bc8f330d3460b47958e2226e23bfc9bd1b0a24ca3b6c70f1af51d1614e8d60844311ac110803a8e6f01cc781472993261f8c4924723931e1f8c4904719927638a46fc4691856231f435481ab190516de2db86fc8d1b1bcc31f89d48c43119c28a84cf0919183e0e788be8b6f1be47218b268b5f002474144a78562129a110c2210d6e1bf40e386f91afa2d0414782568b5b) (ReplayFast.packedGroup 6 0x20e03a80730d4e39ec27e808289ef266450d891a877b268c50d8924858b254c4c789c3124224ec162897c81d71db455280ea876704cc1d98066861308ec18b40eb81d6389418443b39c622f1a1cbcbc313ba0ff42ed430980a20c242cc8396861303ac19c80510cf20c2415a8e2117da0ecc27b83bd0bea179c2f9803f077203542f1813102fe05d40d383171c320c6c198832d1a0e033c291850714321adc0898853137228a446043bd81d6014418482b51c420ecc27b85db13ba04c41de44f7851e19fa1dec05101d60c2415a8e2107660ce40f081f7034e0c5c18d850113b20e5449f43b3992e046c37143098cf231a433c86a9077a0c24313806b00a503ae55280ea85ef00bc01885de842b141409880311785076e2cc8aca81db002401640eb80a203ac076846b0a46341c10a83b7096e0f0c0ef81da842b148c23582150b3e2f1c0ef421595fa08545f640ed88d6019c28280ed03bf168401640ed8d520ad40188e9881d701440ef80eb0d4a1684037813300ce365439c40eb85ee01440ef807501da17cc5d583b30e7203ac27b89ef0d520adc03742f783be014403a807301da17cc401866d175607841d982f700ce01bc62489ef063636bc280c6cb13a20d1c49c8395853a21c2076c1df01da076e0288c6718b103b60ef82f7072a03b46d0843f01a103b603381df00de0bdc02889ef03b6077c17b839501da110c30940ed83be01cc03380510a0201bc076872b13de00fc17b85e318920cc40c980cf0db61adc0898853137228a451fc9931302255c49f8925058a271a514c62f1c9d1cae02881df05ee0e5459a85d90c2710f4068450180ce19b4648806e88c717d40fc85de883336dc06a41df85ee01440ef83978b3e0e5c2918bc715950e5e02880671595077e0288bff072e0bdc02880670d2a10642f98c1b0d4e0ef4230867f038e184c188832f149a077a230c5db03f6069c3958cd88833014434a806705ee118c51f86a707720e541de83f50cfe294428080d087eb178c06a81a70e550e5e17b80510bea0e5c51486a30b42167c20c85231d5a11845e3803100560fd220cc0670a063a8c018802b08320fd2514c05114522ffe39c84f70d52085457ec5231a0e1ce411f8c7a945301441cb85f500ce1a5460d86a7077a07dc2ed867f00e2071c1418ebb06222bf418d8987137a265c4a58919068e28a234aca3f0d4e30fc20186e30d2a141a51fc6a9147e1b8a1cbc2f700a20e5c2cf8acb178e148c0334acb8b4239e21cbc0510bea0e5c39c84f70d520ad415b8aca872f019c1cb4bc38bbe2c3c2ec43978bea0ee44f78aca85ef01442cc82f708d623cc3548315856e00b217bc0510bce166418a8bab166a01d41cb80eb05ed2cd6221843f0bb103ae2918d0701d50bde033850305ee2cd25d5c5db088e177a1cbc599144a31f473d80670a0610141cb431580a2179c2cc8bab17fe2f0c63183149787179c2cc8bc318b31ce427b8c1b842a1aa218ac19d161a2f0c36c8897062a18aa5ffc59918fa2f0e37185d10b652eae02885e7175601442f385990a46320a5d5c59900ce16d41dc82f70bbd2c4e2838c5918352b2e1dc802f0bbd28f61748a3c8617142c099830b15961aa257ec60b05d62c4a56cc1750b29076e19681da842f01c403a8e6b0396085a568c59d00d92b2e2ce806e94fb0adc57e4a55933225dc4df8dad1269214e42989c083b70abc5688311025604cc0ed80cc900b21a4627853f0d8e20141628d1294a3071c52a85049183268c4608956838f019c120806c80a301440e34a118b363b8247ec4dd1b56184435f48c1945224923b6c7110339071e5e180490aba2b2c0e3473588d62c0400d830b157d1c8e43f88c111fa28422adc877117223d4508402d806200b425b445d94a22582024c0490eda2f0c53e81c70ab601243878ad90db6148c39c872308ba181c36e82690d3a18f474480370e6a25925c3c60706e523ce2ce88f296d72e1c18b4a7d954a012234bc6a10d2e0a0c153491f856a34923dbc0b301fd0fe623584ad096229d453e43f787f20fdc20f846086f70dec4b442718c5e09c239ac735125116ee4b089871232252c18e8b3c89533c2c5d7437385d634da146c5ab06ea1e62131c60105ce247a024c0490f6d042e424826680930a340248bff1b5d034637184251a0d0126146804902163b02024c3730b3a1a94024828d1786132c2638ea701a2148c39c8ac71a0e1b745a386b704c616ea068c13308d6019c3c2855b09521024052805701a1226e0e985ba82170dcc2ce8049051a2f0c23587750266321c29b8c7702160bb444d8d7701a632fc4ab89cf127e260449281eb006608de0598b6a821711ac2ce87750266321c2ad855f000e1a940718d77014a2eac2ff8cf5021608dc3c28c790832339a63bcbc3051a0dcc235859d0eea04cc643855b0abe001c29b86a50092180463b86bf05d6330411bc7390db208dc5a34cc182661b8c19880d1014a034c4de8cbf98de326642287ab17c531be1a38c6e990f11ac25684b117f610fc2854c83872216ca5b0cb6113a10dce5e1846b06e61aa263ecc5d0e7129f652e850a851b2f0c235828d0ada2e8a425c46b095a29d4281477f850608b2146c77f178631f41464623898e0d3630586be851b06745e18a7d08d60a3435285a3069a131c3ba81330d762d1c3118313048a)) (q (ReplayFast.packedGroup 6 0x24e2068c51f124215344dd855d0a9a03440cd814e8357073459c40d183561534645855d1242119c5b286f511e603446678785107d034623388c3091a139c05f80d10a4201b427f824a8357147c0d585630336085473a8df483b7079472b86ad0f3e20c438f8d451c8906ae28f89210336077c0ed86a5044208542d2824106220c6c0d58393081615742a685610a6e119c2398a4d10ae1bc472b8bcf0d5a0a4c4188829106a2cac58c87311c161e0447c8a9715420dc468880a7150a04f424784e701de02e43ad8725038626ca10ac19b124215342ae84671186029c10a8e568443158c2b080090b4908560f286ad105620c4571871f1a3239120efc5630ac215741a98a1d183e292c6d480070c9e1b1a0edc19b08ce1aa42bf85208337076c0cd81df0aba147c6f5859f08ce27d42828cdd02f6028c1cb41df8cd6167c2ae867918d61cf45ee419b83be16640ed855d08ce0854110825f054a242c2d9819b090a12c2152c1db03be085433a82210aba097c23385cf175a13e4610425f8b32119c35485030a0a33845ef80a118e200c477442218b32119c354855d11e60c5210ac1df03b6085428f8c350b32119c354855d0a06141452c8cdd02f602845ee80a314ad0856152851f0441077e28f81db0aba119c28282150a0633dc6388179111a2ab401881df17da0ac4181421583b6097c2ae8467054a19d41d981df0a3e141410a813108c10a962ae867908ce1cf466c851f0549097e28f81db0aba119c281850519ee088412f85cf1dd22e1212fc55d14a10886233855d13b9076e552851f03b6097c1108deb0cd6167c23389f519ba0ee405185d88443076c2338a270cd6167c2b08563117608841dc80d5014602644614aa583b6097c2338aa51dca37ac28f8cdc954b076c335859f0ac210dc335859f077228ae5c7857483b7119c0ed8a2b160e2a9428a85031217166459a890a954b2c1c2cc8a2b03b6097c49084670a3e140c5528b3518f12c1e523851f1242076c12f84670a0633dc0f2830295971684035430388ce140c67b850506060b42515c51f1456028c23385990d52076c12f8505014231c45ef806a954b119c28281e518e204941284a5988ce140c03a807118f231c2515c51f148e28aa528ccdd0e01291e3838b649457248423381db0a0633dc0f2850504be2e14181ca1300e6016420441db9c2a076c110830287df19dc0fc83b90bc108862cc82208607076c18185630ac20fbc66c43039242097c2b083b903b619dc2f081e11cae343c73f41db8a3e15842b188590606001c006883907de10dc2cc81da87df1bc45b243038ac2158c42c854d04be2484181859901460fbc0368b2111850c0e2b0856310b2119c354857301320284181425f84be167c3358077086e31ac6f58355145510de2b085631455097e28f8b690a3e10dc12f846713bb141403385210d52172470887008a430ad42b9443788ce15842b18859086e166435482b70ae5147642c806c886f097c05185630ac2216474089210ac6158442c854d08ce147c036813306062c84246425f88ce097c28e84371dc914762cc88f3154a1aa221bc25f0ac2158c667846107722f0c2cc851d0f0a01b45238cd884bf119c4ee867914a21984380835519b2097c152c50300ce295a12fccd908ce148412f806f0266142c21b843f0bc207f4152869a94a329645284aa5856e0bda528c9dd0cf2119c28f85050a06019c0988a5114af2cd42d0806e94a311846dc853e93bb15842b18a5914a2198438289dc94a32d04490854d09ce147c2b0856308c2119c24980bf1b7928a60cd84091842015c5a542218ac2158c110451d8a3a0e4a4eecc3719b1267e33a87a687ef198418743bf877e0fda490c70316c923062338561080a2c1a449c33b18511dfe62788931851042e0858b0f0efd21c605f84909007135c6d5432985ce0ca23cdc4d306990c0e2338e3d11850a0e2f6828284430ee45e1402f806200bc03682f70bc2167c33f421181d608443818c22842303ac02882210bda1c2410883030507198466c422181d60144110855d0ac20a0c2f9885910061e6a42cc009077219dc569479b81d6088402882830bce15843cd88490a7e003401885750b150a0e07582210ac2014423082831007001c3cdc3530e571c0c68a44618b420ad40048a1d0cee1182141c0510506166417b428381d608842b080510e060a0c309c3531a290a0e29f800d05ee18bc52b422181d6014433c872b0442184c14180088c2701442f380eb0c26172460946138e56014407586790c2628ac29f800d0cd6162a395c05101d619e414180068cf30d4c5e9422184420024309c05101d60a0e33a8c128443014417b859914ae0034036806f03b718bc29f40eb80a203ac04185a10b3e076c09881830505076e55281db00a2020c2cf822083b703ac2a5805101061a940ed8133000e2dac38885191a0e28643c2450186be092a1fac4d905571c4435f428380e201ac15b824a81072a940758051010619e415582b51c422fb427e828300e2060c195867f08c2371c1fa42ab8cf203ac155846b0eda1e6a155c679010601ac15544458936267a155c0510d5219e407582f70eda06742b886b718990a0e004824106320e5c14785f307722b4a125c24b063109fe141827f0bb5020e075805100ea0aac22284490bb217d404188590d51) (ReplayFast.packedGroup 6 0x4a6569844a822b01542e686ad10562b8c1a981cd08ea045410a813316d60c6c1608e0880c714dc2ae86ad10522c641a986770ac61584031846100da29f414285e1073604a424d899c8253126c6e1406381420d4c02a8d31022a1ab44788829163220ac0e685f71c320854031813316d60c6c2e9406380aa0d4c0e6855d0a6e08540998b6b06362e3409a8aa1014e0294069849d115a018c4cc4115856e06a2050c0550aba14dc0a580a1009a1ab44148b191c3e38ea050c14b0142281428680550a4a148c0bb8129022a26ea094c5991905045602a855d0ac6138429b85eb0d5a00fc414883516321cc41778a6b0d7a3a3419d8115126502860948e51014104a633b85610aba04a42cc83b90bb104a62ae856107de158c0a58055007e1384177814f14d60b1442981290f6218bc41a8e32829f064c0a986e282530b14429862f054902862b0855d0ac62164735814b0252028c2cc82510d52015c15c80a116b504a62b0855d0ac6216473586770296185c0fc814f03f21aa40e386e3101e10242848129066e0a84559414f8d4a0ee42f1414b86a6052c37881df0db5052e1a9855d0a6e077c0a5814e83bf1ce42798a38839b1a9c27e8a491cd506a615a806c8297052c1a985610aba06a453e83b9050a17820d4c5610aba158c28e414b8ac615842ae814b10b20ad43068615042e28ea0a5cc8b0aba14dc73580a31a1a109427f806d056e2dac18d86a90296053e0a789ba8297166472b82b70d5a20a458c814b014e0294069849d0f01052e6888e0a826b2b8c545847905822512086c25f0a1503461aa8700817b17bc30d40978cc217bc2f0408b9732236202ace15148e0154068810d0295015609a80bd001603440a5838d06ea015449084670a3e1414045842713fa2e140508097144e350c25d83eb035104d602a8561017a158c003867300ee1574005814b01a2248428f89fd026a26ec1c6851f06ea1abc4158ae30dc6028c18d81a912960fac16080a71a8506a617889bb0dc60c6c66a822b10c2099c345413581a2119c2cf8a270132350c1e983e90bb102f602a80bd026a119c11081cc826b2484068814b071a02f4102838906ea0154233851f0a0a04d4098812500d605e400e805b0b461b8c18d826904d61aa40d481df1a360bc4247822709760be4430868b1c46099e356882b10522b8c4fc82bf054a21740e08b771219077e00e84670a3e141426a8819153e12c405383bf1a2200e4758413588ce02f428f8505029603441c48e5b00b6077c09a420581a20e241c6805508ce147c6f5859f0cd627d473483971ad6035205ec9210aba034402a814b040a0e342b1856108ce147c05e826704e20bc418a848f07d60b44378867302161b7c52582f906361dfa168c83d0d5a20a44fc8f071b5221a44498a1a84e3028c0a542678a3e034402a82050ac615842ae84d50db6028c37883bf1dea00aa102c5630ac2167c33580d5086e1d7c1ea83028297147c0a541cd80e610145a6414b8296015423385030806305c0a5820501a1052e02a892108ce147c52080bd172e100c60b814b1375067604c8572829725846a2894a817b052c0ce4055948e034405e8055021b0e2428f8c16817b015408680bd08ce147c28282d1039a119c28f8a4107ce0b44565830080ab03444908485071a395c0688485071a04345ed80bd1242119c28f85051a86140c52c881909760fac1f48c79142601cc02a8135001612fc356882905e208044fc8e7f054a099c138837a897f121423380bd0a3e140c63c810d133d121605e80d10a3e081212fc43f1841073673081cc840b119c40f8204821b2c4428f80bd01a2019c0868d0c817b147c50280bd04bd0d762cc86a8817b03441c683e70ac6158405e8ad11b15097e2338a0501a20e344618d0909aa346c2848561013e097a18ac8650dc50c0e0e38b0486032db435442a58fa213da12fc4090483203c371410d80ae0e2408642158d52071e2d0806c821b119c24685bf118503465238921137603440e38c0d021907360bd87008337075c66d410d821a085406881c703360074233856d08ce147c04581cc844319c4202862d118108162338204821b08540cd81c7003a0344233851f0a0a140c0e68403024a022c097805b0b461b8c0d5831b04d209ac67b86a9118612340d480cb021a37bc1148860842b03440e381e598ca077e28f89f6839b119c28f82d11dca0e3c0488b0c838f24842a689bb033614dc2ae854d029f25d44da88e3132d052e37886f50a3e158c233807706ba247c2b986a90ffe18a4570850881a3291c068410f937e25dc58a899881a3034449089ba81a3147c70a819b08ce03442818a750a0a052c490810f08ce0344281819b029e00740e381cd19c231e403983570e01076e02d86e304d616d20e3ccf703b5053e068810f08ce1414281819b00ce04c42908ae11c220c4468383ff149636a436380090c9d052e42584b7097e2972087c10f08ce0344281807518f201c4638866906a61c02087c07508ce03442818c7900e214140cd892114822d04638814b012e0d4c0e38a4d019612fc087810d029e2b4403685b90b66072c30a414f86a601c403a860d0d5a20c438f83010e0218f408585c10f0229540a7862f1c51073623381e51186123427380bf0b6616743f88d45104d034670a80d0829f27244ce897b1b5a))) (q (q (ReplayFast.packedGroup 6 0x71c00e80d106ae05d45a783390b3e1ac441489f9010a1ac441a873118c220ac5458dcd0b3e018c60684eb0d6220ac5458ab5106a1cc441489f912c226e40bb8b7703c224642f183b907be0f8c2fb81131266029c451847908f60c7c209414983f6085c0a4422195fa1a52068c1df01a219c400e822106aa362a110c063003a1bf46c58131065601ac23789e30d7637ea068c06301a2077c00e8d8b080a18b473d89e3047e18a20fcc73f16a21c840fc80dd1b05085e0f882dc842b07c41a182dc840b162c29f41f98e8e280c06e81be83bf027c754414b8b32378208bc5990bd631f458981250482076a08ac37f0fcd042e1c18b89166606cc0538298820f0e0c599410592fe0e0c4e2401d803a018c02a80510cee304a00ec01d137501362cc8bca803b36340318075013e041c08286730216007408b804d186a0ce4145828103be04540a586a51c26100c031801d136a1ab441489f910562b8c545846b067e0b7c06987c709620eec0fc84c9126a2fbc17989271166305c05382c6822b19cc08a41f989920f84116822905e2074439c8c1683bf11ac02a801d131626243578aa9105620a44968adf13f20b7c06987c709620eec26483d907c208b411482f10366074439c828c809b01344cb414b8ce63974380411580e201d477a410b80c6041c082867317a6167c5a4410797d2052a082c09f1cbe26dc358809f022a077c03181050da607e44b2410590621c7c19c8701067618f400e846b00e201d44b28a9105fa0e6c49487c7095a2fec0748105020e042a0fdc33b12c107e641888290e3e27e454882df07361ff20efc11508d6027c038807500c601545e98677051628a461087c7096239241da84e9048616646ed86a91bd22c7c2d84115813e013408a41cd8d5a20ac5458ab506f1052e334861b0295045e03880750ce6166c62d8ef50472386c735822e809b06a408b849700aa027c026826f0dce13ac0a4c6ad10522c646a9882b15162ad44fc88310e3e26d447889610292126c5cd8a651c6d071e031870082971c14615814a835301544c341938d6a20c4414871f13f230b460440a1875602820a5c6690e0a1bfa09ac31f141d045e0318bd3050e19dc33c814b174a26da05ec0770a7e21242ba88390506373a03bc5e70b322f0a031c0630ac2158c6c5406380c601dc02a8051017a1c0c6e540bd80aa01442cf85630ac2157414583971b8e15d203bc063017a01da052c31b154101de08b80a500ed04a65978b0c80ef04d42ae899709d61b9c02a85370aba09bc031861900ee01343568829163223c409489f910562a2c55a81498052394c4da413589d61b9c02a85370aba09bc031861900ee01343568829163223c409488350e6220c438f84450936266c19d85c109e21a22094c8a112ca257424d849d075a1b5a08bc06300ee157402a80a5009a09bc29b89831316256c472886706761ad441489f916320b7416f81ef01ba037c11140bd8ce61c1448940a593761ac42ae899700c620a458c859f0ce614dc24d839b1455018e02a80630cd2029402887290e1217b461540a580c6029430d86690e0a1a6414082e2814b018c2b18561014a17942cc839705c50296031873b00c6029405e8117025204d416686d313a625446578938826b25ac4a08b5915420c6c5bc41298cd20a8c0fc80f9025208a41ee869a825319a444882910dea1a62052c55d00c6158c2b088591cd6029408b8055025204d417781490da6214a0a7c33d128d052601f855d00aa13842b1856114d6064c0a4805702aa2d6a09ac96b12c625645ac8b88825326444ad8989128a32bc496411786a60b8a052c5f107dd018e031811700aa08440528e5e822f015402885630ac2179c2cc83970e5502964db806300aa084405240638252157402a8117009a0d4c0e680631cae0abc354814f1989045e2ae8997136e26e409481170a6e23c409a414f82662b3209ac6ad10522c6424d849d10562a2c55a88310e3e04d44da41178252015429b898b0c7e29fc1d683ab0d5a2394433883110521c7c58c8116826b29941d587ee825326ec4db80630cee15742b1856102521e042cc813510b239ac35482b3108d04a603181290d5a20a458c85370cee126c1cd8ad31cd6158c2b0814f0b321aa415980d482ef288c4b0414f8da639f20a5c6d312c104d62cc8b730bd207ec5e18e6b1bd104a61a982af039a2b34099821480c7018c4dd41178fde1272031c063137104564ce86d312b902861d688aa80c726dc2ae899700c614dc05086ad11e220a458c88310e3e20ac5458ab5093612744da84db1415028602a85370d5a23c44148b1910621c7c2ae8867130602844c540a58c5e0292050c49b093a136c5044063814219dc031811513a6275c4aa896b063a18bc4e28b7303c207e449e833b072904560318677014215742b185610a6e090c2f48b730b3207840fc81fb17860bbc3588e6b00da20a44fc8b1919621aa41eb83d30132027416e811706763a32052c6d312c5018e05080a500c6395a052c353039a158c2b085e908c201b415b835c80c726e405080a500c503e62fb80f8814b14dc2ae86ad10522c641a986770ac61584052846100da29f414285e10736126c3c040a580aa14dc2ae85cd06a6073433b85f7022a1ab44148b1910562a2c3c0849d093611ec069839b014e04a409982b70149) (ReplayFast.packedGroup 6 0x1c3c35f80e301ce134c26c819281cf36841dc80e703fa2eaa0c9c5ed0b3228bc38780e30d7e2c8c04a8c4709c5039e13f8a7881c71664332801c819700743318076812b17b42cc82f70b3211b45c8404f897a119415287030e22013c36283731512025410980e3019614c428f86d901ce1a942cf85a10726124461e8ef7142a0edc2b787a51cdd039e25e84650d520e4c24880991bad032e071804f06e60a9438184bd0d8a1c4404a8213007a2a2414884651112309c67b82b901ce064c1db839300ae0164065888f013215bc03882a90452175c354419388ca12cc25681810529039e1c9805700b2032c00581dc81c7013c25e809508ca038c2cc838f01ce309c38d81d30396016c060877481cf31743a54095897a013c1b982a50e060254071838d050a039c61382a11001039e52e84650e961b640e981ab0b6a2c343ba86a501ce39bc5b5850081c7013c444889b0e95025625e804f15120dcc15287110e060a4423280e3111212445a08dd70a621d2c68d800b012a026477b8a150d520e6c5f285370b4a348c10040e3809e0dcc25e8a89054a0a4407180c514b60ec43818a150e220e6c0c9856f02fa0d6c1c482711a0e09841894271942a14dc0628a5b073608020c9c537018a0e243888703097a11946a182b90abe346c6678193040326f42548845101a1b3c4b48af512c9064e6268d0716aa2dac1af40e3897a013c544837301c6350c28f8d2f03022002071c04f06e612f454482a50522038c0c98533184e223c43285330dc5064e062838901c62df452e870300b6064c44780e7013a001c10086d916d60d620c9ca5d0e061c4425e84650eea032c24786d905c6064c4de42018e061c4404e8d95193a26f2071c0d30e061c4425e84650a6e060440080e90ade123c03a86d906be0f0c4de8c990951031625e82a30519013e15282910c02182c2fa8201009e1c0c25e846501c61d2c6138285018a02fc069805b0eea0b141388dae858b247c120427197c61bcc3d687ab0e3e211463785371aba0e6c2e08e2a81c71c0c38884bd08ca09c425984ad01a6038c0728537058a32fc6d742c5858a028c5a042c58ade1104166427180b21c0c25e846514ea35ac1388b41058a36bc179c6cb0d9a26aa171c2b506110b4664e822483271b3c0c942cd88ca0b166f68774844b328c4b642018bea0a9435c860b0e221c0c14884bd08ca0b14444828d16821d2c36c83291c961a941008a15096615a453a86251cdd080616288890e9617d425e860b051a0a9435c86d91c961a940e88465007a1a44194870305222c2c0388201044a372473742c58bea182c30082a385460a1215ccd430a3e3482142c4bd08ca0a12152c4bd08ca1e6c66386c3100618042fa82e7051a0a14151c4bd08ca0a54150c07303020eec6ae42959002123c29883928523181c3878cc6851b11942488dd7012a0a166bc8a14842721e45368bc9012a039c6a1856f087611241098da284e3135c234887084df18d430f4267960611da130c2b70a41097e6c789a4849715446c442438e2222120c4c36b06da0a540c4423988f6264a117c56b003615c2116c43d08921652113c1eb1485088e3f687b1067d085e3888b1683f714b442a41df8b3622fc0ef84470b9e1a0453a8f0e83bf166c312862714ea3a542f585b90342225c018846d1bd1071e2cd85b903ae073c618841d00b506a624487991a35064e294896082ff3714160417782ca34a20acc01b1cdd04be4c985ad138d049670289d8819f2a045d740cd84c21a6204dc415082e1f9a042c007001220e2031cebf18a5015633b86f88037220400d402d8bea2dfa00fc1590199006e02a801b00a21c0c00f85e70b322a1a00fc055003608440318051182619ac5f482428037006c4dd401d8b3217942ec401b8036007c0428063005a1cd400e402d991a390c61a401d8036007c042806300e611ac00e88f3024a1f1c25680d30136132452e8b0b005a092a04dc08500c611ac00f801b024a1f1c00e88f30136033c071806e824b11ac223843f061630d204dc3b70cea379200dc01f010a018c00e809b157e006c1868db481db0c7417d40cf80aa13a41fc409b803e018c51b8a04805b0ce44fd401f80c60074042846b01da026c067801f172a06a4016817f0f8e0eec092850d02f601540978ec5167e2ee2097c6b11056045e57185ba8137007c031808508d6007401680ed022e026c5564117819e021461a863d0736045a092c0e51b75045e53f89b4821b11744da40cf80c60074042801f005a11ac07680551bd619ac0bf8b950f8e143429183b507221bdc358882b1516261c4d98a1712e9007e0428063003a11ac076801f08d605fc0bd810d0f8d007e00e8085186a018c00f867d02ee11ac0768055145230843e384b11c7204bc09283b50baa00c42748193019e16c408b824283270ac45f640ed800e03b2016c46b13c608fc1978b4703260fec0164177810a11ac03183b302ee064e50e802c82ef018c00e8085186a007c33e8177026211ac610417790a2281c3e34085810a26ea0a4ca8b15c6293c23b40d18c92334a042c06303be034404286710f4d02164cb81df010a19ac06881770dce13ac0a4417780aa1ab4418871f0cd618f443388e51152256c4c585c1075a064a042c1a9010a13ac37380d102931ab441489f9029226d2042c1df0352)) (q (ReplayFast.packedGroup 6 0x1fac6318d8b0252076428c89f681370a0c003800910a200ac525834700ee2a6c0108c4f017a20d43988829108220c4411882b15161ee43da81110d8e050c42180d5175e14dc6c582a31b5237342a080cb0cb20034607809b04b6353a06ac009000e00ac52582830b3e00c431e80d482870a0c0158a4b0b3e001c00486e702850446141802b1496167c00380090dce044442181438ae6050c31e822082870a0c05e88291082002400386cf175e1b343f8853703ca1faa088c07715360a0c05e882b151600ac5258009000e1ee43da83830222196400686cd142e18d431b8d7e82230a0c065c02b058a292a015c07715360084627802b1b621ad441489f911fd02363838ac103f61b72015c02b1b1502162cd8d2c805700ac017c707110900ae00380090fe201dc54d80211dda313a010c021005e36c45608d8a80430024003802f1b62006c4778587005e36c40048007003600844218531080e14cc09b874b11de348c1544021805e36c40108d8b0a1a2b02010c007001200843f8802f1b62006c36a88ee804300845798d1300ee2a6c0468009000e27ac35880a7105620a45458b1908ee00ac3fd83830d8e0cb4169886915f6098a015cd1303aa0a62010c077153602340178db1003623bc23980cb0012001c01887b900561ed4010885110920aec36880850aea292c35689eb19de20ac41488350fce2d0c05a8ae313f21cc41ba886905ba06340f881ef139636a46e0853f0b3616cc2dc821d02a213146c5408d828601dc54d86b1106a1cc4065836b06da059c0178db1003623bc4f5813d030a20a44fc882b15c62a2c0538009000e00c43dc802b0f6a008442888490da20b7416f8275010a0234078857510d2292c08881ef05ca344c0c682e2828701dc54d86b1105227e44158a8b005e36c400d88ef13d6002400380cb00621ee43da80211092050c11386d105ba0b7c042816d011a15d452581f103de0b8e67e8431086a29fa131cda904c6362a113c31b005e36c41298d8b0e0e089a154c6d10109032e0178db10012001c19d87f101961c1c6c540cb910a362a017c0bd105227e442088310e3e362c0178a4b019616bc00480070d9e0aa2065c34700ee2a6c00480070f7200843228baf05be1b340b68a7f0b8610c424c81f10ea100be05e88291082032c0178283058b002400380310b3e0352110c6cd0fd637fc162402f8dce0d7c0178009000e18f42e4867f0d9e2ebc3f885370d9a08843f5402f8dce0024003802e8197002400380311092032c141c6cb0109098e00480070062214426084af096a23bc3668b2c844f14bc372420594be0e942e28bd0819717c41ce40bd80ee1ac454d407780ee36c46c58009000e1b3436787eb0eda1fc203bcd8b0506001c00d870b11de02f426784dd09b211c4434807705762b3c0658009000e210c36386d1010a06d43fd83831b3906d63008243117d032e40286d1010a166c36e86a90dc218aa03bcd8b017a136436384dd10d2002400384cf10860a0c6d4870b0196003401888491a2606d4627836700ee292a0dac2831b520364004800701960034015802d04c6292c3fd83a507062d7c63f87e90e3e1a1c58a40bd9b161c2c0048007017a1fcc0da8d1305ce1b0a0dac009000e00ac42882bb036a21a4175880302a106d61418da90d7e182c2fa86c7149603641d2849f0fd21fb438f87b1162a2edc16f40bd8012001c065800d017a292c1418da9053a362c38587b90f6a07ac10280d901ba037c4348b251a260b8c16e833906861bec37e863d0a6e0bdc57481b5044d0bde5f385c685c70a0c6d481eb0e161eb4562871f0412070429f88371b5a1b1a102c0bd149607ac0048007019600341418da9053a362c38582050e9a127429b82e10f5a1eac41187bf0dfa1be419c863d06de1a3c0c28d66840b07ac3d782e080ef15d403b8204817b0024003803101790ae6424857505ed0a0e14184c31b150a0e00480070062214425a82830aa6362a141c009000e36c43ba846b1571032e0048007006200ac06586c705c6362a065c2831b62032c3878b6515710a0e06583c10012001c141870905fa292c6d483a50dba350418d8d1305721fec18088691006313c5b881c112390c061e08b5f01b21fa43f6871f0f62385c5de82de85731c246a085f918221b0436d84cf09ae1d2c298861d05d9032e15c8009000e032c3fd83010bda292c3038c4f10860e0c1ed8da9074a37e43f883630326344a15cc3010bda014415c88ee86031c3c004800706020c0c47783091b620c2c1ed8da886170f0424b86d50fe2235c3f184e30d7d0c2655c83038012001c018801b00a203ac6668e6e8603362c0048007189e235c3f883011802344a180c009000e032c3fd82491085032e1e08009000e00c4065805111de1c3c36886db010a2b1c5fe42fd897a0bf2171c4d905c50bf6232877485ef18bc04242e38c0a3662166c529091d0b1600380091b621b3c3f8835f0d9a30fc3f542b98d9a36c2154c8d70fe10a961a382df0dde034c29b8a7f073612d2151c4c1076a12d2150c4ab03022f0a14ac6cd138d0a46366898084ff32042ef42718b1a1654114c1550321084e476801b121108062678d68826b0c8409a41dd8d9e257a0d5cb9d1379064e3878aaa81cf0c5c188817b00a5038e1a38d96812b02540e78cd6812b16642f68a2f012a) (q (ReplayFast.packedGroup 6 0xf7430382a9009218141ee80d5009217b4302803b018a0f740c989170daa24420c9c3670452257204bc019009218142f68607007624d44bb89bf1312246c0628367133100661ee870f04460f6c00c8031052230041e140198032088c1ed847300921814303870f11ae064c27180968033088c1ed8049049a235c0c9801f0a6e006451b8355061d0936111824d05210a5636e880f07390a461ee801f0a6e2c7410c424d84460f6c1ee870f147a0f5a111c0490c0a0f74148824d001a038c14a8223070601242f686070e1e0a8449f89cf07aa2492150c24d001a0f7a14ac24d04460f7402485ed0e1e2ecc6008c9b136a1d144cb422387ba00ec111424d8076012430385ed07ba09a4150803b0092181c2f683dd04d20a5417e80490c0e0e0c01d83c503d60d8c5df824c84d3269c49889a9136225240f58363177d040626b804900761c3c5d986c3003e14dc50a8a610202123c24885311ad5053e4cc8971125e266c4ae833f06c635044a3401f87ba00ec0a783db003e088e14a89a680ef09941348076803f01242f6814f07b6088c4e780490bda0f7400f42238446012430385ed029e0f6c302803b07c20a0c185812f04990f861ee80490c0e0d1c50686cd1261088e0a783db07ba0c04387803b0092181c2f68605029e0f6c11183db07ba0124303836312620f16366893e86c71eb438f8ac50f522b7c0f58b71038235941e285aa844725dc4a1892b12f226040e081eb177e32a43d4414f87ba0124302814f061603540a7803b0e1e088c36d85291365088e0a7830b009217b4303822312ba251c49784df1335088e0a7830b009217b41ee822307c22592111c0490c0e0f740a7830b04460e945b882a992621b54494422390221d345a2414f809217b43028607029e260c4b7892d13161c64612414f829e012430288d712ea012430285ed0c0e00ec1118b930fd21c7c52a42238e1e1b6c28680490c0a181c1c184770fba2c641118b4505520d8c497422380920e0c2f68607129e1d5449b414f87ba01242f686050c0e00ec3878223029e256c4ae89590e8a25920a7c3e3029e02f21f1c6d51309053e11183e10e8a053a1f0c6d51351088e49a89631726088c4df43df993a0f7602485ed0e1e0f665b2805087af00c41e1c30f0786196c10c430b8e1e0c2c36e43d580661f821e1c6fb03061be2187c007045e19a418742199a9a259c36a89aa82b7266c29d89a880931c3c36d86dd02b61afc10c805b1a0e09a435085810b6e134c1ec839d00360124666815884331c3c0ad80590a5a14c421086970572279c19b403b8e1e17e401d86c10db61b740ad826900b6108c2108c2f04321a5a01dc5f90e1e1a8435f86db0dba160401d815b0b6e016c1f2826b185d0efe26385f3076a34d4224826282ab164402b815516f509fe13f85d8877314bc57f43b79dc22ed4221871480c71c0c07584c30bfe018a1bdc37b07290ece648830c876321cc59a8714873b1b6c65c86dc872f1d2450642b185620e5a1bcc52f1581000e55586db0dba000c0ad81c685a7155c1bc414386ca356c261855300120b4c5778142872f0acc03543958b361b7436d815b00b609ac69d43918bea0dca1bdc6db1432108c04243798ab2001a1adc5a119690d5e2cd85b30b6a21cc44b834d8e2a110c31342b7856e01aa19ec65d0cbe001a194c30d06b90c5e157831686431a8c18ac627088618aa189c66d18d90c36236806a8617341c3878aba8613182c1fa89bc86070adc31c430192920bf6366895685ef26b436689d885230a444b9417b862e0c440bd835e85c710745f242dd8da22542169caef05a60d541a9800685a72bbc37e8d15058b159c00342b98422097a154c943168a251a150c6cd139d08ee267823b091e0306060806a8507273c49f833f12d909d61238d4684c712cc15084ac8477312c6d240c9819214ac247406f8cde001a036c46f00d701ac037806d000d08a636786d51346006c4ca422787e62592110c4671112309c3548cf7172e380428441fd845216320fdc19f03f9079606381d989a20b320d0c025004e0b820a8c0070aae2ca2031c8851ab6154c0318e43028738d42c84111958a2cac5d08c5f0799032e38586be8137166c36d85b30846213a01ac09b0e221b7418d8885167a1e8c54a879d13f202cc15d803512b2032c5bb8ab1055500d6388803481d7130c15540d5817a2562065c9f901de11cc01a8b7715621b0c17685f500a202f636a897281371c4426c834d01de0aec04bc2ed0d8501de314869d08ae101a033cac10c5214b420340319c861bec22486fc80431c4412f401d803a1bba00fc6cd1351003655587110e06003400f89bc801b00340058aab0e0603ac01080670f0a0f9c5d18cce803f1b344d2400d801a2bfa00ec6cd0c8a26b2006caab0e060abc19680210af200743a5823b0019007600e801e8057006c010c51f01d500760d0800d80de01b403580768013154c0314007800e0024018802b1496026c6d8800d0a7e166420c85e91b162b0438385290a5e14b467c86dc801b026c6d88009000e0074006803100560ae4525401d813636c40048007006200ac52588490042313c03b8a9b012e1984363801d0ff61acc4158a8b15c61c1405e8d130db635042868a17108502f63828bba8137026c29f802b14960a0c2cf80210012001c36786cd0fe2) (ReplayFast.packedGroup 6 0x1464397896b0352024437181cd1282305c201895b014a1f9c1ba8383084a11644ac41cd8576203c0fe41a99aae3272033c6dd00360de41328dd300cd01de00d865b0db614bc29680770db9029620b850d10be2374356882b15be02943ef85ab04ba1fdc3668197958225b2052c375070611d40cb80a51281065e4ac850d0db61c1c4b68d93193902960528d110d9a0c6c541896c814b1ac44158a8b15c605fc42f88dd12be006c28c8e6f0436258c10e80a50fee070c56d8a76814b1ac4415801b1cde2b8c28c821b12c608744b68a8b10be2374450847919de1f9c0a4837d0636073450181970dca01b40d483990149087620b83848437166c481812882ff02d40bf41fd8d9e02944ad41f78c8a0a92052cc9d0a321b3c397896b182e25043738e6f014a258c38989690d5e20ac57183270c6e2a2c42f88dd11421b3431a83230fee2e040a441a98d9e1abc41488410a6e07da052c5190b360292048c6cf0dce39bc64e84670a3e258437186db035207f42cd8129071e02440a1857b059907f628f86e306361b6c23381fd0a3e119c63982cd0af60e620fec0a7172e34442018c17128106a628f846714822d046ea84d10b1206a428241f792c2327428c8ac9068e1bbc4b08c9d0a3207dc4b440a582521b8c0d980a483ef0d1c13c41f585620b5a0f6c1d30a5d077e3ec81cf026d03962aa80e50545071e16986fc8363117c21c855114c106b64ff81ec833b125c0ce41a98a3e06a20b9c01b1075046e09b823a8187030c0b940838036020a061c11b00d901ae061806a824f049c035412d825a01aa05dc0bb00d502fe05f806a826704cc0354099813201aa09bc46900d5002e0058136822b143c08a41a58a7a14d20cecee7093a2d1440e41518e1606541aa835302a1065638586fd0df619cc169419383963c220c8c2b5056d0606260824a82eb30541bd41738a621d2c6f6823d0642101a0adc34712ad055626b82eb0329053e1df8aea8287055c13582cf066d04360a1848c8043008400d8e6f043604320a1c38f1a19045e4a886cb12ad04365b2821080ab1bf4576805501d30d5400340498e06018a010c21900421c0c0244063993e1b6a024c885013d00861798048803f091c19040098012132c010801f170e1e546d5401f8042007c2de80090996119400c89b912761c4403180e916c22762010c009099611ac08680211b5504362328685003e16f400484cb08d6097c38880e9110a0862074c6bf06f6184200fc0090996007c6d583910e2226d200fc46b003e006403182f700c603a449f86cf048624a2074c0e900c71c4407580190286018c30840e981d203ac388810d110a179c27a410d853a04344e381c1022e358444280e2822f0c6c18e86df12da21f4297410d868e1b3c584829d1ac222145ac40e98e2200642358949129e050c17e401f88d6097a004c01f001206aa00fc0eb003e15442aa800709860c3435386a3022e07d438886c3043a06c411a8bf6803f130c08680eb029e130c23686070e22007c25a817301d1053e07584c30bea043208bc4c3021b0bb45494101845a10f40fe409d813a03560ba8590813b16440aa8190803f0eec21c807304e1002600f809d0e06035426180090aa632b45a78e4309f5035604f846508d61c0c14a409d813a159450f409d943e0c3435386a30946159c00387030df61afc3618c95043a0bb2042c6710ce6001a00fc703003e0bb436184a3003e0bb436184c30d82179c5f883f71409007e18685f5094a27ba001c01f0032166c06285e7013a0144001837b0e061adc388810101aa0c3423680851d2a336c44b83210c4e101c3408057083a01c4147813706560942042c30d010a2a8c47d8ac7048104062cd8a751aea189206ac4ad096606042b48c8f0add000e04e80c50032003400187030d721adc0ef84a7061a2c0425684b3056621d204ec0c50bce006425e84650f762c04381809d11120a34465800d038d02762f3859b050a02742c981ad01d218ac31380710349031600f8b0d012e12f423286c516020b240d1819d04c2350c1ab40978b3616cc58688bf1d2a003469540498fca26c200fc601003e025c0278051009222fc10c4049803e013c02480511939025e30080eb013d012631187030611007e2cc801f06062894035403b83ee298a00fc5990c020dcc075804f003201242ef8cb308c627bc0f0830d077e22fc0a5801f096e01ac6f18d9f022e00ea024c601076a013c07588bf1d5100ee3d48bbf1379007e6ec886c80330f74024860500320c2c06a80190092181c01d8605007e025c08084e5003e14dc2f6830b018a0f74387814f021a2c5431e8c13044a14ec134410d90261ec400c80490c0e17b4185870f14ce043200cc0c5012e006402486050c0e00ec387898912de24b40ad898307b62ecc4c9894506c6300a0adc3a51bf2256c46b8986818b006402485ed13160c2c302803b012e181c01f810109ca03141264101812e119408040c5803201242f6898b012e0f743028607007e00ec272815b003d025e04b80c50e1e3502062c097001a00641ee8222812f00641ee80490c0a17b4303803b012e0314185896f130a24b44c5891507da231c019820b04ae0f6c3668a3e818b00641ee80490c0a17b401d81931316031400f815b049b0a444e7419380320f740c98223930a1b544ad41938092))))) (q (q (q (ReplayFast.packedGroup 6 0x46c08480208237072c0e9811a826b26f43108515099e169c0108cf71be62a8c0b941098b36315a05ec2310179040e1a8800682032a3c37140998b46040204bc4670d52068c04c8d4280cf01b409985091c1e019a01bc5ff012e00dc01080ed8b362c3444b85b3017b0d343154037806e025e05e800080cb166c58688730b661c541c580750afa0402004c5e7012d00064de800100322762000c0210002271c38887bb02e9000634280210c32040c4c0893f007e222c466871104861b7410b81290636255c14e81c1114e1e843ce8ae314422b144fc87b30f7a05040328209124a137400480e313462dd40f181e706d2034c06e81850226280c00081570ee21e5c19b88db04a604ec11980ec82071c4410d824307b20892080c6270c56110c20340d780623294002871100c5032e2ef81a704fd032618880e702f60a2c2ed40bd801a095a058c9ad0c8226aa051c68d139d019e0338b6b0a0a1424220800680cf04c451840338e960ccc01940598b3a01aa02ac493071e305a019c74b03ae07d43a5848b027201aa015c059120d000e493800312aa00ac4a78033000600ac4938955129e1acc41489f9067e2504017894a8067056c554402b806600ac4878067128e2ddc4a082fd12961c1c02a409d85a60932033c02b00ce252c3838bf105b9019e17e802a8067000c55389548057000c4aa894900562a9c487801b030e255a015c9470006255449389490036255c015815b121e019c04e859f17da00cc4a184c1129500ce31e88d910b6227401986b5106220a441a8ac5165627e43988bbf0e86035c05881e10bc60e6c1e783cd032210b4206894113d204d40c4409d9292006c08b40679292251c00d811708d6006c4ab859f1db21de2001c2ed00ce000a01bc037042204a2033c0a3128a0274033895712961b3426781cd129220bc4a988af1c11028e239809d12ae1b344a4821104ad0276018894a80cf17cc36284d91295000e17680670006250c519894a8007019c4a7890f124e0d9c4a3894b098602740cb895719fe000a033c0a300a225244a5806705f9028e493894f05da028c26986c50d8618144a98d850e06255a051c92705da02f44a7890f12860d9c4a384bd051a1b1436186110e12028c18040bd929e07ac487889f128600cc1b38947156e0a142fc80d312a6020e5d084510f0d00ae373815b1552253c48786cd0d9e045c4a489410b3e1ac4414884113f21bbc50d8537128e11ac4f18bb5047e0cbc0c880e68007008405e859f0d9a1b3c4a48129029e020c0158003044102f6373815b124e253c1cb8c7480af1c4423280090986015c5b184b30aaa02f4400823a80af331c02b8465098635b202bc4c3198e00240648b271ad6015c20f8d588193130c66380c908ca002414688cb0b96151a064c4650012130c3888cc70d86032417385270c2202f42e581a8817b11942618b630966155440083930921002600484c30e222c92004c4c300121c4436180bd0196090c12b40cb8e2236fc01889c71302255c49f89930486092409440bd8e22130c54c85290212165c0d8888880e7167c76c400981d61c442f384c3001201cc25884b30aa20eea039c4c30d86040c1218031098604a46a88ca480630084033870b017a032c2ff819702a206542cd80311cba01ca04ec067017a032c2ff870b032e00840a881950b36390c72e82d301390356324865480cf067403380bd0e16040433086770cea071c039c2d3000e01cc06a410180ce02f438580cb03fe1bf414781010cce1a4c56c800682031c2c05e819d00ce056404e8073020107fe16980670ce600820cec19d017a1c2c00d829f1956097c10b824302520be436a89a9126220244a4406780421c2c03341b58df61be41a982d2833b006c4d380210daa054400240bd817a2fd401040bd848604a42618229017a133c26c870b004206d40ba40bd848604a426c84dd017a25dc4df82ad123502f626e84d9048602f400d826104322c7429b819c817b090c26784d909ba1c2c05e897913160e0c0ff87a9044d07fe4c58a8b04cd02f600d84dd09b2133c121812917e61c2c130819d0a6e02f456f8af70daa1be44768973130a18f40ff40bd848604a400d870b09ba1364130819d0a6e202c05e8487162909863f687b1048604a426e801b0daa2ddc48b41c78e1634540e3405580aa184c169425f89b2182c06542578d9e04a2126c0e90df9092e2b282c484831c3461c82d30df1012e0b6878d0096151211dc527184d08d6259822d8d46279418642238ca629ca10dc71106c907f626e82aa839b133c0de40c9899e119444480c91ab206c620f81b0818b031465a414f8be611ac0a741a985621aa2088c0330b322b140888cbb00c9065e2fc8a5282b31c2c47e4129800a2582052c60918650016002803582b20862002c0a512da1c1c03b8c1512d22504002896b0db62fd4033852d0a52259431e839512b6258c01a8a45122224a426e8daa800b02944b68707003604a4297852d000a258c2cd86dd00ce09943388a8c800b04a4294895b014a25b4383807712d230544a0885f11ba2284357882b106220d4571871f0e620c9c36e8067063618f433586730ce22a846888965185206ec05785c1000a057c13787470752280a094c197014b327428c872f12d606a404886e3039a250405289630b360d0409440a5993a) (ReplayFast.packedGroup 6 0x7e00f830c80e301d4038822e80bf017c40b417b85ca0b62035c06b091d04e624a84910e9604e409b400d8d4e00320bac5290dc5044e214811282e7050c2dc415989aa12520aac5a30c5505464ed8b5d139d03a64128d5b0ce619c4074414f885212c20a4cc41010617020a0c9a9168a25ca09dc6cd000100b603f802c826b01ec01640d5838a16aa025c8eb02f50026004804a8033006400480d4825b002413741278012081208dc00900321f12088c01900123702050c0090141042600c800903f101e600c800900f103fe0048019029103f600481ac81f7002466440ed801227c2075c01900120e8a066c0090fed027600c800917a9025e00480190ea1025600c8009036d020e0048ae88103006438e407f8032280a03ec019001227a203dc00900321d1a037c01900121c9a032c01900121d02030c0090e49017e004872c808f0024023405d80121cfa02bc009141d00b60048b5080530ecc5eb4027862601ba012c5510aaa001a00cc01900bd008e1da85f7045a27ca00cc8b500ba22f400c821b1149006600c805700ba22f4014889502aa22640138023004a020a014c061119a015c01688ad0046009401480650a7622c445a862104020dd405383cd0faa1d3c07d4065805200b445680270941018601888b480af00b44568023005222a402b80611171015e02e88bd00ae22542f381fd1169015e01688ad1152017445e80651172179c02b889d012a052c462889902221fa46a940578046009405980fb00ae1d82032c02d115a22a4011802900c30e0c1e687cd00af2c646a9402d80ba22f401380230052018445c806519da2294016889900ae22a41c183cd0faa1e445d088b5118a130c0de405780ba22f40328ced00c212f45738057116900b603d889500ba22f403280270046009401685f5113a331c11b88a880f7017445e806500c222e40138023004a132c5d9889d00fa01ec44c407d8bea1b2203dc1c10415019638888b480c3017445e85e701d622d202ec05d13fd016602c85b880bf232455381a080bb204c3d881a08033006446240518bd216641da8aeb0bbe0fc44ef819f087a0c34131404f8bde29e41408abc808b091c096404184963772004c041120a0114476800901fe2d92022c041120a1b34032400991e20104482800900a223b401886cd1211002600488d50082241402285f5023623c2022c04500122354020890500fe01ec03e82e705d62364468834706de1efc3b187ab030e23a402787b711c9011602080651209010e0198493071e21540fa404191e20424040871300c2017c02e80450082010c04b88dd00ee1b4c39140978e1a090461c86670139020648088f100fe020404b86ad06760d1c41888dd1212208c383868f0c7a06d2062c0590925025e3578ad718c1022e093805a801b234c0e481368013002448286ad10622b14006400980120196484803111e1002602e805f00860184020804500122b7400c89010c8a1ccc6b1400d80ba017c0218061008201140048add00fe01ec5c54009801a24140048020801b010c030804500be010402e80090e461ab441a873118c20d1c36882128013022c47a859f01fa16cc1ba820300122414006803715fe143401987e711c900de5868037163616cc439806508363a543a58c16806f318c1a0400d840603f404588f50012026c2cf85b3161a2364076889709d6006c313862b0426196420d8af90e2e237428c819105fe30fa004c09b161a167c381800d01da031404b8037001100362cf85b3161a003455783b0818b2c342cf88970c4e19bc0fd859f0b66177c1e980c4811704d4482808b042e23c2045c0fd019a24042d3859f040623640458789158a1e2c57187c11042229c5728d6311ba0c6c31e8bb50dc61764312873905c504d6066890101fa167c03f807b0d5e20c44118ac51ac6213410640cd81fa080c00c8905019a1c14084c90900fe01f435788350e620d1c1b740cd8b3e19643138699019a09f415340fd826a2414021804500ba017c03080410212156c10180fd11b2022c3c48ae3114e237412188f081fb04d448285f311c2010c022805d00be018402081090ab601fc03d80fd03c208343c787d31ae60e0c4728d4101ff1c4447840fd826a24142f988e10bda24042cf807b010203f43c7878b0fa620841e7839b0bc618f46b140fd826a24142f98043008a017402f8061008204242ad807f00f6083467880fd056206cc07f82d681fb17cc470831b01fa1a9c15782cb11ba04ec6b983750706239424886b71a8104ee18d87d50e6234f207ec5f3036601fc03d807d01fe0b5417486b911a204ec3ea874f0e6203f416d8368827723846b983831a82239207fc8e101fe16a46b940ff814e01ec03e87cf0faa2a2c3a780ff11a2031c5b788e4826b1ab44188ac50212080c0458cf1036604d415882d706361abc56b8ae4826b029c678807b0212080c0458043008a017402f80610082156c03e86b3105620cc545876501fe234406381e911c904262f385e911c224142cf807b01021acc4188ac5165633c466583d081af016c625882c8003000418480d7000218044de87110136008206bc0d7132626f4000812f02120b9c1758957124a366c18e824312d9042600081090bea26f408dc7110d81042606b8051137a090c11240d78212035c4de4109826a271c00089bd0a2a)) (q (ReplayFast.packedGroup 6 0x20d4398882913f22104418871f10562b8c04184970d0a0d1c0c6832705be002449880951352019410a801d098205b44b98223012d025603a89af014a021c4a4801912be020c026886f004625cc02789a7144a0644194404f87061f9c20b80cc801301340418075135e021c4a489b1068e022c357882913f20b7c0698d8513520a8c0c48bbf03c2080c00c895f1082125c342888500122ec431e804f02c2185c0c882470651021e03a89af0116021c49886af10621c7c0a58095135202ac0d089b0815702ac0a5c075135e021c498808b0d5e20d4398895f05a2228c07bc31b1505025604a8189136202ae1968a82812b020c0438931092e01d44d7804d0b3e03a44428b31136200241868bb1048e2faa043c08b010e26a404689b100ca0b4460a858315fd023e11f852e811307441dc408780ea26bc0528083009a008c4b9814b134e0e0c547816e8107020c4a48089134e02344d880870816215403a89af014a1b2c0a089aa8113021c31a808a810f01d44d780a5132a022c04386ad106a1cc44148b1910622b144158a8b134e020c047886f1b9a05e4286852f0fce11e4129837d00ae01743b9875902d624c414e836f011202ac07b8095041d05ae4158a8b014a26542868479014e020c4a4852f0a5a20a44fc816b03a20d844678b7512bd05e6041894902df2b0457f82d082d7143429784790666029c0bd40878106252404689b1011e01d44d780a5132a022c43786b1105620a441a8a8b10821cc40a386cb1b9a26ac2cd808701d60dac18d81418dc6143429787e706ea066a043c45505a218f457f8bb50a5d020e03a89af014a023c04589950d6220ac54588350e62373441489f9108220c4411801912be0b7c0dc8a1b010e102c6e88d070106236c3b886dd0e0e26c40a3807b052e1934347408380ea26bc045801912be021c2058d070d6220d4398808f06de0a74498808313621b2c4d581410dc6166c0bc852e828318d44d34087814a01d44d7808b132a1ac44158ae3106a1cc4047818d105227e450d81b915163734420886f00ae1dcc0c5836f01d6051c043412382d605bc24e408f811e1c1c1a389b0811f1b7436d852f065e0ccc04740f18fbe02d40ca40cf95c60c9c5458adf043a02c4067847901fe0c9407d40cf88ea09cc06640b18fce16ac0e180cc814b26140528ac3136102964c28529016202944a440b180ea26bc1a3808b0162269c35789850a5221bc00c863712be1b8c05ec82913f20b7c41a873110562b8c18d8d0706da0b040d8840b01e204f40d640b180ea26bc4c280b112920064357895f10562b8c36585291356166c371831b1a0e0afc1c789e08163261429480a595fe3272045c9ad11ae257c00c812280cb01d44d786ad105227e442083470c8a2ec453f82df03ee12644ca404f8c7a342c058404d809a26c403288d71939013603a89af0d6220a458c808b132a013c032870d009a14dc55e8140809f019438682d308b602940278931135207ac0db882913f2288c0c1406580ca021e4d880838e0e02f2032c9ad0a6e01d44d78065135219145d8406581162654041853700ca1a8c03a89af0d6228b4414839b13f2301c2f14065935a01d44d7808b132a14dc0db882b105220d454588410e621b2c4d580cf130a2e7c1a3834f175e021c06f81471b9a01943bb818b15a9033e367895f010632440458995110a15ec1a382cd010e02fc48b408b8116033c4a480190307235c4af40cf9802022e2a989b103ba154c4d88347004a020c29b81b7105221045d78161048a02c2026c0830a6e01d44d7833901160a1c02680cf136229c40b0cbaf003a02c45d289a8819f1bd405e404d81160a0404180cf0dea01341038972809b01d44d780830116033c37a8553132a01344d38353050214dc1e086b310522c6434c8161126217c40a0416192be20ac57188a7024730044a4404d86a6257c1458281009a26a40918973074a37e449885fd0d31048e22d85fb0d3d033e46b83588117060c169835e8107020c04589b1017b0234442808f929200644af408b83ba2214041c6f1136218f429b80cf036d0116122823f008a001c200808a80fb03740414077868a01f200cc33b036e20ac5718b5303660c7416088350e6220c438f875300ee0bd41b6836b1a6624c414b86d3006a06f44d3859b161a336c2f58603135225cc00c80bd05f5006609e8161011e048c3b7876b00ca006453941bd827a0c7443781bd04aa0bec0b0808f02461da409641bd90de1e0c0964077935a0bd44af86cf134a26c43898077006906de03a8ca6836b037c16f816f173d030615a8d4880d704dc246848f0712030402d4067826e01aa02cc51f0322019a021c1df0086122402c41b1906a1cc441489f9068a05dc1b6416586d605941b841ad80ae39620d4cd070dc607b4586413b827601d2023c453008e1f6a0d3c34300f500b605780b50059068e3438bc082f30edc72a41718272029c35184830b721b8c0d9831b0f850266298874b0a3e08f404c41678d46123a08cc17102f20462004c9b1068e01d44d78713135a0a743578831105220d441189f90e620dbc0b380090c9a192c04b4009853a0d1c09f8c0f05be096c208842b001106863228ba6833f00041218c9c833b192c03e419780f604b20cac5a9058501d603a87111349062636589aa80eb2694018888505a1) (ReplayFast.packedGroup 6 0x340048001001e004404c400f8126022c2668529030e1ea457186cd01fe0b34053800f02520b02004c003099a00342948009153200cc053800f0d9a255c726896c8013000c266800d0a521ac441489f90012255c0ef800f01ea123a004c6b110521b34004400f8dc6055c19788df009900264fc800f00061334294800d01fe0b3468d8009033605bc0c980070086010401ec19116d5003e00184cd001a015429480ff091a0b3468d81c2800714a45648003001e0002008c6cd0065003e00685290d9a1b8c0208256800714a4033806f001e119454c84b9091a000c371859b071e055c02d82650c560c540d0400388ca1234053803d001a0304371831b02ae237c1c98cd5101e01cc041822b1a22000a007c067001a14a4358882b105220cc57189f916321d9400886e306361b344ab89251302268c1de80a901b204741708d8100ee003c040406f80aa019e00680330d6220a44fc81750082010e04881de808314a468381eb10ad00ce07f85291532062468d819a8033015c03b400d801a02340c2400d82b22154298803300322d9c0068333065a07946a080d501ee14c407f8161033e0024038817d067a06ba006c15910aa14c400c803316ce010c063804106660cb418d84d1001a072c0338495159233dc037819502aa28041ad80911a39047635a882916321b344c089a3074214e424d4033806604740c2cd8f0035047604680338066047436689bc823b00cc0f28d4101aa056442a832d0a620c6c00c80ff02c2067c004817d023a06141188b82806705640f281c510aa14c4196801900661ad441489f90d9a077a0e2c8550a620cb407f8161038a072a0f2c159065a00d20b9c0ff02e6123a0efc92512da2ddc4d141cb8a6207a46a041c38012333c0cd41958d9a36ba0b9c0ff038a070c24641598dc614a46c7819481ef1b340fa40558d9a1f92021c0c702b1010642a832d03be0e3c0208173092500666a080f70e0e000429480190dc60ccc19a8055005b1b3407f4019818a350407b8707000214a400c802d0dc60cb442a86cd01fe05840e2403388ca12e42b68066805b1c1c00085290d9a03fc16684930af633dc0cf400d801a079200cc033018a1b8c0168019065a050c0218066830b0cf43144159871205620b2c6d101fd03d6266852901871b8c07f831b0186029c24a83891a0e07d2061cd11000101ae000806b130213341c6817080d7275406186e30636000435788350e6220a458c8831165604dc47380ff00d60f2c1e6849b093e113429b80f506da0dc414e893f0396120407140f5830a03d46f8858e80d7000435788350e6220c456289d507360e941d089cf1b6624fc14e8cb702ca07c41e38ba1041e07840d9806b03eb1b544b641f180021abc41888230d1e09ec368811a83df24fc44b8beb181d047e34286190c86047c3178c0f138e075c49f41eb81fe07a468d80090336106c6ea41e981fe123c249857b0836067a0f3c5290dc6031418d8d1081732fe405c4077868601da0f1c0610fe907760b7819e83af16645ec41d39e1e2a8c003806d0326067a0bcc16f14222a8c0bc419d8c9a06720aec62502c2016a05dc12b04ea02ec0ae417982f201b40b7818d033d074605189d8838f05ec0e341838266066a0a2c145019905e60bc818300b5073e0bd8afe839b2bfc0e4c50d0a5e14b40eb821e82530c7409441c780da067a0a7c30d029d02ce05981e9175107160cf88b70011070e6678c79180a066a0dec5a11db103160de80010d9603120dec01b0da203120dbc5b30b72180c44b41ad88221a3a016c1df0059002e275800a834313ac20340098a1200220cfc5030011066e2828008826704cc004412b82560022098c1310011065628f80088327153c004418d8a9600220c4c5490011060e28d800882f7146400441798a2e00220b7c405001105ae1ff800882c3100c004406d80da0022088c46b001103fe233800881af03fc6794055899a035a016c03300a9004e009802c802f005c08840378b3600da013c59f004d05462ce8192808b091c02240c3818604da01dc5a10075052e59b80e88293141c004402180420542082c021020904ee0108d30826b00842ee411f80423a7207bc021137503a6010888681ab008438b40c58042274a060c02105e102b601082ee815700844eb40a5804225fa04cc021134102560108990812700844aa408b8042248a043c0210c29021601089cc81070084306407d80422712037c0210c2d012656f81f103de012403e83ad075601bc03d87c90fb61df42298259025a035408f8387015a024a024c0d1029100c6053847e8037006c0044021804204a435586cf0002006c00480210daa04a2010c021010601240188211033d020e02482b880b308fc0c883108093012402c813a80eb0214029405988ce247c02c406b8b460302032c0eb06e231141928134800300044ed404d8e9601aa020c6a300660e3c06240098012269200cc099039e305c1c78cda8013021c4a4801912be002402680750cf2020c0328917098a010418687071ab62bb450e407580ea26bc0458087129200644af800901061abc41489f90d0a01340328917098a03a46ad88251cc20ce41fe8bc480cb021c4a48075135e002405286af10562b8c07b8b3c809f1abc4158ae3064d007631b804e801326c403a89af0116029404389490d5e))) (q (q (ReplayFast.packedGroup 6 0x2c6409185bd10622b14411861906ea336c0eb81b3127e047414e8209041e09dc1e4811b0d1d010e00189930d5e20d43988043117e25b42f5893f196e34cc18d814112ad010e4d180031326260435788350e6220c4562882310562a2c4458067022a018c3f387df0a1a1b8c18d8a6906d6047402180ea80c7166c001899306ea336c0eb81b3127e0a7465b820f06360f2437181c903dd00660bd803302c2305a00ac005003225b400189c71326276400a8980803b047407540158daa1abc4158a8b002900660018005025e271c4c989d9130200c400c80770b7a018c00e800313262a7428687df020e125c357882913f2222c57f8343068a255c096824f015e1d743bd80e117120b840cc81c103e500760318003025e271c4c989810d5e20d43988829163220ac545888b134608e454e87df0246143400e8ca115fe255c31b8b57023a018407587771712062c15e837080c7000c09789c7130201c40314077938e27644c086af10621c7c4e785c10b8618dc31a8b89073e06cc0cc8107014e004c14c895680e3000c4c98a9d0a1a1f7c08384970d5e20a44fc888b17f22bfc4ab82df025a093c3ae80e117120af40d84063800604bc4e3899313021abc4158a8b1116268c11c8a9d0fbe143400e8ca115fe255c31b8b5700c21ddc5c482bd14d2010c0c54019800604bc4e3899313021abc4188b2b111610cc03186370c6a1f7c00c40639302000c09780031326271c3578831165610cc41489f900c601c44e78c51034501c631e80031326222c30c85bd0b3e00a44ab804f025a1d0c40d865680c7271c4c986af10622cac4d187df00c6273c1d281a280c71abc4188b2b086620a458c89f90c3216f400e805b834a1d0c08d401d91160072002c3470009003e337866d001e064c003400580620014022c06b00dd0016018805b000a1abc41888290e3e210436786ef12c61b3429b817b005a011408740058062018c02d807100ee1ab441488410d9e1bbc36680050a6e05ec022c1110066066c0b080450266341c0c880e7192101de356882b106220a441a8a8b1046210439886cd043a00544318971028e11546e6807381d618dc023c0470d1d005610e8383142e2e243ef85130c6e00540f1407180e229c400189ed0dde1b3429b817b022200cc0cd81dd02c2011409881331a0e06441888e65000d01c6001896f13061abc41888290e3e210458a89ed0dde1b344c58537005b05ec2cf800f176a00b2007c66f0cda001c098800f0291016e018805b00db0194037405b800600c4031805b00d901be367800480b7000c02d807100de3c32038c0731d1d01be35688350e6220ac545819d100e0e0c3c987e70d9a373410e851280b71ab441489f90c8a18f403789bf1332167c3668bb502f60574198818700b6246a037c6ad10562a2c038806f00e625c2037c6cd0706052c037847680e7150c06f8b9e80e31ab441a873110562a2c326864b00f6052c6e6812c80db19144c5863d0d9a27b42cf8bb5005a064c0c6810280b7063c05d402d82f601b40b08d0700b600b4095827480c7321465e806280df08745c487df04ba0332031c063006101b631681c680c7000c031806b8d9a019e2cd817902f601540e981611a0d018e30c806280cb1b340bd800f0065018e4be898f13860e0c35888350e6220ac5458dcd0fce270c4be88831712105c0b480fa806300c401a405582f61b8a026ccc312ad010e29e8163173d00c601880c4808328941944033831205ec088819e806300c4001803313aa010c4e086cd0081010e0018033131a04944bd89d510fe010c4a8804f0d9a0072021c00300662634085897a806700c400180330da201060c4817b02221b8c0cf819b1a0e0c141838e95026205ac1ae8007005a16740a880870b6500ce092862f09dd00c60628033000600c44ab89d50da227544ec86b11062208c59580411346264c44586b1106a1cc441489f9009e06d4318863300ca015c06687731686062a020c9a313020e8422783cb06ea047a018c6cd0062340c37986ad10621c7c365897b162a2722018c0310b32000c356882b15c600cc0bd81170d9621fc4c6804f0dc60c6c6838aa1081606cc2dc85b506ea17ac3f3893918320332019c0c50062000c35680331056264c54581cc80671ab4018882b1516000c0e68af08063000c01880c50d5a20ac5718e0b1b5e1b343658a6f138225ec4e8898d064e0072018c00315fe14340bd813b0d9a04ba016c06d0305003631e8b148007000c0c28003137a003412b4011896206f4214400f82c23432006c09f000714a4560800280131b5400240038a522b2400780090006134400685290022255c061852900620762004c5850012003e0018001018a003c12b40098006134400685290012186401686e3063600cc4ab89d91a22029c247813906ea01aa019c52900061344004802d01221b8c006810d1a0e03fc09b88e7071e324431e817112ae14ec5d8402d8012000c077800d08e61abc414883513f21cc40088957005a038c4b682df063a1f2c688813d11b61d5c05c402d89a214a4371831b1a22029c247849502ce04dc67b8c0a802300240018091001f14a403186e31a0e1b340b081e9154602fa004c00309a214a4004800f006a27540b2810c801f00b408686cd02e500266d7800d00061b3407f81d9014e079c70540038006) (ReplayFast.packedGroup 6 0x52009c6af10621c7c2e08c4110562b8c54583a90c6a004c19140318006264c545832d01120a6405382c70dc5009e00789c7000a007c00686af10621c7c0148019139e034444588350e6220a44fc882b15c618f43238027032e0d140bb8ad4804f000c4c984c1064e255c6488aff065a3054186852f0aee12c411f814f14ba0c5a00cc00f138e000c4c98005003e00343578831158a20ac5718a8b00520ed42cf80190046255c49f81c1191207842f1802701ca02cc492402993b20046037800f801a019400f400d801e00340008003138e27644d189930d5a20d43988829163227e44158a8b002206fc31b863512da222c0718dcd16ee037402b805d0ee61d6436a88db019a1f2c05b8478802300344e3800f0022000400189d91346264c35688350e6220a44fc8831104620ac54580050782000444580e31b9a06d431a80728023000400189d91346264c35688350e6220a458c89f910562a2c034801080431b540bd86888023000444580e31b9a06d43a18196801f000c002801f001a27644e380110002268c4c986ad10522c644fc88310e3e208c4158ae31516222c1e0800f139e00842e08c2d01a2310453280a10c6e08740da810900f205fc024400f85ea000400189d913261ab44148b191062208c415876715c62a2c56f888b000a0f042cf800f034a328401480730a7206fc516812d01ba10bc1d3801d0ed201fc4ab812103760e046b784ec8053003c2cf80031326144423c801d016a255a008c0011346264c35688350e6220a458c882b00d22c644fc8ae3151600044458011139e19240da807b025a05fc6e6895706722bfc1578c550a5d004630c85bd00b6003a006c06f005203a404c803b001a00c442287ab101a004401980848023004400f40318126000c04a807d0156007c00286cd001e02140188541075a2f32018c0e90d9a003c04283c1007e1ea44058030807f11543668a8b15c618dc1938197052e00f4410880d185a18d40668a3501f900f60d68046807700a4055801f0c8a00440424029803e186401d800d005221dc4a686b110562a2c571817f005a017c192825d154100b620a840e8053003401d802d0052007c357882b106220a441a8ae310461c7c42089f90e6200f443589470d9a0c9c007899b0b8200fc2188bb0807f00fc1a58be10ddd00fe01f83490a8a1fe4096403f812e2ec201ec84115c62a2c3668455043a003c001814b000a0f0401e894f192601cc0ad8dcc807b0c9c0398541176100ee016801f0006219c4c186af106220a438f89f90d9a003c4c58033992600c661680ec805b00a400f80050c8a00340168031002226fa018c64b0c8a0f04357882b106a2b7c54587310d9a1ba4375800f133621ec67f8dcd0c6e28b410e80b100ba0df41d7402d800600444c54029803e18640018883131e270c00689530d6220ac36680ce803f007c01a4023876a1304011803b0bee1554012823501f2064453d828900a60c6200fcdaf003e000c7058e191c0a393c06286b110562a2c55a8ae30c6e18d407886cd02f603345c080d6803f06540e7401d855e0cb457f808f0095005629786e2800b00c400a8005008a000200ac015000a000403680308033167c157832d17ae00a4186824701cd00560018005012a029404c807d020a02ac00080e9002a021432286cd162a202c31b8635151611dc0a2847a802b0014000803100de0046366800f8b3e05ec016800f032606345da815d000e0cc4095803c801b1b340e740058062000c00289930d5e20ac5718015001a006400e81010022038c18d8993065a255c1278925003e30ec66d401f898a166c74a86251e1e19ec5518429004a111c25a40118672038c001899302020d44196802512ae093c49284c500221a9c186801f00820cac00380ad007e046200ec00d006200542cd800513b226043578831158a208c4158ae306ea336c2d981b3003a021c72a81d50a5e23dc4ab401d8366166c1ba85b30bd624fc14e820f079207bc158860f065100660068031002a000c002899313b2260400e8101008625b436a859b000605ec0888033031200640cd8e95029a0942021c00313261abc41a873102020c6c41489f91116019c3ef832d022a255c127836b06da0a6c030877711b60b7a00ec031002a166c00289d913020dd466d85b30366007404381d51caa255c2978682803b0dd4001899306fe169c35788350e6220c4562882310562a2c445861900c6075c4b6893f053a32dc09f831f00bd003600a8003000a264c4ec89810d5e20d43988829163220c4595882b1516222c01889a30086273c5a28bd1074a05b46aa800d003a08e43f387df07960f34079850d089e1b8c075831b00ed00760068003000a264c4d1898113b21abc4148b190062005402189cf10621c7c445837701c6049c033400d800a268c00189d913021abc4188031002a010c4e7859b0e3e007474a800d0c49007600289a30006264c4ec89810d5e20ac5458831165600c400a8043139e0e946aa882916322f445a2816d0b3620d43988ae31116336c2d981b3010e075472a89570a5e013c5a986e312da0c6c033801d06d5010e02180e31346000c4c989810d5e20a458c8043024620d4398882b1516222c033811500e21f9c3ef850d0dc62bfc18d895716ae0474075807786e2062c0d3877080e3268c4c086af1052)) (q (ReplayFast.packedGroup 4 0x32c06440138b36180c60e81a8801f003c000c00100de0004003806b0189003e0038005001e004c00b86b1105620a457189f9003217a43018282803325b401b804d1619005e0378013800e003c2cd86190b4e00141e0800300ce00740088013139e264c4ec89a30d5a20ac41888291516208c4fc8b19036a085452f807b0fae205400a863d005a18ec2298258802b166c5da86270a5e310c0db4013801e01ac0034011800e166c00e80050bd232c4586838b1a0e06a40c888970095003e01a8011111627544ec89a30d6220c4414871f13f22c6400780a3139e2a442e18a650ca2028436881b900f1003e00889d50da2003a008c00300221bcc71586ad106220a438f884113f2340c637814b185a1504376809c80231b34007c007000a01542e88cb0800f001c0088000801b04440c484ac800f001c007896d000a007c00686af105227e4418871f09822dd451180d303c2005400989cf0b820e6c25a86d50311004e15180130cde009200ac6af000e003c4b680e3106a1cc4010802880270ed423e400f80de001e00789c70032273c00f800d0006264c44580050d5e20a44fc88310e3e208c4158ae315be00a41e080d1004e2e9c6208637127e00c44ab8327002600f40cb829302be0d1416f80bd01a6036c0c08017000e16ac12281b304da) (q (ReplayFast.packedGroup 3 0x1bc4e78aa9127d000e009800b000a001c00780110b361304001860316760064586809b0636203c36c81430366076c0a98015026a2a8468040158072044a009c005000e003c0058011001a00dc30186af105227e40378282801b166c2608d170bd20ed4028866d161a00341c581a110e5004601a800b800e001400b859b0022007400a873700ea004c033800b0dc60164297400b8b36341c198838b0056002c1954017802e003c002801f13aa273c0e88a7f07361b44260800c803f381400b8005001e130471586ad105221044fc81f680331b8c0f685b4802f001400784c1000e01441c581911a0e17a41da85990046) (ReplayFast.packedGroup 1 0xc000801b005e0022001c185000306ac00080050006235c0fa4003800601ba002c17b1591000e46b80018002002c0078007000a038c008800d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2105252 : (runProg 6 (evenMask 217) (s2105252,get4 s2105252 0) p2105252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  intro h27 h28 h32 h44 h48 h52 h54 h58 h59 h61 h64 h91 h97 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2105252 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3775,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z950 u91 91),Z1881,Z2688⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3930,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1144 71),Z2148,Z2857⟩,⟨⟨Z556,Z4007,Z556,Z556⟩,Z1457,Z2320,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z730 71),Z4112,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1705,Z2472,Z3495⟩⟩,⟨⟨⟨Z88,Z3828,Z88,Z88⟩,Z995,(R u70 Z1946 70),Z2742⟩,⟨⟨(R u65 Z411 65),Z3951,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1190,(R (R Z2195 u44 44) u59 59),(R Z2911 u118 118)⟩,⟨⟨(R Z601 u5 5),Z4028,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1484 32),Z2362,Z3321⟩,⟨⟨(R u65 Z824 65),Z4129,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1751,(R u121 Z2529 121),Z3568⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3880,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1041,(R u71 Z1999 71),Z2808⟩,⟨⟨Z454,Z3969,Z454,Z454⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),Z2254,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u6 Z648 6),Z4049,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1538 32),Z2399,Z3376⟩,⟨⟨Z860,Z4148,Z860,Z860⟩,Z1799,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3617⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3912,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1086 70),Z2061,Z2837⟩,⟨⟨Z496,Z3991,Z496,Z496⟩,(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),Z2270,(R u126 (R (R Z3208 u118 118) u125 125) 126)⟩,⟨⟨(R u7 Z688 7),(R Z4082 u48 48),(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1586 u91 91),Z2422,Z3432⟩,⟨Z898,Z1834,(R Z2645 u123 123),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3784,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z973 u28 28) u52 52),(R (R Z1901 u69 69) u97 97),Z2692⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3934,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1152 71),Z2158,(R u54 Z2863 54)⟩,⟨⟨Z565,Z4013,Z565,Z565⟩,Z1465,(R Z2327 u125 125),Z3295⟩,⟨⟨(R u32 Z751 32),Z4116,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1730,Z2478,Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3858,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1000,(R u7 Z1965 7),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z424,Z3957,Z424,Z424⟩,(R Z1213 u96 96),Z2203,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z613,Z4034,Z613,Z613⟩,Z1512,(R u126 Z2367 126),Z3331⟩,⟨⟨(R u65 Z832 65),Z4134,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1758,(R u54 Z2560 54),Z3574⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3897,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1051 u69 69),(R u71 Z2004 71),Z2813⟩,⟨⟨Z466,Z3973,Z466,Z466⟩,Z1297,Z2258,(R Z3104 u122 122)⟩,⟨⟨(R u70 Z661 70),Z4054,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1543 32),Z2409,Z3384⟩,⟨⟨Z873,Z4153,Z873,Z873⟩,Z1812,Z2621,Z3641⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3918,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1097 70),(R u121 Z2100 121),Z2841⟩,⟨⟨(R Z521 u91 91),Z3995,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1417,Z2275,(R u61 Z3225 61)⟩,⟨⟨(R u7 Z697 7),Z4086,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 (R Z1608 u28 28) 32),Z2429,Z3441⟩,⟨Z905,Z1839,Z2676,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3791,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z981,(R u54 (R u6 Z1921 6) 54),Z2696⟩,⟨⟨(R u1 Z379 1),Z3941,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1158,(R Z2167 u122 122),Z2890⟩,⟨⟨Z574,Z4018,Z574,Z574⟩,(R Z1476 u125 125),Z2336,(R u126 Z3302 126)⟩,⟨⟨(R Z786 u96 96),Z4120,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1741 u97 97),Z2484,Z3515⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3862,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1004,(R u7 Z1976 7),(R u54 Z2756 54)⟩,⟨⟨Z434,Z3961,Z434,Z434⟩,(R u121 Z1251 121),(R Z2219 u123 123),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z622,Z4039,Z622,Z622⟩,(R u126 Z1517 126),(R u126 Z2372 126),Z3339⟩,⟨⟨Z840,Z4139,Z840,Z840⟩,Z1777,Z2583,Z3579⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3902,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1056 u69 69),Z2023,Z2819⟩,⟨⟨Z473,Z3979,Z473,Z473⟩,(R Z1317 u122 122),Z2262,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R u70 Z670 70),Z4058,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1553 27),Z2413,Z3390⟩,⟨⟨Z882,Z4158,Z882,Z882⟩,(R (R Z1825 u44 44) u52 52),Z2627,Z3656⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3922,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1113 7),(R Z2112 u97 97),Z2846⟩,⟨⟨Z528,(R Z3999 u48 48),Z528,Z528⟩,(R (R Z1424 u91 91) u96 96),Z2304,Z3245⟩,⟨⟨(R u71 Z714 71),Z4103,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2433,Z3469⟩,⟨(R u27 Z916 27),Z1846,Z2680,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3817,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z988,(R u70 Z1935 70),Z2700⟩,⟨⟨(R u65 Z402 65),Z3945,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u32 Z1174 32),Z2188,(R Z2907 u118 118)⟩,⟨⟨Z578,(R Z4024 u48 48),Z578,Z578⟩,(R Z1480 u125 125),(R u126 Z2358 126),Z3317⟩,⟨⟨(R u1 Z795 1),Z4125,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1745,(R u121 Z2516 121),Z3545⟩⟩,⟨⟨⟨Z187,Z3867,Z187,Z187⟩,Z1034,(R u71 Z1991 71),(R (R u54 Z2777 54) u62 62)⟩,⟨⟨Z443,Z3965,Z443,Z443⟩,(R Z1263 u91 91),Z2250,Z3096⟩,⟨⟨Z633,Z4043,Z633,Z633⟩,Z1534,Z2393,Z3353⟩,⟨⟨Z850,(R Z4143 u48 48),Z850,Z850⟩,(R Z1794 u97 97),(R (R Z2592 u118 118) u122 122),Z3613⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3906,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u54 (R u6 Z1073 6) 54),Z2048,Z2833⟩,⟨⟨(R u27 Z484 27),Z3983,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1321 u122 122),Z2266,(R u126 Z3200 126)⟩,⟨⟨(R u70 Z677 70),Z4078,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1582 u91 91) u96 96),Z2418,Z3415⟩,⟨⟨Z892,Z4164,Z892,Z892⟩,Z1830,(R Z2641 u123 123),Z3690⟩⟩,⟨⟨⟨Z315,Z3926,Z315,Z315⟩,(R u7 Z1129 7),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2853⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4003,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u61 Z1444 61),Z2311,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z723 71),Z4107,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1696,Z2465,Z3473⟩,⟨Z931,Z1850,Z2684,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,Z951,Z1886,Z2689⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3931,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1146 71),Z2150,Z2858⟩,⟨⟨Z559,Z4008,Z559,Z559⟩,Z1459,(R Z2323 u125 125),(R u126 Z3291 126)⟩,⟨⟨(R u71 Z732 71),Z4113,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1707,Z2473,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3829,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z997,(R u70 Z1949 70),Z2745⟩,⟨⟨(R u65 Z412 65),Z3952,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1196,Z2197,(R u121 Z2942 121)⟩,⟨⟨(R Z602 u5 5),Z4029,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1487,(R u126 Z2363 126),Z3323⟩,⟨⟨(R u65 Z826 65),Z4131,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1752,(R u121 Z2532 121),Z3569⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3881,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1043,(R u71 Z2000 71),Z2809⟩,⟨⟨Z457,Z3970,Z457,Z457⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),Z2255,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u6 Z650 6),Z4051,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 (R u27 Z1539 27) 32),Z2401,Z3378⟩,⟨⟨Z863,Z4149,Z863,Z863⟩,Z1800,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3619⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3915,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1089 70),Z2062,Z2838⟩,⟨⟨Z504,Z3992,Z504,Z504⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2271,(R u126 (R (R (R Z3209 u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u7 Z691 7),Z4083,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1589 32),Z2424,Z3434⟩,⟨(R u27 Z900 27),Z1835,(R Z2646 u123 123),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z975 u28 28) u52 52),Z1905,Z2693⟩,⟨⟨Z368,Z3937,Z368,Z368⟩,(R u71 Z1153 71),Z2161,Z2869⟩,⟨⟨Z567,Z4014,Z567,Z567⟩,Z1466,(R Z2328 u125 125),Z3296⟩,⟨⟨(R Z761 u48 48),Z4117,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1731,Z2480,Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3859,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1001,(R u7 Z1967 7),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨Z425,Z3958,Z425,Z425⟩,(R Z1214 u96 96),Z2214,Z3052⟩,⟨⟨Z616,Z4036,Z616,Z616⟩,Z1513,Z2368,Z3333⟩,⟨⟨(R u65 Z834 65),Z4135,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1760,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3575⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3898,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1053 u69 69),Z2005,Z2814⟩,⟨⟨Z468,Z3974,Z468,Z468⟩,Z1301,Z2259,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u70 Z664 70),(R Z4055 u48 48),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1544 32),Z2410,Z3385⟩,⟨⟨Z875,Z4154,Z875,Z875⟩,(R (R Z1820 u44 44) u52 52),Z2623,Z3645⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3919,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1100 70),(R u121 Z2102 121),Z2843⟩,⟨⟨(R Z525 u91 91),Z3996,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1421,Z2276,(R u61 Z3226 61)⟩,⟨⟨(R u7 Z703 7),Z4087,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2430,Z3443⟩,⟨(R u27 Z907 27),Z1840,Z2677,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3792,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z985,(R u6 Z1923 6),Z2697⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3942,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1163,(R Z2168 u122 122),Z2891⟩,⟨⟨Z575,Z4020,Z575,Z575⟩,(R Z1477 u125 125),(R (R Z2353 u48 48) u62 62),(R u126 Z3304 126)⟩,⟨⟨(R Z789 u96 96),Z4122,(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1742 u97 97),Z2485,Z3517⟩⟩,⟨⟨⟨Z161,Z3863,Z161,Z161⟩,(R Z1027 u5 5),(R u7 Z1977 7),(R u54 Z2757 54)⟩,⟨⟨Z437,Z3962,Z437,Z437⟩,(R u121 Z1252 121),(R Z2220 u123 123),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z625,(R Z4040 u48 48),Z625,Z625⟩,(R u126 Z1525 126),(R u126 Z2374 126),Z3341⟩,⟨⟨Z845,(R Z4140 u48 48),Z845,Z845⟩,Z1778,(R (R Z2588 u118 118) u122 122),Z3589⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3903,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1057,(R Z2033 u48 48),Z2823⟩,⟨⟨Z474,Z3980,Z474,Z474⟩,(R Z1318 u122 122),Z2263,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u70 Z673 70),Z4059,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1575,Z2414,Z3403⟩,⟨⟨Z884,Z4159,Z884,Z884⟩,Z1827,Z2630,Z3658⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3923 u48 48),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1116 7),Z2117,Z2847⟩,⟨⟨Z529,(R Z4000 u48 48),Z529,Z529⟩,(R (R Z1426 u91 91) u96 96),Z2306,Z3246⟩,⟨⟨(R u71 Z717 71),Z4104,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1661 u41 41) u49 49),Z2462,Z3470⟩,⟨Z921,Z1847,Z2681,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3818,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z990,(R u70 Z1938 70),(R u61 (R u54 Z2702 54) 61)⟩,⟨⟨(R u65 Z405 65),Z3946,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1178 32),(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z2908 u118 118)⟩,⟨⟨Z579,Z4025,Z579,Z579⟩,Z1481,Z2359,Z3318⟩,⟨⟨(R u1 Z798 1),Z4126,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1746,(R u121 Z2519 121),Z3546⟩⟩,⟨⟨⟨Z188,Z3868,Z188,Z188⟩,Z1035,(R u71 Z1993 71),(R (R u54 Z2778 54) u62 62)⟩,⟨⟨Z448,Z3966,Z448,Z448⟩,Z1269,Z2251,Z3097⟩,⟨⟨(R u6 Z635 6),Z4044,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 (R u27 Z1535 27) 32),Z2394,Z3372⟩,⟨⟨Z854,(R Z4144 u48 48),Z854,Z854⟩,(R Z1795 u97 97),(R (R Z2593 u118 118) u122 122),Z3614⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3907,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1074 6),Z2054,Z2834⟩,⟨⟨(R u27 Z486 27),Z3984,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u27 Z1339 27),Z2267,(R u126 (R (R (R Z3205 u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u70 Z679 70),Z4079,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1583 u91 91) u96 96),Z2419,Z3417⟩,⟨⟨Z894,Z4166,Z894,Z894⟩,Z1831,(R Z2642 u123 123),Z3696⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3927,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1130 7),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2854⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4004,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1449 u25 25),Z2313,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z726 71),Z4108,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1698,Z2467,Z3477⟩,⟨Z937,Z1851,Z2685,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R u65 Z22 65),(R u65 Z22 65)⟩,Z952,Z1892,Z2690⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3932,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1148 71),Z2154,Z2859⟩,⟨⟨Z562,Z4009,Z562,Z562⟩,Z1460,(R Z2325 u125 125),(R u126 Z3292 126)⟩,⟨⟨Z739,Z4114,Z739,Z739⟩,Z1710,Z2474,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z998,(R Z1952 u118 118),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨Z417,Z3955,Z417,Z417⟩,Z1202,Z2198,(R u121 Z2943 121)⟩,⟨⟨Z610,Z4031,Z610,Z610⟩,(R u32 Z1492 32),(R u126 Z2365 126),Z3325⟩,⟨⟨(R u65 Z828 65),(R Z4132 u48 48),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1754,(R Z2537 u97 97),Z3570⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3883,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1045,(R u71 Z2002 71),Z2811⟩,⟨⟨Z460,Z3971,Z460,Z460⟩,(R (R Z1295 u28 28) u58 58),Z2256,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u6 Z651 6),Z4052,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 (R u27 Z1540 27) 32),(R Z2404 u48 48),Z3380⟩,⟨⟨Z866,Z4150,Z866,Z866⟩,Z1803,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3620⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3916,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1091 70),(R u121 Z2093 121),Z2839⟩,⟨⟨Z507,Z3993,Z507,Z507⟩,Z1415,Z2272,(R u126 (R (R Z3210 u118 118) u122 122) 126)⟩,⟨⟨(R u7 Z694 7),Z4084,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1590 32),Z2425,Z3437⟩,⟨Z902,Z1836,Z2674,Z3715⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3787,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R (R Z976 u28 28) u52 52),(R u6 Z1918 6),Z2694⟩,⟨⟨(R u1 Z370 1),Z3938,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1155 71),(R Z2164 u122 122),(R u54 Z2875 54)⟩,⟨⟨Z568,Z4015,Z568,Z568⟩,Z1468,Z2329,Z3298⟩,⟨⟨Z772,Z4118,Z772,Z772⟩,Z1733,Z2482,Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3860,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1002,(R u7 Z1968 7),(R Z2752 u125 125)⟩,⟨⟨Z428,Z3959,Z428,Z428⟩,(R Z1215 u96 96),(R Z2217 u123 123),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z618,Z4037,Z618,Z618⟩,(R u126 Z1514 126),(R u126 Z2369 126),Z3335⟩,⟨⟨(R u65 Z835 65),Z4136,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1763,Z2570,Z3577⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3900,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1054 u69 69),Z2011,Z2815⟩,⟨⟨Z469,Z3977,Z469,Z469⟩,Z1307,Z2260,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u70 Z667 70),Z4056,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1547 27),Z2411,Z3386⟩,⟨⟨Z878,Z4155,Z878,Z878⟩,(R (R Z1823 u44 44) u52 52),Z2624,Z3652⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3920,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1105 u118 118),(R u121 Z2106 121),Z2844⟩,⟨⟨(R Z526 u91 91),Z3997,(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R Z1422 u91 91) u96 96),(R Z2298 u41 41),(R u61 Z3227 61)⟩,⟨⟨(R u7 Z704 7),Z4089,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2431,Z3445⟩,⟨Z911,Z1841,Z2678,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3810,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z986,(R u54 (R u6 Z1924 6) 54),Z2698⟩,⟨⟨(R u65 Z396 65),Z3943,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1168 32),(R Z2169 u122 122),Z2903⟩,⟨⟨Z576,Z4021,Z576,Z576⟩,(R Z1478 u125 125),Z2356,Z3307⟩,⟨⟨(R Z791 u96 96),Z4123,(R Z791 u96 96),(R Z791 u96 96)⟩,(R Z1743 u97 97),Z2486,Z3521⟩⟩,⟨⟨⟨Z162,Z3864,Z162,Z162⟩,Z1031,(R u7 Z1978 7),(R u54 Z2765 54)⟩,⟨⟨Z440,(R Z3963 u48 48),Z440,Z440⟩,(R u121 Z1260 121),(R Z2221 u123 123),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R Z627 u69 69),Z4041,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u126 Z1526 126),Z2377,Z3351⟩,⟨⟨Z847,(R Z4141 u48 48),Z847,Z847⟩,Z1780,(R (R Z2589 u118 118) u122 122),Z3591⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3904,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1063 6),(R Z2035 u48 48),Z2824⟩,⟨⟨(R u27 Z477 27),Z3981,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1319 u122 122),Z2264,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u70 Z674 70),Z4060,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1576,Z2415,Z3412⟩,⟨⟨Z886,Z4161,Z886,Z886⟩,Z1828,Z2632,Z3660⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3924 u48 48),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1118 7),Z2135,Z2849⟩,⟨⟨Z532,Z4001,Z532,Z532⟩,Z1428,Z2307,Z3247⟩,⟨⟨(R u71 Z720 71),(R Z4105 u48 48),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1693,Z2463,Z3471⟩,⟨Z925,Z1848,Z2682,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3823,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z992,(R u70 Z1940 70),Z2738⟩,⟨⟨(R u65 Z408 65),Z3947,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u32 Z1181 32),(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z2909 u118 118)⟩,⟨⟨Z580,Z4026,Z580,Z580⟩,(R u32 Z1482 32),Z2360,Z3319⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4127,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1748,(R u121 Z2523 121),Z3563⟩⟩,⟨⟨⟨Z189,Z3871,Z189,Z189⟩,Z1037,(R u71 Z1994 71),Z2806⟩,⟨⟨Z450,Z3967,Z450,Z450⟩,Z1286,Z2252,Z3098⟩,⟨⟨(R u6 Z644 6),Z4045,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1536 32),Z2395,Z3373⟩,⟨⟨Z856,(R Z4146 u48 48),Z856,Z856⟩,(R Z1796 u97 97),Z2594,Z3615⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3908,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u54 (R u6 Z1076 6) 54),Z2059,Z2835⟩,⟨⟨(R u27 Z490 27),Z3987,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),Z2268,(R u126 (R (R (R Z3206 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z682,Z4080,Z682,Z682⟩,(R Z1584 u96 96),Z2420,Z3422⟩,⟨Z896,Z1832,Z2643,Z3707⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3928,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1139 71),(R (R Z2143 u44 44) u58 58),Z2855⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4005,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1455,Z2315,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z727 71),Z4109,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1701,Z2468,Z3488⟩,⟨(R Z945 u91 91),Z1852,Z2686,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3783,(R u65 Z25 65),(R u65 Z25 65)⟩,Z957,(R (R Z1900 u69 69) u97 97),Z2691⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3933,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1150 71),Z2156,(R u54 Z2862 54)⟩,⟨⟨Z563,Z4010,Z563,Z563⟩,Z1462,(R Z2326 u125 125),(R u126 Z3293 126)⟩,⟨⟨(R u32 Z745 32),(R Z4115 u48 48),(R u32 Z745 32),(R u32 Z745 32)⟩,Z1715,Z2477,Z3508⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z999,Z1958,(R (R Z2748 u118 118) u125 125)⟩,⟨⟨Z421,Z3956,Z421,Z421⟩,(R Z1210 u96 96),Z2201,(R u121 Z2944 121)⟩,⟨⟨Z612,Z4032,Z612,Z612⟩,(R u32 Z1493 32),Z2366,Z3328⟩,⟨⟨(R u65 Z830 65),Z4133,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1757,Z2541,Z3572⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3896,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1048,(R u71 Z2003 71),Z2812⟩,⟨⟨Z463,Z3972,Z463,Z463⟩,Z1296,Z2257,(R Z3103 u123 123)⟩,⟨⟨(R u6 Z653 6),Z4053,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 (R u27 Z1541 27) 32),(R Z2406 u48 48),Z3382⟩,⟨⟨Z868,Z4152,Z868,Z868⟩,Z1806,(R (R Z2619 u52 52) u59 59),Z3621⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3917,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1095 70),(R u121 Z2096 121),Z2840⟩,⟨⟨Z513,Z3994,Z513,Z513⟩,Z1416,Z2274,Z3211⟩,⟨⟨(R u7 Z695 7),Z4085,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1595 32),Z2427,Z3439⟩,⟨(R u27 Z903 27),Z1837,Z2675,Z3716⟩⟩⟩,⟨⟨⟨⟨Z35,Z3789,Z35,Z35⟩,(R (R Z977 u28 28) u52 52),(R u6 Z1920 6),Z2695⟩,⟨⟨(R u1 Z373 1),Z3940,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1156 71),(R Z2166 u122 122),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z569,Z4016,Z569,Z569⟩,Z1471,Z2334,(R u126 Z3301 126)⟩,⟨⟨Z778,Z4119,Z778,Z778⟩,Z1736,Z2483,Z3514⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3861,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1003,(R u7 Z1971 7),(R u54 Z2754 54)⟩,⟨⟨Z431,Z3960,Z431,Z431⟩,(R u121 Z1249 121),Z2218,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z619,Z4038,Z619,Z619⟩,(R u126 Z1516 126),(R u126 Z2371 126),Z3337⟩,⟨⟨(R u65 Z837 65),Z4137,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1769,Z2571,Z3578⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3901,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1055 u69 69),Z2017,Z2817⟩,⟨⟨Z472,Z3978,Z472,Z472⟩,Z1312,Z2261,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u70 Z668 70),Z4057,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u27 Z1552 27),Z2412,Z3388⟩,⟨⟨Z880,Z4157,Z880,Z880⟩,(R (R Z1824 u44 44) u52 52),Z2626,Z3653⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3921,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1110,(R u121 Z2109 121),Z2845⟩,⟨⟨Z527,Z3998,Z527,Z527⟩,(R (R Z1423 u91 91) u96 96),Z2303,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4102,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2432,Z3446⟩,⟨(R u27 Z913 27),Z1845,Z2679,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3816,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z987,(R u54 (R u6 Z1925 6) 54),Z2699⟩,⟨⟨(R u65 Z399 65),Z3944,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1172 32),Z2170,(R Z2906 u118 118)⟩,⟨⟨Z577,Z4023,Z577,Z577⟩,(R Z1479 u125 125),Z2357,(R Z3315 u96 96)⟩,⟨⟨Z792,(R Z4124 u48 48),Z792,Z792⟩,(R Z1744 u97 97),Z2487,Z3524⟩⟩,⟨⟨⟨Z163,Z3866,Z163,Z163⟩,Z1032,(R u71 Z1988 71),(R u54 Z2766 54)⟩,⟨⟨Z442,(R Z3964 u48 48),Z442,Z442⟩,(R u121 Z1261 121),(R Z2222 u123 123),Z3095⟩,⟨⟨(R Z628 u69 69),Z4042,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1528 u96 96),Z2382,Z3352⟩,⟨⟨Z849,(R Z4142 u48 48),Z849,Z849⟩,Z1789,(R Z2591 u122 122),Z3593⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3905,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1069 6),Z2045,Z2832⟩,⟨⟨(R u27 Z480 27),Z3982,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1320 u122 122),Z2265,(R (R u61 Z3129 61) u62 62)⟩,⟨⟨(R u70 Z676 70),Z4062,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1581 u91 91) u96 96),Z2416,Z3413⟩,⟨⟨Z889,Z4162,Z889,Z889⟩,Z1829,Z2636,Z3689⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3925,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1127 7),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2850⟩,⟨⟨Z538,Z4002,Z538,Z538⟩,(R u61 Z1432 61),Z2309,Z3257⟩,⟨⟨(R u71 Z721 71),Z4106,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1695,Z2464,Z3472⟩,⟨Z928,Z1849,Z2683,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3825,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z993,(R u70 Z1944 70),Z2739⟩,⟨⟨(R u65 Z409 65),Z3948,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1186,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2910⟩,⟨⟨Z587,Z4027,Z587,Z587⟩,(R u32 Z1483 32),(R u126 Z2361 126),Z3320⟩,⟨⟨(R u65 Z821 65),Z4128,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1749,(R u121 Z2525 121),Z3564⟩⟩,⟨⟨⟨Z190,Z3875,Z190,Z190⟩,Z1039,(R u71 Z1997 71),Z2807⟩,⟨⟨Z451,Z3968,Z451,Z451⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),Z2253,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u6 Z647 6),Z4047,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1537 32),Z2396,Z3375⟩,⟨⟨Z858,Z4147,Z858,Z858⟩,(R Z1798 u97 97),Z2613,Z3616⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3911,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u54 (R u6 Z1077 6) 54),Z2060,Z2836⟩,⟨⟨(R u27 Z493 27),Z3988,(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),Z2269,(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨Z686,Z4081,Z686,Z686⟩,(R (R Z1585 u91 91) u96 96),Z2421,Z3427⟩,⟨Z897,Z1833,(R Z2644 u123 123),Z3708⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3929,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1142 71),Z2147,Z2856⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4006,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1456,Z2317,(R Z3261 u125 125)⟩,⟨⟨(R u71 Z729 71),Z4110,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1704,Z2471,Z3491⟩,⟨(R Z949 u91 91),Z1880,Z2687,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2105252 ok2105252)
