import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s2454613 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 140203706269886) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 14228185172) (lf 29140078370853) (lf 29140078370853)) (lf 8523341855) (lf 122060489244826)) (node (node (lf 1302673) (lf 3309863) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123428) (lf 125355600674856) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8412670172896167501956) (lf 15504007331)) (node (node (lf 47830433718291) (lf 3440975) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 138553901154406) (lf 16040583343) (lf 16040583343)) (lf 120410416455883) (lf 15638257833)) (node (node (lf 499741) (lf 3408249) (lf 499741) (lf 499741)) (lf 136351858458776) (lf 5704933397) (lf 140203773452495))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 17046757502) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228358193) (lf 6376087639)) (node (node (lf 1319057) (lf 3309873) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 139650057355316) (lf 129204227498147) (lf 129204227498147)) (lf 118210990497987) (lf 128108474179749)) (node (node (lf 18143619768341) (lf 3473751) (lf 18143619768341) (lf 18143619768341)) (lf 483379) (lf 1695823) (lf 7449960547)) (node (node (lf 4228112407) (lf 1105925) (lf 4228112407) (lf 4228112407)) (lf 105015911276715) (lf 47834326425623) (lf 140753461969072))) (node (node (node (lf 1368199) (lf 3211535) (lf 1368199) (lf 1368199)) (node (lf 127004935774371) (lf 14630920282) (lf 127004935774371) (lf 127004935774371)) (lf 6644359235) (lf 122610245099679)) (node (node (lf 10403111059) (lf 3473723) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 128656283091016) (lf 4094042157) (lf 4094042157)) (lf 44535120437257) (lf 13208364209916567142438)) (node (node (lf 7969822186296669536392) (lf 3506533) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1387137825643986964) (lf 16040714439) (lf 8389484645)) (node (node (lf 2214846489) (lf 14227767301) (lf 2214846489) (lf 2214846489)) (lf 68723570860085) (lf 972895731106496662) (lf 25233924200))) (node (node (node (lf 1417361) (lf 3473689) (lf 1417361) (lf 1417361)) (node (lf 10920940892388331929636) (lf 109961363914776) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 11953940559313576148996) (lf 6913040483)) (node (node (lf 83418980840616371656237060) (lf 3490115) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7449485359) (lf 136353804124246) (lf 7449485359) (lf 7449485359)) (lf 114912455598217) (lf 57731273498697)) (node (node (lf 102815008776339) (lf 3342701) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163456660) (lf 5839151171) (lf 13503516619794991923246)) (node (node (lf 87650737709102135901454371) (lf 17046683653) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971885) (lf 1117012018962432152) (lf 2072764)))) (node (node (node (node (lf 548899) (lf 17249050873) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 14630838362) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216705583) (lf 745557)) (node (node (lf 1433735) (lf 3457321) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034107016) (lf 138549740404776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56629748359235) (lf 1876069)) (node (node (lf 5838659603) (lf 3162451) (lf 5838659603) (lf 5838659603)) (node (lf 3288703017) (lf 139653681234026) (lf 3288703017) (lf 3288703017)) (lf 129207314784459) (lf 16712016101)) (node (node (lf 10805813397) (lf 3506553) (lf 10805813397) (lf 10805813397)) (lf 32439015923739) (lf 119311307530437) (lf 16040927441))) (node (node (node (lf 565253) (lf 3383707) (lf 565253) (lf 565253)) (node (lf 8412526040113757855876) (lf 11275477032) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1441185969645944864) (lf 8523604055)) (node (node (lf 1543675923) (lf 3473717) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 119859250413626) (lf 129205167055019) (lf 129205167055019)) (lf 127008023060679) (lf 1044961022799544484)) (node (node (lf 1261025489527668744) (lf 3440987) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 3959840787) (lf 6375989319) (lf 7181262891)) (node (node (lf 10805829783) (lf 1089553) (lf 10805829783) (lf 10805829783)) (lf 855787295844221098) (lf 1540282755446358038) (lf 811059))) (node (node (node (lf 79790579942186610048679940) (lf 3326223) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035920284480454790) (lf 15436226662) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 14161584323) (lf 140202699579551)) (node (node (lf 14161240211) (lf 3350935) (lf 14161240211) (lf 14161240211)) (node (lf 499757) (lf 117661971955796) (lf 499757) (lf 499757)) (lf 12101532530700077023240) (lf 128108608413863)) (node (node (lf 32437673631771) (lf 3424615) (lf 32437673631771) (lf 32437673631771)) (lf 101716973740197) (lf 5436465225) (lf 200118230614060)) (node (node (lf 270361) (lf 14630469637) (lf 270361) (lf 270361)) (lf 4094074909) (lf 136903762043093) (lf 136904835801273))) (node (node (node (lf 1679493) (lf 3195163) (lf 1679493) (lf 1679493)) (node (lf 97318121824421) (lf 125354526933016) (lf 97318121824421) (lf 97318121824421)) (lf 125907571876035) (lf 7181492323)) (node (node (lf 99516339626131) (lf 3162439) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 126458467762266) (lf 4228243495) (lf 4228243495)) (lf 128107668971721) (lf 57731273269289)) (node (node (lf 837756402579759250) (lf 3285391) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228177943) (lf 102157552558725185994768402) (lf 16040943823)) (node (node (lf 15235063971) (lf 1187975) (lf 15235063971) (lf 15235063971)) (lf 1135011022429913244) (lf 6376087627) (lf 210015244632158)))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 15436144742) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866543) (lf 6107602973)) (node (node (lf 1695919) (lf 3195179) (lf 1695919) (lf 1695919)) (node (lf 58827026554915) (lf 116560312827956) (lf 58827026554915) (lf 58827026554915)) (lf 47834057990211) (lf 55531981545509)) (node (node (lf 118207768879251) (lf 3391829) (lf 118207768879251) (lf 118207768879251)) (lf 11879702697) (lf 129207314768067) (lf 136904835899561)) (node (node (lf 1302559) (lf 3416479) (lf 1302559) (lf 1302559)) (lf 11584834534455803985946) (lf 972894631594852500) (lf 16040730801))) (node (node (node (lf 1613957) (lf 3260681) (lf 1613957) (lf 1613957)) (node (lf 3154452519) (lf 12483436602) (lf 3154452519) (lf 3154452519)) (lf 175926021586976) (lf 52232909938767)) (node (node (lf 1812127763) (lf 3408183) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064430763) (lf 136351925076026) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7896134315035445444742) (lf 61029942616163)) (node (node (lf 119309428007063) (lf 3440993) (lf 119309428007063) (lf 119309428007063)) (lf 12550824099) (lf 14027448523) (lf 131407411962027)) (node (node (lf 12819095707) (lf 11274616837) (lf 12819095707) (lf 12819095707)) (lf 855786745484361882) (lf 122610110882003) (lf 1859763))) (node (node (node (lf 6198790635083801870468) (lf 3227925) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 16644186232) (lf 26940786663461) (lf 26940786663461)) (lf 14161633475) (lf 1144036915530023070)) (node (node (lf 46732801122323) (lf 3473729) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686309) (lf 128657088397396) (lf 11879686309) (lf 11879686309)) (lf 128106595147973) (lf 1071984270166999238)) (node (node (lf 10404224882845128286226) (lf 3211625) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 99517816152213) (lf 14027432137) (lf 69826438324327)) (node (node (lf 1335331) (lf 15435874309) (lf 1335331) (lf 1335331)) (lf 68723570810925) (lf 136903762043033) (lf 136904768684216))) (node (node (node (lf 918828892453732484) (lf 3391779) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824393) (lf 138548666662936) (lf 97318121824393) (lf 97318121824393)) (lf 117111747322053) (lf 7181459491)) (node (node (lf 117108525703317) (lf 3408201) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 139652607492186) (lf 11879702695) (lf 11879702695)) (lf 8560262138234951729288) (lf 66527500509225)) (node (node (lf 1946378261) (lf 3359091) (lf 1946378261) (lf 1946378261)) (lf 170428463366166) (lf 14295916691) (lf 16040911023)) (node (node (lf 12013887651) (lf 11275395112) (lf 12013887651) (lf 12013887651)) (lf 516155) (lf 52232909905947) (lf 1720444884026638398)))) (node (node (node (node (lf 1335443) (lf 3293443) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 16644104312) (lf 99517413531813) (lf 99517413531813)) (lf 139650796044446) (lf 1024029)) (node (node (lf 270353) (lf 3178801) (lf 270353) (lf 270353)) (node (lf 10994736874783114616866) (lf 126455917625396) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 98530627489893313900199942) (lf 6778560549)) (node (node (lf 963853893275631750) (lf 3539285) (lf 963853893275631750) (lf 963853893275631750)) (lf 434227) (lf 14027432139) (lf 15638012073)) (node (node (lf 6375612447) (lf 3441023) (lf 6375612447) (lf 6375612447)) (lf 105016045559963) (lf 118761551593620) (lf 17248690353))) (node (node (node (lf 319495) (lf 3260685) (lf 319495) (lf 319495)) (node (lf 6912532515) (lf 14228267092) (lf 6912532515) (lf 6912532515)) (lf 5570601027) (lf 69825364418639)) (node (node (lf 82814444134824463330082835) (lf 3522871) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3020251173) (lf 117661166649416) (lf 3020251173) (lf 3020251173)) (lf 8486466157489704943750) (lf 61029808136231)) (node (node (lf 119309428072601) (lf 3375461) (lf 119309428072601) (lf 119309428072601)) (lf 29140480991253) (lf 13893198023) (lf 130857656139946)) (node (node (lf 14966841503) (lf 12482723845) (lf 14966841503) (lf 14966841503)) (lf 4094124061) (lf 122609976631447) (lf 25233924200))) (node (node (node (lf 368657) (lf 3277079) (lf 368657) (lf 368657)) (node (lf 26940786647049) (lf 17046839422) (lf 26940786647049) (lf 26940786647049)) (lf 55530236715075) (lf 6376005665)) (node (node (lf 46732801187861) (lf 3359043) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 119861129461846) (lf 1433647) (lf 1433647)) (lf 128107668906183) (lf 1071984270166769830)) (node (node (lf 120407194837147) (lf 3539307) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163571364) (lf 6107603027) (lf 69826438324271)) (node (node (lf 6644080675) (lf 16643981317) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 136903761928345) (lf 1024061))) (node (node (node (lf 385055) (lf 3309861) (lf 385055) (lf 385055)) (node (lf 101716705222821) (lf 109962437656616) (lf 101716705222821) (lf 101716705222821)) (lf 7822338331541218279556) (lf 15369789635)) (node (node (lf 7822122132367603810436) (lf 3539273) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226795) (lf 138553766936676) (lf 12819226795) (lf 12819226795)) (lf 58829979639883) (lf 128108608659657)) (node (node (lf 4093911069) (lf 3506547) (lf 4093911069) (lf 4093911069)) (lf 136901614280857) (lf 14698569923) (lf 131407411994831)) (node (node (lf 29139809902627) (lf 12483354682) (lf 29139809902627) (lf 29139809902627)) (lf 516143) (lf 122610245001371) (lf 140754603065566))))) (node (node (node (node (node (lf 155655) (lf 141304359002361) (lf 155655) (lf 155655)) (node (lf 55528357437477) (lf 14362001415) (lf 55528357437477) (lf 55528357437477)) (lf 4228341807) (lf 122060489179290)) (node (node (lf 1433745) (lf 3375401) (lf 1433745) (lf 1433745)) (node (lf 8560081976655523119240) (lf 126455112319016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1630279) (lf 15772442819)) (node (node (lf 2080579607) (lf 3178833) (lf 2080579607) (lf 2080579607)) (node (lf 8781505959783715651750) (lf 139653412798566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206509478091) (lf 136904835915977)) (node (node (lf 10805813403) (lf 3424633) (lf 10805813403) (lf 10805813403)) (lf 136351858360472) (lf 46734814781461) (lf 140203773452463))) (node (node (node (lf 73733) (lf 3482023) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 10200743953) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4228358177) (lf 6376087631)) (node (node (lf 1450129) (lf 3375413) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 109963645616186) (lf 129205167038635) (lf 129205167038635)) (lf 127007083520195) (lf 127558718603460)) (node (node (lf 1261025489527685140) (lf 3490135) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 417827) (lf 5436465223) (lf 7449960523)) (node (node (lf 6375596055) (lf 1089543) (lf 6375596055) (lf 6375596055)) (lf 105015911276699) (lf 52232641372183) (lf 1153052362061512880))) (node (node (node (lf 1630343) (lf 3244303) (lf 1630343) (lf 1630343)) (node (lf 127005338443943) (lf 15301640209) (lf 127005338443943) (lf 127005338443943)) (lf 97322144410151951708749891) (lf 140202699612367)) (node (node (lf 12013723795) (lf 3522875) (lf 12013723795) (lf 12013723795)) (node (lf 401453) (lf 136352864600136) (lf 401453) (lf 401453)) (lf 12101532530700077023300) (lf 13208364209366475784230)) (node (node (lf 7969822190145161576584) (lf 3539301) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464594523139899412) (lf 16040845519) (lf 7181475885)) (node (node (lf 270367) (lf 14228168788) (lf 270367) (lf 270367)) (lf 68723570860077) (lf 999917878962077846) (lf 141303956185305))) (node (node (node (lf 1679505) (lf 3490073) (lf 1679505) (lf 1679505)) (node (lf 10920940888539839889416) (lf 116558433779736) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 11953940565910645915652) (lf 7181475939)) (node (node (lf 86321931657363) (lf 3178821) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 138552827412566) (lf 3154468903) (lf 3154468903)) (lf 128107668906181) (lf 57731273498665)) (node (node (lf 120407194820755) (lf 3162479) (lf 120407194820755) (lf 120407194820755)) (lf 4228276263) (lf 5839151123) (lf 13503584176538449985582)) (node (node (lf 11208532131) (lf 17046741118) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 1117012018828214424) (lf 17181941948)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304291885304) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 15301640199) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705567) (lf 1024091)) (node (node (lf 1695879) (lf 3506473) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 139649252048936) (lf 1400875) (lf 1400875)) (lf 47834058006599) (lf 7047258211)) (node (node (lf 5838725143) (lf 3227987) (lf 5838725143) (lf 5838725143)) (node (lf 11215841098488869093392) (lf 138555109113976) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 120410416439491) (lf 15638241481)) (node (node (lf 12684894365) (lf 3539321) (lf 12684894365) (lf 12684894365)) (lf 94902964506261946789871642) (lf 119311307530389) (lf 16040927409))) (node (node (node (lf 1122437) (lf 3178761) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 12080021521) (lf 1368103) (lf 1368103)) (lf 175926021685296) (lf 6376054815)) (node (node (lf 1812111379) (lf 3506485) (lf 1812111379) (lf 1812111379)) (node (lf 129205167022243) (lf 125356808634426) (lf 129205167022243) (lf 129205167022243)) (lf 127007486173379) (lf 125909249589412)) (node (node (lf 101715094462613) (lf 3277149) (lf 101715094462613) (lf 101715094462613)) (lf 12550840499) (lf 7449731143) (lf 61030076801067)) (node (node (lf 12819112095) (lf 1187973) (lf 12819112095) (lf 12819112095)) (lf 855787295844221082) (lf 1540278906820018198) (lf 679987))) (node (node (node (lf 79791760533807327459983364) (lf 3424531) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035923583082487942) (lf 15704342545) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 15235326147) (lf 1144036915530088654)) (node (node (lf 7748434236364146507923) (lf 3375425) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686315) (lf 119860995244116) (lf 11879686315) (lf 11879686315)) (lf 12101532530700077006856) (lf 131407143526599)) (node (node (lf 50031738724379) (lf 3457383) (lf 50031738724379) (lf 50031738724379)) (lf 101716973740181) (lf 1513254010252492816) (lf 200119438622764)) (node (node (lf 88521290514576) (lf 14630821978) (lf 88521290514576) (lf 88521290514576)) (lf 8389107765) (lf 119311441764505) (lf 140754200363224))) (node (node (node (lf 1417373) (lf 3244315) (lf 1417373) (lf 1417373)) (node (lf 101716168335525) (lf 126454038577176) (lf 101716168335525) (lf 101716168335525)) (lf 117111747289283) (lf 6913024067)) (node (node (lf 117108525670547) (lf 3227975) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 128657491050586) (lf 7449468967) (lf 7449468967)) (lf 8560262142083443769540) (lf 66527500738633)) (node (node (lf 981871590655615122) (lf 3309935) (lf 981871590655615122) (lf 981871590655615122)) (lf 170428463464486) (lf 14430150867) (lf 16040943791)) (node (node (lf 11476983971) (lf 10200743943) (lf 11476983971) (lf 11476983971)) (lf 1135011022429847708) (lf 6107586635) (lf 210015244632126)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 15704342535) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866527) (lf 8389353501)) (node (node (lf 927837191354318982) (lf 3244331) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831894059) (lf 117659824472116) (lf 58827831894059) (lf 58827831894059)) (lf 56630151012419) (lf 7047258181)) (node (node (lf 118208171548823) (lf 3424597) (lf 118208171548823) (lf 118208171548823)) (lf 11879686313) (lf 981897982156300482) (lf 128108474212521)) (node (node (lf 2214846491) (lf 3359103) (lf 2214846491) (lf 2214846491)) (lf 11584825526706189451290) (lf 118761551708308) (lf 17248886993))) (node (node (node (lf 1105927) (lf 3178765) (lf 1105927) (lf 1105927)) (node (lf 56628003282983) (lf 13422362641) (lf 56628003282983) (lf 56628003282983)) (lf 175925887369248) (lf 69825364451415)) (node (node (lf 3422740499) (lf 3424567) (lf 3422740499) (lf 3422740499)) (node (lf 1053944578930204834) (lf 138550948364346) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8486430125394151096454) (lf 57731273252903)) (node (node (lf 119307817394325) (lf 3490145) (lf 119307817394325) (lf 119307817394325)) (lf 12550824083) (lf 14027448519) (lf 131407411765419)) (node (node (lf 14966579355) (lf 11275378728) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 122610110881991) (lf 1728691))) (node (node (node (lf 7379382255801213173892) (lf 3277077) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 22542605918217) (lf 16912449553) (lf 22542605918217) (lf 22542605918217)) (lf 15235375299) (lf 1144036915261587614)) (node (node (lf 29139004497941) (lf 3506497) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685025453) (lf 136353669906516) (lf 12685025453) (lf 12685025453)) (lf 110514274869385) (lf 1071984270166999206)) (node (node (lf 10404368998033204142098) (lf 3391851) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447589) (lf 941365585509941392) (lf 61030076833871)) (node (node (lf 2617548835) (lf 15436128358) (lf 2617548835) (lf 2617548835)) (lf 68723570810909) (lf 136903762026697) (lf 1153058409375531192))) (node (node (node (lf 253969) (lf 3457315) (lf 253969) (lf 253969)) (node (lf 101716168335497) (lf 139648178307096) (lf 101716168335497) (lf 101716168335497)) (lf 125907840344261) (lf 106993846205060452603936802)) (node (node (lf 117110136316053) (lf 3424585) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819243183) (lf 126459138850916) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443769480) (lf 13282196222757233557544)) (node (node (lf 4093878299) (lf 3391859) (lf 4093878299) (lf 4093878299)) (lf 1396149972701069334) (lf 14698602707) (lf 17114718415)) (node (node (lf 15235113123) (lf 12080021511) (lf 15235113123) (lf 15235113123)) (lf 4228341807) (lf 12765570287405265141786) (lf 141304358887647)))) (node (node (node (node (lf 1597587) (lf 3326211) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 16912449543) (lf 125905692598437) (lf 125905692598437)) (lf 1144019321196232862) (lf 8389304349)) (node (node (lf 401425) (lf 3211569) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 128654940913716) (lf 102816082665643) (lf 102816082665643)) (lf 98531217785703672605851654) (lf 13134550210374361710628)) (node (node (lf 963857191877664902) (lf 3359063) (lf 963857191877664902) (lf 963857191877664902)) (lf 3959857203) (lf 13758980293) (lf 136904835670185)) (node (node (lf 2080595991) (lf 3473791) (lf 2080595991) (lf 2080595991)) (lf 103916399648939) (lf 1761367) (lf 140753462165712))) (node (node (node (lf 581639) (lf 3293453) (lf 581639) (lf 581639)) (node (lf 6912598055) (lf 14362001425) (lf 6912598055) (lf 6912598055)) (lf 6644342851) (lf 69825364418591)) (node (node (lf 10134659219) (lf 3359035) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 119860189937736) (lf 4094009387) (lf 4094009387)) (lf 1646665) (lf 13208364209916567371846)) (node (node (lf 6789122479188201341064) (lf 3391845) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661720085) (lf 14966972619) (lf 130857655943338)) (node (node (lf 8191210140627843104918) (lf 12483338298) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107771) (lf 122609976533143) (lf 25233924200))) (node (node (node (lf 368669) (lf 3375385) (lf 368669) (lf 368669)) (node (lf 57727649128485) (lf 92369177608216) (lf 57727649128485) (lf 57727649128485)) (lf 55531042021443) (lf 663585)) (node (node (lf 83417800140907063963435012) (lf 3391811) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719403) (lf 125358687682646) (lf 3288719403) (lf 3288719403)) (lf 119310502125705) (lf 1071983720075411622)) (node (node (lf 102814874558611) (lf 3178861) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571348) (lf 5704933443) (lf 69826438291535)) (node (node (lf 2886000675) (lf 16644087928) (lf 2886000675) (lf 2886000675)) (lf 139100906021045) (lf 1117012018962530504) (lf 2097405))) (node (node (node (lf 647199) (lf 3162407) (lf 647199) (lf 647199)) (node (lf 128104447385737) (lf 116559507521576) (lf 128104447385737) (lf 128104447385737)) (lf 8412634141899923931268) (lf 15369789603)) (node (node (lf 7822230220957683957892) (lf 3162443) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 139653278580836) (lf 16040452267) (lf 16040452267)) (lf 58829979607107) (lf 128108608659625)) (node (node (lf 270365) (lf 3539315) (lf 270365) (lf 270365)) (lf 136901614182553) (lf 14698569875) (lf 131407411994799)) (node (node (lf 55528088969251) (lf 13422362631) (lf 55528088969251) (lf 55528088969251)) (lf 516127) (lf 120410684874907) (lf 140754603065534))))) (node (node (node (node (node (lf 286739) (lf 17249067261) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 14362402902) (lf 55528894308389) (lf 55528894308389)) (lf 4228341791) (lf 120410617757850)) (node (node (lf 1695889) (lf 3408169) (lf 1695889) (lf 1695889)) (node (lf 8560118005452542083208) (lf 128654135607336) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 43435608825923) (lf 15772442787)) (node (node (lf 47830836387863) (lf 3211601) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450033) (lf 136355146301546) (lf 1450033) (lf 1450033)) (lf 120410282221763) (lf 136904835915945)) (node (node (lf 10537361557) (lf 3449251) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 5704818709) (lf 9372022478413690945710))) (node (node (node (lf 172037) (lf 3514795) (lf 172037) (lf 172037)) (node (lf 8412526037914533249156) (lf 10201735192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4228259873) (lf 8523604059)) (node (node (lf 1712273) (lf 3391797) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 116560715481146) (lf 102816082649251) (lf 102816082649251)) (lf 118211393167559) (lf 127558718603428)) (node (node (lf 1261021641035644936) (lf 3539287) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 417811) (lf 7449747535) (lf 7449960491)) (node (node (lf 6375858207) (lf 1106053) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 1540282755446358086) (lf 140753059315888))) (node (node (node (lf 1122313) (lf 3260687) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 15302008932) (lf 127005338427555) (lf 127005338427555)) (lf 13356277955) (lf 140202699612319)) (node (node (lf 14161207443) (lf 3178813) (lf 14161207443) (lf 14161207443)) (node (lf 4094009381) (lf 138551887888456) (lf 4094009381) (lf 4094009381)) (lf 12101424440460528091144) (lf 128108608643271)) (node (node (lf 7969822190145161560200) (lf 3359079) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1387141674136010772) (lf 8781650092566125297862) (lf 8389484589)) (node (node (lf 2214830105) (lf 14362001413) (lf 2214830105) (lf 2214830105)) (lf 68723570860061) (lf 999917328870719638) (lf 141303956185273))) (node (node (node (lf 1286277) (lf 3522841) (lf 1286277) (lf 1286277)) (node (lf 10920940892388331929608) (lf 117657945423896) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 112713432342723) (lf 6778806339)) (node (node (lf 99516071190675) (lf 3227973) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 139652339056726) (lf 4228243499) (lf 4228243499)) (lf 119310502109321) (lf 66527500755017)) (node (node (lf 120409073901723) (lf 3211631) (lf 120409073901723) (lf 120409073901723)) (lf 4228276247) (lf 6107586627) (lf 16040943847)) (node (node (lf 11476967587) (lf 1187847) (lf 11476967587) (lf 11476967587)) (lf 851282596235411612) (lf 1794139) (lf 2089087)))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 15301927012) (lf 95119098552483) (lf 95119098552483)) (lf 8523341871) (lf 745501)) (node (node (lf 1433759) (lf 3522857) (lf 1433759) (lf 1433759)) (node (lf 58826892337187) (lf 102266661453876) (lf 58826892337187) (lf 58826892337187)) (lf 56630151028807) (lf 57731139264549)) (node (node (lf 84023517438318590189256710) (lf 3277139) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318524526761) (lf 139654620758136) (lf 97318524526761) (lf 97318524526761)) (lf 129206509461699) (lf 15638241449)) (node (node (lf 12684861589) (lf 3187075) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051498) (lf 119311307415701) (lf 17248936145))) (node (node (node (lf 1220741) (lf 3211529) (lf 1220741) (lf 1220741)) (node (lf 2751782947) (lf 12080783412) (lf 2751782947) (lf 2751782947)) (lf 175926021685280) (lf 8523604047)) (node (node (lf 3422724115) (lf 3522869) (lf 3422724115) (lf 3422724115)) (node (lf 837765199746654370) (lf 126456320278586) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023044291) (lf 127558718357668)) (node (node (lf 119307280507029) (lf 3318163) (lf 119307280507029) (lf 119307280507029)) (lf 12148170915) (lf 7449862223) (lf 13355938164155175485482)) (node (node (lf 14966595743) (lf 10200743941) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 1540282755446259734) (lf 203416228479026))) (node (node (node (lf 79791760605864921497911300) (lf 3178773) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 15704662122) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 13624729795) (lf 1004422578034032798)) (node (node (lf 1220629) (lf 3408193) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 125358553464916) (lf 11611234469) (lf 11611234469)) (lf 114912455614661) (lf 131407143526567)) (node (node (lf 50031738740763) (lf 3506535) (lf 50031738740763) (lf 50031738740763)) (lf 103915996995749) (lf 14027448525) (lf 200119438573612)) (node (node (lf 88521290481808) (lf 15301640197) (lf 88521290481808) (lf 88521290481808)) (lf 8389107757) (lf 136903762043081) (lf 140754200363192))) (node (node (node (lf 1679517) (lf 3277083) (lf 1679517) (lf 1679517)) (node (lf 128104447402149) (lf 128653061865496) (lf 128104447402149) (lf 128104447402149)) (lf 125907840311491) (lf 6913024035)) (node (node (lf 117110136283283) (lf 3342663) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 136354072559706) (lf 7449600047) (lf 7449600047)) (lf 7969930299079227113608) (lf 66527500738601)) (node (node (lf 1286173) (lf 3342703) (lf 1286173) (lf 1286173)) (lf 170428463464470) (lf 14698586323) (lf 17114718439)) (node (node (lf 12013854883) (lf 10201653272) (lf 12013854883) (lf 12013854883)) (lf 1135011022027194524) (lf 6107586587) (lf 210015244501054)))) (node (node (node (node (lf 1335431) (lf 3227907) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 15704580202) (lf 125905692565667) (lf 125905692565667)) (lf 105015844126878) (lf 1024085)) (node (node (lf 1187857) (lf 3260715) (lf 1187857) (lf 1187857)) (node (lf 58827831861283) (lf 119858847760436) (lf 58827831861283) (lf 58827831861283)) (lf 56630687883331) (lf 7047258149)) (node (node (lf 118208171532435) (lf 3473749) (lf 118208171532435) (lf 118208171532435)) (lf 797232803100295312) (lf 1053955576194228418) (lf 16712016073)) (node (node (lf 2214846487) (lf 3383707) (lf 2214846487) (lf 2214846487)) (lf 11584834533905444192282) (lf 972894631594852500) (lf 17248886961))) (node (node (node (lf 73735) (lf 3195149) (lf 73735) (lf 73735)) (node (lf 6912548903) (lf 13422960712) (lf 6912548903) (lf 6912548903)) (lf 1597507) (lf 69825364451407)) (node (node (lf 5570224147) (lf 3473719) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 139650460008506) (lf 1417261) (lf 1417261)) (lf 8486466154191170060422) (lf 61029808365639)) (node (node (lf 119307280490633) (lf 3514795) (lf 119307280490633) (lf 119307280490633)) (lf 837768498751226002) (lf 14966989007) (lf 129207851638955)) (node (node (lf 12819095703) (lf 12080021509) (lf 12819095703) (lf 12819095703)) (lf 4094124085) (lf 122610110881943) (lf 15168323762))) (node (node (node (lf 7379454313395251101828) (lf 3211543) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663433) (lf 16912621692) (lf 26940786663433) (lf 26940786663433)) (lf 8338874188302428700867) (lf 778321)) (node (node (lf 46731190542357) (lf 3522881) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992677) (lf 138552693194836) (lf 12684992677) (lf 12684992677)) (lf 119311039013063) (lf 8781695141208057757862)) (node (node (lf 87421711769747) (lf 3441003) (lf 87421711769747) (lf 87421711769747)) (lf 103916265447573) (lf 1728595) (lf 61030076833839)) (node (node (lf 2885984291) (lf 15704342533) (lf 2885984291) (lf 2885984291)) (lf 95509714816837451367415836) (lf 119311307448473) (lf 1153058409375531192))) (node (node (node (lf 385041) (lf 3178789) (lf 385041) (lf 385041)) (node (lf 128105521160359) (lf 98967321215016) (lf 128105521160359) (lf 128105521160359)) (lf 125908377215173) (lf 15504023779)) (node (node (lf 117110136348821) (lf 3457353) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 128658162139236) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443753096) (lf 15638257893)) (node (node (lf 237595) (lf 3424627) (lf 237595) (lf 237595)) (lf 101716973658265) (lf 14430134467) (lf 17114718383)) (node (node (lf 8338730055520019054755) (lf 12080701492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4228341791) (lf 122610245066955) (lf 141304358756543)))) (node (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 16912539772) (lf 125906229469349) (lf 125906229469349)) (lf 139650795946142) (lf 1567320846086340636)) (node (node (lf 663569) (lf 3244337) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 136351522422836) (lf 129204361732267) (lf 129204361732267)) (lf 98531217821735768159698950) (lf 128108474425541)) (node (node (lf 963857191810515078) (lf 3408215) (lf 963857191810515078) (lf 963857191810515078)) (lf 3557187619) (lf 14027432133) (lf 9150634525732254580904)) (node (node (lf 4228112411) (lf 3506559) (lf 4228112411) (lf 4228112411)) (lf 103916399648923) (lf 52232641470535) (lf 140753462165680))) (node (node (node (lf 1122439) (lf 3326221) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 14362484822) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5033746499) (lf 122610245099727)) (node (node (lf 10403094675) (lf 3391803) (lf 10403094675) (lf 10403094675)) (node (lf 368683) (lf 125357748158536) (lf 368683) (lf 368683)) (lf 40136939708425) (lf 13208364209916567371814)) (node (node (lf 7969714099905612644488) (lf 3424613) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1387141674136125476) (lf 16040714443) (lf 129207784521898)) (node (node (lf 1318945) (lf 13422362629) (lf 1318945) (lf 1318945)) (lf 33539064504365) (lf 999917878962176198) (lf 3080313))) (node (node (node (lf 1206988891270283268) (lf 3408153) (lf 1206988891270283268) (lf 1206988891270283268)) (node (lf 57727649128457) (lf 98966247473176) (lf 57727649128457) (lf 57727649128457)) (lf 55531042054213) (lf 193520355377184)) (node (node (lf 83418980732527781374738436) (lf 3424579) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719399) (lf 126458199326806) (lf 3288719399) (lf 3288719399)) (lf 119311039013061) (lf 1908841)) (node (node (lf 120407060603027) (lf 3195245) (lf 120407060603027) (lf 120407060603027)) (lf 828761849185206420) (lf 5704933395) (lf 69826438291503)) (node (node (lf 3422871587) (lf 16912449541) (lf 3422871587) (lf 3422871587)) (lf 139100906021037) (lf 977398781112287384) (lf 17181941948))) (node (node (node (lf 647215) (lf 3211559) (lf 647215) (lf 647215)) (node (lf 128105521225897) (lf 117659019165736) (lf 128105521225897) (lf 128105521225897)) (lf 8412670170696942895236) (lf 15772475619)) (node (node (lf 1237015) (lf 3195211) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 128658296356966) (lf 12819226791) (lf 12819226791)) (lf 1486237360290619458) (lf 16712016103)) (node (node (lf 4093878293) (lf 3252619) (lf 4093878293) (lf 4093878293)) (lf 101716906541208) (lf 1744981) (lf 140203773485263)) (node (node (lf 29140078338083) (lf 13422878792) (lf 29140078338083) (lf 29140078338083)) (lf 1040447) (lf 122060489244874) (lf 140754602934462))))) (node (node (node (node (node (lf 548883) (lf 17249067257) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 14630469639) (lf 55528894341157) (lf 55528894341157)) (lf 8523341883) (lf 999919527894007962)) (node (node (lf 1302663) (lf 3424553) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123400) (lf 136350717116456) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 47833655337027) (lf 8634112179769926238370)) (node (node (lf 5838675991) (lf 3342673) (lf 5838675991) (lf 5838675991)) (node (lf 3288719401) (lf 138554169589866) (lf 3288719401) (lf 3288719401)) (lf 129206375243971) (lf 128108608430249)) (node (node (lf 12684861595) (lf 3473785) (lf 12684861595) (lf 12684861595)) (lf 33539064422427) (lf 1531270608053633044) (lf 17248936169))) (node (node (node (lf 303109) (lf 3547567) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 11274616849) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4094042145) (lf 6376054863)) (node (node (lf 1204243) (lf 3424565) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 117660227125306) (lf 129204361715875) (lf 129204361715875)) (lf 127007486189767) (lf 1044961022799544484)) (node (node (lf 1261025489527685128) (lf 3391835) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 3959840803) (lf 5302214727) (lf 7181459499)) (node (node (lf 10805829787) (lf 1187845) (lf 10805829787) (lf 10805829787)) (lf 102816351084699) (lf 12617996332616565440534) (lf 811091))) (node (node (node (lf 40134926082057) (lf 3293455) (lf 40134926082057) (lf 40134926082057)) (node (lf 783718705347707014) (lf 15435874321) (lf 783718705347707014) (lf 783718705347707014)) (lf 13624713411) (lf 140202699579599)) (node (node (lf 12013756563) (lf 3277117) (lf 12013756563) (lf 12013756563)) (node (lf 368677) (lf 139651399532616) (lf 368677) (lf 368677)) (lf 12101532526851584983048) (lf 128108608643239)) (node (node (lf 1269787) (lf 3408231) (lf 1269787) (lf 1269787)) (lf 103916265447603) (lf 1712209) (lf 8389435437)) (node (node (lf 270365) (lf 14362386518) (lf 270365) (lf 270365)) (lf 4094074925) (lf 119311441764553) (lf 141303956054201))) (node (node (node (lf 1417349) (lf 3162395) (lf 1417349) (lf 1417349)) (node (lf 10920940892388331913224) (lf 119856968712216) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 117111478853827) (lf 6778806307)) (node (node (lf 117108257235091) (lf 3260741) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468971) (lf 125358956118106) (lf 7449468971) (lf 7449468971)) (lf 128106595131529) (lf 66527500754985)) (node (node (lf 120409073868947) (lf 3244399) (lf 120409073868947) (lf 120409073868947)) (lf 3422871575) (lf 6107586579) (lf 17114718443)) (node (node (lf 12013838499) (lf 1105937) (lf 12013838499) (lf 12013838499)) (lf 1135011022429913260) (lf 6376087635) (lf 69826438225983)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 15435874311) (lf 99517145063587) (lf 99517145063587)) (lf 8523341855) (lf 8389353557)) (node (node (lf 1695903) (lf 3162411) (lf 1695903) (lf 1695903)) (node (lf 58827831877675) (lf 109963242962996) (lf 58827831877675) (lf 58827831877675)) (lf 56630687899719) (lf 6778806309)) (node (node (lf 87421443301523) (lf 3375445) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702701) (lf 139654889193596) (lf 11879702701) (lf 11879702701)) (lf 129207314800843) (lf 136904835899593)) (node (node (lf 846764701413228692) (lf 3219847) (lf 846764701413228692) (lf 846764701413228692)) (lf 11584834534455804051482) (lf 118761551708356) (lf 17248936113))) (node (node (node (lf 1351813) (lf 3227913) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 12482723857) (lf 56627600613411) (lf 56627600613411)) (lf 1441185969645944864) (lf 8523603999)) (node (node (lf 5570207763) (lf 3359031) (lf 5570207763) (lf 5570207763)) (node (lf 1053937981860438178) (lf 128655343566906) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127008023109831) (lf 1892455)) (node (node (lf 119307280507017) (lf 3375457) (lf 119307280507017) (lf 119307280507017)) (lf 12148170899) (lf 100949364644900102929465414) (lf 131407411962059)) (node (node (lf 10671579287) (lf 10201636888) (lf 10671579287) (lf 10671579287)) (lf 846779546229620890) (lf 12617996332616565440534) (lf 1859795))) (node (node (node (lf 110512261243017) (lf 3195157) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 16643981329) (lf 1384489) (lf 1384489)) (lf 15235342531) (lf 1144036915530088606)) (node (node (lf 29138736029715) (lf 3440961) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992683) (lf 126458065109076) (lf 12684992683) (lf 12684992683)) (lf 119310502125765) (lf 131407143297191)) (node (node (lf 50031738707987) (lf 3539303) (lf 50031738707987) (lf 50031738707987)) (lf 103915996995733) (lf 14027448521) (lf 1957999)) (node (node (lf 88521156264080) (lf 15301910628) (lf 88521156264080) (lf 88521156264080)) (lf 8389107741) (lf 119311441666201) (lf 140754200232120))) (node (node (node (lf 1679533) (lf 3359011) (lf 1679533) (lf 1679533)) (node (lf 101716705222823) (lf 136349643374616) (lf 101716705222823) (lf 101716705222823)) (lf 125908377182403) (lf 7181459523)) (node (node (lf 99516339658901) (lf 3375433) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 138553095848026) (lf 11879702699) (lf 11879702699)) (lf 8560226109437932765320) (lf 57731139051561)) (node (node (lf 2214830107) (lf 3482023) (lf 2214830107) (lf 2214830107)) (lf 170427658059798) (lf 14295916739) (lf 16040911055)) (node (node (lf 15235080355) (lf 11274616839) (lf 15235080355) (lf 15235080355)) (lf 1564735) (lf 6107521051) (lf 1720444884026638398)))) (node (node (node (node (lf 1597575) (lf 3260675) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 16643981319) (lf 125906229436579) (lf 125906229436579)) (lf 139650796044462) (lf 696349)) (node (node (lf 139273) (lf 3309867) (lf 139273) (lf 139273)) (node (lf 10994520702001000833058) (lf 125356405981236) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687948871) (lf 57731139018789)) (node (node (lf 711652314142883974) (lf 3490133) (lf 711652314142883974) (lf 711652314142883974)) (lf 1466419) (lf 1053962173398212802) (lf 16712016041)) (node (node (lf 4228128799) (lf 3408255) (lf 4228128799) (lf 4228128799)) (lf 105016045559979) (lf 117112082825364) (lf 15638077617))) (node (node (node (lf 188423) (lf 3244301) (lf 188423) (lf 188423)) (node (lf 3154436131) (lf 14227767313) (lf 3154436131) (lf 3154436131)) (lf 4765294659) (lf 69825364451359)) (node (node (lf 5570256915) (lf 3506487) (lf 5570256915) (lf 5570256915)) (node (lf 3288703019) (lf 116561655005256) (lf 3288703019) (lf 3288703019)) (lf 8486466157489772093574) (lf 61029808365607)) (node (node (lf 119309428007061) (lf 3309923) (lf 119309428007061) (lf 119309428007061)) (lf 1482805) (lf 16040730831) (lf 130857656139978)) (node (node (lf 14966579351) (lf 12080685108) (lf 14966579351) (lf 14966579351)) (lf 4094124077) (lf 119311441649815) (lf 2039929))) (node (node (node (lf 237585) (lf 3227927) (lf 237585) (lf 237585)) (node (lf 57727649128487) (lf 17046683665) (lf 57727649128487) (lf 57727649128487)) (lf 1613893) (lf 778273)) (node (node (lf 46732801155093) (lf 3547567) (lf 46732801155093) (lf 46732801155093)) (node (lf 846773498580123812) (lf 139652204838996) (lf 846773498580123812) (lf 846773498580123812)) (lf 114912455614601) (lf 1044962122311188646)) (node (node (lf 102815008792731) (lf 3457387) (lf 102815008792731) (lf 102815008792731)) (lf 103915996881045) (lf 5839167571) (lf 69826438324303)) (node (node (lf 3422855203) (lf 15704563818) (lf 3422855203) (lf 3422855203)) (lf 103916399665325) (lf 136903762026649) (lf 2072701))) (node (node (node (lf 647185) (lf 3227941) (lf 647185) (lf 647185)) (node (lf 128104447402121) (lf 102265856147496) (lf 128104447402121) (lf 128104447402121)) (lf 125908377247941) (lf 15772459235)) (node (node (lf 6641530511650192507012) (lf 3490121) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 136354743648356) (lf 11745452199) (lf 11745452199)) (lf 1663051) (lf 136904835916005)) (node (node (lf 2214830101) (lf 3473779) (lf 2214830101) (lf 2214830101)) (lf 136901614280873) (lf 14430134419) (lf 140203773485287)) (node (node (lf 1351717) (lf 12482723847) (lf 1351717) (lf 1351717)) (lf 8523341883) (lf 122610245066907) (lf 140203773386943)))) (node (node (node (node (lf 873787397950718084) (lf 3416479) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 17046683655) (lf 125906229502117) (lf 125906229502117)) (lf 1144019321196232862) (lf 1826911)) (node (node (lf 1187977) (lf 3260721) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 138550545711156) (lf 102815948431523) (lf 102815948431523)) (lf 113812943986883) (lf 125909316706469)) (node (node (lf 1253401) (lf 3424599) (lf 1253401) (lf 1253401)) (lf 3557187603) (lf 114362968260804) (lf 1925227)) (node (node (lf 6375596059) (lf 3539327) (lf 6375596059) (lf 6375596059)) (lf 103916399583387) (lf 52232641470487) (lf 130857454665904))) (node (node (node (lf 1237127) (lf 3162383) (lf 1237127) (lf 1237127)) (node (lf 96218610196643) (lf 14630469649) (lf 96218610196643) (lf 96218610196643)) (lf 5570617411) (lf 140202699612375)) (node (node (lf 12013707411) (lf 3440955) (lf 12013707411) (lf 12013707411)) (node (lf 3288703013) (lf 126457259802696) (lf 3288703013) (lf 3288703013)) (lf 44535120453641) (lf 13208337187768711561254)) (node (node (lf 7969822190145161576596) (lf 3457381) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1387141674136125460) (lf 14966972615) (lf 1071985919098699946)) (node (node (lf 2214846489) (lf 13422862408) (lf 2214846489) (lf 2214846489)) (lf 33539064504349) (lf 999917878962176150) (lf 25233924200))) (node (node (node (lf 1286289) (lf 3424537) (lf 1286289) (lf 1286289)) (node (lf 10920688686960707141640) (lf 102264782405656) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 11953868501719538221060) (lf 1859683)) (node (node (lf 83418980840616371454885892) (lf 3457347) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228259887) (lf 128657222615126) (lf 4228259887) (lf 4228259887)) (lf 128107132035269) (lf 66527500755045)) (node (node (lf 120409073885339) (lf 3309933) (lf 120409073885339) (lf 120409073885339)) (lf 846776247694688404) (lf 6107619411) (lf 13503584176538450182190)) (node (node (lf 6644129827) (lf 16912523388) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 1117012018962530456) (lf 17181941948))) (node (node (node (lf 9961593105864873607174) (lf 3227943) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 6789194545579406164104) (lf 119858042454056) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412670172895966150788) (lf 15504007363)) (node (node (lf 1677910035) (lf 3342667) (lf 1677910035) (lf 1677910035)) (node (lf 16040452263) (lf 136354877866086) (lf 16040452263) (lf 16040452263)) (lf 1486246157188972619) (lf 15638257865)) (node (node (lf 237589) (lf 3375481) (lf 237589) (lf 237589)) (lf 136351858458792) (lf 5704933445) (lf 140203773485231)) (node (node (lf 55528894275619) (lf 14227767303) (lf 55528894275619) (lf 55528894275619)) (lf 8523341871) (lf 999919527894007962) (lf 1153061708313116862))))))
set_option maxRecDepth 524288 in
private def p2454613 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x329c4e64cd599362732603c21d180d334e24786ba99a319dc39c4ccf8e4a0e42666c6770f69332e0768167019533264ec8bff804e009418c8bfe998f08743868cc58cee1a925dcc6e70de22ee2661c3bb071d32f624184c497732ee44e84c15846a3052602c0270046305413189d10de212a44de4849980a276401280230f7a262441288631955207603f881d109130160838c04995b0f041c74c5d868a0ecc1e58c5c987f1ec439c4c05938a32b461f85c9138232f41f783fd1809330630a87db13b932f62e48cbc997f221401380230dba316c1318717136130fe65689c501fa30fc4e08cbf07de3304602c9e10c1230144e44cc181fa271465683fd197f30fc65ec9c1004a008c0e4812910be2084467842d0c2a0ecc62ec7df13b930fe0128023187e208c4308caa987f1f2c36e856b0b82120c0148023111223d426389bd18ba30fa65dc445096532b64e280fd195a278440189dd19762e2430a89c0997718fc65cc60b139132b61fe8cac996f1d6c3f44cb586320d02656ccad1967201c4f04cad995a270430a880913b932c630f865c995b271407e802500462e2430f8cac995f310c42d4cad8fda264c414885b195707240944ca987b61f82653cc8d193532960b383b099471b743d2488d904e2232443c985110d32866418344993f264c41489390d35327603884770d55326e0148027179532663dc86dd0dbe30244e64c9789ca1ab264ac6610d7d324e61e89c099231d044e64c8f8c521fb2646cc791109322e3c087f8991312a43684c8785fa024a642c82112612d465a88992990731f44664c7f90c6209463f4c818c5a197429287e8987f009c01186dd0e3630fa63fc9890f7931f64c888a498f71b943df4c5d8b9a317263cc991127531de59d888298eb2624639c93510c531c662f87ba98df1c543e54c6d8ea21b0a635c4710b1d31a64578c67932a232a62ec7cb04562e5462e4c659042260a631c98d10cd31861d9842c98bf260c4c288ce98b71bf438b8c5b13a131764e8871b18b708d44d84c598e362faa62bc1b9083931563f6852d0fd5314e1d987de98a30cac1d54c4f80fe054c4208869931e21a2626c2350dfa2742625cc43114531263148c478f7a2f7c3f64c458b4a14ac3f44c439052264c3f64c4187b60eaa61fc263136130f60148025187130ee10e87130d4930e62ab8586986f22a41318c3590462222619c63d1863143c3034c2f88d6163a616c76d0ff530ae5ee88a2985317243e84c278b921f3a5d2c029004a2e92612c6fd0f95308e30f87ec984315ac2e04c1f8b9a1f2a60ecb3b1145306e38b8bea983318943f64c178c3e16fa60ac6e71827009c0118b9f973e098a5e4cbc91111304632085c4981f0f6c3ee4c0d978622ba605c6751813087435248ad904e22b2603c70d0d49301631f87fc9807161c600cbfb12212ffe1a08bfd914a2fee40f8bf993021ef25fbc7bf13022644452834097eb209448b4bf3890617025f8c587127e25bc48a4bef922e24d44554bed932224425f5c3770fa12fa61e58b8697cf2d6c4544be588ea1ab25f1c7c117c31fac5efc97f17bb26544c94bdb8052008c5cb89bd0f7e261c41188f5098e120c36b865f0cea2f544e64bd98f821aec5ebcb8d12fd2f56014802717a71a6c5e8cb710f7d2f3e31f85c4979b123435d4bcb8cc21a6a5e4c96f130d2f1e3f58bc593262f0e4148bc192fe1ef243fc97d10fd2eb63738bad13a12efe1c68bbd905222ea5ddc027004a0d025dcc9bd176f12a45d14b9f973e22225dac47509e92e6e37b87ca91ef209447b4b978052009c0128b97095226045d1881f1382244449d85870f4e1a6c5cd4bb38ba61f2a5d8c4970b4a14b435d4baf923e26144cc4bad8dba1bb437889cd137a19d425486d691d725f44754b97972a2e5a5d5c6690f592ea624784c68c63157c31884970b492e9e33a8b14974b15642c34ba38ad6171c2e04ba191ea2e7e41189870f7d2e76414897f0f7d2e6e4e686750df21b5a5ccc7bf16df2dbc4524b978f8227625cac4a90e06173436b87af0b812e4e436889592d222525c8c31b07820cf25c7c319046a0d0435f88a3171b26544a24b8b88ba1a6a5c4c56b0b9216fa5c3c3191326266441488211146232c459833f085a04841b64b7f8a822dfa5c2c2ab0e7d2e0e12087050dad2e063b2873e96ff0c040494b7d900e1fe25bdc681003d2de615283b096ef1ecc1ce860096eb19ec3da4b738ee620143fc4b7192762dbe4c8898096db042c0848b2e96d70dac35e8b69916a2d9e4b7894a96cb030c3da4b63882619244004b61819a0d025afc3ab037218025aec1670c012d6e411893e96b3041c1b64b57846a0daa5aac81f114a0cfa5a9c67d0f692d46414890e969f20a448d85a49683002c1038b40969b21045a5c05d1027204c41a4b4984860c0a5a3c80d00152d1634185110e792d0e0058b4180ba20344c68832967f0dac59ec97f167726544574b3987ba1f8259bc50f0c8617f259ac4070fd52cce25485bc893f127c598c50b08a92cbe11c823b165b002c03f8811131e2102595c84100fd2ca64b8899512fd2c9e22584470e6d2c962ba8577003d2c8e12086d696430cf458fc1f70d552c7623786aa963703b42ca4b198f6615bc2b880f3003e2c5e107835c962b11d43514b1381e61652588c02d017a06140b4808100e1) (ReplayFast.packedGroup 6 0x1efc4bf8981130e20a440f8823132624ec4448263046a274437f8c049743268401086dd19712e5e5a88b19136203f4013802317721efc5d0898713a2208c5cb88890456098a5dcc849135a173c58c89b116a203f436e8bb90dda1b9c4e089cd13a219d425487bd0da226043b8881f122233c25d0cb51163226c40138023164b08d45cf4b1996a2305442489ad06ea2c644e28b25137a2eb45a88c01138203cc60089c10052008c3de8ba112fe261c4e888291046264c47a87011982273437584cb0a8e33a43cd4cc19342008433a821d06ba1aa4197832d08de007a58cc849135a2c642e589c1175a3302605c61f19b52c6666e8b2516a203f401480251632302c4e04b199a0e21244d689a1004203cc58c4d0796a221244d68375182931764c0881f114a3172592cb2519bb26d45ff8b50997b084464cc67b0d492c9642489ad193217544e08b25138a30045a84c99964a27145a88849135a03f40278375028203cc4e08c01980230f2592c849135a0dd402780fd0b9e050407989c1164a33742e04b25964a21244d680fd009e0dd42e7814101e627045a880e5197a12a44e88911127633c464d808d139a1c4c64c4b25909226b407e804f06ea173c0a080f31342008436e8d0709e613c42e0851d0f5e15d4592847f041e1a92683c6dd109226b407e804f06ea173c0a080e502862d444d080210952128464c89d1003e06b436f820f0b7e2734682c7af0d4932f640f89810f7532664d389a1004212942508093003e083c11f8284981732f42e085550f5e161c488881f13021ee464c8c0b13a132f64de84831a0a274465e8c0b981626f2682c6e5197933e64cc8c650f71302e36e86eb1816273265ec029004632f2676c96f11e92e865d486e5174132f65d084c6975b2d445d68c1597fe26d2609c76f0da12f6e33a86a297ab1c043cf4bad975a1b745a88849135a00a40118bdb0f8226044c3881f1046244447a8c15187a27042ea89bd1752131c4e884830dea1e1c38089cd13622f54609865f04561b6a60accbd17b72eb436e8b5117b6270460a8917922e30f260acbad16a21b743e08981103e24444bf8829132633b25edcbad0dba2d4442489ad01fa269c4d0802101e62f6c4e287bb130e208c47a8c150282166427389bd00aa2ea438089d0982b1b745a887bb130e208c47a8849135a00a401183751362305460989d104561e1c37a86ff139a26f45ea84c70cbe120c36d4cef842e1a925d6ccef175a2d4442489ad1342008465e87bd12fe26044c38829103e208c4578993122223d461e89c101e617544de8ba913a233e43d787b30ae215bc1ae801f19be078c4f08d038eda1b4a67cccf9062e1ec419589b919f627843b68d018da633fe1f88cfd84560daa67dc407191d33e666f89e1100a27743da8b530cea324664889d4975300a401186e5175132f642489ad138a173c2e589bd197a270267bc2e1086132f65a880fd0052009401187bd12fe26044c38829103e208c4c9891111ea161c30a855513ba20144f08cdb0c3e195465e85c499eb2fb44c04917922e33ce3dd8825131133c64d389a1005200942c38ba50aaa27242e085bf0c8214fc0494cef975a2d4442489ad01fa269c4d080210f7a25fc4c08829103e264c4888ced187a2704079814119de015458ccb190b2533be5d68849135a03f45a887bd1302207c488897f1052264c6768c3d138203cc0a0893b009e26c460a89d1180b33a46024ced81fa00a401289c517b627042c38ba50aaa27242df8ceb8c7e187c66d89e097b721244d680f30ad6164a5d6cb51109226b4014802306ea26c45d68c150f7a27444bf8981130e20a440f88231326244447a8ce917b6271461e89c10baa33aa5edcb51109226b42e78bdb0de226f25d6cb51109226b41ba89b10052008c60a87bd13a225fc4c089871052207c4118993122224ec44488f5175a271461e89c101e633a46028ceb937a1bc42638c13090608ac36c4ce98e9e1db44f08ce787fa1faa602c029004e30144e686ed0d36304c65fc65f04561b4a602c9a1004219d423a86d10d52165425182170ae2007a5d6cb5101fa00a40128bdb17722eb44e0822b0b0e30142aa85c097b72d4407e8c1304562f6a65cc6ed0dce27344e8867508ea1aa42ca82170ae215bc00f4cb386f21f3a649c3790f99313633e86d096a327646598849135a2d444da8cb9138a32fc013802506f626c418c8341114a22ac40f8825110a245c62687cb0bae324a672c76716f932e642489ad0ba21f3c42489ad0ba22d444da8027004a0dec4d883190682229440f88850f96313601380230dba3132659c9d9196632e2671c81f114a2e42670c8291326323a659cb51136a009c01283190682228c41489931966337e3148cda997327644e28849135a17445a889b501fa009c01283190682228c414899319722e242df89c119bb15cc30489c89973187c66d89e1100618fc65c89dc99b70ff43f64cd98c52323c66bcbaf0b4933564c2891e98b7265448d4b5198b621244d6837916a232fe3e687cf0bae270461e8911103e32fa5a8ccb318b62d441fe8c8f132620a449c8cd496a332cc42489ad06f20ff43e885d7138230f45a88c8e989b31341314c5b938a21244d683790ba2316c3e84cd58dba1bf43848ca799aa274262dc71713621b74013802318b61bf4384826313a2)) (q (ReplayFast.packedGroup 6 0xddc3e64d87838219726bdccd314912ca63d68b290f7d342e052809f0dba1bbc6854821904229343a087e114a9356640287dc904329341d98d5914a21d0452a8d7b06ae0d541ed8d5314621efc4c18821119e360c6c2cd7f14b1360e1fb8d81839210b26bfc8050fb535ee6ac8a51076603342148a2d1af32ff41a24d538146027c36e86ed051228a246ac99f085a209e41388d49a9b14543024d2f891e2fee3a886ba8d2f18a43f44429949a07dc34b881f10ba22c44668bfb14a2354c6a68a29040a28b4214832b06b20f6c69744298cc607dc6a68a29040a28b45188429019a35e451e8d7b144a175c2ec8a39146a155c22e8587121e35f641489711a9535ee5148a31085203346bc8d77147935e62e685d1146a28946b6c1c9177110a60fb80a1013e0d741b0831707660fc41b6836b01fa094409d8429039228926a9cbfb1aa629426b1c32106d93536051809f0e2e0a225fdcbfb0d2d352636f87b89a63123c35f48bb8dba1ee2433c7510d79203637687b88d2f29344b98697145235645288d63101a0e0c37687bf13062084467897f105222bc1028a2d0cc634bc1a383b303ee22ec1ed87ab14620fc4431c36b104b0944215480d9ab22944433869714521bb43df8987104623d44bf8829115e35341028a2d12e607dc5268663101a289407985d506be28d418b87b30656352451883f106da0dac2d082531ada131a406cd5914a2219c34b8a290dda1efc4c4882510c625fc41488af1a9a15f41028a2d03f625cc0fb8a4d0cc627944d38d7906be0c5c6a485610ac6041c1b7800b1aca094c4068127101e05dc6984d799ab22944433869714521bb43df8989104a218c0668d77820e35926bac561168d35ce30f85fc9acb07240914d639a9a356452888670b361a5c51486ed040a28b40fb8d65144a1efc4bf89891052209445788631ac60d641b08317019a041c1b782530249358e6a688671ab2294434b8a29149a34bc37681f7040a28b42cd8d651ac628926b8c1071adf0fc41b64d658142027c04089e901e60d7409d832f023935566978a4c9a9b356443386971452081451681fb040625cc4888a4d1472166c0fb85df0cc6155c6a489e5134e025430a861714aa0174419880f101a22ec6aa835908b60f6c0058a3106521eb245dc1371a9a0d7a433c6971452356452886ed040a28b41018a4d0cc6269c04a8a3d1aca172c51c87410f7e29544bf88291326182430b805d10661f843ed880f07660f6c40288671462296419083f119b618bc45d4d659ab21a5c51e83831ac935b622b85969acf08d435f4d65949a34bc34b8a291ab229443768205145a07ec101891103ee27944d380951aca28942e785cb146a28e422e8d67019a161c6b5c6171ad3156c2ae8b429acf028404f813b06c20d7407e83db062e28c41f887bf167a0db26b2c6971452356452886ed040a28b43f08d6387660f6c51881c90f82260c41083f1119e10b26b0c32d065e007a6afc6fd10121f326aec1271ab722bc4ca885a9ab329343a08d579a9e29526aac6630aae35242c380cd06b9354e3e387c91a31354637e8d169a9f20243ed4d4d87b628c46a5c3210f59352618b87ac9a8f200c3ed469783ee028c04f86971492351c528870505121f1c68c4d478d2e29243808d1714b202940518d458f7a25fc41489931a870ff43f58d418e9e1e7a69fc3fd06e107160e280d3024534f6005887d1023263c4084d3b839210ca69cc1c7169b2d3403f4d37890616aa69ac1070b550b1616282bf086534c642680de9a5b041c1b7494586320db234bc91103ee1a5c4a28d2c89fb13f43964945949a25143e38a510f7225fc41489931a6234ce3a88ce6928b198c051809f04fe0a2411587c314a21ee44bf8829128a1af43a88d3194b22014697c74114a934b652687411a571f6c52a4b9d973a2512694c0d3067d1a5e0fb80a3013e1b7436f86e10d2e0a245288a3506ee174c2e685d9145a28e451e8a251873035c61c4d2783921972692c3b50859348e141874f04561af2690c31b076a0cf268fc7070da134763b687a09a3720cc02e4ca3814a028c6514d19814a028c3d24d138c3e18946894d17814a028c68ac76d0f3d34266848a4c9a2717f45204d11863e2d1e4078b469a1f123c2d24d0d81ae0cfa685c4ef146934263a08a44986715cc6194d0780fe1d84423892d12d522ee4b888bb071e1eb405b815291f7263447d43e9888e146c23f43e787d201ac1f34cf18ada1802675c6610cc62bfc3b28b0499d320a44c98b3499bb030c08b4cc18a3a1a8a65cc771048a1b4a609c4af1825317600e84ad0da21b5c3b8824698431dc43d14c15958e1bbc57d4c058dba00bc01889bf0dd21bbc4e989cf180319d43544bb9808e04a25d6cae50b922b5a5d4cba9157e1bbc5414ba98dc21b8c53c4ba58b7e13542e24b19894e1b4249dc7af0b2922265a88bad163226c449d89bd174a271401386f100461efc4c388231112099c01488f50996151c5d489d1060a25fc414899319d21e825d2cb51163226c449d89bd0de221244d680fd0052009401187c112fe26044c38829103e208c4c9891111ea131c2418ba11382161c5d28555139233ac2e24ba18b96308249dcb51175a24ec4da8027004a31743de4b978dfe1b4a49dcb51163226c442489ad004e008c5cb89c5180227042ea80f31742) (ReplayFast.packedGroup 6 0xea277cc4a10b813bde23486a29deb0c1411582869de712842de4ef18c7e2002777c85b024d3bb60b281ba9dcb3b9435d4eeb8e221f32774c71b1b81252e4b7874f12961b02773c55f15953b963d385aa9dc715443cf4ee193321fa276fc4730d45374e17b8738819303246e94edd80fe20fc44c48e9931a23a276dc321080e0e3a20cc1b503722e2220bc419011a105a633c1c9104610b4633891a9db31b9424787b91b2616b2737c40f0c761fb24a4ce6f12913b5e25885330a821e7a76ac2fb055d3b4e5b7833c9da3189c32e85230b493b3e036806f07c93b3636f87bb17ae1afa765c35d06b2063407c4ec980621aa2763c3211d8b0fc41b54ec3862e1ed2760c7171b113afe4b987ac96d708d43348b6a9d7b08443524ebb846a3a3435d4eb983621802643c041190d3ade3ba8eb588221fea759c02d00621652637c5cd18dd3ac638486ac9d5f15cc3004ead85a60f92755c4151d530bcc3ce4ea7882a3a9617987a09d4715ac2e485929d4328640494e9f836a171274ec01b003a391a228c6010c06114428a4d9f8cc2198c57e4d4b9a96367c4114c8d991a098a41fc98d107d3a6e22385149d332bb42e98aba9d2f1eb46cf85a49d2b00b4018859692c726344b14e939caa2962748c201078e0c7419e4e8f86360cf2746cb6906d53a2e40187f89d13201c3e54e878e2a392a6e2ca45014a028c6e2436986d21faa742c2ab0e793a0e3b286d09ac326ac4f48d609d031a5c52c4913930a244a73fc5110e6d24fe314893e927b261449e485f930a217a734ce69133539f61028b8e9cf71cd43034dd18cc21b8c6e848f3930a23ca701c5c71c05245624189149cf31e1c39b4e778f4239d63a78ce69ce719a43a88dbc9173235c45c4e7187fa2f1a737c98513321faa736c6770d4539ae11a8dee9cd32d9c35d4e6781fa171268acd151491399639a83b09cc7020402f8e61818e05a272fc5730f6939761e5833e922b245439b4e5b935627a46b087b49cb31ee44c1c983130a26646734e578e82293272ac8051ca71db43fc4e51891e393e2d286bb1c9b2d9c4904e4b814a027c4f4808509e613d423384b89c9333e43f64e47866a1ed26ffcdff0b7d38be36e87171c5d391605280a31bd5390e5248751149939066da87e89c7f029405187410f3e1d945264e3d84821b4a5dac6dd0dca2ed247ac987008e25bc47a84c69c771d3c3f54e39865633325dacbb5146938de3128e359b521f02719c55f1a1d2ed6052809f176938c627b87369c5f367435e4e2d86561ed2715c32f0f6938a63858b149c4f029405188091b8938964c289830f79388e2b585bc9c4319d410e86fb0d51387e4c8828b117a0e3270ec10710460ff46d1836c9c371bec3514e1986d21b0270bc36d16da0daa421c84300fd35ee3a7876d1bda35ea70ac48f0b55384e33a8e118dea1a8a48fc931130a247c4114e0f8abe383631088229c171c345144e09981a0db2703c3db1ab124ce49a89329c0b02044f480f301da045a701c56b166537ee6fd8a489c031d9c4004dff81fa0db26fec7b30a22181c1d38b449bf719d45224df98e6614526fbc0a1013e0de42eb8de49beb1bdc6f9c6750d4937c62b687b49bdf1c645144c03980629326f6c76d0ece29243348a4c9bd71d3c3d04d678cc2359a6f4c08113d204ac05d81169bcf029404f86dd0dda13d423a8a449bcb03cc0a24d95814a027c36e86eb1b29378e67c87e89bc319a435d4b858d0a2e125f9c0fd17e5377e18c833c9bbb0fbc3fd4ddb890624526eac0cd1ba937661c1835c9baf0dfc07983829bab115c2ca4dd39b421ed26e8c2050d351cc639883b09b9f17446594dcd87fa1fba6e5c8090dfa1e926e4c0a501461e7a6e3c0a50146202437e87a29b8b1c243d24dc3814a027c25487030b9a13ca6e0c5cd0fa136fe06b83409b7b08d435e4829905225c418c87ac9b770ff466d8db986d636de4cc88b3930a22ca6dac9991b6726144a44db1840a0cf45f38b8a9b5f19f439b4dad8c3e36ae3de8da992fe264e414899319b5369e1da838e9b4b120c5a74da3924624d445b4da18032006c3434d9f923a26444b94d9d846a28a26cdc0a5013e02144f48063135612e423f84ee96f727a44d5867f16f536366c6897e990b32144c14d9998a60cfa6cbc5570b522f0e5e1891a9b2b13d451a4d9398b625fa6c8c6f10f7d363e18c833e99e733cc4914d8d820e20a448d85a8914b229419f4d5388a6144a6a0c0a50146300e3b387a0927f02940518d410fd124563a786ba922330741b648a598b6228a410c821149920ce24184ee9047041c2d448218e8220cc52a480f8852293433180cd104228943a08a55114a28e440785d10bb228f451a855708ba161c48a8823127e2e2c36e883390123462407ca51149a10a44108a25114a28e4331880f147a173c51a881f8dd62f445c5480f94a229342148821144a22942cd85db097629342148821144a229451c8557019a1d0452a81370d120294051809f13d201844d5880f0dba1bb436f8d531452292414381e3044e039400f84a309de115c601480f9472155c4f289a7012a1ee44bf89811052207c48d89931222161c30b845b0e8601744198d7f101e296447486290fd216943ab875109352296066874114aa175c07985d514a228b451a86eb0f72260440f88a5068a362e1d987e09b13))) (q (q (ReplayFast.packedGroup 6 0x3dbe021803f0b813db60db811a9ed714fc25c48678cd2219a7b4c1b302d13d9e4078a449ecb2c243a08afa9d9300bc7644f63880e1fb27b0caad06423d7e203838c9acf2bec5458d6716053d7604686529eb71a14327c32d0f69192e327808f0c953d6604580870ca53d5e2b786830f693d560db811c9ea719fc3684f17865a1ed40f4835880ab027c02a41e18642198c11681fb052a0dbc0f088b49d7f15b42c9858f01ea3a6c0b48604866b0034007833498bb182c5734a21820e299a50ec32f0ae21ed250cc2cb0e712856305892693db006419789ec942301b40b44a0d805e00b41b04a098086010436d4a058cc2280611a89fd92121afc2d0c5a106dd27e639c89f58d5626560f2899493e308145c849ed81da27a61ae835b05aa088a4f3c195107d277e38187d093970c6c102833c9357144422a49a58ba6268638787d0932b0b34110499186420fc411a836b131f31a4215498d8cfe317200fc9c7003d25f64e1897c92f7277c4bd497993b625e24bbc9e312ed25d64eb897492e326fc4b8496f936e25ba4b4c9af12d125764e9895c926f273c49b4935936624d2496c9bb1259249e4e58926812726ac04949239356248a486c9a9121900f6015803c8067268c01948c9804223224c2c02f1e2d0156015805480a300ac02840538056014a025c0970095012604b8048809b025c026404b806a012a024c0350091013601a804c812726940494017802e024a00ac0150125004e0098092803f281400f497d9402007a4bdca1d003d25e650c801e92ef288400f4975942a007a4b8c9fd003d25be4fa801e92d327b400f495d9422007a49bca0d003d24d64f8801e925b27e400f49279412007a491c9e9003d24364f3801e8113022400f4087810e007a021c043003d0106020801e807b00f400f40338066007a464c9a1003d022e045801e807f00fc00f405d91920172005c8c9001501fe496807e903324b440c483992d220e240dc9691035205e4b4881691cf25a4473489f92d2227a418c969106121ce4be8872902b25f440a487792fa21da42bc97d10ad21464be8850905f25f4417490b931e257247ec98f11f922464c78890909f263c42748d9931a2362447c98d111d21ee4c6887a91bf261446f486f930a21ba05cc985017124264c88ebe90e3264443848459322211246ec991124d22f64c888bc91af265446e4847932a211a41ec9951079230e46b88c290cb235c432484b926a212a480c9351245110e4b7844283c325bc0f047ad92f61eb2470c9790f59237e4ba87ac91bb25c43d648db92ee1eb2339c9370ce515a6486856891b324242b44873921615a2297c9010a5d110e46f844290e3236c221486f91ba110a425c8e10885211e46c844283c321cc0f0484590e2078241ec86f03c102e642580b880ff211c03f4839908a01fa02ec83d00b920de41b805c903720e402e400b9036002a40cc8190015205e40b800a902b20540054db18dde36c262ec01718b92db601b8b6c965f00e45974ed780863b5a064c0c701913b363308ecc9e7f19dc79f4e878ba63a1a636c66918d91f4e1bd87d29e1f0dec7874c4186563102651c805194532e63408cb8821b00dc0864b818cfa2e02185c09b0615037601280dc81bf009406f4209804e0822105c027041508f601c823c893300ec24c449d8076127224dc03b09351186014846088bf00a422f44638052118a5c1c6811705012e011804a8093008c02440e1804a03822a5c09d0a950136011804c81b7009406d4f518e1e370278bc2cd1e2d32ee0218cba9a8320146a04cdd807e337225cc043097112c602184b0896b010c25a44b7808612da259c043096511f6018847c80ab00f402a4553814a154a07bc02d01ed03e601680f881f700b407d431581460c520e6c0a10399014601e8050839f02840e74053807a014a5bfc04316fd045e01f8116823700fc08d4119807e0462125c0410495091e0208246823b00fc08e4479806211e2114c02f0451072e05081ca84930104124424d8082093223fc03108fd11ee018847a890300c42404227805e089a111c02f044508960178224844300bc1104f19805a3c6274dc51b1d350fa601883e892371c443e848af820e1ef44bf8995115e246c1b8836d04561eac69bcd370db13d3e03783ec9757143c2fe4973932225cc5d54f4d8a1e1cda29bc79d0a6e1e927a5c50f0cfa1de439b4f498ae616f24abc96f12ad3d1e20687ea9e8b262c3de4f43978a1a5a7a0c33d114f261445349538c662b2a420c99112a520d630c875700fe21044c788350e8a017279fc7371e7b146c3514f3b83660eaa41fc83f00fd3b962478ee49bc3123c6f04f398992132c21b84629e6f0bb4175836a9e6b103c799c62f0fd93cc606983d3067d3cbe0bf833e9e5b208c3d5836e90770174496883a9e5718cc2af85a49e53182c5654f278632041c1b78da30b592046408800a90270174409889a9e4b30fc1d44f2380ba117c41b88e592fa2392790c2df05ba0daa78fc1f70d593c76066833e9e371eac41147d38e3617643e94f19817a061407d4f1783ca089a78ac04f02753c4e0f681eb07513c4626786a29e1f013c2ec81429e1b041c5314f0b975e208a784c6791ded3c1e2ec87d09e0b1d045684f03847219b435e4f0188e61ab2353c2110d4d3bfe3a887e89dfb18946f14efb8556) (ReplayFast.packedGroup 6 0x1e9c2c1869aa02f174480b504383f208046b4504199da218281fcc1d139540e62ad855d168d4066086836c9bcf187c6ccc0fd171120666cc88192032379c53a8a97152a18941fb87ed133222cc81c8a9d0dda3eda81cc5c91f3a08d46128a98a04f159c40a4de7a032366440c831b1bce40e47f18ae70c4a0fdc1da87ed1332267c4538c65104e0cf481387baa07b1d2c02e8960a07340e457386251fcd40ee4cc899f114e22cc41383f7076a10ac74782511f3940e67d4831b0c3e18945768b8901fa3ebe1fb89111395127621b849c9bcf379c18d90191b3215f45408a7f0c4a0fdc1da87ed1332265c4cf88a7116622f4413838f071a36040a5814f076a0c6c2158e8f067e0afc79081ff01ba0a6444a88529bcf40646cc88191bce2a045148a7f1f5e1b748098a870dd61b7c53c8a830b8e380c5db9025036e19fc3408651207224d27d7c6251f5e2a1c2e4903b184a2a0a81dc5c90cc60c6c2b587510fd226644598db30d76120c2e080fd1fe53ebe3128fb69bcf40646cc8819063615ac6f38faf0c3e18945738aed0cc608142e490130b7a1b742418dd5128e2fec6128ae89f5f379c7d786dd20263ea457b50138b921f2a7d7d0131f5d40d65238a0f1699404e6f39013040a198c18d8c7918fa242434d8439068202bc102866318f21a6c014874318fa0c6c2b58dd51d1e17241df8a17149e20dc40a8295045a2112809cae715ee17247b187cb1332265c6d988bd20262af43818ffd15e5404e8098c2515e5404e5218a0b139a0c6c8098ff09bcf0c6c2be859b1bce189457389c9147e198c10286ed0f76260463c8c7d12121a6c19e8341015e1d0c21c83bf11b2346a6f3d0350b8e3edc36e86ed0dce379c5798e03176e40940db867f0d02194449b90399f2a04440285037840a375281acfb70dda40ce3788abc9f8b07240934dd598f231f434d8dd5068136666cc90190c4a3f12818c7510f7633a6674897ea03f1d4459a50198fb62c3a805c66f200715944844fff846608bc5964d99a03220648058b0d161e2bc45509003161a2a2c58186e70f76260463e831b0ad63ffc23a85c71b3216527ffcb0d15162c0c37387bb130231f46328ac70636295c50f89e10ad63ffc53985cb203d07060e0902f907e238a801ca8b0cea1bd48128ac71b22260463e86f5200540b62e5858ea05707dc69050298ea2378a805d01910321f6c5448b0b201619d48148f63133231943dd86f1204a2b12814c6dd1f6f3edc3dd50138aca159c334875106361ba443386bb046608bc246881520262d1c421840b071e0efc1de8d1aa00719d41da9002a04f096c21550259c062edc6448543036e1942811ccc10aa540863dd8afea03f36642c9501d877a406e100833ca03320642e490178e121f2a80acb6713362cd2809c5670aca05345964d99819a366240cc81920231f6c807cad50c122bba6d2cda50f792d3e5a7897e9b4b36944bf500d880e3e72804c2471fa7078c35248199fa63e7c40c87db15de2b8c587855f2011402e7fe8b00a0131c247b1899919aa208c3e585d714e1401e6478d81200b209c4cf4ffd9ec6101c11a8ffca0073a3c800c1f70d493ffe0e483b5119e24c46c08d3b0cba0fcc1fa83090c1a15245a64ffd9b6e3e727fdc2351f393fe61838b4c9fef1c243524ff5867e0e3c6c0842d02de02ac0c9815301ba21444354ff3880e0db27f8c6690ea224247f7c9970fd13fae2a084b09fc3151c3a7879a9ef719d437b86d090333f4c40c8aa1153a3f8454948198d123e7c18d8f7b161a278450f8a8b15ca2bc42af87bd130225fc63e890918b6197c2d285a908820ed4690833f03ee07e405488190d4a3fac339848f0d5611d45634feb8cd21bd45814f7b9f3e3dec7d08ae09ef73e7c7bd8fa1150d3dee7cf8feb1ec626646328fbd133231943de899f104e3dec45e8c7d063615f44ec8a1707ee0ed46c0833f071e0e34747842b0296053c0ea8201060e0374426888f168e19bc14c4fed8abe3f1a7f5c31b1ef624242af8fa115d93ede7db897e9ef70e144c089970f7a3dea7f4c5330aa53f4e7cf8fd315022a5c57d8fe786363d8c4cc899f114e22cc41383f7076a218c7474fd39f3e1f6c54f8fd315113f96205840916993f8e5fe89ca9fc31ef41fb8ce199c225fa7efc0dd102e214a7eec6fd0f993f6e3ed8a9e9fb3266419088de9faf053c5a14fd581ba0cfa7e9cfa9161d3f4642888369f9f1c0c3e54fcd813a026432e4fcb863224227e4cadb0c422b9a520ca41002e004c00a89269f8f235c5e04fc58fb62bba7e1c6610cc62ba43bb8aea9f830c844844fbf863624227dec7bd15d93eee7d381509f7320544354fb797ba3d8a7dac85710853ece48489968a4f00ec293849b1f63002c4764faf932e3d8a7d6c66112113eae54a862115253ea61fb8c4b13953e9e4348b2a9f4b157c2d44fa399022d327d0cbc51ec5272e1da89ca9f3f3e7c312862915b13e7e572862115e13e76190836a9f370a7439d4f998c162bb27cbc6470c92005a7cac5350a7e13ca7c9c3f11f230eec2154f8f955e0fc41c74f8d89ba138c3cf4f8b926e1d044ba4f89820e16b27c3c1b302d53e163058af09f07021404086509f032bec3768a8a9eff0bec17f81f49efb091436d4f7b95623d8c5864f7995ee3dde3a08b049eeb0aac39c4f738a761cda7b8c6ff0da1)) (q (ReplayFast.packedGroup 6 0xcfc0fc88371076033442888970b2e115c23a87bd158e26044c386f119da438c06e90c3008e131c220843f1211438e05580af0726242417290cca1b721a40a94cc9914e22fa339cbfd067d01ee85b85e50876101c03d8a7b0ada19ca5dfc015126919ce4d88a2706360f0430c86730fda26644cb88a7117a3a3c19f838f071a0ae40ea80ab106e20ec40d8877112e21b410581530e8201e414c46738c5229f4316862f0c3e18644f789b1144e0c6c1e086550ce61ef454385c91d46404c2c78e23019a1b7422b848309a20cfc53c88a919da130a339c31b130225fc63e88bd17ba3a3c1c687eb058e19ca488c01512f101ee86f856d0bca186466480038c320c6c1e08bbf00061fb44cc8997133a217c45388bd12662eec19f838f01563f345a5807b106d000e3db831b078218a448880031476172475190a3019a2d52488cb5112222eea001c62f07822efc30c831b21ba206c001803710da0db40a988b1218f22f41c74cc98bca0c6c1e08bbf218e3324871407ba1762414428807a9993332486d50e38fda26644cb899d10be229c45e893317760cfc1c78b4b103602ac85d890510a601ee03d819b0326037432e8127008e152a86dd0db21ba43863de8a16a1bf186451b89c10bca0c6c1e090df0fda26644cb88a7116622f41b6838f033642ea86fc9ff146e27042f290dd8c5a18bc18d83c1177e2d2c41d8b2b12be43743f58999132e229c45e90bb071d437618d83c10eb20b9c1c68749117e229c4f84bbf86362efa7e8cfd101b9436e18d83c1130225fc63e88bd17ba18641c787ed0c5e42ea86cc0a90ac616a286bc00501b943563a88afea1a7152432e50d1819a3a8a867c5c90bae2992866c72705312126012802310920492865cad3219315b42c950c786360f045278a37173215b45218097013a1ef44c0898718fa33b419f80cd0b2e115c23a8a330de2132a862c4750b1d430e747901d218307e45a150bf8ac602c42d450bd88de163a85dc31b203a0cfc40d80ab217321b40a950b78c2a10ea5dfd01d057a2efc45150b58e560a62859c0d9068542c65b388da988b18e462250af8a5616927edc63919ae32da21dc43b1fb542b61948b46a157072452e50a98dfe3222853c5cf0b7e358e07e8d62a02f41245954fa18cce199440848198c5241ca21dc8191f421f6c5448b0f202e10ec5384df38ab61574408443b81ae0c6c21d8b0b1be60cfc4558c7311462f742038c8f0fda2b8c30f85730cae2ee40918ac501fa17342df50658cb6132a6f9c0d7077e41942038df29e173c2c6474df3840a2be438481f713ba294c50d831b208637cc3f589991226237c2c3865f08ae1aa26f9cdf316021d446628b06a0cb035c18d834111462f7459d83bd077e27745298a1b080e1fb43f5862f0c5a419221dc0d714a6286c18d87bd130231f41a08407087542860f582aca07720540cd886b02a5405e544831b21422c2c1fb90a513962be480b8ae32076323a852c8a318fa2f746478ae30ae61744851c8b1132e0db43f68c1781fa305a850ca531436427e3de898118fa0fdc84ec43b1a41426e06c80d11a3620dc5a3882f045e012c1315099876a41da83ec5d920f9425684a8152a12f155c5725095903621b2849c5cf09521702848c0970136099a847c38f211b051c300508b85c20bac130467385ce2d3221dc7bd12fe2f743f6862d0c5e1fac4c08c7d20d222f45f6820103f20814013831b2092410c41d8b2b12121d643ae82e70ce610ec1c6833b0b0d422621d8908a10f319445f50858636285c527908511462cec5de836d1f6a02c41c75085863641a419f80d12109218e4bf898b1676209c4315085942e293c7da908511613ed61b68f371f6a0432842c8bd071e313c1c650839332229c80e906906362eec4cf8827132e22f463283f7076a41c4215838f071a3a3c19f830704b6075406887b902a6285c435886d102a225483c82989f9f17347e74b9382a62e4c14c50818e121e7283fc66315bd41f638787caa033215c80c507b8bb23f3a83cc55b0cde237a83bc0d71b0241d6641833e9ebf1a14150873880fb0fdc3f6899f104e265c45e8999114e0ed41fb89ef144e179474790711ebe01f2839c5570b5141c61da906f838610b27afc3bd06360ae47af506d820e296a03ec999114e41a44cf8827132e22f418d83f7076a3e9c215838f067e01f4835c0ab02a621b444f830aa0d30c6c1df8faf81b20cfa7d3c99f104e265c45e8999114e0c6c1fb83b5071e0e3419f842b0156054c16d8fa69f433ebc3ed8fa1161d419e00b801300813e867d0906395122c2c316862f0f7a260463e901d12fe2cec45e831b20c61f9c83383bf067e05c41c7506793ba294c50d90659e6e2d32831cb0b19d333a43de4fa19f422c2a830c9950e71417e33b86aaa0bb011c265505b8cea1bd435250598f7a415e4c0898b18fa22f4413831b07ee0ed482b4b99840a1bb45cc8e8e9f5f20642f287db15aa2a2458790590c3e18a45719013171203f47d7870915f13ebe18d8faea0b33d8c7fac99f104e265c45e8999114e0c6c1fb83b51fe9313e1738c4ea0af0cfc1c7842b1b0210b4055816f060e03744288842a0ab14ec74d5053a0960e3a828c7090d45413e3ac87eaa09b1bdc351504b9186267a808c457163d206640c9010a093185c5a5501d86364072823c341208b) (ReplayFast.packedGroup 6 0xf047fe831b080e182c7fa87ed191e187c53e8b8901fa0db459d8657119610b27fac57d1fe9000e03e8003080e185430590df159544fe35286ab0e1e11e2001c07d1ffa15f489f8625080e000c8a0c56b0ada3e7a89fc57d080e182c7fa87ec9cd31d6c2468e69196d44ce23a8594a26315842d2506998b623ba7f3c6191f4f1d1c68d4c4f8dee1f4203ecffd06363e9c51389ef07ee0ed47f38a7b00fa187c312862d0c5229fc53e85731bfe296c2e885bf01fa428c1b68c7d117a22e48348c4f133e1faa03ec07d0c1229fa7f3cffd1f4e0e147f3861f0c4a18a453f8a7d0ada17245c486010b2606bc060910701e205a27f3c57d1f4e0fdc4f789b10fda26644cb899f114e209c8928fe714fe0c6c1da83f7117a0e3c0a7814b071a36ec747833f05c6076c15c9132a14b157c4844fe78afa17947fa4fa79ffa0c6c03d91311012286c5298ad507ee0ed46ff8a711fce1894317862d0c522bbc57190a50ae617448348fa7166a428c45e8c4ea27b17443e8513b8aae16924efc5d913bd44d61158f9c966717345995131863615f4898913514362774577862507ee0ed43f68999132e267c45388bd104e3a3c19f901d071a0e3c892842b03f2052c0a78307226544e63128cdaa26f34a480e8b4aa26b3ff4404807aa2670374426888f168e402c14c5131880e17942be91311fea1faa898cffd0bca15f41c2874f22623fd42b68e950fda323c30f90cf0bfa33c42c9858f0a36111c88380f101ce2c440b4808f010e3d7c74d51318bca15f47fa91150fda051c30f8cf0a25f174c862512d9d46441c6785119a23217f27fec07b1ffa1f5c405508390a2037282bc9950e793ff67fe9057178a2b4c841860915d9420e82b8ffd178a420a895d0f1071d420e5438ad30bca420a890c19506d93ff682b857d1ffa18947fa4ffda0ae4484543912b1ffa2bfa895ca871332229c1da8fa91d1e2bdc0fb905aa2532c143318af6a24f267c413912587ee448e1da8d80a2432f1482b511f8d0a1ed282bd0571ec5447602384c6a23706cc065511983661812885d10d0b2d441e0c280bd01ed416688387bca0af416418d861f0c4a415c5858aed19e2051c20391152215445e0c28596a22b0c6c1da8d81071e443e45e88cca2171894576856d0c522b8453785cb221e31f48515063846a2bfa82bd0630f7a260445e86250c3e416418d905714fe33c40a383f72215415e3de89810c5a18bc31290590afa101c88a8a07147e415a24ec047099212742655115917a187c18d8cf1028e442a889c40722231b9c11a87bb167b2cf47ce510f8ada164c886c0cd1b160cfa882c31b2209442e6c5838ea2131be4644509f8cce19945a14c4f86360cfc1c7838d01a2067c6275059a0b2427c7b15107931224cc7e6509f8c4a281c51f8a7f1596427c5765059a0b2336a642c74f190944161df8f2ea0b30c6c30f862920b22a1c53d8a7d0ae618040a389ef1362289c316862f080e1fac842909d9c4a22fa842c395071e0aec1739016a0b318b4317909d0c5a18bc82c86570bca421404d8a4f0f7a101c4c588270861440624184c8a10b18a4316862f2109427682c84071bfd416651b89ff20b22b4a842d09d080e2cd41da9084a13b0c6c3de897f1676101c84e803700720dca84ec7bd130231f484e509983f20d02694c31b077e34a26ffc31b2131330e1c68c8585161ce221dcc850f7901ee21d807b1986182c54a4cc380f610ec55085e51bfe26644cb88b3117a0c842038cc307870f0c15e838c9987101c30c8a2b136a346c631832106da43c466150418a92122c2644dff80f610ec5508615152237fc2b68f630c3e18a432b8655152617245c490131d46388c3e7858f01fa1b7406684830256115c2688a5d151e048c82084c29fe70c847f950fb87ee43da6ffc07b087618545488dff1332319454e8a7521f61ee26ffc07b153a10ec5508615152237fc8808f62a20703ac0c7510194ea1ef44c38c35130222f42f28a2b13e626d430f862f0c5a18a45498619080e1fac87e8b2b10d22d2c1e182bd21ff0e341c8832902a543f63ae90fd15321bc47018a8ea1fb0b843ae82eb153209947018047151d37fe52e8a9d0c2a2a442b68f630c3e18a454985cb0642101c3de897f167637fa87dc6dd0dda1b9c3788a9715322e9c5474b3f8dce08d459f87baa1f314642a950f78776360286eca2d0026005c00a896e80f710ec03d8f8500f610ec86e860b14fd437603d843b080e182c51f8a071392186486e8fe68d272d2c41b88e50d2543d62b58594a1cb182c85bc615159501ee85b807b15ae15b45458a5713c2179418d843b07820fc430c90e511462cec5de838f071a0af4879c81b10da0db4878c19b0162054a872cad721de2c341e0831b067e033430c8a57143e278475185930b2e2b942eb85d308ae29cc56380cf008e430c2b0848721ca407441d88971d1e07e418d838f071a42ec03c819f219a3a5a877cbfd07820c6c19f80cd203a2b5c5cc8afb0c32295c4f08e250b2e20dc45f847510a20e3c3de8ac7217602ac4c4819b032603746398047024d1a4e8758b2b0a92122c87685a509921a4c21c8462a1db152424584c4a1d706943138b2aa1d3152426150e78cc21b8c34d50e5917e23cc66a84c50caa1692871c61917fa0f0456b8b9915f60c6c71288bf14ae287c4f08e8f203a)))) (q (q (q (ReplayFast.packedGroup 6 0x473e29d8604a39b1ecc2e48eb2a39706ac3fe51c98276471e0d681caa29f08d4335914f06dd4716079835aa3870ecc1af51c18b56393672686be884b08d4083848f0dd2011c69a8921124a30d443288b904ca049c2128370a37f125424b8b2ca37b0f841f18070a37746cc1b651b98b56242448e51b7888a12e28dac6271f1146ce48488b0a3630c2c21951af820e29ca5aac36d16aa22c28d6c3f1156946ae18c8e5ca3530eac16783b0a34f0b8c0ed8296a34b0db48c983fb107d468e3d4833ca343199c18e88de968307fc5a04e838cfa3a0a8cfc667063a24228cec03b169646528cdcb3b11ae0db41b5866b01fe040c5975199835e045a8cbc67f0d0225d28cac529034a2caa8c9c36d05d20dba8c8c561090e16aa8c7c0cf063e0cfa8c6c3cb114e24f41a2833d01a6033c3d4831d0d361d1c22c8b42a317013c27851898d42147a8c3c4712295461600a8017007d460e3858be48c6b18d465b51818eca1b4a8bfc561102145f601680310b3145ee2e0853f1975384623b8e10a2f3027404b84cb146545de31a87e8a2eb02ec07b517385720e328b8c0d70ce545be5b7833e8573075415c8298a2db07641055167917e26648b3516b824e45a64328924a2cf0e3439287ea969f155c5a74bf58b0e2fd447051658aae29ea8b1cb2b1f42235a8b0c44d0a7212c25f7cbef0b0d456e2478ab6a26f0814131512da122081452151098cc6235a859c02f00621aaa588c03b006e16aa431c82b0095209618d83bf216517fe33a910884bb272c573407b870a09745508a7510c601ec89b861f0c4a18bc3168629152a2a4c41285730c2a2a442e48ea31712163c71180bb225a044c078812b02d245642ff8539197520962b983f7145627cc41285cd0fd616f42548a990ea21d7454d8b2b0ae628ac4da83850c3218542fe860116962a4428482b516223a8a89bc3f7077629d43f68999133e22cc47988270c2a182c5488a950ada209454790fb14ba175c2c7859308ae039c078915b226d457e247915d8d761e9c2d2515b945a26dc36e86ef0dd22a5c54c86750d4a11bc23b896f042a01c28acc6fd0fa144de216842b1f3a196c12a84ca904b182c54a8615152215b41dd8619133e209c4cc8db3116624f41fb8a2b136a1c5489785d3152e163c3a0874708ae2a6c5a59159226e2a64371866121ce209435e51378e2a1d9489b515987ee28ac4f9874f226e2a643ad875d20df41bc59551378cfa44d436951158c32346a03dc8630fae202c03d50cd8cee2c52431c25d00f62a7c4048862a14f0724218486384ba2a7c5508a2b13e626d453a8a9d10c62a4485386f10f7226044bf898b117a2cec5ee882707ee3edc62a87eb191e18bc866908586420db47da80b1210943361fb81c91b0610c41db90cca14f09745478a9d15421ef44bf8b3b17ba445452e84070fda323c30f862515262a542b990a6a22b097454e8a9f10c62a443de898b104e25fc5ee8aa1145627cc4da8a7507ee07246c187ed18aa10c41db862f219b0c1c80b4fe78cda08bc35e486384ba2a7453a88631fce2a5c37687b91316209c4c48c7312fe2f744c38c3509762a841fb8fb718aa1fac647861f0c4a18bc8a08a93152a17f48668a5d0b9643f62c790ef888e438e28d847aa19b15f451589f3008e07246c190fd0252049c1dc8b2b0152213c06f4fe784ba2a7453a8863152e1bb4547825d15420fdc7db87bb0c3e1894314914112fe2a545498b3b0c02171c86490a7220d218e12e8a9d154229d44318a8f0de21ef44c088bd15423edc30f862522822a5430087e1028e3cc61d98eda9adb18045d3d1070b2d218e54e8bc508ea452c67d8a928d271be45d3425d8006218c54590e3161a0f0452b89e106361a4c57d820513e222a445188ab18fa2d6c5de8c731266233430c8f651fce318c4478d6d04ba29ca6b6cf850c2a2b5c2b689e30bae43bc2c780e708ae439c58187650cfa1ed4593873903e2282212ec61515ae278452b87471696287c0e490f71a760fcc1fa8b2b04ba2eb42e9862721a62b1a12ecf850c2a2b5c2b687470c1643bc2c780cd08ae04a4091825d21e21a6c1c9866721991a4e54590e3161a3cc445488a3115631f46768c5b18e6233430c861515ae3e142b68a5913c61a4c53985d721de163c07380f108de11dc4bb80710cf608547fb46938c2a2b5c7c2856d225e2b1c1e08a8b14ae287c4f080471ada2eb487b8d3b07e60fd418486929adb185456b8f850ada44bc56390ef019a35b2798cf312177185456b4f31a2b62a2c8718b0d07820c6c2be8a57143e27848ac85d7175a29cc310862b0c4e3cc489b90bb16560fcc88a515987820c6c8ac833ea2b72a2c8718b0d172207dc1e0831b067e033449d8ac70afa40743448a57143e27848ac85d7175a29cc79880cf1076430c4af8561090e3a5c3378748a2b30334877d0c91f0924ee2e9870f08ea24ec35450e38c2a2b5c7c2860b0ada438c8774863800601ec587880910c5455e4178836a2ab072406e486380062a2c586831b076a1ef44c08c7d1a420fc44315153890e44c28a8c4752295453e0848814a29b03342cb514b8ad6171c2c75149815204325b0c1f716c1451e2e58592a28b0b7c1325143880a2caa86fc1df21993fd6453833e93431a940fb8b9080fb17644d0400380fa000c7fa8ffd8c2a29ea7fac00300fa) (ReplayFast.packedGroup 6 0x481e2fe8a14a0e3172c08b4f3387ea41c2205c40b1e6505e621881790855477e0c091d982f610b28e8c5cf0b7d47361fe874f0fdd44261cd82aca167007c31f8926a14b1e0c04949d79696068c595416f8022003c00691cd12f20c5c032802d0056275c4f187bd130225fc5f68b3b241e270c85989cf07fa0db407e910902de42942ae8109015203fc00f8587135e11743048971124e173c8e8813c82df275c4f1816f001a003c00883fd239a25e43de897f16760c5c1b5822b0f6200ac017822d047226cc4e9870105061e3c3695109a166273c90789c30022003c00691cd12f21ef44bf83170ab6199446b50a593ae278c006800f00220ff48e689790f7a25fc59d8bdd062e26a44d1802110223cd43f58c551e6e2caa764c207078e0cf275dc40d1e6e1faa4ebc16f001a003c008880523bd0cd6154873882df484c76489e3001a003c008897f02de25ec85989d70ff61fe40dc87b1066a190c04982f90e723e2a19ac00d001e004450a897a82df05bc4eb8ec913c61fec3fc81b91d76191c0498eb7066a0d1c3ef4ebb93ae3b244f187fb07de0c5c59d836b04560db462d87f90c3e0044007800d0f6226a44d18021138e04240858ebb0b4a120c36d895d047608e48df4ebb8f6600c40168011001e00342ab8eba9d931ec4018802f23b205bc4eb8011001e0034909897f16763b245ee898719da0c5c3d989a9134600c4016920707fa0db41b590a5065626ec66d8b3518aa068c79b8b2b103a25b475d8b3b1e6e0dac4d18011001e00840069219126a08d411687611be6442290cc9a9134600440078021001a1c041ba895d12d208e46f9919aa14b275c0b78011001e00348e6837f241e09f438c8701138626fc4ae845d0f42151c26186b92149481e008800d001e275c3d8816f242625fc59d92190da625744c58827062e00ac01783fd06d608d44d98283060a10c421583b3243a0dd4903896ea43b0044007800d243707244b45219862e4862764c011001e00348e68979062e1ec436e8ec9139e1b7c4e986d3243308ac90bc3fd06d5275e90989d713c61d3c4c150a589062cec5ee8011001e003418b87b307fa0db43f780fd0c3e168c2e2801e93af1d3c008800f001a47344bc83170f661ec44d489a300620084017876d0eea1dcc3b3895d0126275c33481910d56273c36f87bb1302261c4bf8b6716761af435d8483214a1ff41f781b50b8a3c0c11d836d138e04248df50a58022003c00686490c8a271c8528926a42b1d9485452138022003c00691cd24231ef44bc416f806200b43d9800d0022003c0b78ebb8b2e25f20b7c011001e00340b7896f1d760ecc903c3cb0fba25ea8e4c1b903660eb275dc00f001a00440b7896f239a25e418b8ebb22e225a275dc00f001a00440b7896f1d76278c032802d00564724903801f242204ec8e5d1c72396072a908c5b50226482c3fc52078022003c00691cd12f20c5c032802d00561ef44bf898b1676316c4139207027603f4839861f0ffa0fbc1b65207837a10b41f791c70ff94726032802d005647b275dc011001e00348e68979062e45c44d78011001e00348e68979062e00b401583fd0f7a25fc4c58b3b104e0db42168a0d81fa06f409d416f865628344dd83b3240e3aec4f191c90022003c00691cd12f20c5c4d489a300421ef44c0897f131622f45ee88271db60e343f58c55085a10ac0cf82e702de0adc5a6520f8f663a528e4c011001e00348e68979137600ac0178cdb1332267c4598c65104e3e74215822b060a09fc49a82570f813aee9038a0d07660194016802b23923aec8e3920f135e04ec2da91fea41f0044007800d239a25e4906c1c9241310b4712ce25119d3aee8e492070022003c00691cd12f20c5c3d987b1005600bc3fe87f90e9e1db43ba87730ece2574126809313ae06d433485bf0b8a120c25984d91d920a144e789350dbe3aea8e4d2070022003c0068a0d07660cac4dd83170f6626a44d1802d0056008403489c723921ff43fc876d0eea1dcc3b3895d0126275c28a8191035606d40d886070276249c4b4855f020e0db445888b7117a24041c6838f0b560a54149814f237d47264e3920700ca00b4015800d1eaa48248e489aea4171dd43b98092a4130044007800d239a25e418b81071c11481e19589bb0022003c006802d00560fbc20389e30ff61ff43b687750ee61d9c30f895d0126275c3248645035a06dc33489c7124e04ec2af8d4b12d1481681c88750411480e36892018dae1dc41234deb8cc208d47ce88b5186a33b45b3826509961af418285471bd547de30a897aa39b0044007800d239a25ec40491f6a3ff0194016802b23fb05140a08113039547ee3328667168d2fbe22e8b8b06821e9c5f751f986f61f3a8fbc00d001e00448e691f58fb625ea8f9c23504c1475610286e3171d47368ea91cd23b522962ab80d7114a208a8f8c3ef16b147be3198cdaa3db05140a081a9039547ae1158f26a3d31ddc3fd51e7812210528f2cd4713c5478e35f81051ffd42ce3d890b2a3c3116c5a151d5801a003c00891d523bf25ec3d991dd9d2a476e30a89c2a3b31aac4e751d78c12249a8eacd4713c6271c3d98e951386155c31483171c3a26bc032802d00560044007800d0c12249c8e891d5027604f43e387daa3ab1ecc7aa811d23a706bc30051d18f66072c0d391c70c01)) (q (ReplayFast.packedGroup 6 0x271c42e89af005a00ac3de920912fe06f459d924d027916e619b806700ca0e141f28011001e00342dc87bd13b618543ef897a8b730044007800d0b7247dc4ddc33700ce01941c283e50fbd16e61da898118fa3a3c2d889c707e225fc59d8f9d0456495c18c8faf1316209c62d85570afa26a44d1802b0022003c010800d005e176c2158305057e3c841288b4d1366189c14185a50e0e125c4ae45b190ba26bc008800f001a3acc4e190450ba225e43de898b104e16c44dd83f1076a48ac692861513c606f4914897a8b630044007800d10ba26bc2d88eb3138616e40b291d68b7321744d785b11d66270c008800f001a41142e889790f7a47fc20985b913c547fe2d8833702de019c03283ab07660fb48ff83fd13c619246fc51ff90ba26bc2d88eb313860c64008800f001a41142e889790f7a260463e833f01a20cf44c5882712fe2cec0c8859b135200841b6842b021a0afc93750f582de019c00783b10ece0aba859c16f0022003c006842d1a4a0ecc925504590ba26bc2d881131d66270c0068011001e0194015802d027a471c2df857323ad31864138c609c13172c87a45b190ba26bc008800f001a16c4759897c8b7325fc5ee83fd0b363cd43f58c550b712e3e38086d28b7325fc59d83191e6e260463e83fd10ba26a44d180211f6a2cac0689049078e0cfa2d8c5b113c60ff442e89af063226a44d18011001e008400685b90ba225e43de897f13162f7459d88271e6a1fb43f58c550cae3cdc2168b2b078e41222dcc00d001e004450a897b0b62278c1fe8065039621744d78319005a00ac09e80fd06da22c445988b91332262c3f687eb0c3e18944938573242231e442e89af23fe278c18c816f0022003c006837b0f6a16f449a865f090624242dc8975199a19f44e7895d040a1b8c8228b8e8b731d444e9880924cd16c642e89af00ca072c70485b1001a0044007831902de1ed432f85b90ba2172c4bc89c30f7a42cc90745b990ba26bc03281cb1c1216c4018802d0b2a16e44e152698756493e40183ec8b730034008800f1c1218fc8eb45b1805a00ac2d885b9027938267048065039649b41d9924f24d2276c3efc8030fbd49a61e483c710ba26bc75989c306320cdc016802b0022003c006802f0f6e49a43de830512fe2cec1b6836b01fa08ac09e813b0b9e0dfc1418609124e15cc9395275a2ae0122939c0fd02de00443da85c50d8a2dcc2594eb38b963aca934c7b70b3621744d78319066e26a4016802b00421ef44c0897f13162fb463e8b3b104e0db421880fd038604f409d85cf06fe26fc1279269000a157406885870682117441b927190ee082a934c9a9004249a2937d04910a949b67048065039648a41f78df8a4d714a435d52298b3621744d78319135200b40158011001e0084006922906da03f409e85d10b9625e44e187bd1302262c63e8827067a0cfc216842b057e02a40e19269a092215408652298022003c00688b91316351c9084e0980ca072c42e89af066e019c008800f001a25ec1f6924f1c12172c8ed4e0990ba26bc18c802d00560044007800d027a03f49148e0912f148a691491daa14b1e04852524f82de019c008800f001a0fbc1f8892d0752493c400526782de1ef44ed87cb0d8a1ed243fc87f04794996154873ea4c7209c69252618602107292fc2fb0125497615484110761496e1e583fd063226644cf88a71166209c19e836b04a249661e5842aa4af0c641fd810b06d9430610090c09f5f0f247d74257860a08ac015802f0dba095c14189b2a4ab317c21652538c72122c2d25251837a04f2692c3f11a49493e17d80930efa0aba926c59b063205bc008800f001a03f408e81af06da06d41f8924b875624b284fc9a91346008484f869a9f0f06a408e4e958e0a1f42706c3ed07552176008800f001a3e1c4bc8337023e0e0418c802b005e07243de897f1312262c59d8c5b18e6209c42e836b086208ac182827f126a095409480d71c1a25f26fcc8050ff92176006800f00220fc449683fd13c60fec1fc83ef1f0e25e43de897f18b60c640b789a9134600840348e0d138621748b886090c2e007c1d983c7124e2d2c31f83a90ae62cac2fe88010a4237e2706c011001e00349198e95124e15542b58e0d138d3e1e006800f00223e1c924c97b142b0044007800d1429479631390d29f0f0034008800f23ca007c7c3922913860c6483b83b310121f727c3c16f00ca0044007800d07de0fc41fe892d13c6200c3fd87fd0c7e191c3248f8701260bec1d851e586320044007800d10ba25f491989270abe188470e91e490bb041c0e483191352008406b85570246217442d8c7d1676316c19f836d232641cc2d58617078e4672923c3fd214549160928d5b06dd2fbe10286ef17dd490e3ab883ea48319d43555219806200bc36e86e7243148fe207836d23bb068c3f64a15a3ba285291ec40f02060db291dc7bd2473364c2d55237806200bc91ac70d0d5948ce018802d246315b42cb522f9036231a916c487165948ae20389a9134600843de898112fe22f45ee8b3b191e102c3f58c55210948a62e48eb38ad63aca913c6611d2d4776008800f001a18548ee856d12f9489645c836ea4471b644e952219a1e257290fc10b0b5148762e285c70965486660089d2a42719142fe520f91ae25fa859c011001e00342ac85572165) (ReplayFast.packedGroup 6 0x271c04989e307fa18a418c89a9134600440078021001a108c4df82370bae0dec3e389c3126a01a42ab874f0fde266445388b319aa34f47d7836b24a608c45a644638b62024c42e89af00ca00b4015800d0396047420e9261027a04ec04882f305fa108c11b87c700d3108c03489be846f26fc04989e307fa16c411b44238b62271c04989e30c520ff442e89af06320cdc0158011001e003401785d90baa25e41bf89c30f7a0a0c2ab897f0e0e2f7459d8c5b12ba1fbc1b586b90b4901a604989e307fa16c442e89af00d212ec2a9842313660dec11bc2370bb5108e19b824f06fe1f243d140938b62271c42e89af066e00b40158011001e00342dc892d0846118c3ef88b71202239c4e1887f0aae10442098093023a04f409d85d906f61f1c3e489bf048e482c3fc861f0a7e343c91148e7884621744d785d722f921fe43f8337001a004400785b9125a108c231885d135e00b40158a0d027a239c09d4a0d90fe02340068011001e16e449685b11eaa06bc87a880091cf05bc03380650f8e1ff43ed81b31c1921fe3ef88b712020cdc0068011001e16e4496842308c616c44e3885d135e00b4015811d027a04ec2eb85d90f8e270c4df87fb0ffa155c852861f24411f7e19b800d0022003c2dc892d0846118c2d889c710ba26bc0b7802d0056495c3ef813d0276175c2ec87c70f920dec4e189bf126a239c3ed897b079621fc3fd87fd07560ea42a181b324bd21fe18c89a9134600c4010802f10fd239e19b800d0022003c2dc892d0846118c016885d135e00ac3ef813b027a1f1c03380650fb60fb243fc3ef0822104c1b6836b0126042411a82310a42274c5958c01139e3e846d847df884600342d889c7066e019c032811d1eaa06d4926924f0ff9118e0b7806700ca072c0d581a724d2472a211c00d0022003c21187df001a004400789790f7a25fc59d898b104e108c4dd887f11ce16c44e38557001a004400785b9125a25e43de897f1676262c413842313760fbc43f9257131224cc62d898118fa21744d7831902de26a44d18065005a00ac01080fd027a06f40e581a71da20eac59583b308c641224ddc85d135e0c64032802d00560db407e89bb027921fe42e89af063200b401583f91e42464c21880fd24a1108e2d889c70022003c00689790f7a2624499897f18b62cec42e89af06320cdc21189c310fe093c1bf8a0d1faa0fe4118836a9fab0c642d889c70f7a260463e8d3d1f5e25fc59d92571352268c0108b4c941b155c016802b0c4e3b4450690729a7b0f1c80d487f8b62108c2ed89c3138e0044007800d12f21ef44c5882712fe316c59d8319136621fc1fc8f2106d610ac11d8fd490ff26cc18c85b1138e0044007800d12f21ef44c08c7d0846270c7d785db12fe2cec92b898b104e316c43f836d06d604248228d3d03a608e419e8fd593a60f2c4bd8fd50c3e39527eac5570b4a120c7ea4d3d8aae1ef44bf8c5b1352268c0108b4d0c4e16948df84911a7a08f2822c3c7067a0afc215487f8b62108c2ed8319138e0044007800d12f21ef44c089c30aae25fc59d925718b626a44d1802111ce042443f85a509063f544ae91bf0cda24227eac011001e003438386150c1225ec4938e550c8a190c85280931dbb090c36c487f8f7a262c413898118fa26a44d1887e91cf0c642d889c70f7a260463e897f1316209c62d89a9134641cc43fd0eb1352008432b9049078e118e162833c884716c44e38011001e00344bc87bd12fe2cec92b8c5b10ba26bc18c89a9134617544df823707f2411421180050ac604241b785a90b56189c247887f1085108e2be87bd1316209c4c4893312fe316c4c38ced130231f44d489a31dba20b48758b2b0092122c8f2904121da169421186eb0ac2214c47384629dbb15f44d489a3109e108c8f28edd23fd108e0e384231fa947fe427857d135200848ff80dd067e0f1c5a551ff80b60f248d85045801a0044007823707f216c44e389790f7a25fc59d9257131224cc62d885d135e0cdc4d489a3005a00ac127837f208a43ac595848b23ca28342d65045866e093c1bf800d0022003c11b83ef0afa25e43de898118fa0c6442791ff208a3cbe1e48f2ea3ff0034008800f046e0fbc2d889c712f21ef44bf8c5b16760c644d1802106de464411a822d13a620442b185a90c3e475e3b68800a08b16c44e387bd130231f40068011001e16e4496885d135e0c640b78065005a00ac07e8109027603740e581a7067e0ecc1d542378022003c00689790f7a262c413897f167621744d78319066e0194016802b06da03f412b8237049e0dfc09d89bb837a072c0d58831834e42ca12bc3c9038e482211bc5b1138e0c643de897f16760db4084836b0afa495c62d89a9134600440078021001a095c1e39233124e157c31085a5169620dc2458487165608dc40a42578b62271c18c87bd12fe2cec1b6810906d6495c4c58827130e33b44c08c7d10ba26a44d1833f04ae10aa2dcc5b1138e21744d783191352268c008800f001a0fc41da85b912fa26ec2eb85d512f226fc3de92091302261c4bf898b038e070c63e8ced1676209c747833f1f3a0db421580a904a2095e12b8f2101ba2134429883f1062012482049bb801a004400785b90fbf45f44be45b98022003c00691f70b721f7c4dd89da8fbf0cdc0338065070a0f941da83f10b62))) (q (q (ReplayFast.packedGroup 6 0xfe006803e811700340454041801a01027b7c00d1edd010e0068042941300345044ecb801a3b2a038c00d00e145f606b81c9136604a4824882d0099442e31987e8a213175407b50f58baa04f280dc00d0f66406a859c51b0a2542961679108a13f0c14141501b8b923dba7eac18702d13e863128c469e8b0b341564ed386323ace76987ba9c1b19f43bb86da9bb30d6c1af837704452d0622d8b4099eb15b48854c05801a010402186dd0dbe257436ac67d0eca1b525f7cbb1092a13fc4254a158cc2283450a8bee97e316ac29485a897df3ffc595826105862d2a50ac23321161af2506c20303f62d0a4f1c5570b0e08144ed845b06820d1418f8181102a0b2441b49db83fe0c741a049d3820e048a4e7ccf50b0d26de2ab80d7136d271e33e877b0669270e3198fb6937720143fd49b78dde11745f887de93670f1c1038344935f123c4d4c55f0c4216924d1c6410b7d239e25985c490ff0c241018260832b011c0ca485d87a6034c1a246398c7232da0eec55f03b91f7e1028bef0f522e2a2d8c7510fd5118e22c86650d35077631985a883332d1c02481958912131a0b7c4011699019e31987ec80cb157c31085a88063155c2d5402f8bfa150c39b402d8efa190c400402b832e06643f6402190021e1c3fe400f85d2003a008c1dd03a60cf2007c2dd0855003601589cf001a48dc4d9400d80220034007803112ba01944db816f005a00bc01589cf06be0ecc2d887df12f226a44d1802124321f044c3897f13162d9c59d8827085610b41848307046a0dac3d483710d7e1af40ca852b1a7100c601589cf006200bc920402b8022003c00687df12f216c403289b7005600bc3de897f13162cec413885d085610b4182887f12e2019c4e389af0e32239c144822b06ea118a4d7c5b10022003c00687df12f21ef44c5882710ba10b421582c3135200840e388370022003c00687df12f21ef44c08bed12fe2cec62d85b11316209c42e842d08560b0c43f8971135e019c4e38935060e26ec4e181c713a6155c3768987186a01944d18021105e214402580db0b0e1a6422d8263045a20524e9c5571352268c0108107037e208c2d585291699019e0338011001e00342e7921a935f16c4008800f001a019c192836d01fe04244d785cf003d26fe192855d121126ee3ef806700ca26dc0b7802d005e17546ec48e7805600bc38c828290ff0044007800d0fbe25e437585b10f7a262c413885d085a10ac4bf8b3b130e33b44c08c7900ca26a44d18021058605ec41b8d1b10ee21fc1b8836b032a1ea41928323102a116434d820904b20c1c26584c70a4620fa43fc9a9004216c4008800f001a1f7c4bc87bd1316209c42e842b058610b40bd8b4b11361bac4c38ced05ba21fc18589c304aa1174832487f838e0b740e1816f005a00bc03289b706ba1f7c4d489a30042346c5a5883f11360c2c127825507063acc82089c690bb01944db816f005a00bc8e1483181522d0a2d8c011001e003403289b707e216c23efc011001a003c03289b702de00b4017835d00ce1f1c50a91f48b730fbc61645b1925a16c49244067801a003c0088065136e019c190892d0b6225ec8be91da8b6305bc016802f07b60d7a231c9690127041c1b8406780ca26dc0b7802d0022003c006802f00ce0fc4496835f07b64922033c065136e05bc0168011001e00340178067116622e4467898b0f7a024a033c011001e003403388cf18ca48441b58065136e05bc0168011001e0034017835d06ee24d411a89d30022003c0068a1512f6108e4048c248127276c1ae835f06f20ecc6c0896880cf0db407e8065136e05bc016802b0022003c006802f06be0ecc21681bd027a486a032c09313c60ff403280670846267c41389ba884716c44e3809319be278a033c5b1138e024c23189e280cb16c44e3809313c618a41fe885d135e0c644d489a3005a00ac01084230b721ef44ed85d70bb2270c4df855700ca22c445b88b318fa2404467899923be41cc92990450fde03f40858b4b02762cac0de8cf680cb0c6442e89af0846024c4f1806707fa0194016802b06da03f409d81bd0396069c3ef899f104e42ca3efc065084600b442e89af00560c642d889c70126278c1fe836d01fa04ec0e581a7037a04241b592570b721ef44ed85d71386155c2ec89bf00ce18a40b789a9134600440078021001a33ec3f7892d1e6e0eac85983b3119e229c66a833d24a616940e9922c8b73019c04989e307fa21744d7831900ca00b4015897f13162cec413836d01fa04ec0de88310395108e2d889c70126278c008800f001a108c2dc85b1138e024c4f1862907fa21744d7831900620044007800d005e175c2ec837b0f92270c4df89350aae30143ef836d06d6042411a89d31802273c22e820510fe1d3c3f78999133e24f4453882723be34f484f487f8db21b4c241865f1d2d1f7e45b88b31202266468785a50fde274c241874f0db116e62d889c70126278c1fe831904560dac231c8b300d3266466f40678126278c1fe885d135e0c64016802b0022003c0068463011a06d40d5813b00ce08ac123836b06f622e47a2897880cf118c0d5885d135e00ac01681b5027602342d889c70126278c0338011001e0034034831506f6108e4bc82378f7a25fc5ee8cde80d3118c0d5885d135e00ac01681b5027a04ec0c8808f0b62) (ReplayFast.packedGroup 6 0x348c7b38a3903b228f45a08a2501ae183c52091db14620c6c6edc3c1067d2d063d785cf0222239a0ecc6cd14a235244c0874718fa2fb490e80d70d9a29446a4898117da31f43a3921d01b2155c4c38c3513ca02544d381d908ba116c5a08ddb213628a20ecc0d918f2197c4f28095134e076434d521d8aae279404a89a713b6161c30d91e09ecf021404180811d0243740308d090d0a089c69186cd14a2291433e8a491a922604341892310421ebc2cb80bd017633c452091cb1ece28f28e5c6830cfa1ebc90e4f678cbe157c7e54d23948a1b345288d090cfa29246a4898716ce260463c87d71a2e197c05280a3013e018c22b928f0d36138c1028a291a461e7a740ca450d9a2944684867d149235244bf8bdd0d061a1449187d71a2e1ebc05280a300c6472c7b38597251e138c2e38a3d0f3e1d3c3b38e809ecf1a0c3428923148a19f452491cb10421f5c3d880830102018402f808500c628e494e929f04463d9a94fd1cb10421f5c3d880830102018402f80851bb607dc7b3c35f07d63d9c8edc7af16b9376e3668a511a92261c5b3898118f2197c05280a3013e2e2c51a871909de376c3cf51cb90421ebc0418081010a02f4076860114723d9e3078a409cfb08bc40a4dfb98fa0f4c0bf83449a33093413f4d17948a1b3452886dd0dbe292468b880b1a3120863668a51104228d473e86e50dd637ea721c6750cee390a72bc0a50146018c947869d0f3d20867b38821014a028c04180851cae291433a870b252d395e7b38e568d971b3452880a50146027c36e86df0f3e13cc3658a489ecf1b34528867d0cee292452286df1cfb208452c86cd14a238fe30f8e349a17039c2f048219c7e342c41086dd0c3e1ebc6e486151472163c2cb86cd14a228f43dc897f18b6260463e80cd0976020c04080850bc203cc07390dd16f6292468787ab1cb938fe68588210dba1b3452887af010602040428a350e161bfc38c8a45149228a46e48615147a28e42c785970baa3d9c51287b90d0a1a0c4c0892318f203b486e82052396439a6e4c0830102021431f8d2b8c162902685c44b08ae1b3452887af0cbe018c6858a45253a11ec41086dd0dfe1c642718a491452164c6a4898118f21a6c3a08205149a28b434280ed1245342e34e8821814a028c3cf87f30f491b363668a450cee19d438480a50146020c042879f0f4a201c3c246cd9a56197c0418081010a018c34486cd1042292468585c90ba638fc51e8a35019a3d9c24786850d06248c07690dd1b921c5c73e8a289b930294051879f0e9e1d9c35d8e8714b1342e51c8d0b1a561f0c3ed929e9b37155c7284d0b814a028c95087a48d9b1a2469580631a16174c51a928f0dc21b345244d0b8dba1a2469580a5013e018c94e86cd14921b8451a85cd1b351b3636e86891a56028c04f86811b921b343658d0b1452476c3e382869b37366c22784eea5471cbc2fe4e878c52390271fc7af0ba64a3c2cb4d2b8f5e4a8c51c858f1a5602940518083010a201c71f8a450cea19dc34e92969c7f34ac4048a550f5e4a8c51c858f0896018c344847b0e2a38fc03187af254628e42c7844b0d1211ec38a8d2b100e202452a85931d0e1ebc05280a3010202143a0879f149a1cbc3428923017a02ec30286510b7d4a8e69592a190124a7e30a8a54904319f437e8820a53b112c23f529b8f5e020c040808500c6187c3148a3d0b7a16fc3128d13089e290428a86010d0a0304491529991aa1fba689c7af1a254a5e3c2879ea52b059c30252939b6636f2695cd2b14b21f2c32f80a50146309452487a10e9e0ff4717c9491c5d34ae3e58709148a34ac601c0a501461d0460152918ece2932947c44b08f5476e0308ec1044e476a68ec0a5014634727d9c90911622d625b2c55f1f66019a062c0c516c94a3671f8a54a1330c7484c528b864608b490b52898286051405d811c9c17316c5ee89e5014a028c04a89a7091e343c2d6915d0f4e158c2b0874f0eb61fb435f81a11ffe382c3cf4efd8a9619720ebcd4912fe316c5ee89810dbe19844f28095134e157c03381dd1dfa24242d282ed020a04040eb91bea50f03cc2c952858d361ea41a051b789e646dc27a45a18f561682871cb2721c54a0e55a8e73155d4a06887838ca4ff0cac1ac927d87ae0f64038527b8dba331293cc4110efe200293bc70517d5478e5c68c5b22ba16942d6875b0f4e15842b191e2a2bb2e3462d915ca4e70ddc1bc805083b30b1c19c805d1a3624244b0868f03b21d243378b46a4df177402884eea4bf15ac92f526d8cf61aaa934c57b0c82499e0b18600a4bf17242c750278aca409a928c4a9176e42a436c8f5302221a04020524f864e24227ddc5f3033a05d47dd524d8ab22ca2925c93d114e468c34d52498e02490612186d2a46f380c5db81b7022d48ce32b9208a0370cb4197901aa45b1fac62a802b05c22caa915cec5156548a64df83231029489e02e89610e91488e34791a2a39f15b48e78cf0a44315c42b78968a437289400a8017002625a290cc319244d484618c836aa417063407b51ffa3ea0dac1b68235020e29aa8facadd1ff62a9a8edc0a3013e0a0c3e4827ea397115c2cb81c90f7a262463980cd13a544c621b9130a37b1f841d98432801b00348de5185801a4612833c00d20cd32760068c9c811300340444f59801a3d62043c00d010d)) (q (ReplayFast.packedGroup 6 0xdec1434dc39bee289478d8b58901f335438b80a1013e155c70288230b4a16a45168a25090603f45f583771d06203c09d4d198e2e1a246e18d191472381451692a11d81381645988a70146027c18c921104560a0c14381f706f636fc5124de999aa01a268cc0a3013e020c030806324be15ac2e48ea308f6007422285c11bd238143e882270e0a346275fc0bf0f693a4e3148b591b463e22409c81306153a066fb8a249cd7157c3198d0e9cc7059c6784e5b803205a272bc7ed034216a2725d25b19b5390e11592109bdf2cbc35f4d958dee1f326a0c48f23c623ba691c3f71e15344e2bc87b4988b14b48574bef98b62f746224b5d8af62d725e8c21706bd2dee1ff875d0fd520ce0eb86010f6a0cac73148218a22396a366c3cd085510a6195835e846f0ff45ac41d98a2217f20ebc1d71472208452288330d9a2944031929d0852365411b8a490cfa29340ec8a5513ca02544d387c112fe2f743a18d7f14b2185c3f687e91a360ffc2009242906710a411b8a4903b2295430f929b1d2510a60318085046e292433e867f0a2a076452a84290c3e344c749442997a228944108237149219f45bd8a450852075c51c86cd14a21ebc32f87bd130231e44199093146a1bac5c548338d9a2944410823714921ef44bf8c5b00c6075c94e8a39014a027c51e85db0aae1bfc41985a496f708dc5248b7b03ae28e43668a5101fa04446cb8a3c97a308dc52480631042075c94e86cd014a027c08f85df0bc612a437f84ee846f076452a8d850d9a29445e8823703b229544108a450dbe075c51c87b912fe2f744c489330c2e2fbc51a85cf144a07244c5882713ca02544d387e1076610b421983ff08020b0c7d14bef904229143668a510dbe075c51c8bd10f72260463c81d90cbe02544d38b8b08520b1c5f74bd1846e208452286cd14a21b7c35781d914aa1ebc0418081010a1ee44bf8b3b17a2275c2e080fd0fc2348c86e831906da0ff46c24d2383b229541ed8a311a2f0c846b74bd18d9a29440eb8821148a1b7c3dc898716ce018c94e865f014a027c27a84ed090639ac35f49d7889e12ca11bc821148a1b3452886df03ae28e432f89e5012a269c51e85570f7226044c3897f18f22fb45b38c5b176208dc51a8b8b08ba123c68782c70b0e1aec35f85ab02fe0bac4eb4237810a1abc25c882103ae018c94e80a5013e08dc27644b9889e12e211bc821148a1b3452886df147a1ee44c5882703b2295432f8095134e1f841d98237145a0f6c51883f123be10ac1618bd117a610a45f7c05d0e3e25843a54bd183b2295441087e1076629143668a510dbe075c51c8a3d0f72262c41383db14620fc421582c323be197c4c38b670aae25fc62d8bb11676279404a89a708b62f441948e1697a3075c51c8821148a116c0ec8a550fc20f6c51886cd14a21b7c51e87b91302155c32f89e5012a269c41b924f102908de0ec8a5510421f841d98a450d9a294436f82371da524fe161842a846f208452286cd14a21b7c0eb8a390f7225fc62d898716ce26045f689890aae197c4f28095134e10a434c82c703fe1c7c2c380d901a220dc68d881511f618245f741d78d9a29444108a4503b229543d780830102021468b844b03ae164c06682370cfa1a1452489230dbe03b486e87bb130231f43f083b31b1d08de5268237147a24fc4108a450d9a29440318d17251e075c052809f09e612a452486df09062e744108a450d9a294436f81d914aa197c05280a317f61aec52c874f100a1e8a49fc237147a1ebc41081d70b26018c68b928f0d9a294436e84d1174616f405d871914522f440eb8d1708ae208452281d914aa197c04080850d3608143f08d7f145a19441ed8ebe846f1b3452881d914aa08dc6c241d780c6208468b928f08ae1b345288a4503b2295432f84e30b8e28f40eb842917a61ef44bf8bdd127e328c52c41d78d9a294403188211a2e4a3c2e38a3d0baa28942718457148a1ebc32f80a50146020c04080850cfa29246a486df130231e434d8d2314b2194c31481d714824a8c3cf4d2383b2350452a4d178102020c0428d17148220843d78597148a163c40786850d06248c0738a250d9a294433e8a491a9225fc62d80bb1a46472c7078a3c9a47345c4108a4503b229543d785970b1e203c6a08f829a2f076452a88210f5e165c522858f101e1a14341892301ce28943668a51010a020c04080ed21ba19f45248d491316209c4c08c7d017a1ec4302873519ea1f8418d83b314620ec45dac3ef1b012d064c387bc904320844cc8063010a19dc33c851503b229546bf8a591a26390c3f448218d9a294463288bb18ca1b3452887b90cea19dc0ec8a55014a028c041808519464a5a365c167075d07660ec88210f5e018c30a8a390b1e2d04522928f0d961b345288bd100c61ebc0ec86151472163c4108b41251e291422584571a2e197c0418081010a1a6c3a08a4d0cfa1a1449180bb01da16fc86e8e4b040a37ba5a0c7af0b1e112c3668a51010a19d48628a4909662ed471187b9147a261c5b38b409a2f07643d785931a13185451c4b418d9a294433a8a490cbe11d451a86e5091e1aec3a78e5683b3020404180850f5e208403181d90cee19e428a85fd1a55076641086cd14a21f5c041808100c202145228d171a1219f434286831492248c6a480a7130231f474090dd044e) (q (ReplayFast.packedGroup 6 0x180474d84471881382e0308a451c4e29446a287b912fe2cec0418081010a4374705870d0dea28a45248ec387fa08d49084449889215ac23c4e0b80c229147138a511a8a075c35281f71c0937166c5833c9a8b01845228e2714a2029405186dd1a89354619887b49a73070c69c4b6180c23712592c56b0f6928b619e8345144b0c7c06e49e584aa0dc24d3c6a503ee3b4a4b3cc930bb9027e04f8061148a075c351409f80c2291404f870914a10d462cb83510f69027e0308a450dea027c51e8a49091e1b740308a4503ae1c345148a250d5607dc3e0823513ca269c4c3897f186a2d9c59d8c5b0d7e1b043d387a90cd219b4622908b0ec6453c4b34a2580c2291431487c1130e25fc5b38e0a814316b45d78c8e813f0184522870914a21bd4524870d14521b745b08a2d144a08d40308a4503ae1aac10b8d51013e03f43df897f16763b0c1b7409f80c229140eb86ab042e3544050809f0f6a0d441a4813a944b018452281d70d5607dc5288a25008e2c9294bc01901ed2d860308a450e12294436e87bf130231f40eb8319252e28e42b586ab16c2165a94bc061148a1c2452886dd0dea29243df897f16761c34514823506320dac1f7898716ce485c52c92970e9e37b435e52978afa029405187a11002201431f90e514a930de0238c371b7d4a463888d18a51b0ff45c38cdaa49f18b465b522f89861954687521d81e6478e1ba835ca1a7172c07b506589622c8a68cc5d719470dec3e84c0387fa4842407d225129d01866018061101e201c52c4bd583ca088a030c80f14b2300c4028060812b48bc1ea4061812a29546018061144a075c3a08a4d1a3239e43c3868920ca18545ea8ca31472438c857c5d50b2541960308a2501e63422651c61517aa28e40798596812b29540418081010a437468c8a51079642bc1028a290e3228d434c8ca30f82262c413898719da1d1c0308095134e186441d8b4b114220b48ed804920c942be6518a510f82260463e874700c202544d38dfb067a0d1440d831f0c2a214c06e4d19901e296405280a30e824a443cf4ca394a2203c52c86dd0dbe328c9468a4898071f6c6014bcf8ae62f3a5eac0830102021430a860b1a3228e2030cbd51492203c52c90d314aa300c4038a510dbe1ee44c5882700c228c4410c3f121ed0186857880f14b2434c52a806117aa2924601880714a21b7c0eb91e3145a208471651e394aa0f2c7694c0394aa203c6018a589aab125c8da482181060204042856d1a5501864078a591aaa1d9c85781d70106018404280630e721cdc8f18a2d1042144c00e8f5706560ab2410c1d70ada20828f1c80f14b2434c52a8c03100e294434a87b91316209c3a381c9012a269c10283cb0c32472a8edc42d08660b7c18551cb885a10cc5a582df11360c2a6aacd5521a7203c6c250af901e29646bf8d0914a935462bb8575124534761f7837097ab2f5451a880f14b20294051876d0dfe1e7a681c31906dd017e02f8cf097ab203c52c80a501461db46818bd51451340e8578d1d101e29646a88a510f8226246398987186a07244028a551a06011c43f81270252098c05482050c2a02544d386191036214c06f4d1d901e347452c50af901e29643758d5114a1340e4078a5903ae08ac85786dd1a0542be8578a350456075c86986db0da6120c38086fd145229441168231008e1efc4c3898919da31cc26484c70a9211647e289e5012a269c08180ff1659434e407876d14b142be0eb880f14b208ac5cbc76d172d426e3ae87eb05d2372a63bc36f18ee098a7d1c31916b13e0e00d80f69ecf175c8ac4e4585860b242194e2f8c5a434a6e5c6610d7934662b68a409067078c111480f901e28a44198dc71492346452889831019371e1fe86610dc608d44a486bc9a33346405280a31b9520ce68c880f145220cc4cc8c65101a29444048e449883017c39c48339882292468c874f1b8e29444078a290dda34640418081010a20cc86e82051c0b362c76948338102020c04291391482337c66d8a3d0c3e20ca620c0810106021489c8a411a321d3c4078a2907fa1f9420e81d70ea208d45268e4510121cdc39c8a510a221ef402f897f167648447ce8a2d188228c268cc80f14520ff43f280a50146020c040808514aa1d045268d190f3e1e8436e880b0f861bf43e28715149228d433082351c0a1d6c3ae8e2f133244e466f8cdb148228f430f85730bfa36642de4e2f87fa2794050809f012a269c4598db3242e0dc435f8323064a03f42448143102a289408188429c0b1bf47178a489a331d3c3b287eb1492266433086e32525203e05280a3101e1d3c68c8a510e2e1e7a6fbc57b0af2248a6e1c289050e078c1134d198f7a25fc5ee8cdf0102020c042880f0e9e1ef44bf8bdd2272290451e8d1914921d4452685730102020c04291391482075c39b87390a22017c605860080bf020402f8dc300320aac0b44dc38106018449181670559366622684b29a3302940518bd4901f203c7388a50901f0ff43f5871707fa028c04f8083133222cc66a8d991bee28b41bb8289050e083c1268d19147a370c4078a389bef22cc45380a3013e0c649088e051bee08ac51c8a3d05062d847514d9991661c5c1fe80830102021430f86290c4a28f4520883321ba0c64702836d1b3228e2419c573106537de051809f063248445ac822b144a) (ReplayFast.packedGroup 6 0xfc489a532586420e32991c6db0da61be4258531f92fe2cec90853138fc20f841f19312a61f1ef44bf8bdd263e4c3a990c61f0a7e1fa436d875115b94c7e2b5856d15b235fc3058ae2a63b1ebc355931b88ee4c663f0931787be4c561ee8070a6271ebc64e53118f5e1ce2987c56b15ca15b47cf8cdaa61b1d04571530b86b2375c1af53098e822b7a683c7eb18aa341a49fc2c9127d4c1e4cb88bd1db54c1614f83a8a6071da43b58012a6034c04341868512694c0639b873d05f61da45df52ff81ce42ba97ed2fd15021b9c57952fd8dbe1bb4541527395f21bb4544405f80be49ca93fc05f24fd49be02f926e801b017c006518580be461264ec05f1939005602f80148027017c009401780be005a7cbc05f1f2d014602f805080a7017c0294b7f80be2dfa038c05f00e14bee2ab8fc6a5f3156c2ae8b2ea5ef1bfc3b784a70db14bd602f80810026005c00a80430db14bce3b68b970da2129c04152f18f6615bc2b8835d041e00fa977c0f3031647143d98592829320dc0a48842a5db0b5411352eb8cf219ec4bc491180be005c4884ea180be190c3228ea09d2320447488b4aa5d316ec7b652e7971a2cec96092e58f520dba971c3fd06d94b865e28066a4fb017c93e52df8f621ebc5ba867912694b762de85c50b9e045a96dc05f0af201c428285fc977f017c00b8bbea5b308741ae4f3b8a7a15cc2fe4f39991a16fc2b5857701f1323605d8116928706e479d488d991a439a0e0cf3903821972210c48d0a921322130c2350dc61984102869b1272250c59d888d115a0dac130842106794b5e3d886d71ea60bfc12352d59a8a20da969c7ef25a336d46e552cf8e7a1cdc17d82aca59b017c00a8013002e24b2962c737258a1cea965c3f11c2d4b264278854a58f1d9c39b873b0ff64b1634292c385f20ab2960c2350dd21afa88dc7b10f5e06dc88d52bf8a72113428952bd803a143415752bb8e0a1b4a95cc333066225ba95bc78310013d8e0d78f62a56b1bd436952b38dd6117426152b18df21b4a957c15f075d4ab61518738a55712942de52a98ea22a6a43dc87b10e94a9e8d3888f1a354a963b987f8a54708ac6e552a18cc62ca294fc115010d4a6e3cd92498a6243e2914c10714b90dce203832106e546fe0878086a33301ec546519785960c528cac2410509453648489970fe1437e16a83a8a14b1d446e350a18a2212c2833c741152d410e3a08a9aa06b0c845464fff9556081453b4f7d836a10527b1c0c102d13d1652e882115193a1602f801323093a061028dde9cef18545674e27854a0ea2705c3e90bf937de06b8d649bdb06341f64dc98aae3a5c3d68497092a22e470b4dc585f21ce26cec6470efa1fe23e9ca89158a1f4c5384d9980be005400b801312f5361627884f30a3a11fa6bdc2ff0101358656d8d6115c5020602f80809ac31d043b38ade940b1b8c5024003866e000a452c3191149355e02f818500e135163d492288fbf1bbc3ef4a0d804e28326a1c03b237d3426013904280071f940014c8780723ffa620c9d12069149e21e852697f7150c7b94b618cd22fea58cc7712491296601d919494ab1a047be4a518d0a3a12526c2bd21bd292617b90a0948b14e46cc4a3d83e2429251cc1e51e8928d60609198945319f48cb444980be0054009801712b9075e58c80a380be004c00b80151411021607380ca8107017c6434081802a419a030cad5161e2064571405f80be28d40308a450e16112452a80850106020405190dd00c229140eb8319145229443de898118fa1a9404280830102028c86e81f71b8928c68a683409453355c224c4491a11248e63e8e8e88930184522805f146a075c58a40a38892028c51c44498892018452281d70d4611240308a4500be28d40eb8083010202142348d610c1229043da8cef1bed11260308a4500be1c2c51a40a380c2291402f8a3508ea075c38586a2813f006410b8eca80bf017c52881d700c2291438486a503ee28c452a80830102021404f8999114e028c86e80a58796377a051c05f14a22d844038a59013e267c41383fd146229543ec8615085a28e40e48e80813f017c5288b61100e296405180a500c229143848d4280c7091c36b405f9462029405187b700be1b74620880b0f49017e5188a5500be28f43dc8a4d12fe2cec03184bb013e11240308a4503ae029405187b5062e248c3cf870d0dea28a4524823506d60fbc6e488009247017c51e8a4d03ae018c25d809f08921ee44c087b5062e261c5b38061148a020c04080850e9e1db46f68767149232ec35e8e9b121235143c387f30d4a17142fe81e701862904491855908de28e26a2c061148a029405187a50e1a3672526ca310f7225fc5ee87b7014a028c52c880b1ced017e51887b7014a028c02f8a5910161e843d2874f0dba33e434b405f80c2291405280a318821ee44c3897f16ce316c6bd879f0dea29242478a4d00be1afa526cc410f72261c5b38061148a028c0528d7b0f3e1c3451486f5046a292202fc061148a028c052879f0dea292404f84bb03ae020c040808500c61e9c3348d0f149a187c3108b270e72290402f84789a2b242c5954c41814a028c36e86e51a2928c66c28061148a389c528809f0976075c0418081010a018c6a287b912fe2f7470587e107b628c41fb8f63166a323c30f86250e9e28f452084490bfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50d6a1a94378d0a3712a1ac08d27e215b400e8019273205a4a0b806d283f504c23d53f19a5e0074a0f93f10cf61a84a19801502ca06e43018e9b0a121c2c23c543386620bf4a18c2a503e950be208841300294fc6a0f8d2f003a115c23f83e908fa01bc26893f10e2a06e400a8411054a020c198942f195250c40fa8719045150c63d787e107321812a17c6dd07de294472f53f194a20cc41f793c10c0617f40b283a50f5e00540418301082207d452a81f70e2a4fc2a16ca8115e62bd42d88db51ce550964068a8aa83f34bca0f870b284950ae03d87c1156137161808dc4a8532a2c5818b3f1619509e45e8caca84b34bca0f84df003a11fc1f4942100da509420b53f18dba4fc2a12c01902d2180c00a942385e60c043fa87a0a83f007423e84790cf61a84036851b283e50860dc81b10c05507e00c8015010605a417c86050f6607d2a0ecab328372aaca0cc741155d505e0c28168a82b01ec5594d3195ca2c0c6988ac6a827138c2c95411863632b2a07c6db03da1ed2697cd2f281b02440478414939f273c3dc540b8cd21af2a04caad1532448c535540795a219a45675405954e155c55253ed8c2a2b329e5c6430c05397e30f93fc9a5f02441988e5f239e0e94697867b0d421c3437a93ca9a5f397c8e783990fc215b400e83ef08ae1b749f687150dfa11ec037851b0a3a29449dd85fd0c3e18f469781f727ce50146cf893d1b661a6ca004d2f8ada17f431e85430c3e29448e783990fc20cc4697540593321fb2697c6fd1b3e1c5c38a809107de1b7418a87a10f8a0d649f387ed133224f46d9940128062b145718b071a5e2c02a01cd9f27fd500657a8adb15e62af42478b60a7ff1a6c3a08a9b27e7081454253ed9cbe473c1cc87e107de1b749f693f30c3e14ec52893fda7ce39249fd53f39cbe473c1cc93ed0ada007436e85fd0a02143c29e853108f6138c37f93f2a7e34f9c9f893faa7e7007423d845725561f841f7859310161e8418293e727f64fcc9fd87c112fe31945ee93fd160e16c458053fd8fd64fac9f780270e82292c509925915354fce07993f30f814fee58293f995ee4fde3a08b0aa7e725fc4c58bdd104e4fcc9fac5b127a21fb29f9d0a714d94fc66cf87bb130225fc63c8bdd0d364fbc3f553eb9b3e4fac9f78bd321ab435458253ef95ea1d4457953eda39e057c2b6808f003a190c9dd85010a7211ec27184e70e3216f403881cb0b26375c9449107042649fa72fc091011e4fb472f841ca77b42ec5874e5f8e16190c3b98e5f27794fb600e83e927764f3a9f0d3e115414fae3f58999127a319434d87b915ed4fa673b8b00a7cf3d9458753bb8c861dcc9dd53e597a62bea9f1caff15064f7c57953e1961a2a2c57d93df840a2f4a9eec31527b7202c3d053d9846a4cca997c377265d4f5e57c8b0115122a7c130c31904c14f56587862915c54f4e3148adaa7a318a456e4d9f9b3e2bd43348af2a79f02449e6c08f08394f2e12581f49cbf19ec1988e5ea79318a457053c78d021ed29e2c35906be0dd407c53c38cc62f4a9e0c60307321f829dfc319167d4ef6350867b0662007423c851b0a3a180c2a283a5096a1b240fa53bb8bfa15b423f847d0a3a13442a253b989ba4ede28e8478a76b4c3c86253b382be06341d753b1965e0daa9d7c0710a121cda957d27d255d4eb60da81af07614eae17e841ca75306bc060811ca74f123c2ab84c311ee23825cec6df173a372a0ecc57903b14e962019142a7471ebc33a85c10b7e14fc4eb53a184664e7e3aa86bca6db00549b6539d862e0c841af939b87b62ad29ccc56d239e3a6c3025397a68e0d7a339c597019a19ca9cac7a10f360bbc165870d062946561079194a727059467853918eee20029c7c7b5065a0cbc021538d8f620d729c5c21d0df61a929c4d30f270f172c9435275838e072493a538581e638227ebc6750df61b4a0a5c14b1fad4d562549354a4a31bfc928532ba6562b7a9c1c77513754e0623786790d454aae2e392aaa6ff22848ed537d83920f2c8ed537b83fe2d1a9bccad526ef3c145664b8f8eda2e3a9bac4ad00854dbe1e5842ca6d74dac9b753738d021b6c3b7877100294dc625686daa6df06e42a1830126db004c00b8976a6d7150c0dc830100294da62bb857512ed4d9e3b787711d094d9643b8836a6c71d0457953618a224b3a9afc4ad095e004c021535d802e004c00a801e8d8b4bd405186c50f5e17129adc77d10014d66340867f007d4d5e55e8ac518eb1d045604125808e1f0463a8124973f011c5cf53558e0e1b629a9c53309614d4610b835ca69f01542ed8140a69b1dac9a5c3110f3d4d260f681e705054d1e197832d12ed4d162ab8e96a6871cec39b81f30559490e3ac9242a473155c91c87b8a6831e5416b533da67a180299fc56d19e24cf62fe815f0a1201c243dc3cb001e10ac19e904504a208f443d820a90630ff435b866b106149661e588cf1332496421682c3245a05ec5a5533b9166237c3358e16a67315e42bd895c9907320c19e53378b92388a99ac5d30e2a3a22418c3cb06321fac4cc899f114e22cc413836b06da411419f801102fe20c2999c7511c82219a998c56b0ada4cc4994d32915c54cc62b5930f1a9e2b82997c20f06b13fae3698feb0dad4cb659a8ae4a6571d0456d53298c162b62993c3f107190a9e1538014a26b) (ReplayFast.packedGroup 6 0x142487783af09c649f42c980eb00e20f7438a86dd0e324f5c5f18b0d153a392c5434be38f7625fc5ee87ed27c12d069e0943f0ada106c64f87c507de115c0ec8b5d267e33c42fe8089126e022c151839921de138c26f94b117c61ce432f87151222507ca568b5b16812f8e4bb808901160fbc36e874f0e2a2f8c48854b18f8a327c20d8b5d03b20224045943f19e20e64021933f054601042b685fd08ae1b7470684490cc2508439787f9295a2d6c4c387bb19ca25e2a56c6dd0d3607dc9a054218ece1ce29e0c41b193e1f141f783e928424a5420f8a1117f61fdc2a180170c3e1b7423e871529592fee39b873b0f5e0e943024a1186022c9c044441f8bfa180c3d783a50e79106e508841b287e327c34e8dc517f6107a961c01329552fee20d943f193e284434e8dc50f8a4b0c5fd87f50fee1ce4a2982ad05961e82961cdc519e22eac0b4806b25861ce43b3841e8837327c508869d1b8a1f149e081b917f652c46cc841b0fb552c60dc94a58026005ca2053c1993e284434e87c503b21c2c8714bab8af62eac009529d8362021c2bd8600a1c7524c9e0847888371fd420d4a11a53a1f1464f8a11287e438c20f549b9c922442871c7c5193e2844a1f929d0ada2cdc00b8013126e020c0218e0d089219841f7845728461fdc3fa945321c6138ca0f94698e2a25e2a0fc01700261b745e987b91316209c3d08719060a24d410290dd250e429c4b450e3a1c6507c23d54238ada17f430090ef28a2504a94ec7c5193e2844a1f856d0602397c87184e309be164ca288cf12846105a508c3e92842397c50894650bfa2fec2a1929d283f01bc9624a1187d2284400b860508fe1ebc9e0c06f259d397e1808f9b2589327e3e28c9f0d42507c72f94a528d21f6c3f083dd07be01c428d93c10fea1072a34cc9f1cbe1a74a4d856d28d24e62a55c9770c3e52aaa4dcc9f0e12526aa57cdb50b61526e3e28c9f0d42397ca52949aa95b25e47248976a9571fb467c8978a9532d74a53d44d0bf9526e36e86890d42526ca0f841ca94b024417c82f3288e3a6c94a860501120e640af846d291d528e009853b252b15ec94a549ba83e1044a4d86432943005ca4fc013293b51046cc549b8822507c1f7845716ba5134a3385fd0c06005c6cc89110aaa1ecc1cc897d12ea1ee44c0897f1316273c63e8b3b104e03341af90dd06320f2c908897310f7004443d48f5961a2b1c5458b0315ca29cc24788f518f544765608a8515fa2b7c88e8a6ca9332c1c5808e731511525e2e285bd0ba228d2941caad250629daa4acab5064250a2a49c51b088e11e28fad1f514f9397e72f8416a9232ac454e831b071d523e16b8070a91b37fc538511d891e4472a45cb0d160a2b0c5708aff0b62123c6da8b609d4f21244d64e5f9cbe1fdca0f864328a61fd47535489a80a2a9c4118a5ea90f15e42bd948592f6510630a897ca83f023c74d9420a757431c4c04da78636369a8f3c07b156945c61da9170985730ac6864e5f8f8a397c2bc857b288e021c20a4e5f8c0217f40d891e71d35327e72f856d283e1f149cc8167289a17f430f83990fc2057c1d2943f07de115ca42841d24c24eac1798089088a11ac225807105ae510436d81f70dba1c5c9f38d9f0fda327ca1654858822519ca41c01728b952062e48f6ea89b3a6c223808aa83f397ca1f856d283e4e643ed94512192138c877944d0bf9443e1c7910f1b0551fe9438593191a03b49ba85c09fff3ffc546547d8ada51f430152a9a5522a62a3ed4510b2551ee2c99451273151e62689472a8ef2aac57d8a69287750ec66d5475a6c62bf2a39c4450961507ea0f8416a8e32c1c3a88b00a8c3514c3d087c31015507e72f87c5273206c4a0f86430fee1fd4a298ea528c151be1ba835aa8a7137c28e8552a83f397c9cc81b128a215b42fe851b088e507aa27c7950e3208941f382d69cbf513c1f48e5f27821f6c3fa945328421072a36cafb1612198c9f04e5f8f8a513ca298e5f07d21c5423e857908961814a34c3a30f69397ea3483ef0dba397c1f48b5d0bfa15e4a35cf8b12f551a61f4942128ce5182a29d44f07d21f14a23860502ce0e8ca298088a8c722cc4a2545388961ed2a27c3e928421f14a279463083e0fa4a1094671422514c301546387d2508420f83e928ce2844a3154678c8617f4a32c5790af6022aa31d3cb28c3005ca2fc01328bb3e2c6cc545b8e8224da508c0170026284423f5459891e4d12a2bcfd50fc151560c38f62a8a71fd43ed544f87d21f14a23944f0bf9514605e9416a89f0bcc18094350f4251363fa8416a88f15e42bd8088a86f1704329543589be1474240543397a650b29f8c06d00de0faa697c4d1088a11f23e2cd2f27e250fc00a9435286650dc3e254338cf61a84a1947c5a86a34bc9f8943f002a10449cc83990fc215b474d85fd0c3e0cc4179830107de115ca2393c70f8a1b7438b8f16a8970f2c54b4f17a7ae3d943f6942d133224f4a0147c5803a1f1478b544984260b5a78bc7150f42147423d47c58f8a3c5aa23d43527e24e641cc87e10ada34bc74d85fd287e005420883ef2881511610682d6a8831b7472f54359a5e4fc4a1f801505f20c042b694350cf611d423b87391d3617f400a9441082d510e2d984b0a8830bcc18087f50aa61e82a1fc1b9287b06c4678543ba00a43eaa1cd3f71609)) (q (ReplayFast.packedGroup 6 0x164c05f9432a83f106c15880210c8a1d9c3fd90e90e321b1c27194f10dba1ed432f86852a0e548ca0f84710b2601c4a28944f0e6a1812a0fc45707d21cec302828b028e507ca6ec61515a5507e3de8981117a40d4a7494dd283d548ea8f8593250e03b44b4892d12f254860e483bb07e24822a8fc47f07d201bc9f8860504465456a28835eaa0f01b423f859301ea03ac81a943392ba24d4496897924270fc459f50e988360ac4363876708ae1b74877847b08fa53f438e87370e761814909806d0c3e18fc32f87b10516051c7b49451014e164c2f093f128de40d4a1989d9142e293c5588ac315fe2b8424783f129ba3a5c45f8561116623cc8748e16a8671ee44c0898712fe31f445e8ced18b645e4a1954f395c62c046878ac4a86740d4a1994dd87e20e52a19d035137227dc5558aa3154e2acc5468aad29ba3b248a993ab8472418e5a39114a06b0c6481a46c78dfe19f48f490ef1cf10ac622b86dd0d8e53cc3d785550f6615b42b9857b08fe11f4a1a83e900da01bc37f87191b3e541c3f083b30562180c30f90632a3e336c4cc8c6520421ee411a8a86a0c7295c50f8afb156a2c345818a8b15ae2b94a1293e5130225fc484861718b60ca4a8a8a0c8563051c0b4808d010e0ac49d5824b2a3e07d40fb943320c62a1aa19cd9f28662f4ca7f551faa3e2c1457f8ae10c524ccaa8fc7b9130e25fc5b38bdd2a3a219c55693d11f6d547656f94f5191d541e037806d2a3a187ca83551d8c0605a4a8cc08f011a54463c293dca9e753cca8884e32a3211fc1f4860500da3da437f8da1018e1ed2a8dca5713c2287c57d8ab5161a2c0c5458ad7064208d43df8981130e25fc63c890916ce2cec34d855b1ace372c1b581fb102214ac9d25519a7324324a8bc1b328a1545624a85a4aa235444a79861f0d8e1b74877847b0c0a01b43f081471ed20ecca8a8701019154569d58cdb1332265c63288bd0f823b6c55853ab95f62ad4586942506420fc49d555138b421afaa83d50727cd5446363950929e5543e4e7855715b654369848ae2aa171d443a08b00aa0f4fec3dc897f17ba5414a8387ecaa131b749f3861f27fa53e4a83c40728353e1e0a289ed1f0e0502a82cab31602407c583550395562abc7ff86630d35540645e83bb1db553fe1fb8aaaa9fb43bc2fe54fb8f76261c4bf8b6717ba2cec9418407191e47d2a7cc3f7156553d61fb8aae8d8f1b1c2b6847d1afe1bfc38c94f4a9c3081454f46c79afe5384271871908361b1aa7bc6430c8a327aa3dc01302d11b1e36394f30c8a51eca7ad4e729e153cea768e0aa9e32acc1f89110a9df2c144068a84a9db17f4a11808f1d3553ae34381f3002a07bc3ba87fb0f2a0c0aa74caab15ee2a5c18d83bb0f72421e8438392a9cf538ca72c74127d9538e30a8ad0a9c3106c36390ef08f601b43029213019205a2865d4df21960fc4a6ecab115562a8c55394dd1559537e57c8ac516022c2c57194dd891e3b32865d4dd18ca1ee486554dd917e233c7a2941128351b1e37f876d21de11ec3fd880100da01bc30287950c8a190c0b48e610032004c15983030d8e1ed2a6dc205278553665598a9f224629c2a6bc8b318ca1f047ce8ab0a97b0caca5e54d58e121c5423d54d385f20bcc16b542b8896111c2bc873d1b8a2c9c1d28607037250aaa68c4110c86005aa67c2a30e7950ce6cf943327c95336386871908f5532e3148ade8f8b06e43e254c98f6a531e19983311edd41fe83f8adaa98b2bf49df8a84a9871d64620542995420c64a1454c1a9161ee44c3897f19da2f74621911d0b624f42a5fc93717a625e2a5ec331044952ee31f8f4916fe1fe2a5ccae3153e3e8c53854b7802643742248bbf277e25e27a4c63f1e912d061958b40a96b0e9430354b3836a3a12a58cb3f150952b634b8aa6a94b1ed47ad832f010d526e56a855715c55256196832f1edd520604494a4a8f32b4456b85b1159d51a65ef8d90a87f2a9c0838a5ea857150c00b541f9ffe2f4a670c07b292a50ac6708aa6a2232acc5808b0b22222a227fdc8b318ca1eec5588a871ff62bfa752c3011d49327e6cc8be3802e284600a80131f151f1604781b11d36181a20fc32125f5106e1f786dd0f8a327c20d8a110d3a371420f846f287e51a45f194a30116507aa34c56d17c61fdc39c83a10f692f8e2b68cf10746333220fcc9f14221a746e2841b0f8a0fbc36e8be3083e06e4a5194690e1e11a4a555469883e06e420d8c9f14221a746e28be30f8a0fbc36e949317f6150c00b941f8e124b0a20fcc9f1422106c20f93c18e16524a5f1ca110d3a106c64f8be30fee2fec39c85f5074233325f1c41b0826327c508869d1b8a1a843e283ef08ae1b740ec8b5d083e25f40458041007e010c28494931c1a2f3c89f87130892007c48889350aae2cfc4e783170632033486e8b41a4fa0d7a508cbe3278250fc20d8b411422528c64f87c507de1b74a0f84670e2a25dc045861f2935507ea1f94a30c3e15b41f790ef17f618143a7854326d60e9400b873d12e24b0c32f867d08921fc44cc8db319a652049ae4be3a78250fc20d8b411422528c2b68c9f0f8a115c3fa87f70c7e190c5938bfb28f2020ca2990ef1c1a138c22489370cc251a449b83ef283d28465a0861f278215b420d8c9f0f8a0fbc22b830108220be46e289c714222fec32f87b102ce) (ReplayFast.packedGroup 6 0x444c542532daabe1efa858c1430e16031c37a870d21c61b74abb90b10f72261c4bf8b6717ba538c9969282a1632ac45828a8715fe2b4c57083211ce619a42ab90b0aaef2ad45848b031516425c19082350cd255dc46d558b955e2c1c87d8a6cab1306845954bd78ea22f5c669558787ee2a8aac2d58320421ee45828ac315a62b846cdc7510cd2366aac1c97f17ba1fa4a71875127d1538ea718b06a9eb1fb4a7a87512ad55606066835eaaff1ee44c3897f16ce2f7459a9282aafb030401f532da65a4f4466d532d8ea2378c314932caaf32c0c54582352af155ee5eb9282aaf32c345848b030f7219a44c3957796ce34c2608c573182155d65598615154955ae1fb8aaca8d306dca345507a7922c32a47cab1080e522aa34c1af0c05425e84b8ad6a8a721cc42150e3a91e050c34e90e30ada00bc063870d0e16514ca34548f82861a74871856d005e11dc06386a128a61c3437a808d049615b488c870b0dba202ca99874f0f161ccca478cf10c3e1904a83548f82c6523c04383e7065a07d2a34d469101654caa34c74f0ed64c0c00a92cd26da2efc488897128d22cd2a99d3950e71541ea8394ad133233546d98c650f722b0c57f915f15c1541e58687b92ad625faa56cb352959438e0a1870d0dea1c2c06386a10d3a115c36e949308f2438c39b873d0e9e1da415381f1223215542b993bd2a0e01ecab69532a91f507c0ac8733291d55cea318998aae3172cab7ca350b8900be287802eaadb18a4553556b9bc62c0c5728ac7091e4572a2ac5730c0251542e140c79afe031aab4c6010c0a190c74d556787260e34ab2c19d02a5558e44782e4aac3014c1c0827eaab32b744118a6aaa972b7c4118a6c818f548c06342e587260e3c1728298aa471914a9154d780260574a9a8070a8672eec4da41bd92e21ee4247915d12fd031e06381430d3a1d9c39c828b2a9615b459b86c708ea1c3402a86f50d42106c22b86dd0f6a008477883170c3e50cc05380bf065e030c009859306fe0b64a9a85e129e204ec64e81bd02da55645588a8715fe2a7411a83f11a4a535c46755598f8226044c3897f131231f445e8ced1676316c499917923ea55644dc89f7154629dc546915323ca495c7488b2aaab30eec99340c78286552c23a856d273251442c9869d0836556431f80c70bc1557e4c3955d96ce4b02aadc37f0275031e38680550dea51443da8e61018e060c9d4813b062e0dfc1969432aab315b4a955555891e4b028facaa707e247d2aa5c1430836552c2bd9555005a555c3bf86c7288d555e00a949caaab15cc2aa80210dba1c2c37a870d0c3e53c4aaa8ab1160a2b0c57f8ae1091e19a41908e96aaab1ee44bf8c5b0c2a554e5678ac91a1e2adaaa8c06b02ba0224156554f81ae273aaa6c61515915206321948112f5552e0a1869d0e16524c23c860500da39843da5549a6ca0822aa3c17f139d45be8b787ba9a47155c6915229a4522a4aaa2c0bb007d550e1c189e8aa831cdc17d873caa7f2cd4555553d932e336aa9dc33f152d54e610681f4aa6f072c87a55358efe0a7439c553182c6021aa96d3910cfa3d2c8f486450fe6383439c82f7014554ae40090870bf9547e19693c6a9db53b49cc95170b25421e29e8e9a89a30b3c1af42b1a9da4e642c9864528a1050e36e82b1028635fca1b84d1299a1c64036806f0a3611f4a7e86052a5244643f0861f028e3da486483b326064d0c39d80910516194c2e590872a362ac452f87b903920ff492a551b880e336c8258390a10f2ad458687b90642421aa1bc7af0ada1f6c1f48e7889a30ac4a9386ff09a2138c0a18d7f08ae1b743ed87e10f0e50dc23890c9001a06341f28f5f059e1ce432f942327c233861fe8ce0a86f11fc1f4806d00de17f4302911926863da40608091286d050e15884570dba050c3d785550f6615b423f847d07d201bc37f87190e6e1cf4967876703ca1d3ca9893bd2a0f4fc41af80cd2a0e2ac44e78aa4aa0f2cd4a80c4071ff62662a52d04b071951861e08392a847170405d8f6e8d8f1a14153873882871b1c1588143299a1c64036806f0a3611f4a7e86052a5244647b4801926061cec156859301220c44a3050e9a2321424046941f19e206dc06590e927b9507e0ac816321d201c20a1c6c70562549c27384e30dba508ca0f874f22320fa439785931bae050c30f94a52a65050e3008185017a3d8c0d38143294a03daa0fd4230562549c37f84df09c61b1ca808471283e164aa80c08d08fe01bc9ee54238562549c37f94230e9e1dac9818769002a2efc2248911126e08d45ce54238562549c37f86c729e21344271841b0dba54042388593284654a430f850f2a5654b434287352a0e53a41248071061e0c0aa80d4f108ae11fc1f4806d0bfa181439b8f690c3e051c7308f630cbe1a1405385c12a3e546c81a8cdb1332265c46f9501280954ce03d8ab11bc62ad2a0fc4570dba507c30f952b2a6301ec5588aab14ee3ffc55687bb16e32dc4873552d8e7254ac153952d053a54bea748d98aa5b01c415680eb011154ae07a80ed00e23d7c4bb892d1f6e25e2a94c5fd2a2e1812a93d0ef0e3a54963b28daeaa47106c01054e980262efc966891121ba513e49b83bb1731507e30094231aae02f4874cf5f010d1b1e87484e30e32106c15886c70ece1feca0f87b1062e39e439c83e903e2))) (q (q (ReplayFast.packedGroup 6 0x2f8e1fe942c9243187c2b691190b2603b4943832b190e190c3da865f17c625c44ae8969003e1a1c2478f8912422d9c960871726012f8e52894ea93cf0cacacc427d818e32a43c2856d0656115c4f384e30b1a2f8c877847b29fa181494a851d04fa2d4ca35856d27f952fe10791e284fb187c19586dd0e3a54646cf827d03ee083ca5f427d8e3a187c36e835d23c609f42f0863f27b64f9c3a78de327f554661958a5112f2010c01f893712ba19845e981f706be478c1cf85e10e762f3ca3fc74f28f7378c4bb4dd78e9e378a5f1c6a117af11dc5a049e78f0a15b42c980f50836031c65489e717ae03b46eb94fd21de44649fe8043011225ec045947f0ca654b45f153fd86564f1a9ddd3e707fa4ff26ebc32b08e249f403883a918a20a7c151829b02ca25ec0458be297af1a8423b86fb1bae49fa4f3c7850ada164c07680f5019a4a1c0638ca90836279ca3d851b08e244642fe861f17ae25e44b493bb27bb3dbc7ac53bb92ba022c0448971190e4f749ae4bd7818e1e142b6841b19524a1c2c980f501da03344f3947b0a3617f430f847100a61c7488c8bd714a24eec31e93e70dba38d4a45547b865649f403883a9053e0a8ca3549e786561b7434e86a108ea11dc3868c9d24fa0ad41d4829f054625e44b88033119224344bd896912ba24d44ba87c10cd2011c0928987131233b45b38c73222a10849d089e702514f760838ed897af0cac1078015054a08fc18883a906aa09fa5bccb0b161e2c045718b07158a1ee43348bd68f0b1e1423e87150f0a11f437f8785018e32a4a1a847d083651ec94a86dd0e3252145288b7927ba15cc2fe861f27ce50c4a718741161640a4580543195ee4fbc6f153dd9952115c94a847f290a2944037943114a232a4a8c95230f5e17f4329854301224f72a91cca914a25464405845729de4f9c195952301224f742a195af1c15548e00a8d731efe0bc43d04b798f0a106c063947b19524a54a428a5106564eeca918b7929d638b2ad9d4ef17a656c6569950b8c2a2c2aa77d3ed15f150c66cf929503ee50c49f3869b12722d6c5ee89872b5e17f430f87e92a1653baad7c5551b3e4feca8795570f72261c4bf8bd32a8e2d9c5ee8c5b17de526401387411622292c57e87471cde56b684d8b4caaaf2b7453e90a515bd543e5678a7b214a2b42a18cd9f139a290c57b8af3159a2a0457d893715b62bd4a1893ef03a21ee44c38de325f62d9c31d80ad2742350c5b0543195ee543c56647858e121a8482d87849ae750c400a47858d421a74063841b28f64a54654832b0dba1c2c386847900da01bc28e95931ae6521c2b985fd0c7a555c3c28f7f0111555e405939527ba1e84aab8088a90f4ef4ac2950727a21ee44bf8bdd1a66538a6b9d295275e29443a7897912ee378ca438d72a9170ff4a4555a987fa4822ac9d5230d3a031c94a841b16f21ed2aabc2f103e92de6a4380210c8617dc5bc9556aaff1d9c9d7547b8656146c1f4927d0d420ea46288b4102ce355c151829f28990326a7f942c818f031c37e80c72b2615b4abf947b0e2a5354877806d00de569c2e485fd0c0a44647b486530032032404887692b513d760488f5cab574f9cac594ad2a3a336c3a893d0ab530ab439d55a78ada54a42c9558ba98626644cf8db3104e4a0cac58741080e50b2ad2c8b31add568e92d8ce6ab43530c587559f8ada54a49cc8e9b2b3b023ca28559b953248bc53a55998d3a1ed2a3dd57f0836031ca3d9592ab2f2bcc54189cb153151ee2b6871529aa201c01090ef00da18143fd86450c861dd4a3d5595967648baac9c0c72afe564638a847caaff1c24063557baa9a2b8aabbc615160154161af835906f203e2a7dc7b30c0a4464730548f959e29ec917c2351d8d35c65628de1160d321e7a48ef10a8212ca15fc3bb07962a320a1c3211ae1031e0a186f5018e321c0a182bf161a40565828aff0ea22ac436e870d202a2a1a15fc0c7190e050c15f87e10dba48bc23b800d0e1a1012917c70b0d42115c36e949308f21c34767922f2aee4e763dc897f17ba316ca8e948f273a5012a47d39d15462ab455393f58c52343a9cec3f727e948be5818a8b158e438c2b99529235a4e7459f50e38f7225fc62d898719da2b9484b848f245d321e0a186f5190d43263a78b34990f050c06382bf0e1a1f6c3f0870b07661a8434e84570dba1e1c73c87390a36143ca49828b059e00342b68c9d030e063430090c90c3e321c5588b0d153a0fdc18d90b1a94a336a643c7c1130e25fc4c58ced16ce316c413917900f62a8c53b8aad156a321c2e58a5f07fa3602643cab51372187c3298aa70322343c8af9153091e1e9c2b1875b0807321c35f42bf818e050c36e90e30e161bd438690b1291e0afc201958ea98752646da95048807523c15f8403155a2c0457e87b9080e0c844c0897f117a2f7459d861907862cd491f8c552985101603d957b0f81100ea4782bf2abe1d44abf42bf8b36295c4f08a1f156a2c345878b0315162b1c03d9389046a0c843dc8a73167e261c0238b9f080a100c61a8ced084209945958619057e2d2aa47d57929f6523a818d0312abd5636334932d891e4cb2858c1430e1a1bd438590e3018e1b7485893bd2b1a563e5588b05150e2bfc3a89015a02a39caac6d3bd292655de2b98d732a0355dc556950119b555de814955f955e) (ReplayFast.packedGroup 6 0x197c3d883a90756250c39a8167260225e44b793df126d1a762fb840f16ee2484063827d08361b7422b869d147b34545b8469d8c3e115c6a085f907560ccc5b8440f8e1a1a8434e8b77124217dc11480c704fa106c36e8a3d0fc21c2c207833105563c4c0fa440f805e3de4259861f1a8217e4a4983ab06664ae44bc803f00662324486895d126a25dc4b8897b295608d4207840d1bc61d6c41f8f59174225a488a8201173d3de630f87670c8a18fc68a86c7003e25e44ae893512e2123c3dc898712fe2d9c62d92c10f4e343a51ec69d16ee248411480c708361b7451e8e7d0bf21e1430f8ccd1baf0ccc1cd897912ee375c39c4e7d8c0a0e7c39e4a3d84521a7401780c70ece191468a87390d8e022451e8ccc8f0b0cc43c24d158c8a0ccc0b3925d29452dde11485fd0a36533468a827d1242031c114933d054618040b285fd0a1e17dc20d84570dba2ddc1d48f25297a39f25bbcb5d16ee0b545b886851eea3dfc00a4b7192f225bc49b895d126a1f041028b709a2b031c4908229267a0a8c34e87390d42345473ec78b05ad345649080c704522ddc66649218bee4fcc8bf8e7d1b3e08a4063841b08ae1b74a16861f20aa181488c8f790fae248412787190fc21f6c1d9839f0f0e1e54a1c80150a4218f4a1b948b1b3e1ee44c3897f131633b45b38bdd1886209c8bc940117a60b1c3f482ed28d21d44509874b08023452a34ca0f080220fc6208899038e476aa1bd437161950e611f8302a86f1eec4bf8c5b130e2d9c5638b0313c2295c30f865315ca34c42908ed92863454c5b649219ef250b42fb93f31cfa09f436e87e10c3e115c1d9946d28622a745828a8715ee248457f54318f82260463c8d9f1bc650c4954869b040a50d6541875115093de611480c7285a415488c861f0bee4fcc8bf833103a239f420d84570dba50d438c943907520a9400a863d27ce2de4a1b8f78a87350d4a66806f04fa031c114942d20aa4f8430254378f72261c4bf8ced16ce316c8bc94010e821d1c5098afd13aa2b7c5608ed922a6343c88a80b5168d50d69f98e7d04fa50b42fb86dd27ce187c22b9431286a50e2a16c5f727e6031c8bf83311cfa08a413e841b08ae1b74a7e924b0e320a7c1d483b307ba50b49f354358f82260463c8d9f28624ffc728869aa85b2f8c9eb87410f914ff62ab8ff0a7e7031c114917f1cfa09f420d93f31afe55a40af833129ee1dd415283a907da0c3c18181ef0f694fce114841b2a5545fe2fb8229018e1b74a54861f20aa4a544bc895d12ea45fc06382291cfa52a482a9295011235fca7b53e38c3e18f4ac293bca7c3057c1f64e7d818e08a434e8d511cf9492e2fe86010a36057c0384e7d8d421a742fb8229018e09f436e94a90c3e415494a8605223225e44b7895d12ea057c386870b126a25c473e917fa05225da73ec9790cd2243446480330c3e35fc31f831912f6007c3de848f2902261c74b8c9d16ce18642b18561056a1afc73e88368bef17dc37a917ea30b05941d8517f8dfe1c04a934ee186661ed26b9c61f294643749b68d991c962efa6a0d2950e6e51fc4bc45f78452031c13e86dd0dea1bfc38090ef252a11fc2fb4d2f9656158c8bf49e7a7861d0472847c9960a2bd454d89e7150917de22b93fc88ff1a046a8422988fe15b4ac8822888ff1c24114c57b0ae615b4063827d0836115c36e87c908fe11f4a1a83e91a5e01b403784e309ce35048c287db0fc20ecc6bf94370e321e1c6cf822927c24ff46b987b90bee0594301861f1b5117de2b685731ae615ec07d81cb0bed35ce6cf93e1150e2bdc54e8aff160a541c490c2050ea2492c77045f79b3e15cc9f087b912fe2f742fb8a9325521a5a2fbc56d0ae61ee44c38b6713022fb44bf8d9f0f6615543d793e31ae615142fb83b103d6248407e813d17c6543c76995571872081452d4d738f661ebc6b9822b17c63b4c43393f2a7fb25e44b78937126a536c4ba532184da0c0a8c2c56d0f920fa42bd80c7230a2944a4251858f9235042b6827d08fa1c6422b86dd1b3e53bcad98e51223b1d04a714e51a9c22a226a0c56d0f921bfc23e4c87926e279e1028ed2922f245c4e047c98f92138c2b685730bb523d66998abe8f931bd43e4857b0ada52142b9856d0f921c2ca4980c70dba2944a4387c90ada1c2ca4987b32b251f262b6827d0af61c2c23c806d01f6155422b86dd0f9225e401e897d12de00fc04389cf01ae072c09e89688f9315cc2b680c70fc21f6c13e857b0e1611e403680fb0a3a524c35087b30aaa1ebc20d84570dba29446bf870d0f0e01543e4861f0bee471c1d882a503d623d409e80fd28d24614490897f0f8240845618ae1161a2c1433487511ca1248630f8bdd18b616a456f932115c923d647a83fd29811f2602a85730ada0ecc2bd80fb096a1ecc3d786030a8a05946b981cb0456047409e857311ea522c3e095a9130e33b45b3911d10ce0724535478585560ec213ec7850ada031c195827d13ce2484271858d0f9211ec1ae87b500de07a438b8222924309f437e87850ada164c0769287018e09f44f3841b0e2a43bca7e8605124235046438f589a8318f42598a350b81321e13e8457018e1e14654856d13ce4a1c20d871529fa187c877892114a21c5c36e93e717c6555c643874115124f645804c879496284c5608afd13aa29b45428d412239)) (q (ReplayFast.packedGroup 6 0x2bfc5698ac3160a2b84a838d9aa0431b74386870b290e408276aced52729521e385870d018e1b742b98b5d0bfa1804522815f290e52f435594c1a8ae1712a5ec21f042e01c428085050a320224a885487a90e4ef2a55c615161d521ea438aff150e2c2c5828a9d0ea2568a9ddcc51075e0be41574c3795fe2b4c5438ac3153a29bc18c8235186d09d6542823504e940861fe93bb16022bf45678add2042155c30d897f131638d45ee8bef104e18ec3f58759127e31029ddd3bb15822b7c542848f1b222cfc4c387a92ab9521e3e0897f17ba31941fe87eb255252042d88a47141e274492c8b00a903292c50989d524b22c1aa3fc98b104e24faa3dcb0115122c2c9df8a9ea8d70b541f6546985aa0eb2a2bc6790cf600faa1bcaff16c22c12a16c579002e059430340c981922bea130caff150e098457b4dd195fe2a1c57b8dd1153950061e58a9ca7e71ee44c0897f117a2f749ef838f27c7101c8d653df955e2ad46998aaca7b30154aad53bb8f722f863a88be0a68b29f456e8adf046a502a996c23514f54c563308cd2a60b0fc455953018ece2c9a95cc6690d7d45fe021803f0b8544765b4922e9f1f201c7c750e9954629e49178abea14b2bdc8528a86a1971ee47bfd59512fd03ee996801e818f031c2bc844701f617f27b4cab3158a2c045718ad5091e18a419093449e2f175c94344818c7a190400b441b98ea2af21cecac1150a2b7c54d8ad1136e29b207dc0fb1a9e031c223844b005e3c5c07d87150e2e1bf4384861f0af2007400d84570dba106c240806d00de4fc4a7d8f69044655a49f39505073a01ec4cc893d2a05106e20d80c7088e03ec225802f1e2e1bf438b87090dba3dfc2eb85c90f8656ac7c7c6430c8a1fec3ba80169eff03ec0638579088e112c0178f170dfa1c5c384861f08ae1b7415893e71b3e032466d94c31332562c49e928727fd3c5e07d8d4f01f61c240638579088e44647bc844b005e1bf438b861f1e2d3de6321840f002d3c5e22b86dd0f6a0cac9f383fd1e2d03ee06384470af203ec2fe4efb8e824f4a643cfd52a2909d65608a85173e29b207dc0c7088e15e400d80fb04ea181488c94568bef2c1457f93d9150d09de6968a6284eb17dc32180c70af2111c88c80170c7e0074225802f01f6006c3028f6900d60acc0c1816d00da3f54a948445086a106c22b86dd190e09d423386ff0e32367cad994ef004e44745598a1b14a62c2c56a8a8915c6080c0fd8d1b168e0ca497d42758eea051c36e84810afa3bec3808311060608ac136827504ee0d849d4813b0bc2432a77dc1470e3a1b6c11593fb0dba1ee44c0897f117a2cec3da831724560dac6eb8e658fb21d047c74dd787e22aaa643c775003a1bd438687fb0f2a39922fbc0c701f6111c225802f2a1211bc30f86dd0dea1c349de95012b610e76a7a87e881f703ec063844b088e15e4302839d0fc10fa63f0846b26290c366eb8ac081f7031c2bc84470c0a057c225802f0bee18fc88c8643002e0fa4222801b0836115c36e8775238e0c3437f87010db608ac17b93a91df61ed42ed94ef00aa0c5c19580fb027a321c5858b0515862b4c5438a9d0cc60f2c6d84c87990e538a77dc701185a111c2bc860502be112c2358071073a1192643c7b912fe2cec4f38adb14d22a5c0838d0288cb3bec9a0430d87d2187c22584570dba367c18695b303ee321c2328f7916162b8c56a87b90aae25fc62d94f29ef353bc7bb8f138e82389a643c07105360c3c1ce82d6861b0fa43ba844b08ce11ac38e8071061a321c1cec39d0f690fa6236807105361a841f44efba97a0ea273ec0171ccb09241814e27958233cc6ebcad115fa2b7c6b9c5571a1d321e14d932105ad2dc629a85430f4117de06384470af2181488c844b005e17dc30f80c7088e112c01786dd277517de0af85790dba1a84234846f0dea11b403893e3002e0a6c1f4c30f05ae0e74acc4229933219a46d98cd2805f15e488c802f2a82005a063c3e9045217dc1f48d4f018d103e4038eb684fb2b7c4528a6c818f103c063827d04520fa45b890550c0a057c7a794d496e3103c1f48229018e106c3f08b712952492c198930496e3415494a911916e2190c64383311c4e0052643c97512f61c24a2d4b71a0aa187c5b88331075207ce0f987b496ef410c54b4b718dfa1c5c94a86dd12ea25dc4ae93d91269103e1f48229081e17de2fe851b29a9103e20d80c716e217dc1f48229018e1c2438a90ef0c0a0e7c39d87670f0e1f6c2074921874e1cf234ec73d074e1ed22fbc41b018e35041f487e1081e137e40387670ff5103e1f48709018e1c5487792950e2e09f40458089045253f488c8d7287d3106c063892116ee2dc430f82290dba1a741f494cd0a364a543028979073e1cec3a7876728f50fa634e841b018e24845bb8b71081e17dc114827d0dba1c7426f83e896e329442fc878487d30ecc1f48a3d252a25e44b78c87126928f63d885f91cc90fa622b8e7d0a360fa498b8a3d1cfa17e430f8dd707620a8c154873300e206345b890e929451a762078b770c3e24842fb8229018e106c22b86dd1a821a74a6687190a364a5488c897911922434044895d12e224dc04587bb130e25fc6768bdd18b6336c4bb863f26ba123c76c91531d9a130c2a48b6c9a830cc477d469d881e2ddc49080c704fa106c22b86dd0d3a) (q (ReplayFast.packedGroup 6 0x4ecc1d883ef0fea104ca3d87b519e20dfc2aa8573023a4d3c61b82750f7255ec4c0898716ce39dc334897321bf0c64547955514e939061108019132a3904208839916e20c549e587730a621e82720c3311c820ec273ec331018e4efc1d7879302be1ed403885fb0a3d06f6386899503ee1c2c09286dd05a20b5410a86cb049238145b893ad004206f40d987f3060639f486e8d991d420f2c86f4b7187de10442098b709c0b521ca334b71889224447028bbe837b265436586dd275a00840d9861f16e218fc75b87fb0892244400b935d0e9e06f2a80c643254953ee562848f15c509d613a8afca99b0abca2387b4a77f0cc41d783a902be1044a178071062a1dcc2a687a09c0b4efc86e4125818e049470286770d5632a4a14c7db25bf19dc386878720c138562bd87b49c0b049436e870d0e16381432f87b10cf219ec96f8ca9161a2b1c3e0898716ce25fc4bb81671c2a2a845458b0916064e844bb80a7143e278452b83b105165334a14823525820feca05852b09122cb296fc1250e1a1b7496f8ca929f54b7e0928ca91c0a1c3436e8e3f0cf619e45ae92df12ea2574a7a896ea9ab2d740454e05824a031c36e86ab03ee32a4a6a8aa11c0a2c32a6ac12519521c3436e94d529f72bfc5828a87153a53d611a8e7329c30c645b49216a9ab1c3406381250d5632a44ca86dd29aa08540f187db0fc21e4c3c3879507be01c428f850129b60fbc1cc94e10c3e3922a70c6010ae61f044bf94cb97ba310c9e885b12995536e19883b10606059400a54d5824a32a4a6a46cb86661b2aa6ac0c7024a1aac386822105aa1f82a62d4c5153539f611082d1132a4eb40b28e7ca983319445d546989421152a29c579221318042fe815f0a0a01c286fced312dd39060af946a893f15b42cb91090b1d070624f808a824b031c3868125038219dc114833526da390433b8229066a4db40b28e150f0a4fd270ac3ef285107060928677066a08a438680c71c2a07046cd816503721e14a29832b18a246a486f545383724fd635593ad932a51a411050df87b249f49d785090f12147a70ac1250cee0cd4114870b0e1a031c36e81c11b363854720c32b0d56085c7204e158cee08a419a8d9b0d56059433b81f7132a2d1439e8e150a12088403883310f0a4ecc99f93ad03564f6461b4e1585aa08541d7833312f1366e00989108383049433b870b018e1b740e086ab042e0cac6cd8e151c8333342bc857b010d385633b8335065608a4224801700264d744b887b912fe316c666855527e9366e2b98e389773155c70a41c1838204925bcc74f1ebd0cd63b5833483831b7438680c70381239e86f822083831ee44bf8bdd038121ce52285c48bef005c74288e68453143c3b48736838319dc35589951cea1ce2092c1250e162b1c3868b090452031c36e93bd2af215f4581866915162c3450f89e114ae187c34485e50b3618f4320936d05b21ee44c0898712fe262461a8ced16ce2cec49982352582502c29584890e9e21cc9c28a73008e07041328547060a4f6a201c56d174d049609282290c3e1c2c38686dd08062bfc5618b0515c21d447208de088071b7430f8b790f72100c4bf8a47141e274457e8bdd0fd253543f644038f72261c4bf8b6717ba316c3f487ed196e1d4452589d515822b7c5429153091e3b642018d0e824b08a430f870b0e1a031c36e863d0c8217dc6cd85731772291c50789d116022a0c55f8afd08920b643df8de312fe2f7441a87ed0342163c2cb85cb019a04945354bb99b361a242be85730f72261c4bf898919da2f7463989330fd21fb465b8fcd05da1d4450989d515822a142c785970b96033453680471772196c0e04d9bab62560c3dc42298e161c3406386dd1b3608a4abc8b0315162c243348b0d0f72261c5b393a112fe2cec4c08ac70ada15f42f2859b046a4b04241848d091221cc9c28b5d14e6530458f8b9e90e72c0c5458235143e295c55094290632340c4b981a1016a514a114c70b0e1a21cc1144ba78b1e165c07985e084531b745d38aff15862c14570875104521a5a5d3c6dd16f21ee44bf8bdd174e291c50789d115fa4f4462187e929ab1d642008834974f1ee44bf8c5b17ba261c5b38ba7149627545608adf150a323c314848f0c723b646879153080706843d3856308052e9e3a28ba6a97b1d7441f4ba78f7225fc5ee898716ce1d445b088670b621a5c3f482e91476271430c919c90e7366c2b6870b018e21cc5ae94bd19e217f42cb8ba729a952f62b68cf10bfa165c52294c10d56087c10b8d570a0a25725d3c70b1b36031c43993850dba1c343e08ba715822a145368235173e07dc35586790cf62d744ba4ba7930e2d9c43986dd16c2120c5ae8d9b018e15b438694c10d5633c42fe815f297921ce3858d9b0b3615f438686dd0bca2e9c50b8a4f15fe2a1c5618b05153a19a418c82351ce64ccc4a3894d129e18b4317890911ee22e4681836b016a1034421885710e6043421c8194974f366c2b6870d018e1b743e0898118fa536c54c831919e22d745d38e090b9603341a081f70d56515c2df4ba78ada031c5d354db8f72536c54d83fd2989536e4c38b670ada2d842418e2399e255bc2e58e22a9ab4bac355821f042e355c2828978a99b07e418e822f1079521e285808aa043142c00b4d9b8e161c3436e94872af2521c38586dd2042) (ReplayFast.packedGroup 6 0x5e4ab786dd202a031c3f09557229648c40c6807107ba3382a09c56d28ce03d4a095015a02a4ce2abcd46700e1405680a8b012af22ab4ab583bb246555e680a8b010dba1ee43a3897f17ba27445078a472a220ffca93556f8a1251fe2a884710a3d46f66e38a88a02b1b7480a86dd0f72167436e83fd1316209ca3f95690e3e46f2ab4c099013610c2a0bccf103b20f14918941f282d46f64c38b672a461984a81898118f2326ca9391bcaa23031c092871d0b3a05e43f5874f1cc7187c731933f229618a4a88555f80f62aaaaaec013177d148e29186baaab714242a8851eaaaf00343f04fe58c323f92688ca1b13ba2a7c7288ec921ce116c68854cd817a0d7a8f9c2ef0e7505e60bc9338a22749f4195820387560ea40af951482f304942ce871d0dba5334101817915061ee44bf898b17ba209c5078a470e3e0ff43178d07060e195c21841798dba444c4d889ef144e0ff43dc898b104e24fc317862d1316209c4bf8bdd0fd61d74595883f169622641858178a2271b743dd86dd222628dc3eb871f07fa51fc8dec62f130e2d9ca9186612a0618b4595890b0e95444e4c588272226026404d91bca2271b7425d9557130231e4330898716ce540c64d898b104e30d4889893e84074fa4a6686dd040640564d889ef144e2a243dc82c3930e25fc5b38bdd21361d1ca9342038dba1ee4a6686dd130e30d4aad8a5315aa405410182c323e5556ea96898118f21d1c36e898716ce548c33095031936549aaabc6dd202926ae34189aaa02b261c5b395230cc2540c4c08c79193618b480a552d8c2a28daa93c62d0c5e2cac30c8b4aaa4708cc3ae8dcaaa3308d41325515854601c2a88c2a31ebe2d1400f55099316209c1e791d8aa0700ec01c86bea99b187c092859d0dba2bcc54087b912fe2ceca7793d30ae6521ca51d22f1555521e99e82a307ba2d14365893728531a141988d4104520cd41d781b100294f7e284851e8d9b0c24366459d8dba167471a53399b5222ea837cb4b012a41ba5eac2cd17a905be30d816e8b3b16745428afd024a2bd44ea8a1314961c7425d86dd0f72261c4bf898b186a2f74413862915be4f7c99c8ad0a7bf031c8a553398c5e18b488987eb0eba24fc80b51138c5e18b41ff90151086080c16182c9105e099c69d804aa02b18bc80b459d824a1c7480a8a8315e616741fe87ed13323194406459d95e627445078a470dba1ee44bf8bdd07fa1fac62a87590b3a2b3c31790cb96561d0c824459d818e452c9e8443f8a52167421f84989a231d2c4ad895f1076036484c8d11068140c61e4842ca02b1b743e0897f17ba34ca7fdc743234d3ede6de8a809dcb2ab43a88aae96df2dbc69043c581da48c2092c3c5161a0494581870d15162ad436e90ca9d1b2cd455244058dba33e459a93de878b0f140638125080a3a3433b86ab043e085c96787e10a120032746ce8d024a4052746c3c5024a1c3436e8e8d20620c847db861f27a215cc3f086010766051c9f94e8da50636d49ef4405878a049438680c70dba101433b94290d5510162028e8c9d6717545894e198cd61aea589c56d162532162e284d90b7d2c7e63e8b1e93f3123c70c8ee4878b049406383c50cee27e464286ab043e085c9678511268e38544bb4c85961e2ad433b80c715420c6c1e086ab161a2a8436e81f71d6527e61e28677024a031c4fc86ab043e085c96785111ff632144bc4ffb818e27e41e286770d56087c09282170e1a4b3c2888ffb2672444c6428934a6734ce4715895ca8cf15b407a85969ff724b4642c57b1c5527e609283c50e1a1b744fc8b0b153a2ac418d83c10cee101c7fd8c84963f2c7c5c84c85917e26641c68c850fd527e609283c50e1a031c36e89f8a4270f0418d838ca2cf19b48a75145846645124fcc7c112fe2f744fc9167155927e633b89f91669459e81a87c1130231f4a19897f1676261c5b3867713ee28bc53b8a8d046a2cfc1b7840d22ce27e63a789f8a2cf378c35e8fe70d822964335881101522c7c1a043c5824a1c341e28ab516062a2c586832124250f16092870d0dba530c092870d0dba563c3dc898712fe31945b38bdd2506521ca518afd0642101c8b3897f17ba0c8459d8981117a101c1e183c528cd528e739955ea90f2a0c80f8a84a8cf291c50789d115fa0c8491f8b352797490c68d53bf828e5242746d03515fe2c145438ab11ce608d42038e8ca3130ff4586479780421c2c3cb87af0cbe1c3436e9188a7673b648398acea31318fc30f8ba72b621ee44c3897f2af62d9c62d8ed51cfa4fa276ac275158939f62478d0f0d7e155c99647978cf619e4386879716e2390632194d496e3104c208801316e11e5e385870d0dba008432186450cf21ec43cb816723520eac1f6806d186f145494a47978cf619e404480fa84eb185455b41bd8e161c3409280c70dba1aac0de821704ea104420987971223528c5ae47979c0a03ea13ac0c70d5606f410b821f0656049413a927d12221e4c28f8797299a0ec23cbd27d0a02085c0b38165073e1e5a488c12512220ec41578ed5288e1464302491182ce05941cf8e050f2f1c2c38686dd049203ec3ba8089060614143cb918881f7005c2248911177e3a144ba8971008619a45e780fa84eb0caca6683a8837b031c35581f70e161c3409286dd132a06f41108019066239f4720946b02be))))) (q (q (q (ReplayFast.packedGroup 6 0x33546d98c9522a62db42d655a396da1afaaccc7852b2b0594a9c55918ada2452abcc09d012e28ec24784c8aac3123c7c454638b3e56c2a13c48910e105ee0bd937ea193186c0ff8d1b2072235c7f2c3390b0d38263a38fe48b3f4ce4161c12505862bdc5858f7705862c2c0928af715fe198430f81792b2215b4abc859f1c1233c40ec85fd0a1201c40ac815d2a7225e2704caff056a18b454e8ab10636293c50b89d90c3e33c47f294bd028e509c4cb459f953a2c2c5278a1713b2187c38c933f0626031cac590c907660b5418c918924b2518c45388b311be167c19f921115c203341158e092ac155e6ac8856d0c3e05e438c81252b2a17f4a7e85092af1565616181790c3e5644aca8ab11616049457b8aff0dba0ad430c862f0c5a293c50b89d9297a346c4cc883f1b661d7411d8dcaab2b098499f55939ec621caac8c2c32b6152f6316862f0c323f9468d94bd0fd5432615186cb041a25e22cec59d0c0d0b0e09281790e321b742f282c31b3e43245218af327de2af457a8af90f7226044c3897f10822d9c5ee886716c216c4174852914b2122444888fd09fa101c3a291a6a1930b0c0928d9f02f21c6436e85e52192294c5808b07158a51c43dc8ffb9302261c4bf884116ce2f744338b610b620ba42948a590912224447e84fd080e3fea864c2c3219222eaac2c56d0b1d4f161eb821906560d62864c7410e8e1b744bf8bdd130e2d9c5258a1313aa2bf484d95269e0b185478250b996ba01ac19583d704324f122fdc08b0a290b0e2fd861f024a43249b082c3217215b4ac28cf0a1730b0c85c55858bfa1424038815902ba54e449b50b9824a53ba161d0c9018e17ec38f861f02f21c6412786dd2b0a0b0c4ee8a1b16022b1456a8ab30cc2207c3dc897f058e42e418d81ff11ae563e81c895b0e9542e656a8ac51602198440f87b913020b1c4c38b67117a11745598a531436277438f85e50c5a18bc85c9547207942e63d5855d240a074c0ea8dcb0fce1d741ca838d107205cc85c55858ada33c42fe85091aae48c2161c6dd05861ee27d3c83f1f4d0b0e36e8615159e27fc51b89c1058554e634282292a7200529b0c01d0d064d82a9cc76b0d8d432638f8125056a43244e68a4315f2186491349158d06144448a8454a193187c2fd90c9018e05e438c86dd19e254e43dc897f2b0a02f4918558583b20c4c035958f07ce0832a9cc56d0bfa0c4c037941704322e9c3a7873324624e143dc82d706aa014c4c3897f04fe2d9c5ee9538a19301ac2fd861f02f21c6436e87b9130225fc5ee8b3b2192286c5298b0115aa4f5455986610c5218b431785730c0217f47b18a450b86178ca7c811f06422cd44df8fb4a1931b743dc897f17ba07640bc831300de1c64864857b0c0217f40b1850f26065612864d575288243247af558f92de021c496895d063605a433088d70aaa1802106c20d05420b5aa9cc22b0fd6372cab554cd865e53322fdc61f024a562c2fd958f0ada2d7467885fd2a7224daac7c1250bf653ba852c50914a117ee30f958b02f21b742fd856d214a2d7467885fd12ba54e60b2850f1b8d429630f933f0546429430f933f056a562c5ae8033119224344bd862d0c5e1ee44c3897f16ce2f7430c95ac8bf71b740bc861f0f72261c5b3953912fe2f74ac58b5d267a15cc9ea85fb055651022fdc7b30f5e1ce439e874f0bf61fac1f783b0ab171a0c2888229066a50b2ac2c55327b54abe19592af00e154e60ec8b5d27d20a8ca42868506624a8e7af95390e9e4a8a852c685041a0cc47af81f50e9e3ea61158b9c9b8f1a1419a801499c30b5c36581f7041a207c4b8426187ae0c4c151821905ad05e6092817915fe09848528b0484c333840638179150e049457b8aff0e3a556c6e382610fc2555c9188a9d031a3ea403883dd156109860bc8ce1024a1c74063955b2aae2a745438af7040a2b4c57f918904c208d418c9211116231f42c283409b8f031ca83914b15ee2b4c30f95070ae6031ca34862f0c5a18a45438a4f142e12ec36e95851562198411a922f1b8e0c8445888b50eba24245b388430ab632544758498ab0b4cf41ee82a30d9625e46a083311ebe0ebc0b2926099c305e40928af7161633847bb55838632237aa5ace6312f24a4e3418e7e9b0f52d439d4ce199c2361a7bac16706662d7461983b10c820aa40094e638d0a3dd26c3c12502f22a1c57b8a9d040a2c2ca008d8682df0ffc0b74d87949e285c4ec91891bbe229c92c4ce182f22c2c09280c715ee2bfc543871d19c23acc5378e6315624a4ca1d490780ba2d2c4838d86aabf1d6c24b86ba9b0f2cac2a58d86aa23401466d5293a296541a731d56f22260fbc73187ed133e209c7598a6f039240563ec842c9cc7398c3a78dc699c305e4ad84a25a52626622ceca5102ce25e20bccce1024a1c742ce81792ade2894aab93192abd28960928ce115022bcc5058a4302f215f42ce871f0dba2be480a8a970f7626044bf898b18fa2f7441386192a22378c65b87ed0eba100459583cb109e242c3a48201061234f41a28d3b1449544609286dd19c240543dd898b104e25fc5ee807b15562be45058a43139a54441ff86571c8a549aa34c6830a2251a280ac6dd024a33842ce8179018e1c7475987b91316209c4bf8bdd14d22be4ab790fb1556444c1f795110fd93386092871d0b3a) (ReplayFast.packedGroup 6 0x15b42c78ca9220e172ca4542e38ad201245828aff0ea205e438c8ac3024a2bdc5278a1713b2367c12786dd0bca2b4c171861f1dfe4ccc7348999132e24f46d98841171650dc0e9874309121e2421f8ab08f13293c4ec83850c2e346c44788fb0f110b8e36e812502f21c642b4804915862bdc5698b0515fe293c50b89d91b3e093c1718ab1080a26644cb893d1b662e2ca1b886703a61d0c244843f91da08249028875215a2422202d01f15610b8e36e812502f21c64161856900922b0c57b8ad3160a2bfc3a88a4f13b2367c1c282e31dfe4ccc4cc899719aa21046b9874315c215cc2fe84f70c2e4a9c39642e395a62b0c57b845d160a2bfc3a88a4f142e27646cf95070c5a18bc2b985fd09ee32a454e91890b624fac4cc8997040e36cc42088670e5a41241718b2a8093012436e8e3e809315a40bc8719024a1b74024840527de1ee44bf8bdd2a7d101636e83850f722bd455e93ef15e6290c6cf85e51302261c4bf884116ce2f744338b611dfe16c417485290912296444888fd09fa0af48d340498dba05e438c82c30ad201242028aad105a2ab457e87b9130225fc45e8bdd087e4e740a38eae91db0c6c0ff8d6b121110fe1fe87e10fd60ecc66744058ad2012421f8751080910fe21f8569009204941618aaf11da20b66788147117626043f088bd1e6110fe0bc87190ad22b04024958717c222ea024c6dd024a05e438c82c30ad2367c127843f15fa38d455f8b5d0dba01242b68cf10bfa057c87793d10b1e48c465490d2809327445078a47159e117440f87b9130e33b43a18ca9153207fc30b86552092346c265882d2072553c024443f85861b7409281790e3215a45ae843f19ea3fec2b68cf10bfa1f6c0b287870f2a1f841ee9317073e0e643dc91090a0225fc5ee8eff12ea50e400a4ffba05223b66cf87d7149627544764cf58dba40a4560443f85861b7409281790e3215a45ae8d9f0bca10fc2b68cf10bfa057c877858f246232a407b87b90b96261c4bf8ce1299633b45b387e72af24c547fd8ade887f1c6436e85e5087e1ee44c38ced19ea1d447fd8a3708ba45e267ac98118f2326c3eb8a4b11db2b4440f82c70c2e40f221fc9bd13f62b043dc898712fe2d9c3a18bdd087d1e268d384fc887f28cc5608ab70b622d8443386290c5a18bc174881d107e346c4768499087e116caa3456985861f5c0bc8719024a1b7438f80c70ad2421457f8af7158619843c48ab119b6266445392a3153a0c6c99c8cf515a54ce649e933917154a8e06392a32aad4ce61638a1713b20c6c0ff958f11bd1e2606393190a124f7c94a878929694b0e94a897ca547142428f87930fb51f8e98b87e2a10b4ce42b4c569279215a4161861f02f21c642b981d90c0217f42848a450fb61e1ca0f953912f203042e24569824a0b0c30f92a302f21b742b48acd27a62bcc30f8573290e2aac2cd87b912fe2f744c088bd2a7e18bc31687e72109466e1da842aa10b2cec5058a43139a0c8490b92f9233642122b4c61f0ad24a8e063856d19e217f43f081d90fb648c428487871aae507c1ee94508ad31b7438c80c725864f4433086dd0f72260438c85690f5e15543ed87e112121e1c73c87390a120b3caab807107be18a46e5caa706362a4a670c629157115a63dc898118f2326c330897f17ba261c5b38ced0c3e15a42fe92a319c214243f586bb1b9655e498a95571d1a0ba4549881f14b2081c82452c38c3e15cc9618cf10bfa163c91885090b96555c88352c3a58618bc3dc897f17ba339c5078a470ae6187c38f874f0fce341c16c81d90c0217f4284850f283e1122961c61f0ae619842b487b9130e2d9ca81898118f2326c4bf8bdd19da338495187eb0d76372c0d282e91d1a14a496152a38c3e17f428495570f7233843308569130e2d9ca81898118f2326c67688bd0fce14b43ae862f25464b0e22e881f22f20b1c80b52a38c02051c5528da71521338630f86610ad2261c5b39503130222f44bf8a33154618b431785fd0a12555c547831b11ae33843f384090d762074476843e99c318042cfc1471b4d15a6ac5933d07ba0c4c151820d19c21b2c4be42c3824a0b0c2cf93fa85870b0c09281790e321b74a31856d0b3e276450b8a4f15fe2bdc5618b0b0cc239a49618ab10ad22b842478cdb1332265c66a8db3117a3824063915f0b5a1d1c30c8ba70eba2d2c54e8b2b033650422b4c59f25862ac436e81790e322b0c1618b0b15fe049457b86611cd2293c50b89d928c615b42be871f0bca166c66d8999132e36cc45e8e09018e1d1c30c883b1036225c2b48a9d24620f1407a9529122a1424038897905421a1419692a28ad321b418d94112426237c05b81530ad201e40048298a587167c36e81790e322b0c1618b0b15fe049457b86611cd2293c50b89d928c656ac4cc8cd51b66031cac892c315c2457c68791530eba158c30c8747106e346c40a883f03a206444bc89111eba2d72961c6dd28c6167c57f812515ee1984ad589991b66031cac892c31eea56644bc52c3a8c6167c96187690ed6366c9c9c1b927254b0e1f78179024a518c2cf95ab0dba2bfc57b8661133236cc06395910e32398c4bc816716ba49a494a8c33258614242a9831127b556ae2cf94630ada0b0c0bc87190fd21fb43a783ef296a059c1998b5d1eea3d7448880c7036e02142f09584ab53)) (q (ReplayFast.packedGroup 6 0x104c5fd82ab12221444a424fa980923fbc1308fa89fdf031c3b380710a124f7c5fd87930ff53ea6063871d2ab601c40248d7f0ece3d7c15183d71ad62d14a424f31882650bc00b801312f93c8e57190f7154d3bce088803e9dc3142496344ed8bbe13b2757c63f0b9e45fc0888c849c7f03c43974e35aa5248c26fdc8d50b6123b62ab88ec9b43164cac29107273135ae15186ca91db3efc7f7487182ce022a417c56d105b17542c7472f8ada42ba21fc509262d07d615581f483f70ff492c41999de65252092cc791716081c4764049809207ec38c8ac7105a1cbc30f8125161a2c0c36e81990ada1f841d987db0f26031c3dc897f18b620bc55086730f560c6c6878ab515ca4c5c9ef843e905f20b40cc87e10fb6031c91887950ada07ec38c872f009235ac1ab83c52aae2e9c07983552a5218f4320805304fe14149b6823f0081066602481fb0e322b1c127812515f62c0c3308b0d143e278452b86dd15ae117440f87b9130e33b430b82c71a3620dc4178871154207fc81c89cf01a2035c0cc4871824a012457d8b030cc207ec38c8ac7161a2b5c36e882d0f72260440f82c713c2295c30b883710ee346c63188bd049e179419b8d6b04122ad412ccd8b17c107ee0248125161a1cbc416871d09762a2c30f8afb1606198450f8a570dba1eec4c0898712fe26244c58c7916ce316c6398933104e031c0fd857d0ada165c3f0914b0b1e03341d98ae50baa29cc0e4920d1a761974094812303420b7c12c82550d361af48988525205e117a0fdc12500922bec5818b0d15161b74416871d0f7626040638c7d10e22ad48f389cb25461f8458483b3001a07ec2a884f70a3d21c60248125161a1b743dd8ad71ad621c45504d6b995220b2667c31b07822e4419f81ff057202bc17295652425223e11c8b46905b01244168719024a2bec36e8b0f1606198458687b91302031c4c58827130e2d9c127872f13c2295c9de857d199e2ad430c83bb1eca1d1c41b8b4b10a2226c4478aa106364df4484916f1a6302bc06e488f8ada2e9c1e28641111d333e36e8049024a2bec397861f105a1c645638b0d0f7226045878b030cc2202c063897f18b6261c5b38c7d143e278452b8ccf15420f2c3a38d6b15ca34c468791530022158c8314d6b8e822c2431e864126da0c443b582a919eb1e8487c873a999f1b7457d8b0d0f7219849de856d130e2d9c1e293e72b223d6c4bb4b998ea62db247ecdfb1e45223e48a953912ed20b6092871d097601245458b0f0e5e187c57d8b030cc22c344f08a570dba20b4a1289311302261c63e8b67018e1d1c85d856d0a4629cc75985d515420f2c1028345019a1642291c1c90c3219745a589050a961494291487195f62a2c1028b030cc2260418c817890cf1754943478b89063252397c049024a2bec581866110ce1e2c55a83b3161a1b743978aa106361eec8b78981019a31f40638ec924622ad455086dd0f76260463e8d21143e278452b88ed15ad1cbe02488670f160ecc58686dd018e1cbc91880f314e61ee40e4898b104e46b4216472f90ce1cbc0068049024a2bec58186610f16031c3ed87930a3e13dc1f183e125b64d1c9518b09066e2ad41d98b0d0dba2b5c0fd871d158e291422e881f21c607dc2b994550c02178c0a391e3019a273c3d593f283f71b7456b87b91316209c4c38b6713022fb457d8661143e278452b871915161d0c9d086172092346c41b8851111e4f940fd90390b0e24241948a0d01b621c40e48493228610b2447c45b0afe24241948327168d1e2e433872f00920494581878b0e5e219c1ef83dd25b601245ae8977262e031c1ed81250ada33c424f85fd0fb60e7c1cc81650e3a14043c3879528724db23c5d31707be0f7496d8b5d12ee42941ed878a90cf1f84397478b95421b7457d8b09161a1eec4c0874318fa198450f89e114ae2b5c30b8d1b106e1e2c38c8ac708ba207c87181ff2072273c2b980d10bfa2d1c27b94268f172a8457d8a1f13c22a2ca36820508b6161484c8341063e2052397c049024a2bec5868b03161e1e2c3a08b0910ce4fc447e83e70ada07642fe80c7268e505c91883c50e9e1ccc397835712ee3ea40fa4867961e1d0458493bd2b162d74678959512ed1e2e41688cf117e0124587812515f62c344f08a570dba219c55a83bb0e823d943a388fd0afa33c40a386191a3620dc5a5888f10a2226c3c58aa117320c6c8b7937d21ae0b923c5c56d0bfa142467881d9018e505c3c5873324620f146ab944912ed23f6092804915f62c3c4168ab50e8e0eec45f8b030cc22c3450f89e114ae1b742f28ad70c36346c41b8c6310ee23f438e8ac7049e117440f87b9130225fc5f68be1219208225f0c005064e0754ab34a5987260fd40a948fd8e322a2c7bf942490cf04940248b0f1eca2d740ec8977055650a2416c04929822c323c4c331075d15a617787a0897f1a6c5f38dde85c70be41d542c38636235a0bccc7918fa411c4844049824a1b740bc87190ad2367c0248aff15862c143a882e30586187c77f8999133a217c6d98933286e334c57080c70c3e15b42c792310b96033453781c90cba12fc094443f8ada031c3f08ca90b1e48c41ef85cb01ee10166d08ee085870b0c171856d0ad201245828aff02f21c6409286dd19e217f40a390ef0fc20ecc21f8ab1260e101221fccf12462) (ReplayFast.packedGroup 6 0x49e4ac582b51ebe0a8c39c873b1c02197c28783ef082636643dc90dd089217dc9ae801304ae261c4bf898b17fe0f2c4b8890d16ce2cec4138cd3242210ac17588129a2309ec2b6826d00921b743e08e3513024cf463e8d15005e1914a9c896f126e24d44bd83cb1d01245e66786430aa51f8e036806f09d909ee0248d7f00921d9c13d89170fc61c6466786430c8a54e4017948500260c443d08cf50aa60a747704ccf8ece1fe213dc9170fc61c6413680490dba20143dc898112fe262463e8c5b12663b5413d80210c3e191431f8fcd2a7255ec8a993b3006e22240179485014e2d14aba93ed0e8e18545488b9126f644525a2cb011ae62b52017c6830a2200ba13dc6dd04da1f8c38c80490f72260463e8bed122e20141f38793018e1d9c3fa93df03b209eca9c86851ebe507c0d5957f0c02063c81a8555019a3abc56a8a911bb62a9213dc0490fea1b7413687e30e32245c402879503b21e4c06393df0f72260476a898b104e31f463c83e72052407ca428091288e371417c84b30c02197c78c815d1ec601c40e58bcf05ae176c0fb827b027a55d45a28af917162b525a2cb911e89245e0248d7f0fc61c6402487670dba245c3dc897f18b61fec3b38411082654e47a449178ece245c5a28e631fde057c86482a90042190c3228d1521312d1620884130fea54e4ac58911290925963d781671cf61b2a48bc7671ebe0a8c5a287390e76143c6b584110826527a448d32d159d1f8e0248d7f04da1b743e0898118fa1f8c4bf8b3b00921d9c44887fb07de55d4acb8f9d1ff64cb2448c6dd009209b438e87e30f82260481780c72ab601c49b088bd0ece1e5444894852a721a14322873900420a2c1f794f1206a55d41dd838c912305b43e0897f1676261c5b3898118fa1f94053857b02ba2cdc30286010c3e191431f87f5002655ec44887350f6a0c5c82394f091231f044c0957b122e0b644c489331f9a261c5b38c7d18f21c7c2f287390606197c11595752b2e540c35e86bf0a561d8c24a896510d222444088327199e2be456a8d111511333eaba88bd18fa4fb448492fb0e8e333c5485047aaea4fb4acb866125f6281453d47e38e3a031c0249047100a556c3f1504784da1b743e0898118fa40bc02487671fde057c85790470c86421402490af208e345432286430ece42b43fa83b321920aa400b90dd177e3a0449b50c98e721ec41d850afaa72104c3c250ad80921d9c82386430c8a34543fa8f250552426600b949ca10b2dc43fd5047809200845b8850f28ca181a817c0491afe012471a87671ebe08941f3902f2a021fe43fd864529a65282817c0491c6a0f9c3b38f5f044a4d0414e901f0c8619146cc801729d1407e0ec8021290a4a745d54e3580921d9c7af82a3168a1ce439d850f1ad60fbc2088413296d35ae51e802084db09b40638d6b28ce1c64063856d0092407c03785091fde38d280fc56d0ece01c41308ba70c7e505a6b5c26d0e3a55bc6b58fa9a82601c26b5c04904da1c7406388bb131224cc4c38b672ade1d9c36e82b51ebe35ac759956f097615b46bf87670b2e0f14a0b95290c3e14447e6896912f623244ae89370cc2148a6b5cf5f1d66444c93e82a31ad60fbc2088413168a38145df914b0f76257400f8969020e08d47bfc97f16760dc27a4c41313561fe4a80861f29a22fee009935d089225f46b98970935718fc3fc44ed9dc201c213bc579135509b60248d7f0ece1b745fd827700da01ac9b0826d04521ce47bf871909661ee44bf898b18b6209c27685e31e920fac196820f2a721914a0f86010aaa00841f78fa915aa2a9487b8a629f531ee44c0957b1316209c4c38b6717da3abc066835f07663b54abb848f29de3254330893f001e40ba757c5871daa1174a7743eba90a03a41f544ed80d64d846bf80ef07d60cb4a5f43eb80d60ab4aa89485288e0cbc30080cb0c3e18fc07e957b20e616b48ad8ace84db2fec13b806b26c201246bf87670f5e1ec43428b3707d61c64a4280e902ba180430280cb0c8a18fc39a8013062233d43fa830304da407c08d43eb87d65214074954287d701ac111871d00921b740778eaf06be52140c387b90c02032c4c0898712fe187c07e8b671676316c8fa90730b522b345678a7b0f56281213bcbfb018e012413b80710a124f7c3c992c684ef1b740248d7f07d61ee44bf8c5b16762fec3b38f5f1f52197c3d7868309da2cdca42871904320c4c4eb85e31e92411c010861f0c8a004c14e830304565224a6f957b0c2a0c8413b5047a90a0ad41f7902900260b64a6983b3205e4834531502f8f7226246398ea712fe316c4c38b6719da55dc76a957b2af2540c5dc8cd31ae6068c29690169f531d9c7af8d7f205d13b638e805100921d9c7af86dd1afe2fec06387af0f621a0c27683ef290a1eec1c1897f13d22cec62d80bd0c02187c31f94891f52523a276c04900421fec7788f6b0f2613b2814c64525390fae5fd80491afe3dfc814957f00e20fac3d787b10a1254a4a3750299afe1d9c7af8219203e08a439c87372a6a0b3c814501f86ea1a0c9c680e529093dfe5fd901f159a2b3c5528a7b1efe203280fcbfb203d40be11487390e6e54d416782cd20531444a42857b299a004c3228600a03f01246bf8ffb8c2a53c27d4c61522212fee0248d7f0ece0cac7d4806d00d6057c88992af24ba))) (q (q (ReplayFast.packedGroup 6 0x2d8c77886010bfa10441d285f70a024aba13fc0490ada09fc5d344218e3a01240928787100a1e5412b8d9f0dba1084a71827f215e53ba13fcb5d0ae62d8c77886010bfa10441d18a451cf617dc3da85bd022e3814098812f03d207bc13f44218092201436e81250f7625fc59d898716ce2d7412b8d9f0ada33c42fe8165148a41c421090af139a290c5058af3157a2be456d8a9719a6495c30c902ea15f3fbc3dd44218e3a093c4028d9f0fca1b7457a8afd160e2a6c52589d515820f2c3dc8987131633b45b388270e8e2b7c30c9315091e346c5a586bf12c6226c17591db0ec649d421050719cf641c42de50ad8eaa20fa842c0cd208f407c814874115b635dc534502995c635dc538501fa0522b7a7f7c97f1676261c5b389810e8227745298b01158a2a7c5719315091e0c6492b87530d7e24242b08563165d34e657e8b071536292c50989d526de484411d8d38935715cc4d58c852a0200843ba94b29e932bcc5668d7315b53abe3a7877508920054009801726ba25c498a8936824b01246bf8124968715cc31f89ab2a0200843ba8b430bed0ac6190838e824b095c0928d9f00921b7415887b9130e25fc5b38c5b29ce2c1c757957b203e0d82757c5730c7e26ac01095010eea2d0c6cc42b18562407c12b8d9f05621b74024812521322b8c3dc8981018e262c413898716ce2c1c5598b0114a6286c4ee856d158a123c66986bf0ea61d546978ba7153d34be63e831b076a3ccc48480111a5d0ac645d8eaf09760ac430f8049024a42642b682571b3e1b744c3898916ce24cc7a488671f9a421436e90469d5f0ac430f8049024a42642b682571e92138e0638ba685630124092909904ae3fbc45d87190ada26044c3897f13122d9c59d8c730562219c2718af329462a02271d0990ada33c436e80c70b2e0334a2881b10ffe1d3c9a2874120510ac645e8c7d0ada3abc27182b09fdf15b436e87b9130231f445e85fd21de2e9c7f750998ada18fc4d5950100421dd45a194bb0b8e17da5a1c63f036a06c473d8606824b095c6cf80490dba2014092861f0c7e2d0c3dc897f1312316c49994e72af63f344ee8a1b16022be45598b0715aa155c30b88d70b4a0c9c1948495102a1d0c41b4b438092049431f8257100a031c6cf88bb130242645838b43203e100a5a1cae315662be45298a1b13ba31f454f831b076a34843a18909067e07fc2b0856302fe2d0a84cc56d0092049431f861f04ae20140638d9f0dba3d245d384bb1d661ee44c3898916ce24cc7e69047210b27345798af514d21d1429150479f9a1d0480ecafd13aa29b43a385229e93367c36e8f490e321f044c0897f18fa316c82389cd1486282c5408aab15b62a5c80e83b51a42186418d833f03f2346c48490d91ae9411e63e8c7927fe50641dd87410d323a3c54d4f498f7226044c3897f1312262c63e8b6718b624cc4138fcd26ae3d244e68a0b15e62aac56d8a9715ea3ccc30c915f205f1d145a587530eaa2caa7a4c7410e8e2bf454d8a1313aa2abc56f8d0f1a4244548a98f48824b095c02488051b3e40bc45d897f29ce2acc56a81252af635f62ab8d7c86c32c0456a855717622be45298a1b13ba2b14a79848f19a611743a1862b0d7e0bacaa38b4c824b095c0248805205e22ec4c094e718f204946cf85730c0217f40108e7b03620304a288fd5203e2b5457c86dd0e3a2b145228b8b0b7a07dc2f1837506c140be0928049100a031c12b856d28ce33c445d85fd2462163c7b1897f131203340798e7b167631cc2f0871929e247d4a0d90290e822bcc9178a80a05335dc536501f8e3253c2092c049100a031c12b8d9f0dba22ec4c08c7d117a3fbca7389dd1436294c57c8ab3153e2b544e5812515121c645624fef8ada3abc7afcab3153e3c661da831b0ce53abe67881472462033481a87d91cca54ea73dcc8510e534461459326977f398c04444e989d2163a276c013259a4374a278bbe84f715b4136c60128a2165a12bc26d00921d9c36e825713561f6c13d8d110e3200bc3fc861f0c8a3454a9c87b912e224344b78033126e232400f897b130225fc1e5831918fa316c19e916f1d92454c0ff817f21b22d0a13dc04904da09ec12b8e7b005e1914a9c86430c3e1f8c3b389ab018e3c6438c952f2a7208941f3802f0ada02247af8eaf09d93d7e1f3876729a61fea78cc6dd0e3a154c3dc87a1130225fc4c4831118fa316c4998d991f9a3d7a73dc049199e095e13d80c704da01243b386dd100a1e4c12b83e71cf61c7478c861f0c86191431f87f52a721ee44c0897f131231f462d89331f9a00bc9ef8e811ebe3662740c0891d0201c407592309d031e54740829d26413d7e00992cd21ba11249ae8971006624dc4648b9122a6343c3a391151e9307fc2b18b469e33095c3c9827b0ada031c024876703b218049ef8e349cf70124402826d04ae0f9c13d80c70e3239ec32186452a720894017952f1dc355bc2b680891d0201c4757c15d01d616440c785d503993a0614e93409cf709ecab782570ada031c024876703b2180471ad41f28a248c212bc049100a09ec13686dd1a22093c38c82570c3e191431f95390f7226044c3897f131231f45b38c5b12663f3468a802f12e225bc4ae8033126e232400f897b091e343c1e583190e8e19848a986bf0ac60cf40e9906284af20142b68767267e) (ReplayFast.packedGroup 6 0x4f7c21085850c8a1fd4750953912f2168454389cb078a2a722d0c793018e4f7c2b68719174e0f9c7404585805e031c3b384e39c6a33c2210c63f1de233c4a0b83ef277d100e4bf8b3b130e2d9c4c08235064227f21b0c7530d7e0c8448485610ac62db4597862b1db10c363a08d9884ff15842b1888e84af125496a4233948e55e451941258092049413f8361195208cc29182571b3e1b743dc898712fe26245b38c5b12660c3438c8403084253bc30f87411f9a4c344ee8a1b16022b54544855720e6185c9d087431762042c5a6442188060c3438c8233009209fc1b08337024a095c6cf8d7f084253ba232c61515f1108602486dd0a460e143a087b91316209c4bf8c5b130e2d9c98689dd1436294c5808ad51512155c9d087431b7a2ec43a787ff07de477c83744038466012412b8464861b08cc36e804904fe1ee44bf898716ce148c12b8d9f17721b7412b804904fe148c11987b9130e33b44bf8c5b061a2d9c6cf8d7f20e108ce024827f0fb60d8429182571b3e1b7411984e30c3e108438c87b91302261c4bf898916ce2cec62d89331f9a100c4e68af315022b6c11a93a10d7e16844b985a906460c942c244e38466012413f87db06c2148c12b8d9f0dba138c38c87b9080626044c3897f139a290c5798a8115b62d9c59d93a1046a36f435f874f0b421ffc4b983ef06460c941b885858216350a201c6dd0f72262463980c71d6648c43a0840289c715b4a7e8ba6884315b42714403819a40a2119c04904fe1f6c1b0852304ae367c36e8af515fa292c50989d515be2c1c3dc898713122d9c6398933018e100c25d87191d662a1480e8a6d0e8e18ac31381c90c3248c45a580cd1656048c11985a30d7d0d86024827f0a46095c36e842106c2187c4f187190b0923f600a8017126d16162c28d7f11f9279e3a18b4a8b0b1ee44c489331f9a260463e8bed18f22bd457e8a9b142627545688a8515be08142c290e693c71b74024827f08420d8430f852304ae35fc500436184fe0d8438c89ab0842012429182570dba119447ed4e511fa2be24d5cd7f009123f63e0898118fa2fb4a7289e713ba286c5298ad5153e2b8c2c28a8888cb35fca714361809235fc1b0430d95ea2bf45688ac115be0c34247865525650d8636e84210f7225fc62d898716ce012413f852304ae367c232957b06c21084a7245238c7e26ac5a144218092108430f86dd13c61c643e0897f18b62cec4c38b67130212ec13f90990fb615f412b8523140a2be2291c6dd04ae012413f87db13c61c6484c857d0f8226044bf8c5b0976108430f88fd131224cc4c38b670ada367c9b18741139a290c3a280c70a4620b453444218dba278c38c87c1130e2d9c024827f21321f6c09282571b3e10843a790b921923edc57949e3809209fc84c87db04ae367c36e87b9131224cc4f1861f1f9a2d1484287b9131224cc30f8fcd12fe316c4c38b67130231f49b195030e82273455e8adb152e454c2478d0f07961afc2b187450022418a5a2cd450f71278e36e804904fe1f6c84c82571b3e11944f190af15f1278e2b68741152e0f2c06388bb863219ca232c7b91316209c4bf8b3b130e2d9c57a8afd160e2b0456f93150e9e1d1c3ff83ef1a8a189c69c427f824a0e1412b8d9f00921b74402827f0c3e18fc45d833708ca1ee44c3897f1312262c5b38c5b1266209c7e689e30e32538c5a289dd14362c0457c8ad515c62a2430b855720e64e845d88743169656248374b458e8253ba4f1c6dd1401119619580490fea18fc3228643018e1e4c2b687b529d6114c00b8ba70a3e1c647d4927d0536119245dc04904fe18fc30f880504ae1b7445d87b9130226245f68c7d12663f34500871929c653944ee8a1b15f22b5454f8ae31512279c2c2c58513c528063dc897f18b63b54abd8f491e262d1245dc04904fe18fc30f880504ae367c36e857d117626044c3897f16ce2cec62d8fef09761c645008a05940a23f663c8d9f15ea2c1c54d8a4b13aa2a1456f93ff0e8e081489888fc9fdf2624499897f18b6261c5b38d9f0dba3f346a2908526c63fbc4e68abd15b6334c24791531db21d4cad14fef8dba3fba842c97f18b62cec4c38b6713ba2c045628a9f15c653cc8af848f24ae454c2b187531bdd35164c489331f9a25fc62d898716ce367c57a8afd160e284c4ea8ac115be123c3a391531a1e1afc2b193aa90ff006c28a427f809220143c3812504ae367c13f90d3210a22ec86b94e329de01244c38b67186a260438c88050dba1d044ee8a1b14a62c0456a8ae3151208d435f887f092a4bec6a28617106d435e2b98b631de232142088e85094a2d7496e50858e321e1c06388050ada22ec7598989070631cc4f690d7210a48c286bcb63022e3212869c27f0e3201240928787100a095c36e842129de012412b8125100a1e1c13f87190dba434c86490b8a1a715cc5b18ef116e2129420292dc884342e43e0897f1676261c5b389811b3e10848648a0195e62a0456d8a9706322802864c7c112fe2cec4c38b67130228163a08b01153e2b8c5448319140942e65838a9b1cf70f2c3e444218ada3bc49558b7084ff01240928787100a031c3ca82571b3e1b7438e842104fe22ec85c898712fe2d9c62d8e7b29c62ee4838d57b0e820d825dccc5b15e62af45668adb091e155c5dc902f8d7e0d9c46b4e7b8ae6)) (q (ReplayFast.packedGroup 6 0x9d602487170e121c5413a8ab3158a3a4c8318ae3091e2be43308fef151135ae6b58ae29d2709d4024870915f2198438a8d611ed109d6064804919ca1c5438b80550e1209d48318e9315564f4c03d8f8728ed3a4e38b87090e2a19847498aa714ee2a8c24786291eee336a749c05500f63e1c84c8e9319c250ec530509994fa299487d8ea598d248ba749c407091e3a9452d83211d254216314943a9f0f03cc1bc85d71f0d41c66db8370a0c71724770501d94fa2a4c18d8db09d4b123c33083ea98eb078c020427580921c5463a8ea52aea198438b8275203a55342ab8d44a03b0fdcaa68cd9891e33627f7ccfb1eef36d49604f17a2ca29f2752c0490e2a35862b98ea51ac13b862b98ee09ac315cca4b860098eb012438493ec819301243848d7d0092358438b86dd01925682082d51d0ea252b2064cd6100921c247b286dd00921c5438487171ac23fbc064856d1b3e3ddc63a901d155e2b7c3148e6900f63c5c56f8629091e2a145258a1313aa29b43a38e090c32323c68d899919aa36cc2d69523020a20fa80ec6dd00921c2438b8d610e8203227bbd33709061d047bb8ac09fdf01243848d610e2e1b749f394c300921c24a734fa9876a36c27bbcaaf07d62a127a4c01b022d3c4e2038aa49dc316f4752ca450bf93a06572875115bd39f69548aa09c6b2b043a88ac69c4f4fbc57d4dc795a21d4456b4d618092201c3fe80c7111e35826b5cab3158a22445444d618092201c3fc85230e2e1c2438a86dd0e9e35846be8d9f1ad60c84a0e4d7d95fa4d8c5804d6b9ad6155c6a294049ad7236c3d68b671172334c8744d45956e224453d4d398026005c7c54d1596e6366a667c3f11bfd2d5608480d116a9330e44982b897f72b7c5ac8a6c97272a9c6bb8a5e93eb437469092cc935710ac21682db03262e4a060c0c10c01245e36394d701111e5e3dc80fb12fd16763be8f4c837b0c8496541258a12507a07dcab315aa35f457140498092049406380fb037a35fc2ce8ea1082226ac3cb459d809204940de8d7f01f6167466786770ece245a2cec12501f601242ce81bc922f49e4ac587391b360aac5dc459d9afe167448b41bd809235fc09280fb15fe01240de80c7161653743858ac30c7e2b842478ab10e1a2a1c4fa8b050cd20faa0dec0fb156204943858ac30e1a2a1c57f8049037a20142d08523160a2b843348890837b06f407d95b0968b48bc57f41bd809235fc07d8aff0092049406381bd160a19a4558870b15861c345438bfb0a462d125fdc0fb00922bfc09280c7037a2c143348ab10e162b0c3868a87168a03ec5588b0b00920eec3c38aff024a031c0de8b050cd21c3454386dd1de20fbc190922f116222d445e8b67071a1c946de4b4595c2224624783eba45e2da496041bd8ada1c2c33b876714021aac3ff8ef1174e4b7a07dc12500921b741f58d7f1122187c32186450c7e06f43dc897f18b603ec38589ab1b8e005c5fd41bd809219143218d7f0e161c3406389f501f72d140de80490e161c3436e867b1d6e03ea5a2c0491afe031c3fa87978f2e06f2448c12507d62244024870b0e1a1b745a28cc3199f0124385870d018e1b740de86790cf61e5c5dc841101f7004c07d4cc38dba0124092870d0e160fac4488b45122f245c0de4b458cee1d9c93c958b0e7217d41558b4517724d7400984490f7224340198971126a23244be848f046a261c4bf855724722d9c59d8c5b1a1e068c96086c10f5219b48a78f370a5a210a5dccb5d010d2d162b98b630bed22460248d7f00922244385870d018e1b740de867b0f2e245c5ae8411082603ea48bc6790cf65352448c6770ece1ce4151933e8beb19dc11443eb809235fc0248891024a1c2c31f861f0e1a031c36e83eb0bea330c3f1c6770ece1f8c48b95328beb18fc4fa8bb90c7e15b45d387b90ada17d24fac56d0c7e19dc3b38b450e710fae0248891024a1c2c31f861f0e1a031c36e878707d62ee44fa8cc38f72389c4c3897f16ce316c76a957b27d219a473e4bb996022c1c5448ac52b1a2b8a4fac1250ada1b7402480c70e1a1c2c448863f0f722e9c2fac97f167640d43ec86732b362a321f5c63f0c8a190c33b87390e6e1b1c28885f5168a1ee4a42897f0026316c14e957f07d627d25a2cba713e922460248d7f0092224401042b1955a0eec1584b43954a4cb47ce4a05a1ba0f049664a018ece1082448c1250e1a53c436e81250e1a278c3dc897f16760fbcaba832106d6185444849fd8c2a2a424f1c0c7111f33c491881b128a1108633b8dc50e7228e43554125809235fc09280490842223c75093fb13570aa43ba8411066a35ac39d49159d421dd468a94b4911f01240108049024a108420884131b362c2c57b8f770b3b08a43d7850f2b161672210c9ab084116864028cce89c7158c3158b2e8843049458594dd024a2c2c57b8741024a012458287670842333c27187fa8b0b0eec274c8bd1985138e09280491d420be417986430ece15b40638ea509d233d2210c049024a2c143b3856d15fe2bdc33086dd018e10844a384e30c8a18fc3fa8ea12a72161438e85a1122a1e4e1e280888b431914a9c80c707ce08940178ee08b0b2b843ca86dd0e322b0c2478c9504560c0c14e93610b41138e0928b050092031c3c98767005e4f7c2714421818e1e4c3b38ab116160eec63e88bd005e) (q (ReplayFast.packedGroup 6 0x483c6a453b393b2285c57f8ad315c22a7458695070aae0c6c1da83f719b626644cb8cd511be22f440c866b0cda524430b90f1217e3ee2963c7550476502a914c6291dfd46ee05582e4a2874abc56a50af8c2a2a7a84ac61514e1412e547912514c13d461fb8b352096369a780cf01001937fe3d285370aa503066a780c096ab46ec5a88d0524520ed46ff8a6514462d5416188df1196228c45f91df208a42546d34f0d98c6054a682cf0d15911f4e5b486c081833d448a187c70182017c68287d30192201c96393c91ea2450c40390af01814b1e0ec93dea28734143e980c90f9617347a880c106ee4b2c439914316022b14ad086e91511450e06480c11ea234143e58873215f0ddc1bc914327d139be53991ad15163a9487b40c19ea203043e388071cdd030606487d30182459468287cb0ba221cc9de92c7156642bc56a52c7a77a39dc30a8aa52766298a439c7f90ffa54043ba8872818334142b987d3019217342df85bd094a12842fe93db01823a6ca2b86a29cdf39bc5598ad5153e2c3ca0a94f9258d4f7e2b985bf27b719dc3da86a50186079c8bf4e6f9a0a15cc2df80fd277a185455289c1146e27fc5488f131cdd4f265598b0f28e22cd44cc88b3160244ac9dfd22f15114ece56883bb07ee4eae0e48dfaa6f735ec1434f519a0a1f4c7a88d609aeb158c6ba52db842e3262967c425151145969bd903aa25708741bb8c99049b0a2414283110499415e8008ddea07719dc35186a52926415a3eac37b0fa934168958ab316022b5457185571a0a2c3c9ea94f919b626644598cd50b4a125424b8a53143627741908e169a0b1f4c8958d0516fa1dd43b992d51b3134168958ad515c6155c5808a1b13ba2acc2f28a9f0636341458793d529f2336c4cc899719aa237c45e861700c219ac3368da7016240ea682c7d3019244ac5808ab3153e0ed46728b7d100e2c1c3ba87730ffa19a46cc80fb0362228c747860103ee3412895d16527d104165648ad7156e0eec1fb810519b2265c3d588bd0c320f0c89552cb8cee1a8c3529493043e085c9675165a5b64b2c8b253a787762b2456b8a9107ee18648958c8f057a265c45e9212a2cb45945539405156a2a8c9cec3fd19b1459630a9164a6f719dc35186a52926086c10892cea2cb2b2456b8ab707e233642aa9164a68f19dc9a349679d12201c4b353638cee3022965d2db0fa64b2c0648b7d100e1dd43b987fd0f9a10541bd81b10c021ebc2bd85792046021c3528215062a1e929a3c6a50d46524c99dd54114721cf296dc0c925b6185499d85d91fc14cee9578aa4a5b755d496d80c900f64ce42ec8ca2a2cb459456453398c2a40165648ad71522298c1fb9125200a323a03ec37900f94c9ea068800a643063c0d581cca5bf1ed40f386a4a5bb0dec03e52af87e24aba96dc0c91d121764965c8070ffa1f4c06487cd16fa1dd420a81b125964b5640387fd01923ae43d7857b0af233bc04352cb86fa18043d7857b0af23af404352af9592298c953d0f7226331a40a14fe186f21f42737c321254d333e45983211db6237c1c690f1149a08ec1b94cad8cc222c445a88b312122d9c4cc85610ac6557c64a8e6f165d236e5598a9f199e2b523e9ccad100e1ff4a808b7d0eea0324744887307de33946cf913115662c0456a8af915c6155c19088db0f5a2d9c45c8fe116b248bc3e95225864246cc9175131995a3394a7348738ae617342fb81b1036a21cc30348ed961e2b8c9ea88ec995b4fa48989225195a2acc56a8af9161e53e49578a9f282a4b1e6ff837b14e14abe3308ab30ae60ddc54486e3245e08d445a8b670c021afc2419496995b44c42b99225255e18546568ad6a55f15cc1bc8d610c02173451a85bea263489489893e8a4db237c92c5131a2624abc30a926ca55f0ddc1bc9143aaea18548a152a7ab4a4962951c0d71feb3fd492c4cad954a270451b89ff159a2a4418d83f70c02051c65688bd0e8e265ca5e8cda9f7f155c66d8fbf132d49b685d8aa5159a2b24548831b07760fdc3308c8f1332265c46f88bd0aaa423a912d3e924da489293cc2d500e149b606487d10b9a3582912d22522632acc8988ad49fb33f6466d522581921794aba93ed0c2a18641dd874722561f428b2c601028e414a895c9c1146e346c6318ad72af618a466d8997117a266466a83f722561764842512baaf63b54aa9848f0f5644ac2d650538c2a2b5c1f8832119be0eec8294fe18cc2117437093151fc24e9a8afc0bd030a03e28adc5d11945453e58794f92919450e56a8ad707e2298c5a18c6921f5348e6918a70a263277450d8a5315f22c3c57193d50cc253e488ec3211b91421656a8ad7159242145315111954a2b3456486611a8944263748a80819301246a780c8a1c7155c66c498f931e484286bc1ff1355434e0098936a1930bf4126506397ba418a85ccab315aa2c3c857ca71153e4266a7c8dfe8c9f19ec3275063aa7e2bea7f7c21724d9027e196809e9eef11745634f6985a20b4c1af4e93a23a36f247ed33b133109d600988fc8193012438a87090e2e01540648ce504ea2ab45418b031d26418c9e8807b1f0e336c2038321133222cc8ff4e93a7d209d6064804919ca1c5438b80550e121b7413a8ac7156a3a4c8318ae5091e479c5728a8b1f0e359c190823514e6253c08392249d2701240648ce5277a) (ReplayFast.packedGroup 6 0xf2c4ff8a3713820c6466f83fd1ef22e1c30c89990ac2158c4538fdea0a742bc5484dc995f22c043308dc9161d3f6e3f4874f1cc53de618c83fd24d9344e3418d129a731edc082840f100e540469c86451ef236640098015288134e6403840f0ffa104c69c8d989b932b8c5808ad513ba286c52993d507fa0c646e44fb99b3218548884f8f82ca1802755c5110556021a69cc807081e1ff4672942f082634e248dc10b02122cb20efc711181104160828ab103be2b84586950715fe2b4c2ab8fdb19b626644598cd50b4a12541fb8aff149e276475548fd843a4b6c12641df820a077c6bf8b0a84fb07240a18d5b13a5077ea6e8105a8ee1f8c13e81df0182187c48d8f8f1a9e0414abd87a90f4e4f8c30a89dd14a6286c5878cdb1fb623f27c7ca911e0f353c857491b8cd2030430f86430c8a351c48d8f05900e3b04334865f1e0a3c1c56f948726b93c1e403870919261e9c32f8f07290e35145364f079a8a486a782c6610f52197c6cf8af91502375c3b3922f0b0a22c248dc65f1536521c86e427d8182187c13e8acf15ba2ab42ab891b1fb22c0a48dcacf0c2a351c580427d8fc6077c13e891a9d570c849d84d6b9b6e336a6a2c8231b46050a448c82114c909f606088911a9e09f48574b5584d21e7a13ec61f16aa09f4691c37919eb1c54783427da7c609f45718b0f21c62b1213ed54d064209f25aac61515c6348c58748919a9e201c06086450c86187c8578ec116aa33d44038ec112ce1c2456d8a8111222af267ac0c10e2a190c32288070fca187c67a8f951f1e004c00a83f1121a00cc464911d26b933d69b58eaa96ab201c5aa8d6b1e0a1d9c3fd8415199f0bcc17c8cf496ab201c38a8b550ece3aac3fd4b559e0a2b8c4ee8a5314360c84a2c491b83be2a445aa8d4f020b03042f28ccf159a1c240828677259617d435186a50ca611cc2348217043e42140db81ad010e01c41bc85d901c604fa082cad515ae187c66d899911664abc1bc922f14f63c3c082891a999f2b5456b80c10c3e2b2466d8997117a26644e08a370bca1d1c30c883b1a36225c63183bb11662b5c1fb89ff1382414c1908ccf21e20e346ba81db06e52d565aa8d4715a92d5656488071d824abc9d38d4483bf077c5588ad3066e17949d98d7f2a1520c6418921691c3560c4cc427d8aae23844848901132e35cc13e48a5820e2982220c67720ad09f666d8ac683bf509c30f85e516aa1e9c3d4827d141e2b3c4e88add155a22941da8d47160655ac66d86171332265c66a88bd103216941c7838d088242fc87881df1f7122969f4827d84fa1f8e6a7957484fb09f433486610f4e353c19b87e300f61c5c4528f0f29de4594802c615160d229619b9339229d1f8e5528ac915ae01ec80283f71e1e336455b427da9161914321861f1a8e55d440386690cc2197c13e87e30eea3e5417990810cbe37146cf47e3900e004c00b801512ea1f8c49b427da91a09f44528ae284fb0eeca43827c914b2294538548d8c2a3662a45c6450c86197ca039111290f37147ca4b5596aa51de567946d8c2a353c58054699f962472a31c82314e54446009801722213e5640387750ff53c3e2ec804f0e363e5432981b7035a3c3aa30c013002e00544b8545987e23722452c3b51149513e1bd8eeaa22300544be4fdf9bbe0cfc0ff8fde96ab509c8888b551a9e2aca7dfc6771b892d56a13944f2222187c5aa8d4f15c63efc5874b55a84e4444a278b55274e516280ecab9076a4072a2cc61f22220c6ca278d4715c651645624b55900e1914321946106360ed45aa935d14ca4e0c1f7907696ab155c2f2831b066e0b0c4658f3307e22d52a30c31b14e236641da90770eea3772a2ac2d30f41513e8888d4f15a951266da8cdaa74f1c542ec8e88a2231f5caba91110c2a0c6c30f85e515ae28dc56489c119b60fdc30c8999132e237c45e85550ac650441e181471a361814631853b02a606443295111a74e191430a9110a887155cabd5111900e1d9c3fd92af082a0bcc88887e3a0fa1f8a888c79d0e2e1c5488853a7866e510c03d933906f618543eb94e7066e01ec2f293a71235510e40394e70c2a1c243e68ac9255e41f41bd8d44a873158424a8e96a86f21b487843f587ea369aa14c2c71bbd509e0608ad30c2a030419b8b0b0bca03045588d7f2765333e2038ccea5470f2c95148358eb220d2a0fc56d283d27e637289f8a84b013ca9b5275813249d25cfc6f1173d4c563709314a7630db40858109276128563718a149a5f00e4697506faad241ba483cfcd120d37ae3708deaa83f53b42c744038dce100a418c039106148b604d922ca1bf1ea486f54198cee54caa01c68928052236371888ca4f7087493d4fdb892e3f6a902c02724094eee19593baa4eb008c93a540f8d02503a362ce850d894b9e11a92e6a82f1b7c84d41958dd206520e0d4650381504e3719522a53b06e494e53a18cd24e8296bc01d25ad4bce37f92f29adf0c646b741998f6606625dfc77f177d4ffe2bc9468a7e70c6ca3053ef83725342997c32d265d4bfe2b892fea56319d495853898b364e22042c57101094fae2b68604a7c70e149f153e58a7e510a9a8c32d26a14af604892bc9c2319d4708536b8fee4daa859c44721654f7e1fa81c324114f6e04c809b0865212e480884b0b4a189c27f53c987fe1d743f7520f8cc2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x16f42df844d234f28d4303511d85521b2c93e85090e75415e2e68db98e361f2a239d3170a124a5213fcdb90fd504e609c827e84af549c66d413988e604e46a793791a9e11cc09c87b7020a095c20788072a024ecc64f4f31802a520a787cb0f28e23bb2783c8071d81095e2398d4f027235f46a7813908e6119430a855713ba2c3c9ea8a5314362c1c66f8ff10e8626644cb8cd50b4a185c12b4e1d864a205261cc357075d04e63db810502720cac6a78e1518722efc4038ce51a265404322949e9c2b0cac34282ab066a1ce43b4801502ca0ebc852927c987304e46a787b7020a0cac70a8c39121e3d743db810502720cac6a78e151872244448781b9147a4a52487c1670f5e259448786069c2b04e43db81050656385470e4eed96022be48de8b0e9da308a40094e1d8f6e041409c832b1a9e30e269cc1c914e530e66898dc90112021c7dc4967977e0054a17911c921f142493e44738f6e041409c832b195211cc3848f31081e201c4b39501121e30e433c867b1772004c69c4bb98c8a2ee269cc67b0cf247da61cc32b0f6a38642bc8edf123201c428a801502be1914301490f900e1c247448d1320761d9c9dc941883eb19dc195821703e911ce3db8105027232a4195890f0e1234e42398c390f5e19e433d8ed102ce38748d4821f07ae4a74a6989109da319ec33c94849c3b0cac5ae81671eda4eec1aa80ca987333bc70c8c391231386610f86a4923349f4038815f277511ce69c8139121e1c243db810519524b6c70c8c390cf21f442ee891908e6154410e926f1ed62d740214e19865649f493f835b043e457c9dd4d398272243c38487b7020a238c96d8d39159e2b5c5688cdf133236cc70c86ad043a01f49968ab7091e31b270cc51b08da4b0a69cc7b7020a04e465494ab0f6e041409c8ca900fa4fa42ab83fd19b23b5261cc6a30a3611b494a948492a315442774919a4fe244e2398eb0921f1edc0828139065619dc384903b066a1a9410b890f222649f4a15841d12862ee2487c4730a1211b494a897d12ee25c44ae85572739238e1bc832b24fa49fc1ad821f01de01c2415c6ab018e1a92359c40f100e54049d9935c827304e413fcd4f2af504e613f946d0f6e041409c8d4f04fe1acc30a874f081e201c5be95010c8a3662359c27f0c2a1edc0828d390272353c3a7827f0aae2a7c58793d50e1251c479f8677207617d419a86a5164e1cdc39c8d9908f22654755857b1f1e3c3c18c8e1d14e111068d482ae82731edc08286b3284e1edc0828d390d66351c220827f1056469c18c8615091e351c2ab8a89084a08d453886c1129a253c3848e89081e201c48088b92a021f346b9836b1b3204c409c861f07de3bb2415cd390d66351c220827f0c2a2b143878807274e0df43e646b384fe244c4cc882a888311043db8105284e110448989990d2e2a82220cd391226266413f87b7020a110441586b3266635c2359c1c901ae155c08389d32596216c59d8c5b0b561acc2d18d02888334e4388827f1226266422084bb11c6177474486971159238e999882b9a9e185441548ad8c2a21266a78b0e88c30f2c82b44418f6e041469c827f122624c44cc844108c21a5c783482b961e4f546e644619a8e4b7476a4441849e155c220846101ae0724471890f12322e3462d8865115a386458888491bee04a4080804d10562d1c336831d0d7a074c6df48e38c2a118461c84571a9e40ec5879229160d118634b8a728883351c2208461124911066a384411232118643289508883351c220894d18e62542220cd470aae2c443448e191ae218540e48c390882294c768846110b60c6408388e316764692783d2dd158d386624a8e18809720ac68d804b0402099a489c27f1e0e4abc489827f1a721edc0828d47284e4ce48d3c6150dba2a2440386e90f9a2b149d3837c9ae3103c40395012766486a489c27f1e0e09fc6b88912a0771c247364d718f6e0414a138d391a8e50a46d9827f234e185438493a7207635c28d3c27f1a8e469aa14c27f1e0e50a4957c91304fd20c618c88311ef1244e6a78913187a335445985570c2a294c58793d5255d50a613f8d390f6e04146a39339284f103c403950121ba4ece322936b88261ff299cd1a72667201ca2751a790be254630a84408de70c64686444194e2035c814427f9a721edc0828acf15223cc456b80691e62353c56a83cb0e12229c13f84411b8d09fe7988ad71a9e2b5434b827f24b629ea13fcd4f15aa3cc456b8619114e1a248d3827f079650a213fc24f1b66335431489ff146e27043db8b4b1076346c4a8895f0de61d242478d0f04fe31b28d3cd4f15aa3cc456b8697132e18644208db3114e18a41e58a3713821a241c285e5285220ec02e889712be23fc3a4866926662d84aaf91a7092a13f2798c40f100e540479891110c8a1ff2896d12d144d4b2e6fb916920e54abe2d28497092a0c641fe93b0a4db217c453917ca2cb104c88e514fa1a6447413a8bbf977e0ccc0b3925ca23b05943c2911ca1a71044a178413002e434a88ec08d0c8a414c5dc50858bb2328e38d8ca2a0a71444a164bbf8efe0aa45df86830a221cfa6c3c643005b00b4287877d170a51946c34f3188223cc269ccd4f1a71372628787691a262e140454d39a0a634e48428dc8a1c70ccc4a191a91bda032a842d0bb2af618545678acd0cc2) (ReplayFast.packedGroup 6 0x704776c6790cf6022a0e0cebd038211a40454ca5866632925d4cba91dda2af277ccadb157a2bccaaa8a80873b0e7457a4eeda2122bca768c2d3075d26de5718ad515f22b1454f8a89136e29c2737c31505960b4c1d44e4b85ea0bbc39c4dc9805610b2439cae316022b149678a70827304e40b28b5d0f0a021a09cc08d011e414a060c139018218fc403852310e61f2a6e3cdc7159d24f64ea8a1314962d3207cc9cd1416290c5a640e3808600fc2e240c181c6030430f8d4f01f224f2637cb0f1ad6120249ed3bd27d2336c4cc88b309021854a1649139cde2ad2240d3bf156503e607c8d4f066e04e407180c10c3e15cc127871717d604541bb85cd00a623f49de8cdb122626646cf893d1b66539c76a8ad516022acc50d947115f230cc2408fd90dc20edc78192049227336c4cf88271226298c56a88211549244e02988fd19b63b544cc893d1eb609340fb861509032c0457c86611b9103e609c80e30182187c6a780f9022a50548f3807b2332392c53b41158e2e456a07cd3bd2172336c4cf88270c2a50a2071c1150e2a04e42e680f90ae6353c3e880e30656017c1bc87b509024b0c25284a118de243e2b9832b0f6a447c0218167121e1904974801301960d54171448186f20cac2e685730c9e19e496593dd0c7a19040b3801305c649f41a9891281c7045409c85cd0e2a1f446a780f906fa12040718c6f9e1e3d9430a950f1599038e6a787150b9a15cc637863d0c82038c6a88f091edd354633d8d5081c715cc19981670222004c06580e305c651ac94a8e9b1d610b8e17183ae9d872c0454f8ec3151131be2df85bd02221284a2b8d511edd120609c81150b9a1c543e880f906fa353c2b99441223e3b4430f84811ede0ccc0b381110f6a1704065865f090603346378b0315162a848ea8afa98df3dd41f7871f18de18543f68a7b24b62a42240c6830a2212043b592649da315cc70585bf27fe3bca637cad51602277454f8a8914a60c6411a9217116231f47d78d3d207904566a78115277917de1d99396822b353c2fb813901f204542b9832b18de1ed26b0c7a50f360bd418a4c6f8cbe318499c861f19b626646d98ed50c2a2b3c5688c6f14f531865808a89158a51c458386e91b7a1a761fe94ae8bef358409c80f9022a15cc1958d4f0d3a447c68985f70c3e18f43208ed118c225dc776936c98c31854531911112fa07241fe8cdb0552267c63086ca9ddb4c0c88e4ed19dda25ec6cc874f2239358609c80f9022a353c2e883790fa21b743848d611e1e4f9c5f186152a1d35861958573223e344c2fb89e901ca4f7208acd4f022a4ef24b2c6790cf625f208ac11501f225945678ad114f62adc54886e929e9259607c8d4f022a18544b24c6f8dd239ca4b2cb0115122b143749332822b353c09c869d01f2045499c861f0c2a29ec7258a90822b2b5457c8ac508ba4f5a07cc13901f2045456b8c6f0b6b2024a554115822a44ac09c871701f217345f5857322b631bc20288092596187c31e8641120e0cc400a823f0f6a0c440f48283008a51dc66d4115a25604e438b80f90b9a2fac25d824f0ae6456c88f8c6f101204542da861f0c82241c7ba83ef0fda1854a3649079ede045c77c45b5a37a2d748bf411595aa2c044ee8a71153e2be45298a1b06320ff49369077126226641d983c70792045430f93c90fde1d6c48341158ae616fc8de917f022a3dd44b28ed105f21b2a07ccd4f277a1c5c6a7912b027215cc6b0832b17d60ddc8ad85b5080a3b2c10c820f123201b407c835b076630cc61cd4e529c530ce5808a71255e2c1a2dac0530ae60cac3da8f5b1a26093461985f70c7a19042da861512fa44440b380cb055230e26e4c6e1171517de1958d130ae63d6c3da890f1b92022404385f6986725ec7ba8167121e30cc32080831b320c441434d61a2561c5c6a781392546456c9f480530e2e04e4a718d610ea2187c31e864128b21fa2951c7171a9e04e48ad92a30e2e353c09c915b290e270451b89ff159a298c55b8ad515220ff4370946d24b21fac8c6875d040e095aa43c1390e2e456c6a7871f0c2a27745388a9f14a60ff418c861720ee0f1c81e511f8662447aa42c2270499520e536874114d144ae6a793bd02721c5c8ad8d4f2256173462c92cb0c3e18f43208cdb0e2e516402294779332217c1fe946d0c2a29c454f81c901ae04a2a2cc99907fa5164a36ca6315aa2fa454854599166229c30a8a71153e366418c9211062236fc11581f705054b2e2b992cb0b7d51062e6903b199a11a4a63512b82721c5c8ad8d4f00a644aca2092a393a2283c5238acf07fa29ac54c92a31601510609c871722b6353c029912b0d3a51044cc8997133a267c49988271ac2187c4599458a34f15cc8d3544182721a74a2051a78b7a16fc52291a68d3b15cc33b903b29261a7430252a386324a8aa2ccfcd1daa538c1fe945914c62b5454883cb1b01516642f8ea707fa19a430a89bf14e22a7c0e48319242238bc83c923d165d51066a783fd28f21fac30a9470a27b0de489e542d9e262d0aa15c18d0fc150a67898a631522448c5525419951a360c52e53ab8e2244aa9cec94515214ce66b08138a6672c1c54f8b0129ea2a22965ca350c014b0e278844b1b09491606b9244a55f0ff49d5529d8fc2141498b526f8d461f842369316a3ef111435151bd8ae6)) (q (ReplayFast.packedGroup 6 0xcac5a083d7059a0ebaa45ceb910014c9e3c09326a90f19fc2584fdd900e3f72826c675209951de36c867f27c951b63b68b7ca8d719fc045545d8392297a6b6c56d1ad951663218645002d148e4038522a8af35d468d51b5820e464408391b5165e340a438c56d10e150a6066859290e3190c3be850f1e9a181c3418870a84f004c00b803c9863072c0c4859297732efc5dc896f21ba059c61852d59a3607fc6ba51f987e24b32898c0e70b29434e2eb83791626420606387d09e63174c62c4e5da26220823fbce5d1e891e4e877873a8d6709dc3c945238fee1f6ca8085230ece33943fd864507de1acc78387171d121e742eb8311243636649ae90dd16b30724083898f86322d62359c7f70ece1fec1f78ce50c8a148c99a95010fb615b402a8f31081e1acc6cc94610892557424782350dd247e486e83cb2422263c45a830516ce420464a90d2a3f3557419587b5199a197c7c3880f24353cc63fb93350ece1feca808ccf28ad1fdea8087f69e0b175c8fc4c6986ee4f123fbd4290ada1f6c29187f70bae3a243848c69276610147984d71802a5172634c5230fee175c7448709283d148e29190128fef4cd43ed94290fee4ecc3598d710892005c00980151b3251840838975119224340e4848f0cd2203caae8f07284e0c645ac83ef07f61ff430f85ad1e4e50e474b8cd50ac624c48f28b2e96b30db4634936e901f203c3d584248fef1f6ca14856d28ae3c1478390350fee1ff4322921b1b324d7496683f116b231a487b47f7882a1fdc75c4f05a852515c99a87db28d61c243e6837d25aa1ff430f864508924b347829458a5ab10543fb92d4a8d750a499a856d1b3e516432287fd0f8a223aa2cc449243651849ae92cd2aba0c84407545796fa1fec3228414a8534cd475b87751f2a0bcca14544194d22aac13e8adaa85b29ac56e827d155950a63ce856d0f42031c2a985970a3254a2a0ad597155936e62e98db89917190c6454bb38e1e2eca618c64318614906407848f0f4e34d2407c48f046a041c40792c08ef71dec92053ff8962466223cc6a50d4608840378478a7c345fc2269198a79b1dec39f539780c24e5c40393b2a77f05943228bb90af218029cbc06101821bf4403840f2a021db497a4a55803a0054258878314a94abe1bc89dea30b1a041988015285e1e0c8c24d4d8f0602242518f52986f104495b4061818201846a6867f0d0219f461b816503723b2a871c3150f3d30de6a780c10dfa353433e86810cfe1ec43d7806125ae059c89f80910ee23d741718c37255e1b6404190e2a55f16ec2d980cb06aa1f4261bcf4f186d44fe20e8440a1c70bdc6524ecb811a021c19984409cff32e400a4d4d80c2030437e8d4f24ca39fc00e83311972005432081650372250c1d8878503ca07ac36b84831a9a15549de92e920b630e26a6ce2d1e9e353273fc0c100c21bf49328d4f24da38b489f87651d064ab49d7815f1d96438c73f80409d972dfc76592f4a27f030437e926d1c5a353c030913f02ca438c02092af2673113488c52af8182018489f81651a9e1bf49368e2d0c3e1b4436b874f0456181482a904d27ce1fa44cc88b329ce4a8e6018a9ea27f1bf49328b7f227e010400982fb194944fe37e9265003644fa932c53f0a861b4289fc65326ea4662871c1b70372438a220c44107613b2e3bd82a90e7e3294288804297070bd417886d285f70bdc17d86d28d2f2a5c228cadb1f4629a2184cae515423e8c53940618182353c0308b5d25ad018606086fd24ca4a8c65c93cd2672030437e92a319720cc400e8d4f24ca0fbc1c28b7f02ca3e3c2aa857308a20c2425886970c062e0c93e83d70aa20c5403086cf0f3d01861d9833703a21b4c3a7806097070cc400c83af03ca4abca82469780320ddc1078eca86130cdc19881d10dfa0e143688b830dae1d3c0f181eb075e0ecc3528061a7ce1fac4cc899f19aa209c61c93d515c627745298a1b15aa2a2403086170b4a10ac0848307061241bc68d8491168d114695192651a9e0cc406086fd16fe3e3c2b9855502ca4ce400e8451075e07940f586d70da6120c258874f227e4f9c97486150d2d44fe00e86fd1dbe44fa228c4511e9f01b47a75339a5460304999c7651cc54a8e06086fd24da4a8c3b7917f0da2181c2558870a547499406086fd1f1e2dfa936c5790af601025bfd19901062dfc369526581821bf45ae92a30ae64994609847f24d94a8e6a78b5d01821bf496b92a3011e02443b78f3d03ae1b44255808b0662090437e8e6f1dad4c0e66f8ac8a5d34f545718de90b494b5e33f86810cea4b3e514945b12f54b0e3b8879ca547353c5ae80c10dfa49b400e83311972461400a876502ca46a41d583b103ca07ac36b84b125464abe0368450a5470fb476583790232073c0dd4ecb99ea3b2a936cb5d01821bf4020857924d9010602080430dad49b62fe860102ca46642268042966312ac59840e3802e005407152658cfe1a0407152198122023c2bc90210bf9475618c8a96a37b128c96b51858da609140f5918525e91a5e5648ad70c52335c34b51998dae35ec368517f8a7a14e43684f3d8da6150436b46038c063cf4228512b8c0e059c1d18eed0f69447624792189c6b38d455f4a1194223662884c33129b60ea41d882d327c141de282851ea0a708d413f4f658cf219ec0444f0996ba) (ReplayFast.packedGroup 6 0x367c77c947b0e82531263ac7731ae12e660518800941301c43f082d50d4925beab88ee08d0f15b405185fd01223a6c046827b06c31dd42088800814735fc32286430c7e0084291856d0092028c6cd93fb12ba4e64237847712dd028e01085230092028c31f856d0d0e223c9cc846f08ee1914321863f0c3e2824224935d0026518400a92cd091e1b944ba88c9121a1ee43348981130e25fc5b3836122b92826321896f8aa61dd43cf830f00e205747b292df0111223e2b68ba72462163c2f080e70d4619e433d892d1e3225ba343c0a31afe148c31f86450c86187c010868705b2223a343c56d1412115c9cc81470d0e2e645798adb157a2bd4555848f0dca0eec3dc898112fe22f462d915d1a1e1c943d5839297331d0457e89d51426292c56f8ac1155e352436f848f130e25fc6768b3b18b6457426191530a4a06f2504cba714122e9c6cf857d206a1ef44c0898918fa242449994331f9a1f6450880cd02fe02bc2c885e1023e0374429881b0e8e1d1457a4a11a9420cfc8214a099b3e2c044ee8a5315c62b145838af915662a7c372848f1a9226044bf898b1d9a457441387531a5d028e6bf852301464fec32285230c86028c6cd8021009218fc2b68d5112ba41542379295011125762b692310b1e178407392eb0d45223ea2c8a10814735fc31f861f004215b4447905527324a540af80a308de11dc6a8890d00e225d400f8971119200cc4ae897b056a1b942478ed90f7a042c4bf915d222a1d4c85640a38042148c0248d7f0c7e187c2b68c7506561ed4051928f0eea14743cf831117521ee44c38ced046625fc62d8b671b3e3be45048b9898eb057c0108523009235fc31f86450c86187c3de898712fe26245b38c5b126631d47e68b991ba6154c038847b191651626e9c46b1e9e278c7c5488f8042148c0248d7f0c7e15b45d3888f1aa248c42c780cd0bc2039c35186791a1725ec4b8895d12de1b9418c949499170c3c3cf4c758eea3abc13a86df08912e666cf8b0113ba2b8c5628b0715f2123c3728ed919a6454c5cc8c94911f18fc291856d174e00840248d7f0c8a190c30f92310b1e17840788137026a1a1c63a855300e2223c97e831326f652ca447cc750aa61ef44c38b671d5e52cc4474c758f7a261c5b3806f1e9e278ca428ba9111d28263a08afd15be2b04aaa8a8493c70cc400a82a5285e0ea2447cd9f18ea3be2343cb0113ba294c5718ac5160e2be436f8d49091e3b644bf915d1d9a316c3a9943084532a641e08b008277085464c40a38c8a190ca2c80150d0d0086010863f0ada028c33a876d0dea3bc4609948b16fd028e05180210eda3bc431f856d0bfa43bc44740a380421db431f856d186e2d8c36284af1c450086010867d01464e440ec822909623834a1e8082814700843bb867d0146148c321864514122c64178813b19150bc63bb867d05e214442588dd31c190bc633e93cd1cf20be48f440218eda008417880a30ada522c400932713c619fc5bf49e39002105499382fd09621b623e4c79520ca021a3cac67f0d02021a364c56d0bfa02440468e9b04f5008617880a313c60082276c88f10010bc617886f51e990bc632286430eda13b497a85231afe4b3c52a80a3027612c436c82f1292e11ec28e879e827701542b6801b0cfe4f847a995290c0a11142c8816927522e9c1bf85e1030604ea276c7011afe190c3228a550146148c2b686c91d4251646cc80c7174e13b2364c0c70c86191452a86c90112148c0518d0b283d1b262918d7f018e4fec36e85230f7225fc59d867f00361c043b686430c8a2954051856d174e1b243fd8f5505fa1b6c22695290c0a16440b485e103064f62364c67f0e021b742918d7f0eda19142b687950fea1b2436d9035045648ac3ec836b0f921d046eb46c9803611343648605060605a403582b2a59f1e0c12186d320cf521c36c4f4d8cea2f6c2378c8a9cf71f044bf8b3b1d8d342e68592308fe7369c55940a38fe619f43bb8bbf14123d349c8841301452826321864501451fce3f9876d20ce30dc0108e550ff2104c5044c759cf6410a598c67f1662005a504c6f50ada17f43008b5d2042057c1cc83a514121a049674a09a042028c50485390a024dcc0388c752681419e322864314aa1fcc37a8d7f20ce517c6bf85230ada02241998167252a031c1718515174e3d3a833cd7f0fe61c0437a876d0a464fbca2c8c2d0f2a031c2b68ba70cfe1b743da8317295e17e422686db05ee0eb49fd83b30f9219cc8338a9ea95f19fc22a86050d920e9c18154578c32515a75acd0b0b1d1fce2b68eb5230a1fcca7e51858cea11bc6a894af0f691fce75a86430c8a41548c29473233219fc33a929501124bd43f987db29ed3ad62b68eb5186e1db4400841325ea17f45ae94a29cf71d0473d54b386261e7a186c30d04e952be1998040a94745fc3408e049d6b148c3218645230a2f6c3b68eb525ea2014a4bc56d174e48c42c780cd0bc2039c044867f0f6a2c6418b93fb0f7a260463e949729432be4a25953aa92f525ca4fc6eb0dda29e2a4bc7c1130231f4a4b8a9f1ca20d02a4bd043292b0f2c8b74523a66a148aa47d3990b1d51de2fe85150c0201b47b14c8b8c8619149ff45238a46523c40386fd0eda3a2464587f90ff6191420a82fd28ee2dfaa47c523100e540437e876d27663ad675a92f4a91b))) (q (q (ReplayFast.packedGroup 6 0x842298dd18e163d9458a413fa84a0dfc09f4c8ba3aa5282447d12d1455114e321863f004215b42c7849f111e48c42ea920b030a181428a801d08a637447234b8599162e1436f94409ba315b491880cd0042163c2ea85231afe0b8c18b93fb0f7a26044c48c7d18e65284697d0290e82407a59cc381050911462288a9682d301c459c81688987130c8b2801299a30e0414049bd8a4605944de8d9a972720b401046a78e261a9a292d0350a4a2e4c6ed9028970b2e1463acab115c209f45374b858f7226246398b931e3214925adc04f048d291e066827c940b01b4282808702d120b62b6882d1ad927d62098165235126f69ae89bd2435274e33a87b4937b1ef44bcc1c9131231cc4e9496fa4fa278a48bc44d1ed523c6583866315f12346251845488a3375c228488f80da11c424f48718cfe1a04044459181ce17542c84525952635dc52e42298d4a1e7c1778a38814745946cd40218452028c01085230ece0124292888f10e219dc2fa8e6d1e7e1a9439c930119e2245c51c488f8ada0492268ca3909a104960ec812490e31494114856d29fa09ea292c0210a46012405182290ece4cfc261806f255a154c3cf87b105a60b44189880126162dc2261c77d0a1e2e1443844b793ae32ec35142b19aea2422092c5fd024a180213bc66b287108ce14595668453148c05186430ece008402482291d4224546bf8b0b0c7e19142b68233174e00bca9c897904ee19dc50e4277a1de11ec39d851d1ba508ce0248aff05622b0c570848f096e08cc13b42b195861ba43708a8715ee0c4433b90230f3d08ce22b8ab1153a0eec5618049005e0ac445488d10466130c4788c790a4a19dc4d0452588ae11ec6e8851d26990ac65ad8ced0986151c3cf934d05de33446e8427784ee27d2119c5470cb6342c3cf42298042028c291863f0c86012444784570452191430f8a05056225c43dc898712de33b40099461002a4d74119852492e32af437286e70cee302453c496f856225bc3728a4692df25fc59d856d014618fc3228523004235fc4478457045228144de953912e20cbc07685930bc225bc8744a478a4618fc4bf8b3b130e33b42b680a30c8a00846bf888f08ae08a41588a050ece01244de953901120cbc07685930bc225bc8fa861f091e3b6426180fd0a8e032c3cf85f923e50ac611480a300422afc15887b90de21bac541927b15e50ac66bf80211602028c291863f0c86223c22b89bd0c8a112450282290e3e15b42f2898112fe262c45e8b3b104e1864a9c8089014e0cbc07685930bc225bc5418aad07760fc41908f9d045a0ac41e189ab0719281601780a2937b1914321863f0c3e2efc4b3891128b25184224935d121a149646485248453223c22b80a30c86008429180491afe18fc322861f18ea00bc1148a47137a4b340099461002a4d7486e8a05121a232401986e5091e3b643de831b22de02a44c0898712fe262c63e8ced18b6209c30c8d210986454c163865b2186472a4dec71f0bca0b6469789bd14662ae45478aa30f7a0ed418d898112fe4f7c30c8c7d117a316c690833f058e436441d881b112e21b415c815327e534be3b386e50f72261c67682331316209c4c08c7d05b234bc4e28a03154e2a4c30c8d21058e3ccc5a58b2b0a9212342614d2f8dca1ee44c58827130e33b424784c30a8e1e7c3ec865b1a170c142194a4793ba294c562852515c508a62f289d1141e291c55f8add15322c04556822908921ef44c0897f0c3254e463e88bd18b602246909153014e0b1c68d8c6317c22d1a63ac6450c8618fc30f8bbf28b231d2447c0a30c8600842918d7f0c7e12dc322861f0ada09dc5d38c75096e09dc447946113eb54e4697488f8092223c6858abd0f72261c676823312fe316c4c08c7d096e09dc2b68f5f2a7234bc009935d21ba09d44fa8619119200cc687874725a934be69780889ba70bbc3cf4d2f8ada3ad49184d0b8ada322e54c8f19155931d65df896700265184224935d21ba366418c890d119200cc372848f0f7a0f2c4c0898712fe31f45b38c5b067a343c3d386bf058e074ca2b496f81e651bc8f193f1043a11ea364d2cd1e324372292c6e50f7225fc62d898716ce33b42478ed922a6343c261915d016a042c3d385251bdd0e661fd8b2e8277087c35640a38276028c010856d0bfa18047708a452ae104ee09d83990146148c2b685fd174e1b2474d808f12bb1054a9543998a460e6409d8d7f00420124051856d0bfa18049fd895d2b3e146c74d90870b26023c29885e112de072c7b180710f3e0c4c9ec496f8a4600841cc8d7f027615b4051860127f601244ae959f0b2617842fe815d03064baca2693a91d7a4f6209dc3990a4600846bf8049014615b42fe813b12ba4fea343c31304320a221ccc0a3004215b42fe8601148a25bc1cc86870ada028c2fe8e9b281a54aa5ccc7f3153d284654f8ab307e242743f946878a4635fc2b68ba7004201241cc888f246203347af90350f7a260463e87d914210e660108523009215b405185fd073204ee2b690ef295204ec92543998ada028c2fe86870c0205948108b5d0042148c0248d7f174e0e6491886a3019a19ec68543998a4635fc2b68ba7014617f4343860102ca40840af8b5d004231d45cc83ef07320e946b885011c0a01c4645831328892af636f86e51579322e3de898716ce) (ReplayFast.packedGroup 6 0x75a010c56d02760a7c3b3812504da2cdc010813f10ce486c5d5801503b2148c6cd8e8500862f3c9ae8d7f1b32243401988c90b220c340e487bd1316209c10992cd0c3243dc7228b4b07e643aa109c56d004204fc433813b053e1d9c092826d17562cdc00a81d91d0a010c5e786012ade4cfc0af89bd019a084a09fc56d02762cdc136829f0ece049486e8d7f1b32148c6cd8601028e1ef44c088bd027e4b348fc9410827f15b409d8b370a4609b414f8767024a366c6bf8d9921ba0f2c5d581d9002a0c6474287bd130231f419f80cd067a07dc01e80810042164497a860102be04fc4008b3916e109b6010826d0ada0a7c300813b03b21d9c5df808d28a255bc2b685931422057422842d7811a02449c8867d16fd09b609d8bbf011a15b4136829f8c8a190c31f861f0a4600842c8813b0ece35fc2b6829f05ae3a84a2c92f51d0a366400a94271ed60c3490d80f30baa30c409e430d802a509c97a81c90f7a26244c58933104e19742a384ef236e1f646858f8c85af15b414f802110ce148c31f813b0b2255bc3b38f5b05ae119c044832f01da164c508815d07d90b5e2b68f5b177e18fc0108597078a1acca948d4d122d0a7e16b8021053e119c23a84570a4635fc32286430c7e164409d87671d42437497a80131b3200549ae844904ea0c6460288c9006624343de866117a626043a381ff28ae242216bcd7f061a0f9c010829f08ce191431f813b0a460c3c16b8ab115c2008423384530a4629bc3b3856d1f1a291c2c942d78c8a008409d829f08ce114c0e68d7f061a0f9c187863f05ae13b404486850a010b5e31f80210276191414f846708a635fc18683e708ea115cab787670ada01c47c6829d2a6a164c16b865f0cfa03340fb9441285a1b7c5e94453a5fe1142187d56f061e54e403880891c7e0734276430d80420a7c233847508ae1914321863f0c3e148c2c8813b0ece1c7c6bf856d0bca24545df89670986453c5dc92f51b324d7422488c9006624346a48c050cc20c641e5897f131245bc7698c5b0e8e05fc86c81ff1a3623ec5a38d75092a212a14fc29f0a461914321856d061a1b24750430d853e18fc010813b2ade148c2b6830d08a601c4a9a867d0cee165c0668b8518e914061f387bd1302262463e8c730a4a03340c785f92a8113b60ae910288a704ec14f86450ada165ca9480eb0a221146a9c8088861b20bc01042a581d6165a14fc6450c86187c29180210b2204ec48a8bbf12ce130ca2c942700861ef427784f11312151c2ea89331a4e486a10cd2fd0f75084e0108523065649f45a0948d13ea0d6c10c821302ce072c1c1803d007e43d209dc13b0ada17f414f8e9b011e02444ae85230ada0a94010813b0bfa0a7c74d854f210e11c42c8832b2952492c93e821329664c2a14fc56d054a0084433813b0c0217f429185911afe0f14918914b019a0a7c3ba8773137a114c351867b0cf228142fd429f827613b4152802122960f142b6813b0c0217f429185910656059414f86a31dda274c33d86791eca12e4a1389510bf50a7e09d82a50ada0084a3383c510ce17f42918591061a153c90c85010a72022c277807124fa084c14f805106260b5a186c56d0c02059491880cd0042452c43385231002104497a921b04ea366c9ae844912f23522169c54f0f350a961698523004204ec2b6830d0bfa3a6c9558601028e0a9423a845085a7008418682a52b3e1cba152c021061a119c23a813b1afe15b415290870eea1dcc3038b5d02ca35c2152c13b00420c3423a84570a4635fc2c8856d0bfa18045ae8e9b0a72528c0b2815f0a9e4aac9d48c87220e0a941f782d3153a2c2c5708b5914dd0b4e6cf87bd12fe262459d8c730d2e52e4a3a86df0e822f4c54d901f06722fea152c56d249652a414f833100420ea416982a4990f175409f84f3019a013c9eb93fb25fa1eec4c08c7918fa500c64544519afe114209fc1cb0baa04fa5c9c5d523150c365c9813b804204ec321864500260c343ba905508e24e6494a95a702ba2846038830f1f19278e027828292eb13343cf45918dfe0122186c13b078a04ec18686430c8a004c010870b0eea006c00c856d047e48c4a9485150d5a01bc2a8934b04410c3609d83c506190fb67b680ca861b190c09d8645002608fc291863f0ada008409d85911afe48c40668452847f006c6bf8167252a0ccc20883ab1e9e145209dc6450c8635fc010813b08ea327c09d823f0c861914010847108ce02244b7959f065a148c2b6939910ce3f54643835b041e0e0a09dc23f0c8a190c010852328ce0fb4a2c8081002a010ca138975093e0124277855100e204ec32186451afe0c3224fc76d0dfe1b621f6c0211ba208fc91880211d6618fc2918d7f07d9114ea208c750f7a26246398d2e87db03349fd87bd131231cc823423f8c8a190c6bf802108a611d464f84532732051c0108467011211d42918d7f0c7e08fc1f68451a7f640d450887bd130225fc45e8b3b1cca11421f6d399220e1dd401086450c8635fc2b689e302be0fb418782a59f1a164a11fc45327320084233808920aa1754ad380210baa1dd432286430c7e35fc291841113c6057c15283ed238e4424063830f047e1e7c1bf84e12511114e32286431afe00842b6845328b2366400a89750086509c3a082750e1613bc2a885150c0a127c0c2923088a7)) (q (ReplayFast.packedGroup 6 0x2f3c0a38483095208fc232825329ce3b543758af884a750743dc8981130e25fc4c588bd19da2cec41394e71daa286c57c87f311e21174190838b103e2424263922b03a6094c902423f8cea4ad20dec0fb0042166c0de823f06c2041211fc1bd0042112c2f284c3051a4fa430a85570b360b6452989dd14362acc19083f10f7a26044bf898b117a2cec62d88271d8a0db423e91df047204246a1823f0c4e148e41f883910da346c878838a851b166c4e08a3713fe2b3c56a8aa507e21ef41dd9233030619a4146450187760fc491944ed92d61d8a261c0fb06c10d9e352821b00e10bc63de897f18b62cec4c38b67130228dc4e082d715220bc44848323064a11f46a1923b06ce1afa23ec62b243d0bc6a898c0926590b5e1e589a6837b0084225859b012203ec95b8c370f060bf422981bd05ae0dfc3de93fa85af4adc17e80910cfa0b5c5cb82f088cb2b5455287bd06424de44c0867d0b09112e07d844b0eea01244028ea90eea20143ff438b876e10ac15b838a88ab0edc5a544538cfe1b6c228c579089a17f2225c0fb1ca906f633a9322827f1bdc33a919881f7191432180fb002a516400980211afe527207dc13f01f606f47ca439d8b0a23321ccc67d0e0a1dea0dec021018219f43bf86450c8618fc17e82f916fe383439f8703214104fe010863f027e35fc30f80fb177e04142f2871f030655ecaba93e9047e00ec24b84950f7a26044bf898917da2cec4998c3d1f9a06f20c1cac915aa2a941dd83f10f7a0c84a84898112fe262c45e8b3b18b6209c1e1838d071e3e740ed90bf135504fe0108d7f2b6203ec0c184831afe18fc30f8021027e08fe22987bc830719f43bf86430c7e3a0c7b882f0827f19f43bf8bbf0c8618fc0108aa50f7a25fc59d95350e7204fc9b082f7172e12c209fd1351c1903ee010877501f603047ca88070dfa3aa207dc63f004203ec6bf957a81f704fc31f80210306041430f85e5047e0e643de897f27d24014334861501f50e664e08a3713fe2b44a038acf154a2b543de828d877626044bf88bd18b618643a28d1b051a24242d28329064e112a146cc630f56158c6ba82952acd060e0108d7f2b6200846bf863f2af600846bf8183027e012430f828d07321ef49bc8557130225fc4c48bed18b624cc61e913b20e62c447e68c3905b22c1c5808af90c2e125c08589e716550e661ce86450c863d9476f8e1912de2462146c7bd0042187c09f8d7f0732185409f8d7f0042187c1cc898117da30f44bf8c5b2276155c588898912663f348398b3b030612ec16c8b07153e2c043348497092a1144084810b16da0a32228c495092e0c7c18e8d43168e070c4818efc8733270451b89ff15a2501c5678a9115aa0f2c3de898112fe262c3a28c7d18b6209c30c881b1076346c42988a10732235c2d2831f063a112e24a8b4687331eac2b18d75067a0cfc0fc80dd0392476a187cabd157e09163758af2847f04fc0248775100a1e741799382830704fc31f861f0042060c6bf950b004235fc09f861f0c7e060c76a957b2aee1ef46c98d7283072b4c4e08a3715922b44a038acf156e1b9424787bd130e25fc5b38b3b18b6457435f8d0f22a61d4c1cc413f804218fc3ba86450c86187c09f86f50cea32e45bf91990da64e0c241822b030609146a6823f061e112c22987bd2a15112e5698a9107e24c7c3de43eda2862a920c1c6430c7e191409f86f50cea084c8cc413f804218fc30f81831afe04fc2c88cb91a9a0e741f693792a161dd4228844a88a725fc62d913b2af5112e22584831ee2197ca7392730f2d1146136848308970a7ca86439d8eea10440b38ca518a20bbc771927c827f35fc01086430c7e112c09f839d07db539c57c439da7f6527c3dc837f92fe539c47880fa827f10449c1802126f2119401084112706538c20893830c7e4c34010863f0306190c225841127064de43228a550eea0e7409f93f7293e0dfa09fd473027e46621cec0210c7e060c321841127064de43228a550eea1b7406393fb06ff155c19594470c3e1ee44bf8c5b20e644ec07e848306fe059c06580cd139e11749ab437fa88e21c404486db08aa0bdc2fc83b083071914321863f0c3e00840c185911972353411f837f08a21dd481a839d08a62b6c30a855715f20fb49c1865f25e5114e23e8453160a2a6c7f18a8488a7198c229447d95c22a4c7f18a7c88a7155c1f6439da06a11445588aaf154e2aac33192fa86ff1dd4188824304da0dfc14184d70f3d0dfe3ba898506061fd43ce430f956250145538bc30b49060e010863f0c8a190c52a944708960c3c010845108a618fc30f903506fe060c1ce847d15ee2a5c8b88a6888fb198c23e901d152511f62ab92fb1a9629ba0c1c0550c7e00842ed86450c864a240e58183031201b49a7860510fe3d52229cab1155e2aac5518fff0cc6207a228cad3154a2b345488fe314f50c3e208938326f20dfc1878615136d0c3e02a85db2512072c0c1818903164d3c18783aa88971c0496743ed87e23a5c3d68483117233f436c43998ac61eac1cc93b0878b198c7e0430f81863d52122c67525621be41229199288e128c9c7430d8cf249ba146c30d1a862cac1469048861b125c92b81091a862cac42281fd20910a7e5a787bc84db1c1c76e4213a8e61a8a09fc44b08f9043e18c916e810b043c042413b8cfa) (q (ReplayFast.packedGroup 6 0x13743cd45378d4614dc3d284dd89ba408a2dac7cb0b6a2b5a31fcad715ca2eb4840925e8c070334248812322d20192248caf100c215b40768e2d08fe19fc4bb423d847a21f4440881100fe158431384910b490c261848a731166233c6c045a183e230fa2cec7b32179148e1fe82370a2b22cc92c4197832e4482285cad71eee2bea280ca190f39133e3a288368383242465f836a837b1dd43fc40fb8e16154a051c1eb0e7100b64538dde804300b401080c101f6028c72941318e0a3622082c44d0961028e403802c806318042fe8013140a1452016c03100422b4ca8580a3005a03ec280803101f600b40de8d9b038237e2051c0a3005a04c408240a3806206f4051803127f600c40de80fb100a1a5a096c8bd29ce2e62018c0fb005a00c4280802d025a00c4098c1310ee63bc2098c57301f644ac6a8850b1c8104be33a86f50da104b60188d8700621dcc01680fb0ae616742de8bcf0062023c2918405022e04b4098812f099e008477883ef0092381419887b503d207bc142835d26f21854a3d459d806200b42b980fb0b2314e42fe4523804200b42b980fb1c1600c404781bd095e1e04598940f1c81140679d940d1de1133e07d8b73006300b42b980fb037a038c0188eb91c0112de115909f08610dfe1208b8e851b044c8e8428186ea0a02018c02d01f606f42b980e30062474c60840318bca008407d802d037a15cc07181c100623bc41bf8105051a03243a784830a0212dc25094770c0216fc0b184cf00861ab41088ffa896f120c25b8501a7d2367c5ec86df29dd0dfe016857301f606f407191d7038315cc75c40e38026038a082c02d0ae606f407d8b5d1f1e038a018c0fb1bf100b601081c1005a00c40828f4b038200b407d8021006204149c881d907de1ddc33e8ab1037a0c842d08b0b0b0a16444588d00806307040188b370f5e1672018c02106fe00b40e0871f0bca180cabd803127d1060e190920e8063060caba85570f7a26044bf898b17da22f459d8c5b104e30f4018849708fa0c841f88ec52ad2477c1b6823b0a45060e56a81830a022a92301c02106fe00b40e081bd01f64e443bb867d07de07642c886d3045655d459e87bc8b2319f43bb86ff0e0212c439c8e0d09b707ac12344c39522448c53143bd96de1ef2051cd87014500b60e080fb005a0ef4209802106fe06f47dc43bd81f638040e0437f81f616840e042f1906e346c40a863f0212464a147cb47102a346c435828f077a054c1c941c1804235fc0e095b084131a044f441c1804235fc2f28209038255ec14693e90c2a0bc2146caa507e20a32178cad51566191458341c1804235fcabd8d7f041201240e082f10c2a03ec5838b0106fe130c37386e515123c2456244c38f7a25fc62d855708fa125c529803113022fb461e898b104e261c5b380fb258e2cac26183ef127e4122261c77310010dfe0de8d99277e059420983310cf60ec40f286a485e318543de897f18b600c44c08bed187a261c5b38d7d0aae294c5838af9092e11f436f92c721950706024802101f62b3c35982f10dce1b9453d8ab706fe00845ae896503810dfe0de80fb004244445ae816512ca180a178c021159e501c0108ad115aa1ef44c38b67258e03ec5ae896505e108260108d7f01f61794104876d10020fbc146861515660c843de897f06fe2cec67f823e841300846bf957b01f61db440083ef1afe06f432182090dba136c11f87bd12fe2cec26144db837a1db407d880108261b7497a86150dba03ec3b6880107de008457c9273115e1bac2328a71158a519402784a70a9e382c27742099afe190c26d87b912fe2cec32180fb0eda20041f781bd04121bd411f84c38c2a08ac33a9211153e30246778246841303ec3b6880108260e140de86150f7226045f68c3d1316209c4bf8c5b1676155c1f78a5311e22be46cc847d0a42477c2c88bd3139e0b1c824881b1656231c1048f2108560cec1ea4209907621e41918319098608222c8cd9907de1db422b845d158a164497992f7094e153c457868109de2d6c538464381f61db440083ef0f7a25fc59d86b30eda008437a8675047e08ac9088a910c8638b2359c02126f10b3616682ae8d2f4ecc68a46458cd2107a292c37511f9125e24b8524806300ec01b80311405190e677926c8c7f20fc5a3810917e117e633a938a8a4b189c89d44db807600dc91c8a02898741bc04a83070855119634082411e79114622e89ce8897198c17ec31925f506f601081bd01821e0c07d8b7c837b06f4010844b2b61094e5678d49159906f63de897f167603ec261844b0042094c3bf81bd2af615cc77883ef05fa0324179809108a2397c3cf90f91ac62e92228c0212ae90d8645e845285fb19f46e242538f7a130c07d82530eea00840de844b2af63bc417983ef2aea260417e836112fe2cec22888bd0ae60c84229c3bb211d11460648573012253c4190836d01fa2f3c2df84510966136c2e78287050608741c043618f7a008407d809106c2367c2f2828d27d215cc4c0898712fe2d9c59d94e714a627745838af906421b7c484922b06da03f45e785bf0906114425985cf0d7629c43a9810325f10d86a738ab2851b270451b8ad5154a2b441dd87bd064226044bf9509117a2cec3a290f3071d094e01080fb037a130c225957b0eea3bc417e83ef012215cc22994770c02) (ReplayFast.packedGroup 6 0x1d1c68d8b7d234a187c78d40e194e22a245778ac515c607247078047020e45aa05cc9bd1a9e1bf4070915906f202e45388a8903be0d1a24ec58510b50d1e58781c907fa4f545718c43020e323c465885b133210c409388b313c902e6070915906f2182c1a380b91f3e2bc456c8a6706a30ff43f68999116633542fd40b9937a038430c860b068e02e48ac856d0b26163c076834b08ce108c9e3856d289a4f7404394a928f902e68ac83790dfa15f419b80b90ada164c2c7835101da10a421193dd2952567a214c67f148d0d462b6951e81732bc405c8ad8868f26f407086fd03bf263480d8ea30ad603b49e38f6e81c326f46a780630bae17242e981df068e0d442e985d70afa03845458bad14e62b1c3bd81c9008e049c42d8b3b02862ad4301842881c31abc30c85d30b92175c2be833707fa02e456d8a3b1406271453e90cf15721bbc02380e10caa18b424e88cf0d9a429c1839526893b011c0e4885f116623cc093928b0992417424e80ff086e3ec2070c1c90fda50ec4cc8aa710be0cacac0812881730ff466f8629133226744cf885f1166335449988271d4e3f342fd8a5b13d6298494586cd22a620dc68d8851102a35d40708325021242fc05c45fb9e3608da1a8ca7115122c3c9ea8ae3158a0ff40e48047020e310c7774347937a17242e986fd1a9e018c1a3801d0cfe15bc901844506a10d1e1a387af0cfa1a04111806f08f6165c076897b1eb217ec90343479fd620cc0f182d11dae480a0efc9bd0ba6172403186fd068e1f1c0ef8357069a0b544f48209106600747f541df937a018c1a387c713da17242eb86fd1a9e284406681df143219fc340945b1451286637e89bd068e1f1c03189ed14220d3c2c587b483bf077c5874a1186ba4e343d9832d0b2e480c2228040868f0ecc4de85d300c61bf43e68355068e28645084a47888a480a50cca1900de3da46ff4a11937a353c2cb92310aaa45042e485d70f6e291c3058af107fa2842523ca71161e2b8c1fe8c669433358428e8dff251e2e0c18a4a119d322bc456c8a6714fe28840238c4303923bba502c0211afe1d8a4dec9bd13eb008440387db0ec526f66a783f28b0b2f7489c43f387e61d8a211c6fd1d0619f47ad8e2b00850fce37e9397136e018c211913d2aea0fcc42f88b311e627d44de8321119a30e433e87650b0927d637e8063084644f45388a8915aa2c3c57c81c91fe63e7407e822b172a3b544b780470dde131c2658129090619542c089679d0623c47ec43f3936e233c4cc89bd15aa2c3c5388a8907e6286c4ee8a5312ce3cd41db8c55202d26f630a882114c5108e21193970ec61eb64048c0e8847353c03187ad08464abc1f6909507da26dcabd94ab0c523c2a3d6c9b71e2e353ca4d86450bca50144f387ab28862b249818acd0776158c3148999132e267c85888b3117a209c3a087470c324a2c4d5838e8847018c37e842306f2357c9de957b136e18a4647899919aa16942418e8329ce23c47ec8ab28847018c37e85dd084655ec4db94ef137a120c74193e70c52323c4cc8cd52912552c33187ac937b0fb430a89bc93cf425c0108644937b2b145388a8915aa2b8c57c896f008e34d43779069098d25965648ad71a0a2b2c0ee8baf0fd519164b2864515911eb64db83210f5a237c45c8999134e08ac73a86d8936f0ff48d649a79f3a50fc1b8497995ce2bbc3a08aea92ef288456c496f958a117457c406380c6085c82d41df87fa4f54657902880c719d437e81df00c647dc7bd406380c6077a4b2c6451dcd240e9f18f9c83bf19d437e81df120625943e5896f12ee174c4bc4977a6a612c44bb82471e7925e637e867503be25944b787cb1926240c78885dc92ef2e0c610496f8cea4804097496794e2360c55949658dfa19d40208a1d065e1ed42bd88090ec524660488314827f04bc3b7813e92071bf433a80410cea15dc71540638cea1bf435187711812111403141cb8632240a0d3d1a91bda0eaa0c5c18b034e072a47eccdb07fa55ca3fbd0351232187c5c480fd1d46033448b88fd183a1fda48cc5c90ad650a448c40f7961e29c454f8ab3122e449205dc5c90ad6164c2e4856b12ca187c99b8b890176163c07b844500da11ea4b2c87112ce228c5ee896519b62c3a4b2c967115624cc4518bdd10e2259466d89e1143e295c57d8ac714e62a841e581c91b0219741fd83f90a9218647d3496790e203344b2895d12ce014c6c783cb14e2072418c83fd068210c40fb8305050608ac6dd4967953e29740e483fd2029259606688cf114e54444aecaa123562c3a48cd035122e336c4cc88a70fee53e4a6c47f7a06a1fda48bc8cb17ba233c4598cdb1bce4b8a48ac9991166485a481c3b520ea349247ed03525c5231e2e4884b10ff21fc440c5c90ad645ec5c4487f8b9215ac43e808f036e32ec99b487d991a164a438c7171012404a425c56b0b1d21162eb8571226120be4568ad68fff1bac3dd47f5960608d468147f383c63faa3cbc4750ba644bc2cc87af019a1aa43c1c1f706891dee2be85d7235e2eb2246c489091a2cb23b1d0e5201d1cbe3048ad48ce319c448446c987963fd2359cfa31ab635da34bc7050f99194e0db864d8c9a008432946458ab2155c56c43f3860e0fcc85346438ade15c44bb414581ea0de42eb92ef028913763d3880e85eb14dc351809105ea))))) (q (q (q (ReplayFast.packedGroup 6 0x5c00a80130bae07a49ae89371012366466f859d0026005400b80310bae07a43f8936d007a55747c3925b21b924de01885d7184a11243308013002a005c01885d703d24d746128449091e1fc49b683fd1e0a32ccaae90dd046a4b045b492108fe3005c00a80130fe2204e0108d2a8fe3351c4bd4031802a005c009897d00621bf40608813148100c600a8017002600c4404949c806324dc0188a29148100c600a8017002625f4021808100420304030936d0db23a0c36b892d23f23b043a787af064243743e68031076a0dec30f921b18561fc249bc017002a004c508893712fa010caae8a29124e008406080610172480c49690dd206a197c7d44a29802e0054009860912f928660378d609423005400b8013008604fc0608a4112fa204e307878b9a9e25ea365c6fd1d051b1611a8319020e49046d18d028cdf17240f443f3a1ba0d2e1fe83190d9107a62b58f6e82731be436c40f78ac219bc48440e199b6305c68b40bf817e1d8c0608061217249dc05f876300c242e41f980c0817f0d1c2b580bf06961bf48ac80e10b2502fe60d81e9068e29c40e48b0f07fa294c4ee8a9f01ee1c243e8837d049e02fc580813911664a8c4a2823b01fa2e2430f86b31866336c1e383c9133e209c40984308d671c2481d90cd110104e65808a7107fa233c4cc8d81227216c41d98aef160e04e436541e983d22c0474a837b017d07a60f4859d86f6101638b87d083d32be433086af153e2c3c1fe8a71068e07242b580f70d6608ac11c8a110f162c1c61984050b620ecc2c7899f0b3a111406388270d8a25ec25984310662134c18287b503d20a0a508c319161e0ff45298a1b13ba2bbc89c90a312122e1c81383c7079220da3c5c6af153e0c641fe81390d960ecc21688cf114e434419f41398832190409c46cb8ad61674362911f1b320aa4365858f120e045c44046c58a7e12948d346b3868e03dc2b58a71161e0ff495188b3119e26646c091390b620ecc5778b070e2e447c05d859d094225ec3658f750552106420e459d8b7a1704320863d146a3a1466e82e286972c041a385c914e22c3c544823506962a7c1be8ec30fa222d436e87150e1230d45628af9008e44da1a5c3470b920d2c35986770b391ace58085c90ad62c3c58386690e121b14630434b96022be478786b306563d5c1a546c5962a19e433d8475163625ea359ca890dc608d463784810c3e22d499b8b670f150d2e2e4856b223e1b144bd40bf8dfa0ddc54f834b0ad6172405f8e890b2a2c3c07b86b3230a02ea359cbb71c0603f430f88fc86970ddc54f831914e22b8c1a587c7068e00845778e0f124a22e48f88c2c86971bf435940bf8dfa03841bb834b0b923a2407b85c90ad61ed4a6480bf246e163c23780ba81ef2a7c18c80f6869703841bb8a9f019a19fc34086752a8a0d2c2e48bb71d1202ea1a5c34b0d673a241a3434b95c629c43e383470b721aca070c0e101da0df2070ca110696008499a8e890b920382508c67f0d0225ea1a5c37d06962c941a349ed8bae328a1a3c34715c527a69158321156521863ce88610f3500fe08981111cfe00fa4f2cb83258516ee2dd81b7233126f62e48379028a03cc8fe49a78cea48047bd4993a12642a4089936692d32a9c4d388b31332323a4b3ca731a8a2ad2327ca3f0042295a2cec56b143a193c3da859d1edd24467438cd290c3154c03783148d8b03b42b885928bf7187c4c944558cfa38b2211c3b908a90fb6587862515dd0d467418765257e1cda1a3c35114e1077e7c28b0e8173018c37e80b906ee2fac6af81df0b921d8c2b9834729ce3a0c2568422868f02e41bb8d5f0dfa2fac0ef85c90ec64e5caba83211e0e26dc8ad85cd00a61a1c2b98a5313ba286c5388ad5161e072430b83ed19b61fac79a861f0e9e17ec1158a4906d622cc1a38b07084614445c045fb9abe1bf414392bb0db20c4496b84af24d21b121f6c999133e22cc413922b1dea10c21a3c8cf1332360c3f583b72795077e05c83771abe1bf45f58f0700c6077c95785d70ec64e5caba8041068e2c3ca4d92e927aa120c4b340418f5e15e42bd804104823faa1a3c0b906ee357c37e8beb03be175c3b180630bf6539a0efc6fd01723c1c1bb8d5f03be0d1c1f68491a72e1d8a1f6c3771e6231a40299195003e0fb4538860b14ce514c5ae8968803f2b8c3058ad928a62d7400f43ed86a2182c32a864309222bc4925923086a32c3c9ea8350868f077c37e80b91e0e0ddc6af89b707da3cc41a3805323290fb6abd83ed2aea18542ab8a7127aa35121a3c3771abe3c1c1a38603961e2b943018a72868f0d1c5328a7114be488466f860b0642265c1b08a66868f0d1c55386558c520d421a3c321068e2b8c79193310c1623341b08ad8868f337c6db814283bf3db437e80b91e0e0ddc6af81df161e2b94539861515ae3cc40299195068e180e4db92a71569077e30f8cdb1e0e3d7432583771abe018c0ef8a6914e21854531856d0e8229b42fdc02f08450d1e325856d06561ed433f8ccb1eb1077e4cf88271332335445983fd0c3e07242fd842d1e4655ec1d9832b0ada4cbc4a187b50c9a2444a3540b980c61bf44de8d4f017200847ee88071d121db499a83792026038401087b70c32182c74c8a0713922b9c51f8a6714fe2b6437780470392041c093886110b633b459d8c5b2082) (ReplayFast.packedGroup 6 0x2a2a25ec8b516ce30d44588c790cc208d49608205226e12f48734c05920226ba5fdc55f22392fc61fb8aa897cf323c56d40cb819602123cad11b0f2907be36c86d103de091a5e7c0130c9a1dd45be4bbf956a0c6c550453783721fea17ac53705ea1a92599c5cd0e0612a4599854307392ee63858ede950b2a143a08a8088db2a4c7d5862900422a821a6c34d08da1aaa5d5c1b90c992e663888d8885eb0bd41688314972b0cb4197808492c325843a640e981d202125c2ccc11ac12dc626693b696df19d435187cd06fa41ec4d38479095651ca5b6c22b04252da62a1864c96b719dc7fb4b598c4235125a7c70522b50cce1998084967b0dec7b34b398a7e06dc0094643803a1a047f540eb956a03ac19b807a81d7190c33b86a30d4a11dc237821b042201c404280eb0b25190e33b86431d7a15b419b86770d461a9499d8995216614f439c490f95f62ce42b68643055619dc351890f2166294259cc677223e3334351833308de021259bc7150fa1037e09381290152037a109cf3d04261b5a58dc7690ed6004a589c57713a5202638c880894ab0cac1d74a47864246cc7ce490f8f5e061639c853d0e79038e195818501c619f43da856b0aee13bc155915f148e0d6a0c2c32b01220aa417183a9060228d40c2835f06b64c4488f87b5121e088c34185c900de3e6c9cb8512921f0244195911f0f6a17041118683121e01bc2898f9a830b0cac17182a9075228d420880bd22be15ac2e48f571712447c9ee40e38656038c1ac835b17aa0ea41d781b1030a004a071c32b148e2f54155835f0aee1ed434180852a8a02f41d58a55002606e4071808894ab023c20e86471b3a1f1c2df4a4787520ebc4be81b1146a004c323877d1b3a1f1c2df85c30f5e14e439f4185817a06148af816b0b9218f479c48e191c2336a2bbc5770aea0212510c7f90ff63adc0dc80128b4b16942d58621144128a61aa8592942303c42c949f98bae0de4079814093c712bc93293368c7f18fc7c249859dd2014a4bec3af075206c420e497b88261044009492d81d602123c4c3191b7d1aa60ec8b5d01091a9e5818a8b245e2ad22f1c46f0d5113be155878888131d7420487ea89d719ac801447388ea1a9a224c4a308ce13aa1cec5c10b7616f21a8c6a50d46087c23b8070835749948cc41558af615e4042408b8b8a16fc25485e2811306e474f40878abe1122042c08701160224009406b8b32165c2b585e08087010c38087650cfa1e6c3ce830500d62c3c0aa892d0109055655a89b706420e747c940858eca1c04021879d062601c40358b0f161a0c44182879b0cfa1ce439b85312492004c0ab87bd1316209c0aa81ab07560ecc0c68433039218545398ad70baa02142cc8eab216506ae33e87650e6e1ce41998eab06a105561f781b5035610ac21883cb03922a84539837501de3c52035c7db00871c043b2867d10161ce439b8b1910c61b448bf8241089a010c009806b02aa01bc49a8a4904e20ccc3da936909de12c20aac701101619f43b287390e6e218c3688241163245fc009806b04562c3403892ad156a0c846068ec480d71134021867d00da01ac0aa92bf149249b423986010666250a277cae50e6e2c3403893af0a3614645788f9f09de157c6d249358eca19f43cf892d8a321cda493c1590c09246e3078ad686a319f41a8490d930a0a0a3efc0d7040a0c646df8be70fbd238e3b8876f002523262538f7090c719f48c04819955a050c53548138e02091a407c6470c9212a413680129013278c66847f186422a9a3c5c74f0dae08ac13f46d58e9e33a2337c973130119b60f182468a53019c5d781dc889318cc66b806682fb07fc00289db067a05f47e843f3902237cc21b858685db1924323801284eb00dc01c8d0284bb1fa417687ec83d3097453f4169a81a1fec2a187fc81c716fc2e689d6810308d4806403d996e1d6c29486c0802f1eac3d386e71b7a1f9c59f401592fe2cec11a898716ce1b9c35e87a906de0dac0d0866b0d823f9c62d8c3513f2041c0848d43168e218c8a24013802600546cc4013802635fc9b640158026204c9b640138062366c3de8017002a004c6d4861f0c5218949ae89270ae6038a019c7010da900c600b8015002600c433780808063005400b8013008600f401894610e2a19340f485d3266a13c49b6841d08e209d4493856d294e15b400b801500262434464803319e2164c0c280cd28a205a488983f31b3109d600b80150026182c3c541e9a6ba005400b8013006251844be84490bb2486c0f4936d004209d2224c015002e004c4be8043007a00c4a3087151b0a04fc06082758c122902040c03128c21c5400a80170026010c7428081172a173406085c31d1219420f4c1071bd22062018c017002a004c01881e904ea202490d8449252224d2224c0311012486c2eb8013002a005c337935d008607a413a813f0892123c38487f126da0ff411a866d07d64b04496894d129e240445c8e6b2422249c86e8b1308ee238a336c2350dd2123c00b80150026243446480330cbe1e9c3d4866d0cd6485c45a88b7186a2d9c48086a50d8216ac92981f72116246a404c015002e004c018866f10124d72212c80f0f4e10920f4c013002a005c018866f26ba07a4404921a926f077466a8999227120263f8865526d9148e18c852283d31a243f8936d0062)) (q (ReplayFast.packedGroup 6 0x253c45c89b706e134be55682351a4a17242b58ab5155634ac07e85c10906512464a4d2b955a08d455a89b720e2336a693c94f16ce22e44cd83711bce336a692c0c115522a946a7860f156534562eb87d09a170dec0608d058bae1012680d0d3018133fe4039012999707fc665919e99fb14b4170883e99df4c4c10b80ec99d30334065416f8c36346c0b792430fd5335ea0b8b4c99a30c7c068834099971e9c3d58178998319fc3409544997f200c3fd4cbb81da1ed265cc661185532be3f292e88b53166c2d440a18c52028225ec6ef097932b632a8f84885300742144a1d8aea28722dac0210b6904ee3bb813a994705847654c898aee508a598c155295128462b68a10962f0cb458b45798af22cc25f3cdfd066115c63bb8dae82d700847e140ed8ade05aa042c0ed0109056e0ad808482c3058404240e781ce0212072c0e50109059e0b380848187030c042416b8ae2021205ec0bd0109029e05380848037006c0b54019803205aa08bc019022d2dfe5448b9f15892dbe577862115c5243e1988ccc81d7243c0754b5d8e2243325a7c3fd161d28767cb85bc914b0bb49b580308233072453840c5818a04622d4d5590b52343c45249f99e522b52422ca1d1eae02120aec15d01091e0e96d80e906b503ae0758aa08667155c5f7433186620cca3bcc7e10d5a0ecc3c141d780261de40eb432f930e25fc00a8b671676316c97392c102161e9c3d49167188a3cdc42141a988ee147a08ec0f306f2175c02a81451bca27e40d48845137a04747c3832f08ee471493c835c908b27e41bc85d71bca06a442293850239277e18c86610dc640da4d3c2350dc644da28ac5152421243618c890c92fb36dc67d4975819a0d2a486c2050f2923b65cd944f0dee19d483e85d719262dbc7e982128f9f175c3e747c98e06424c599811182224d623cad25907963d023c8c4ad07391e2e868834a8d9f007425689a68af71c0c254878b191112ae0dc8b7e894f15b42c78593273211c46ab446581e647b2152c021158e03048698053054a008406090d314e615f458193ab151610943848bad0fa111262e98b36854b353c9f342738d5e03040108d4f054a174c2e48e8104e6389a152cd4f00421abc060840506f60ddc05f93e70d5e39f43a88a1314962754536834b0caa03347518ade84e738d4370827327cd0a1e01080411c4e353c3a09470850b071c32e42738042010471a86291c4e367c3a8875b091e292c4ea827325520ff418c9439195a4ec2139c75100c2434c32a8a6c844f172460d40418172018459e80410ba6014c2e487051a9e0084142864304e61f1c11393e700a60a0c188864306260abc01083470ada0a947a782870f6225f481a844921de35b42cb861f019a336c4cc899f0fb2229c413833f2831112633f85fd22324f94181c8e30db10a962b68071054a1b4c7f586d72672238a152cca3251e0a92143c6d31fd61e442359076844f09e4113806f1bfd09ce3828272850b01040308b3d04561724010828502c62a82142c0211a9e17241a385c91a9e008414288b313324f9c66d83fd1df65202142c3191a06485c3bd4273850e0a143218313044d09b61fe8aa082c7297432a8a928083018413680410ee21dbc0b1404184da018438292770ada1dbc47182730f2a010425586d6808315b402081b3291d010612080410ada15ec303944d0b1d01060b2804084e709b438287cb1d2a1e3418182730d9e13ca181c70500c209b43e5878d08921e3c47186d7060615b43da857b010a163c26993488607018413688e3036615b4a47426d80c23a54382846504da0c0c0b186d30da2090413784a312ea02142b68ebf0b290c0e25386d904e6153c279416382c6004a136c46500c21c1493b856d0042090c13693552576328c7ae831116ba105c2c7830309a62432232c70500c21e5423280910486419c95d4795a4ee2cf438280210175119603087051d2a15b42328ca30b1e43bc94a95a682c7328c34087b10ada058c2bd81b90f2a1104acf858e88cb15b436986d104de119404784aba8e6163a232c01309563b5a096c37b1d2901860608caf06f6277c65780c111da0184382809104864aec36c867f169e12c2030ccb901821c1401080611a9e004c05c9035025a187c932863d0cbe4f9c66d899911be539ca4d412d804201840608705195e32e400980b908ca51946a78b4f211a4f9c4db812d132e1f245f34cb98042030465789a30e0a01846a780b927ce010430f94e711e22acca4d8fd88f93336c647930927a90106020808f0af6328c74e87c891db32bc060802100c2353c3a780b911c623b44d1c5730ba2044c4d148eda9ce23b2599cb33191132be6a78ca50042018465747a38da609bc3d14cafa9ce42e22bdc57b24cd23b64788ad5156623b454f4ca58172030261cc7b1065a30e2651c67f0d02021258bc377162d327e2568f52990f063416a835707c931d62b68da08d2f0dec34b4c6f8826004a48fc91f0cb931a61f787fc98cf353c3b14c618ad61d8a621c6472549236e46d8a70854f15dc15393108eff1df43bf8012920f15d400e801b0b9a12842de85c1036e241a4c2c71122b64eac1bb8984987f189477f4c39865e4dd49014c3380f629da615c48f1c9a343a602cc05129930863128aca983b2b9c2ac8acc982f2b942af8af098233c4c56b4c0fa272) (ReplayFast.packedGroup 6 0x59a6d0c33113a52c7633c8b1c93db19ec4f64d9f99de165c23b955696eb1ec458e8b9483db12a433a86f90dae480c0f68b749adb274c37a8d5f931a0cc26aec7f90ff610441764cb999b62a82648c60b153d31be03d939700d130766468f4908f61652600c67d29910eb60c683ac97e7339405d4b7796022a243308e92950b351453848d581762be23e7c8f11f6629c2135c6750dee1db45c78f7b04d651cc600441ba012084a175ca6701ae2b2a122c77318de1ff205dc7d7048a4fec6af93e705d62354a4187cf0e82292c50980bb083632441fe8bf316ee24348428a8497e71f5c12293fb11aa520c05d8d2308352f8e38a8fe091ab1f5c12293fb0176106c5f19377266a4f9c08f81c917e6235431289790c3e174c96548d58176106c3eb824527f64cd49f387d907fa235466d4bf38fae09149fd8be326ee02ec20d933527ce19549954be38fae09149fd82eb0afa3572122c7d7183a361c3de897f17ba2dec9278f351ad902ee6af87d727ce12ec17580bb27f609143dc897f17ba3cd46c387d701764fec6af93e712fe2f745bd84bb05d609146cf898716ce32e46b648a588023722139c997227102ee3eb80bb17c5095e403840f1886229205dc7d700424f9c6c3827319220ff405d85b10fd6233c5098a4b0eba24fc12b4273933202ee17580c1004209cc99584bb01761f5c01093e707fa36cc4598d8704e64cac17580c10b9215cc6cf8a85046a4b045f9837081771c5c1138115017509ce6c382eb1b3e1f5c247860b12f200849f38da1133236cc9608a850caa09cca4193150f9d36863eb802119be4f9a6cdc4a108ce2e4a6ccc7451dfe16c48ce8b609b0f0baca3a4d7d8abe2ca2175cd9b0fae0bac9fd8d9900822a146be876d27ce361c92d8b769b371f5c6be876d1cea4f9a6ccc7d712f21f5c6be876d27ce1d3c17593fb07fa1fac6c38b770796496c3078b87150a4ddc59e94829b0f1f5c17580b927f535f63eb8be30fae0bac9fd86fd29ce357c9f38d7d2906195499585c90fa2010405c837c9b0b059c0654d7d8fae0bac9fd94e71abe4f9c1fe86fd167a3454542837916ee01ec92d806919be44e43f6932b12f2187c8a08c9f08fe35c60b386009ab7175c61244af861610c2175c7d70f7a25fc5ee8b3b1ae235f46af93e707fa337c3058f3519b654243f58c55265625e430f8d5b0ae60b64175801306e212bc7334d718fae1ef44bf8bdd1ae230726bec7d71afa4cac3de897f17ba36149f3860b19b625e430f85731f1d36163b68b629afb1ef44bf8bdd0fae337c60ecc1d27cd35c6a0d8321080e1ef44bf8b3b1d7631543f6862f1adb18646ad45918a7e16426b4c7bd17be442a041c8e301061b62122cabd0489358e320863d0025357e3eb8c1d80422f8e30589789753188479347cf8f6e2ea41bd87cf27d92ea654287d727f62bcc6af823506f22ea45bb8be3274e4f9a5f1ca43139a282c1fe851497531f5c9fd8d6315e62bd46b48c7d1abe0dec1bc944b17522ddc8ea833f17c625cc06693e70aaa00842c98c1c9ad31f5c9fd8d5f128e22c45798d9f06f60de45d48fb716ee1d3c7139211100e37726b1c5d727d9357e3eb93fb0f9e4ddc6aec0c10c1e25e23e7cf670fae1f3c68a88070dba1c5c5f193e680c3008406080b9272e0184591c07b00d119c6191867082232c8c2e085bd022604440d54b238f5e2c8c2bb403f895a12bc01f4d5b9a9a2bd43a3893c9a9b1d143a080f89a9718ec72b42d38dfe0b4a697c6251b5534ae0579154996f32dc3ad926a9a4f117437587a717a6081c0ff8d689a4b1bec0244d0b863248fa65cc75b17992eae4318501149118de31b84010fd92a8e24189a894ef14ec5d5497588ae132a49dc1f712751f8e7ad808480d31f8c55280691a9e02e4559860b155200844ba85c914ed25d66a78ab30c162aa40108ab50fc62a942b6806901722a344dc8a2f13ee25d42c94a77954e2ad45468d4f156626e451789f70bae148c52f49698bae3e0a3f1c57d0fc51ace5ca87b480d3349465c8a7700d22ab438486b3100e4cd474490131a562a8c2eb8aa7151a1b1452f46b3997229dc6858a8d136e2ad40348709155a08d435985d3134a11d402f8379207613c44b48aaf0906349c63646b3997229dc6858a8d136e2ad4556823500d22a8c08e86e914be25a402381c91a4e4a0c35980fd1aba0dc2695c0690e122ab465c8a7720262ecc5538aa3023a109452f4d0b9a9e2acc5568cb914ee08d455a89b9145e27dc4db8514997301a43888cb9154e21c42e48ab31d121fdc55a4cb999720ddc546837b14be26e451789f71a9e2acc2918ab50042182c5544cb980d21c4455689a5154632e46148aa7100e2ad44db865519b2297c2af8d0b155132e6775806893db19e4042406980d200845548d4f0c162aca488c235197101a66978aab156a34944888aa313da29dc6958ab51a5e01a45534d2b955a08d43718aa7156a18a44dc8a2f116636cca098d2b2516042c0848d43192927b655389ed0caa297a488cd2f154e2ad43148aad155619844dc8a2f0dc2123c73495a9156a2ab46a78ab315561b846978aa70cc224443ae86291cd226e451789f71332186479a8fa69a5f2aac6a78ab3156a349455687f714ee1b8c69747f78b92353c08a8c1b0fed34be6928aad155608d4697861f266e2e2424180fd192a))) (q (q (ReplayFast.packedGroup 6 0x3c32158cf1d0b2507a645e83f724260a2c425868901762174a0882b10d1231f418d8337070a07a43d6941485630e143fb87e50fae3e7c9948cdb133222cc42588bd07ee50440ba921306360f0c1a18c7d07822eec5c8922304ea346c0ea82b090bb19f46e8484b863622f41fb83c3068650440ba8c7d177620ec5c8921310f2075410586c5849e000a1a1c343085f182c32743438d8a28dc1a18a4f013602641e083f7085e232c5ee884b019a072a425cea3191e28ea1a1cc7d07820c6c78e83428f5b19843bdc5ed12110d0e1a1876b8c1628fa1a1c05700ea01dc02c8073068603e43628a3718fa17942b6864f0b2648c422b8b910f7a1a544c3898919da24cc8bc8fcd0b8e18a451d43438f6e1b1451b807700ea01cc02b805918fa0f0418d83850c1628fc327856d000634941a1859708ae11d43de8b911466261c0fb8ced105645e433a86e518810d0e066834303ee20ac35686772b3d1c0e347916c8d8b183c327807500e6015c45e8c7d07820c6c203833f24265044068858102a624244368895149910e621c90888c7f008402285d30809180e38b90d300a61a1a1d7c167075d153e0aa8b3120aa1812193c667064e235a2a0c7b1062e2c82279c155031a249c28880ca8993039c2ca44bf803a1a14702443f85aa0634038429d82aa059c302843f16bd0a6e3b58739053a4eba10ad4130eba0ffc4a4421392a62b2209fca39012242ca063c70f183d01166a78045018e4ef46a78dfc808b031c09f8aa1042608542e98d4f0e2a2c3c1e58afb1606198454586e3040a029425f88a908ae30d45b389a71ace011424184f0842b18fc109cd4f277a353c9f38d4f042615b40ef4213818e1c0c74184a30cfa04fc8f3820386621ed209fc0b9027d078e8de8b94827f2bec0638a8b16061b8c330813f06561a9c11a88b516ce1afc0f18d231a9e180a0f1c4830f6617340cc85c1036e348c66e413f9606031c09f81e30406244c42442038c7e031c09f81e30b9a1eb45878b370176038e2b58a2901c5078e2e68be2827f031c6918ae515162c0c11a80c700a229cc08380eb0182174c2b68d4f0c0604fc2a8854f24fa078c1f78371116e31cca148d7683c7080c1d483ab094e0a6c0b28012827f1c5406085d3236e13cc04893cf0a8204ae737879e81d729cc5728f9f182e32b44b387ad161d031e0638aa101d629cc563812b151604fc0318e2a827f031c55080b902562a2c60a80eb14e6085456340c7905e031c6a78b0f017604fc38488831676132209fc7091a9e2c3c54580eb14e60cdc563804702562b9452b89e1143e1b1447c8e23160619d4826821320b6115c237822b03c607dc876822104be0ad41688ed7027e18640c88ff88d8b1c2445c84c9951603ac539812b15ca2b1c362810706322c0c1b7867516d9098e6e88b02818f031c33b8a8b01d629cc19b812b158e2d6c4ca87390eca38aa063ca8b01d629cc563804714ae278450f8afb182a08146a78b0f018e250444588ab08c6098c42e84c88d971bf443144c98e8e20dc1e5918f00222052063cac702562b9454580eb14e630546a784dd161e031c0238c7311ee240426486cb0cb21dec09346cb958e04ac57284dd01d63e2453944dd8906123c3658b02818f1f5c5458afb040a30540758a73158e04ac5728a5713c2287c0e483cb231a233c49887471a7636048f286191a362d2c18282df03be20fc875856d032219742c78b1b0a8e031c3cf421589ba2c0a075c82f0bae04746a78b0f23ce03ac34487411612077c2b6802f0b26163c07390a508f503ae417811d1a9e479c2eb8afb0e1203ac10a87af0cf219ec70a42158d4a1a8c237847703be4e645088167042a01c2075c82f15f604745508a8b0256353c58785d715ca2b1c075867716b62c0c0fb89950dd208d424780a50e72252c454463f9a9e2c3c56b80c10c1e2bc2095c84900aa212c4568ad7137a479c095884b115a2b5c2b585d10c7e19d436794c8827b03340d6813c8c7f174457d86fd131a1d046008b088257212c4568ad70b3618fc92f8ea302562202425c82f0b92212c43f8cab0b92313c031837c995715ac2e48cab266e17040db8c8d1d4532ae5458c1514e62b1c0238483158e29cc92f8ea308ae033426388f910ca32aa60ec56b0b924cdc2e081b7183938ae5818e238dd21372075cafb0dee03aa70ac0e70b2537b6237890e89bb2b9426e8ae5020e123c11a8d35238224943d488b91bd9382e0d880189c0b1ce439e853d0a2537f60ef856d225d30de048808d0c9a30da6f8ce8b095632fa6f7c53f1d1537b66968ae484131ec4340867f010a08226f3cc9f299137964078e029bb7449c89c4dd78cfe1a040424c31880206fc9b744658bae30c4073813c828b0de42eb814508c9308e6d18e1507de308c35446cf8dee1b3a652c5c90b9a174465290e5018202e46374ca5a1ca4e5c03480c10fae4ef43828407194a374c02086751826408c6eb874f166a267c41386150985375e6e980410e0a08fc5aa8df49ba71c142b9867d07321d946098d63024a004a6e8c7650e71116e22d869a81d303a40654dc98d121edc7c086df00862c0a5afcb5f05c61804302853b00252d7e0b28b5e9b770f4416391a29b6f18dc41f924322ed36be88381a696eb2dd41ae4da981ba00148dd4da59be24e5a6d1c56d222638542848605005e) (ReplayFast.packedGroup 6 0x9940fb805900e601d403b80570d0e03e21b4c22700b201cc03a807700ae0cec07c805900ee01d402b8073127a1d0431f433b8676293c13281f70c06018c51583690cea19b437b8a330cea026c04b825f04561b5c24180631456353c52986f70cea025c04e86a30796115c9ed88cf11e61312336ca571a9e294c44281e9145e36943b546039a9e294c3f2842e86770da451986f104ca07dc19d443b81320274314843b0cb90da61b4824f04ca19d437c86d71ee21dc4336436986d2293c6a78a530d2654b21b4c693146e12a451d8557090619d413281f70136025c3de898712fe30d45ee8c5b04be16ac115823f172e1d3c1b48a5684cb09945158603149e1a3e02c807700ea015c039905b01f20814343c6ed0675180e301863f9a9e294a301c05900ee01d402b8073044e137449e4501a72e28fa26ec07700ea01cc02b8df51a99132e6a78a4e84cb09941b1c0b9149d099626580cd00b201dc03a805700e6089c49e809b012e026426e80f90dda198c40689871312262c61a8c73104e09940948a2301e628dcab4836307fa493432744dd8cea1ef44c38ced0d561a9422b86dd0df245e2265c7bd1316209c8e193da8933115c8bc43e794ae3f343148ca514750bee1158862844f2174113867d049e218c17d84da86771eec5e4909086133314351933b0a36555a177c67d05cb1d94152c7390f3a14041778314844f089c37e8a4e844f089c4c38c350549089e02c807300ea01dc02b8227101a03e2152c6dd0136025c132822b0f7e261c67686dd0cfa025c04e87650dfe1b6c8808a32844f1bdc37c8a330dba293c33e8097013a1efc4c38c3519da424480884ca841b19dc70c41df9fce08bc64a852b0931072e33e921481d720a44bf40459a9e4ef402282e50b3a072c02282e51a9e2c3c53981df24ee0ddc11380eb15ca0a9472e84a7278a2ad20efc2e5039631d46a781de8397353c0e581de81d7011411380ea83970114172856d0b2603341848ab52b4e1424288820d14e607240e58aa101ea01c41bb863f0c0508366a790d31422039c1f3807106260832184c2e5008a0c242ce8a7286130b942b68593008a0b9408f80cd1a9e2c3c60d911f1542441c35483cb0c0a25742888c7d040623345da8a3c85cb0114417857d0bae174c5d68a73158e0c24382833b1542353c58782e51cba32b455a856d008211fc354886309ba187c8f5433b81720c2641785d706760c24550433b9a9e2c3c0228717105e174c2eb805306ee1a1c2be8bad14e6182c578856d0b920a9472e8ab5267a368c7ae8c5686132c0c53989e114ae15f42e485d3175a2b1c1e0892f1196228c42d8309014a2122184ca73066e01141278a1f14ae07246bb82c523ca0cec184843307f20fec03f84e391420c2a1e0c48f020e2cec62d8d031a6a4644ab08d5509c50b9685d85d70afa2eb42e482e5158e0cdc38883cb06120fec5398cad0ada397455a83cb0fae0cdc4f08a5706862c0c1e0895d1bbe03340fb8597105611bc9cc8c9902cd0f0624788a311562cec62d8c73236a033c6bb4343a30a4132172c7d70ba64ef205bc337046601ec347824f19c6009c1a188bd07820c6c30582c710361bcc436890905ca02dc00281d514b11a3e63e910485cb338c45e9213282207542f680b6833b338c1638027068622f418d83f7242650440ea81751076257c0ce89090bda1b1405b419d858e1a3c3938748816f338c16383c10686009c41d8897106e21dc40d886d117a0c6c105874105ca02dc0a98079033a212a415c677105522060fb8e8e90970ae49094703942e276459645918cee5082119c591004204941a18c7d07821f5c18d876318ba3e6430589c90c3208cc267874510a221dc68d8b91067e07dc82d8ae912e602be066857d0aaa19cc057845708ea164c06e8abb023e1ef42f089870b3633b446c8009032a082a119c0210c1618642c88c5d0fae1d8c57587030cee27241e08343117a31f418d8b91067e2c7c16380af08ee11bc68d8e0518c608ca381c5910042182c30c89c9068631f418d89091b76489a2c8c021024a0d0c45e8c7d07820c6c3058aed139227c430c87470e8218545a5883b106e226c44b88511a420cfc34a8da90f76317c9be4125824a212c05d88bd0b6a1642379c2c726ca1c0a2dac807266a33943b387fb07de06e4909828b0e761e4c29d925f179d049609281e91f0916468728125909607a463e83c1004201144418705008222042da8ad710c604941208154824b0084022804107321c143b28e830b221bcc9b68a73223204942ec851127c922060108c7d07820c6c4404883804231f41e0831b018222062b682b103d2175c539857d1cba2eb2425c1e9109622040108ca515ca220c06085d71cba29ca441c881004207a4022871118fa19d44d048818c16212c3eb87630b92175c994887f9cba299a255d2650955212e63e83c10fae0c6c3848b91067e07dc06686a50f5e19d42c987d381821d8a3d6cb57046a1f4a3bdcbab0e7107a645e831b07ee484ca08828b10961a2405d861510ba07a456780c10cc21dec56541e9909631f44e587e5066e0e1461983f7117a212c34480bb03d20c6c2b684530c3e50440a391cf0bca484c145885d02ea0f0c1a18c7d18f20f0419b83850fee336c4cf88270562174c2eb864d209650240c886e10cc2326c4848d1b016e)) (q (ReplayFast.packedGroup 6 0xec1998a1b1d9a282c26286dd0dca1b9c4fd89ef043a3c043f0433386c6285c01c803b1d9a282c1b989ff06c6285c1cc89f3007200dc01d84c50dba1b9c19989ef143e0ff41b888b516ce31b49b18a12898b0d8c50b8039006e1eec1f3c98712fe2d9c1f3433380420cca1b9c363142e0e644f98049140600e401b803b261e3b345058373130e25fc5b38b3b1a2e0dbc4fb87a90d7e38b437289ed13f612762e39132893311d44f68594885f1c4c866439986e625fc59d827486e743841b1c373100e0d8c5058d4f1436287c01c803b0732538464a4399806e1b8437189fb13de42144f581c907fa263a1b9c807143e0d8c5058049140600e401d89f307321d445098373192a1b8437189fb13de173462c4373943e00e401b894f16ce22e44cd842f06e627da217c6af085e44e4503442f984603021cccd4f14361984357803900761b0c5b3899b166a1fac3f4806907de189450380c10e82368c5094363885e0e641b187e50092280c01c803b0e1201ec034849918da284c7368b5b132a19dc39c873d0ed2111c8598573121d12664f9894f117209d21ccc3990877353c50d4399873210be4038a1e87cf2cec97295028733012450186af0732281c2b980c121a627ac01c803700760ff41b888b511662d9c4678c6d21f6284c71c806887331c240248a03006a00dc89e89eb093a3f121b1c04914061abc1b1898513e50d8e0248a031a9e286c35782b113fe0304199c60f140d0ac66a78a1b0b9215ac13a831911620f2c63e82b080930da450f8399100e0d8c503855f006e00ec1cc86210b5e249445c886506d2287c1998049006a0f9c4f786e913f64e9c7e289ea87cf362413a89f28733285c1cc8a1b06661b7c50586e713de1b944fd8363140e012430789ff162a2f9432f821d13e60f9c2af8b1087cf0d8c503855f28d10e661b48d7f143d0da61b18a070abe00dc01d86330b5e24044c490e106c6281c6a7836886670d8c503833306d3182c50d43338666353c50b426584ca2c52199c363140e157c19943638042287c6f48021143e18a401b803b0b59012601c803700761b741b18a0b192a25344808049140e008450f86290b5901260248a170e2a27ec01d80390dba0d8c5058c0519290d8e0248709142d012635787b70092281c2af86dd066733cc58843178f5e099633d86790991097e1918e1c8443015c62d907302122f7419987ed04ba0d948b1415785560a8c0b081570a0e01c20d2cd4f15d9027694d87368137526c657409981320dec7ee40998e0a19f43bb809b07321b4c120809904561b442418021013a06945718aef16de157c5d48d45153e1d8c03480ed1c59069604e87050eee19f436884830da608ac1cc80990042182c56c8977034a079e05c8a94834b0724793898f0c3e0fbc9c8409d8e0a1ddc33e809b0042299c3058a7081371b446f78df081330bb4a364097820e0dbc1b887ab034a208a026c0570046455c026407580ae008c01a8b4c80af01d432780570136195451d407580ae026c51d8099013a01d202bca230442025c5278057144e03e61bd8d04813703e404b8a4f00ae289c04d8a5310e2079a04dc057144e025c527825f06ee28ac18c837b14460f2c04d88cf114e0cfc68680cd1d4628da12fc097149e015c5138221044f1c5c614422181f2025c52781e7946e03043048a3e81f3025c52780f9017228aa07cc0f9044228ec0f38a53012e293c02b8a2701320ff49b7898f119a232c08381e917ba288c5178067167a1402110c1e714a6015c5138097149e1c141108beb14560c6404d83cb119e182c4538a3f0c2a15cc1588a368443294c04b8a4f0b9254b20f3c097099503e602b8a27012e293c3828099013a295c327842f14a6200c34b8a2301f2404c51d807580ea157c48f409783ce193c52b809707de416430f8df90c16294a0f3c3fd012d078e4f68596812f3894ab4407782b601c203ac6210c52193a039cc7f024d016690e820f01d9015e04b8a4f00e601d402c807700ae078c62086e70f72261c61a807300ea016403b805703c6310404b8a4f0dce079a04bc0970c7d03e63048a3681370f2c9ed409781f228ac04b93db2ad20ecc1dd83ef145e0cac1fe8a5704ae201c3fe87fb12862da204bc07300ea016403b805703c6310404d8097119e232c469888717ba24cc11086dd0dd21b8c5198a43044e3a2452b826503ee08d412f426580e601d402c807700ae078c6208b5b1a6624f2113c7d707ce174c112c0210ec50886443807300ea016403b805703c631040f3c09b012e546207cc07300ea016403b805703c63104127833707964f6c467888703ce03e4371888e83cf088452583cb27b6233c45388870fae01cc03a805900ee015c0f18c4116b607dc84886e903ce28ca110c3cb27b6233c47988a7110e1f5c039807500b201dc02b81e3188235340f38a330dd242440fb84991d61079e38487970fa5078e03b807500e6015c02c8227127a099418b81e31456079c5278d4f14a60f2c9ed84dd119e07dc7a041e7844a416c0f18a2b04ca0c5c0fb81e714a60f2c64193da83cf078c127826503ce088416a82250dea356452b807b087628bc6af8a3a844b078c5158265049e1a3c0f3822483c70d8c132832b145e078c04d809907e231c4218433b88ce163a0f1c265049e1b7437881e31465099619d8369149e) (q (ReplayFast.packedGroup 6 0x16623e2c1c924aa1f021e8c6790cf6039205ac0b50219080610083d11da5153e4f089d10ea227520f9c1f30ada153c94e91188a9f25240f9801d02ca15b43e2854f0b1d1f164a48165011a00844a1894b0f8a175c05d83468b3b01149ea8a9f068e2d3c57c87ed0bae26642ca88a7019a0d042ce8e50928725240b2808d1286252e6b18cf0929307cc2b685112231250e01087c5128602ec9ea4943a7f602ec49ecb4f188e2c3a279cb0d15f62e7458141f382ca33c40f983310ada06e40db84f3223107ce2b683311f1e06e40b283b103e6328a3e2c56d27261f144a044f382ca0eac8d485090f0a13cc03847c5805e11bc33c801d0f8a4e4c0b2808d08820cac3518d2527e91f160b2808d0ada35443e28cf1223206e449e8597128214142888071055e06348e449419aa2243c651493d8ada11bc48793988f8b05942b6893d08de0cc448787c5235124f62b68d5102ca4e4c8d487b106561a8c38893f4926305540b38604805b00b44cc4927a53e032a48fc7450989244e57095070c420084576490d8be61e0c30684c891f3071c0e18f0d098916ae81785aa91ef277c45848f38a0e1cda46ccae91a1e2aea40cc81915b9234e1cc8ab8916b0f248ec48ad902e22cc41848a98c0613121e0cb8b058e210a12fd47105e900d601a825e844300d4110405780ae0f02381c0570e05225602b9226911f00d402b8d2683f700d402b81fa9117015c6cc4887806a015c6db488580ae00d467e488380ae00d466b486580ae00d44864515806a015c28a479580ae00d43ca432f806a015c197416f806a015c0b7478b806a015c3c543f3806a0fca211c057084505f602b817c9097015c01a90c0891b00d402b848c802b00d402b8014909300d402b91e0847b00d402b823c869700d402b834a8d9300d402b86c88a47015c01a8522851f015c01a828e9087015caa442f1806a015c17844cf80ae133a41fc0351ae920ee01a8fde9073015c81e404b80ae012a41bc057006a3de2418c03500ae20c241ac057006a3822417c05722f920ae01a80571c2d20a601a92049047015c01a9526903b015c01a8d069037015c01a93a4829700d402b814a902f015c01a9258902b00d48fd4811806a015c921414980ae00d40a447d580ae4be204ac05701291eb602b80351d211e5e01a80571f751e0e01a90268ee300d4916476b806a015c506476980ae00d450a474980ae00d48d2472780ae350a389c05723391c1e01a8df28de700d481c46c580ae4122361c03500ae2d32360c03500ae3422347c03500ae3ed2343c03500ae43aa005c035001519b601a88168c9f00d4408463f806a2052301c035168d173e01a8057165516be01a80571085169e02b8035107d149601a80571039140601a8057107101fe01a805700fd137602b881a8997015c41d405d80ae0172264c057106d131e02b8b4a898b015c68d445d80ae00d441a443b80ae2cba1f3cdb526290e6632a8a6086d336cc66a9561262a29a21b1c70906a10cce3748cd285eb2a245808ac529f61ba43d642bba93e40cc54042b196ee2be213cc057006a123c19787be84eb0c8455841e999b62c0a0b9c67f0d024a7a088c06d1c0901ce2e78993095226342e086811de500ee02b8035117a0c8459a8cdb080e3fcc75d923f0a5a3ed403f80b50162225c4848edb072a0aec85a4039871a0e540b990f0806f2e543c14035807600d450b81e904ea27cc01c803700e627ac1b883fd143e008450381112712280a0f4c035181a285a088c55f006a285c5e18b108077044401d8a1f007200dc4bf8b3b1a7d044601a90e0818f33e460c40498e0e12a42e78110807727fc0108609140d00d60f480c7140601245078035006e00ec13c8a1f0042201c5038d5b0abe18844f585a70666249213cc0c706d2280a0f4c9ff1a9e185450d40c78092283c01a80370076031c50581e91f9e27ec13c89eb056227bc37782f513fe117426388f9066721947e242f58092283c0f485c918490ac613c89eb0092283c0f48039006a00dc098870513e6404c17a89fe84f3012450781e91f9e27ec0638a0b007200d401b85d11b9e27cc18c82b104f227ba158c7050fa909e6377820518ed07a66a781e90b92286c30a89fe83d3031c50d8049141e201c05c8a1f13e609e450381e913de374c02041e9900e287c0638a0b0092283c05c89f304f2281c2b986fd049e07a437789fb1b821f241be41e9900e287c0638a0b0092283c05c89f304f2281c2b986fd007200d489b88851b0e07a43b2867d1bce01a213cc0370c4a23f2063c43b04f2281c06389f304ea22c463e860f235643444ff42798092283c0318d4f143627cc13a88b1024a01a41589396818f01240318a0e80930d8c1998049140609e40638a0b0dc21b8c4fd905713dd031e0248a0306c60ccc13c86dd202627fc01c8035006e031c3e589fb0ba21ba44f589ef173227cc17ac319248909e61b18333007200ec1f3865f0cd219845098a0b07321b043a7870916b61e743e687cb04f20bd21f3d5030733253c45c804914060d8c01c803706de0dc4190806907fa095c50f4363873227ac50b803900763b3450587bd12fe2cec3578039006e0d8c36e86e50dce340c4fd89ef13e6013c2924399942e01ce01a8037039201ca1b9c7f90ff637141764363807200dc1f34333873227cc1b18a170072) (ReplayFast.packedGroup 6 0x16c49e887cd1ab60df226ac02118dd01863fc8021008a15e403483f71d821c7c06488030182018433a8b9b1b2a513c42d85dd0fd61d3c09784d50f45200e3fc8021008a15e403483f71d821c7c0648db91e0a1f3442d87eb0b621d3c14393d11c2204bc33a8fe90f4515e63fc8021008a3b0438f80c90c3e4e5c2b681f31b723c141fe88030122216c3f585b1050e4f448c28d510af235c242dc3fd0aa211b45f48a6490070ff4029871f00260c443ce88e31af6532c14188a303ee029423647f98c16015a3c5c55115b916e62a88a7c8b6b2b7c2a8c6290c42011401080568193154402286291f3e187c37e87150e12032406085232655154630f870917e505063fe87f908261dcc0a0452383e615b499f911f16360a8c9498be70e760ebc924945489eb4b1c39344df961a2b1c5818a73151608d45cf41ab9c0612a432081aa84ef11d418b8e2884af1ebc2c942458e32154427a41e787ee2d920d2c4cb114104c6376820517ed049e1e583452346033434d84570b31015e13b8d4f12f2015c53f8127152a09dc57382051a9e2bbc03a88070ece33940988069144214d43cd8319014a1bf44518ae91676137a098c9f1114643945de85b4824f069403481310e2a2aec13b8ae701722ba43308d4f15de01d4403805714fe049c1f58a67091e373c56c41a582621c5455d827715ce02e4574866100ea201c02b8a7f070a3adc122861f05da2b642128a131966299a098c27715ce02e457486611a9e2bbc03a880700ae29fc3db8c930f96299c0938069048a095c30f8a130c2a283a093cea5104101d602b807500d201ec3c58acb00ae049c533837913ed049e022827715ce1edc0d28aef01722ba403a806900ae29fc4e4943b0e8e085441140e38c321b0a03ac0450f6e06945778075152a09dc573805714fe27241fe886480eb01143c58acb0f6e06945778277024e2bac02b80750ba611241bc80e3142e299a03ac78b15961edc0d28aef024e2bac02b8075023a299a093c2770e822b9a03ac32b008a02e43c58acb1eae01d47ad80850caa3a8c56c40758aaa15ac8a080ed15b23f6c5d788d880af1edc0d2876300ae03e4533405783ce3b0454a813115d209dc57381e71b722aec08f89c91a9e1c5c57790130c322b644bb81c900ae263c497885b07f20fec3a391e500ea049a098c1e7023e04c43828a9520262b644bb81c90caa01146a78aef0b72263a0f3c523152a3cc408f81e71006231c56c48038a462a544018aef1e0e32b2401c8030caa01120f3c1e70a4721c456c89c91a9e201c5778523008921c64e488711d462bbc0668807069601124aeccdb008924ee96887ea84ef09dc17588070089027e3878c5906ee0874798809f192e25721a4c6770e221a94351821108de0cc465d42eb9392282c57782eb14fe0ff41a48063152a496c28a87eb095708ac3a7823e86932ba449d834905d629fc5058aef134e28321a4ca0b15de24ec1a4806309562a521a4c93b1416299c1758a7f15de2ba41a48a0d941a2a52473c99511cd28364e485e387fa08d428a434995d2282c3f2870915de0ff46568ad90ad617246148a0d0f622e541a485e2941b0bac53f8235141a22cc6d9837101fa33342e08aeb090631b2506c9991435257610e871106ee17e412642eb85d624ee565878b94162832175c2eb2522014c5058aef0956257454a44ab94ce2724291878b15b10bae5058aef139242142558a9507fa0c641a58795019a24ec17544ab94163cc43b142778f6e06942558a6704ee2bbc50f8cad15b1287e384827715de32943e54a1b8b6233345754a178caa2b62506c61515dd12ae50684ab15d12836a278a7f04ee01141fe89c9046a282c5778515152a1c246494a0b8f6e069213bcd4f0e1209dc56c887fa0261d8a13bcd4f15de09dc1228a0b10fd103e2d3891e848b01a420782450ff1282e6a787091d1223b62eb876289572e6c2e888ec84ef09dc33a86f7095630b213bcae90c3e1c2413b82ed0eea3aa47ca42779a9e2bbc3848e8914162bac33489c915b2283455d848f142629fc783944f152a299c4bb83191e4e46e413b82390c32158c50ac603123d284e56c8235084a1ba46158a670bae1912507ce991595282e33b8a0b0ece0dca505cce50cee1d9c5054a0d976642da505c7fb14ee1cda503c091011a19322d5c7ab171a316c2d547f38cea1fcc3524a03910a13122ddd0a91c062edc37f876f0b7527fe5308e5d157112e623a84f109ea14cc25c8b14822f15ac2e48c1d04ae170403793f1022e323466e8dd893f7201c5be88610a6a1e6a26fc23516ae485c1f784df0089269e2eb8379134d27de67a811c91f723ec26249f3a39219424f7c0ed0b2d27ae11a891493bf15ac8a349d581221dcc87149bd810a164a4d3c0f3250e4d4407649a1812202349ff499ba37e032a4c9c7af1d7a03b20dec46f0661050632681bd0025013e07983750baa013c43392f10281234633f88d0930b1ecc02c49678c3e18942fe8aec923303cc1ba821d16e9154e6b08dff1232154a2dbc5b70195190e32180ec89c701fc271495d92ba4eaa4b0c60b15d1245648a91388437086c5f2495f9d1202fa135c6751fba201c3b6826b025e14cc3d146438482190a4aec21d24ee0ddc710858d16e9254e10e9234929f321c355494d836e33724a5c3b9129301744b049438baa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fc06a8075025a2a2203ac08301322b5408a93970c1201d208ac11501aa01a401f8af906322b140418b0f01322b541da89cb1b62228c4788b3b201a08ac365411585d60356041809901821cbc03a40bf807e026456a896f158a2be40418a71169e045458080c10cc201d405f832501aa011c11a888d032a18443b54195832a12244778b8d2581035601f809915aa25bc538811505e62a7c60d8a88817f00fc04c8ad512de2b141798083018201d42ac8af916021b843308b0f13ba02fc48488d701aa22c449c921716ae08e41e042f381322b5406b8319017d045608a82eb81722a7a08aca71158a026456a803f15f21f7c544870512bd02fe041809915aa00fc57c8b010182198403a855917e9026604c81150b92020c05f4099822a026214dc81109890996a8f808484bf25f47f9411581f2097c08a82650e2a0472132ca89160208d40418b0f007e2be454f8c030e2a12f4562425f8dfa045654485d7007e2be40418b0f1a2a2d3c1bc8a9f1ca20c6408a8ae30ad6097c58087c9158a1bbc8518c7d1baa272c32f8ab30406278c3c8425f8632099208acd1506f22a7c18c803f0bae020c5a78a8915f22c3c08a8aef0ada097c580826591ee2d5a12fcd1506f2020c587803f00f62acc5448b4f153e0c6408a8aef0ada166c9ea847f0b3a23f421480fd0662039c6c2411593d62d9448a8b0105f623c201fc03f01060d1c0418709007e4f545878ae304ca2b141fe825f153e04545448d192936336c04d8cd911c226642418b010cbe22cc72186d684bf020c01f8ae304ca2b1458789a72936018c66c8b00822b093c384803f04ca0454580867517b610a409ec9a10835045654f8319049e020c58783fd007e099435782f504be1d3c33b906116b500fe14d8063007e29c454f8709027a0454143c083161e0a1c56a413d8ec600fc38481158b92257a01fc29b00c62a7c132811500aa020c58785d1063200fc03a83ed2272245447e8999045603f4453823f11c6416c30481f715aa0d0409e8b88807f1b3c2e887090cea304c03180550ae6268c1ce8e7f007e119423c429b822a2a243848265158a020c5878b010dd20bac2e8913d153e0c64a7a89eb160e2bbc33b85f5018228444d1829b00250bae38482f2822b1c2408a82eb05e7257c2e487d285d71c2408a806312be172424888da84d71c3c2b980c10cea2cca132c26b0e1e020c2e68b4f12be0bac2b5847504c90bae03e8a9f063242145448083161e09ac56a807b15664e5c17583ed13d615644708b010cbe15ea135c26b00c60bcc1a4808300f60ac21a4c08325ba0d1a179c69304d50ac63b1939715650a1e9cb909900d109ae5808083161e02642ec908500fa2a2454f8235063224545778277018102661a380838106008404c85d30ec5026604c8e88822f0bdc26d40998e2a020e562808315c6008402b855f16de201c08b828704d63c1c57c8099160253cca7d86e10cc21f344928e4f06f622e43a78ddd297102661438f07153e09ac010805701062b8c2af8807185a02641f7869706321f3a143c11701062b8c01080570abe0a1c43988070f96008447642878eda51b450389fa822f2b140418ae30042015c2af8b6f0dba1c5c38486fd15122be44888b008107201c04181170e9e1dcc3ba801305da1ff42098069050e1b7438b870905610a1e403802110fd045e0418b01100e2b145be87fb1aba192417683ef00d20bcc3ce87170e122a242408af9116e12f43308c73153e0fac6e7848314e2046408b80470252489456a85831bd5020e40386fd0eda30941438b7d188619242d98082850f201c616426b80421d8c135904d0042015c1b08ae30abe2dbc3888d1929e62c0448e880717322a7c18c8a8515660d244b98b0684d7008402b836115c6157c5b787111a3211bc13594f3124a22e44038b990f9652e42c48a85050d09ae13583618e2233fa143c3ef18d22acc3fd894116d109ae388826a84f719e42ba8e2c83b319e422386a281930cb45e84061819201844038f9e8283034406c88a88193008402280c900d2050438b81d9017211b409288b1132e300c59a822b0e9e218c7eb82870b6907660a08717019201a40608d1903b211b409288cd0aa222420ecc1410e2e030468c856d0192187c7988053275602ec7ad81d919e253f4a98827a828303240348321004201142dc807b017203049e8922f116222f42b683f70c3e114a064c021008a4e5c064856d02824f4437e80bb230a2f6a0a0c021008a0ff49cb80c90b6a15b40f985b10e824f4c3848d510282269c1958e2d023619e44f68d84828311b442d925b1a2a0dec2dc40c98ada187c88f86a880c3187c06480610b6a33947cf814100d24e5c3e585d30a45050603085b50c3e33947cf8045070a0fdc0a083210e9e1d94a5680c1132e15b41b041418c3e01842da8ce5008a0fdc06487b7064205042dc8ec108da049426a88b1119a265c9e88ff31d8e48fc62a8b51047616bc1a588570aa220848a441418c3e01842da8ce50776011406484d502824f4226ac3850cfa1dea0a0c991060a1e72030c61f09aa3e7c0a0806906420eec634805700c216e4a36878b0cd248bc45888bd071e17c491244d580c216e40648021008a0ff426a846d0f9602e49e885b1133236cc0608e730ba61ba467044d5804201141fe80610b72032419b925b09aa) (ReplayFast.packedGroup 6 0x2b9c36f828b05562aa457887e107660fdc02b8aed0f76260445e932488e7028c574868500ae2bb42398aa902422a543de897f180e2cec9178a7e88e711cc3b38e6288e71a1400e805715da11cc5548d410f0a0ecc0c384d500de11dc2178c9d1cda2a540fb86dd1da511ce578847315de145410b955708ee417a239c0a315d2015c576847313021eec36e86e50ac111ce02b8aed01462ba434280b7152a11cc3dd897f1676301c0408a7e88e7028c574805715da1b7412886df12e229fc2398ae68ac3433455d419d833a54f20f8c1f109b335043c281b3030e00620f8c1f115521d9c325856b1eb6145213ecd8b071907c63428f730d0a1ce40f8827d164a192a13ece6315521a1439c832103ca1cdc85989bb1552028c574868500ae2bb457787bd130202dc54a8f5b0d5615547d68ae6814715d42b0856b014615c42ba87770d0a007429c8739096242cc0f586d304fa13642cc40a38aea1ddc34280a31c1915863bb85a116a515461f7805715da2bc4342801d0f7a25fc5ee857904062aa42a885608af3323c987457595e2015c9998aa915da15443de897f0ac3015c576868517ba33ec98785a10f69154602b8aed0daa2bc22a0c62f12fe2f7459d85379d76207213ec53715521ddc066805715da04842d08a9501e62d4c533827d261d14de3bb8e628a4706fc08181228a2b048454a44ff8e861312068c3f1076a0c644c0897f18fa22f459d8faf1ade3b1c19f8011071e03440cd8153121221ac2ad863e885f49f423b86ab042e0d5c4f74421885e2b9a19dc0ed06761082278c0ed06760e82271c6e70f7513861158c0289af0f2c28a831910f51356a8a8e0488773fcc91e80ff08750b6e18c8eba82af015c3dd8aec80ef0aa415181570026140c95e807684b72b6453389771e59094602b8aed0de21b9c3768abb15d21a4c573423d8cc232dc441419f843a0ebc61d419382121c9a0b8c1030b4d03561fd85ce81570ed418d88cf119a229c45e833f071a369c173819f015605c406a4177876a0c6c4cc8997133e229c63288bd104e348419f87bb071a369c21690450856096c0bb82db032641aa090c3b506360e1426b83f1094e26044bf898b047a065c63e8b3b104e348419f8ec71a2e4114215800f04a202a409084d489af015c57687bd24c6262a11ecaa9130202dc577898b104e25fc59d8c7d076a015c576831b047a187c26b8e5515d20fc40cb83c1167e189c82284e30855136e44c830a89af2aa418d83b5130231f419f898b104e25fc5ee88bd15e22fc431d842b085a369c0bb87710156436a11ecaa9047a015c576859b0f7a2aa41da831b130225fc4c58c7d1676209c690833f1e660fc47638d17208a10ac8918251001e02a426ac10d0616227c42c423d80ae2bb41da833707e20c844e48ad90f7a4f7c4c0897f131631f459d8c5b104e348419f8ec7208a10ac0fb90d90456074c128800f060a29fc185823d10122264357883f11b112fe0e48a66897b015c5768ae708c62aec332869b086e2b642b085d50f7e25fc62d85a4897325fc62d898716ce2ec424a84ff108d129e02b8fbc893f06540fa884489332b9c0108afa81b7161caa380da891312a42bb85c488ff187c4168f9e88e719ec239442181da163c2c98471125a01c21d0c0ed137900be0f9802f0662059c1d891cf0552004a14ec02f06620a72061cb2510021ce41d0856b0e721cdc21081f1148a11bc06185c488f32e5442241bd837a1502232c60b00ae15b43f1859288a7014438789a50ba611d425c84f106fa15ac2508499271d106e0e580ba84ef175413b4419a07e2d121f6c4130822004c3b98b730a761cec1cb87dc87d712a424f43c184760fe41b541979316209c4bf8b3b07f6065c21642df85be10ca133c6e7046a3dfc3dd40238046009c13343af87a24e321cecef30b890dee32c842308590d8618c898118fa0cfc4c5882712fe2cec82289451b021324054908286930ff417fcbc52466336a17dc597019a1de2179c5c72769086e18f8150824b01141e58615024a086c2b687f8824b01141e586150436049417988c700c10bce30a83cb008a086c4ae8999114e164c06691aa843703045318c2125190496022821b00c2049403483370fae164c2c780cd08ce0cc46d783ef0fda266445391aa84371f5c02283370fee0bd402287d70e361fdc483833105e64f3c20c82fb094e086c05d42fb8ca221f42df42f5920e0cc45ae911f05e643249e7841900262c6c18882a905ea1c6c97682830f3e135c2708c890b290bd61d782e313e655f42df42f38ad636bc2c94125808a0494a9e42eb855635047a784be85630ff41a588ad019a15542c942878c6e18d42d34105a2fe0412135c0a906d9092e39c91970f41092618c9246832b092412582ff1cc505a627b8a5080bf014402f92d8825b201c0b48537179d04566ce82ed199e1fea06ac15310d2173a05fc06119b5018e13580c100c6058a04dc3b707721b0a04cc189039d020e6a7803f807e026c538908501062c3c04c80d501722a7c00182b08137026406a80b9153e0a1c3b1407582c20eaa020c63704ba173a01fc0990082030405c809900824e5c034803f010601ea020c0990ec500fe04c8763013200fc06a93970172236a01fc0990fa601d42e887050132020c587803f1d06120c04d403f813200fc020876280eb)) (q (ReplayFast.packedGroup 6 0x2aa40268e2c83c704843b1404d82422bbc0268ae700222a543b1867515d2129c4c58827130e2d9c33c867b0f5e197c4f681e314ce2084554859704a327b434f8bd683c7015c57689c9123229fc12882350d7e120c0f18ad904f22aec2ea913283c73bcc5d041d78f5e11dc0f1416b8f7a02c619083f1130225fc4c588bd1676209c68b838d071e10b421582b7016223e2051c7b1069a2e52026c0a3009a1d8a051c05715da05ac53387bd1316209c0e48011152a028c1d983db085a0fc455441d38f4e1a444e7416b809a2b2c0088a9500ae2bb40b586eb0dbe1bb43458abb15d229fc0248ad925f60c843b18ca9155105ae5788011152a075c02b8aed009a1ee44c088bd03a6197c3d4866302d62bac3b18ca90e72344455441d395e2013456581d700ae2bb43dc898b104e0c1c32286170ab6155c2ae87ab12fe2cec08f8011152a27240e9842d127e070c80c84c883a725fc59d811f00ae2bb44e4819707e22aa412d84c910ae18fc086836f047208b40e98ae914fe207c28a4307809a015c5768acb0f7226045f6811f00222a5457889c912120c844df83231552096c30b825484b71d1c7038aee84ab1324424885101b5075e02690e515de0ecc051cd5915e101360088a95014603cc02b8aed003a04840268a7f0dda1a2457889c912f2219c9c4859715762b64877857104f22ba2051c05715da0484577804d14fe20344c58827131231cc4bf8c5b1676028c0088a950afa272453381c91c8a075c69d842d0c320c1c26484c710a2037c0238255157613c42e38ad90d0e096a0ebc1210fb22bba0abc0f328dd01360088a95003a0484577805715da0dfc57486df07da2aa419581571316209c4c4893318e6093c05186190822115c0eb8597019a03cc53381c90252391402644118e8e10420ebc0570976007422b8597174e033407981d7010a2c9453380fd089e072409485c5098232c2208c9c90c32131c44d805715da1b7c1f68aa90656055c4c58827130231e4330824f0d361f640fb91db243a12fa1f6c1571316209c4c38ced049e00744e4861907761d1c263889b23b6072493a865b14ce03cc027859712ea2aea1bfc24f02422bbc02b8aed002227241f687ff130225fc4c588bd1676209c1bf8aa907e20c8430c8f9307863c84201c1a506150dfe00e812115de004454a868906fd0fb600e8a9500ae2bb43448abb009e299c3de898b104e2084554837f88aa02ea1b6c68106fd028e3448121014625e200ec01d01d9075e06680f31aca299a093c7e1076619ca008c01115de04866bf8af0815f1d9c40283ed0ff5004657890e50afa02bc093861903ae015c57681270f7a25fc62d898716ce260463e83cb0c322bac3eb812115520cdc3b3836d0022024415484111e4a1cec39c8f4f1aa50db6575805715da1ef430c83cb21ca15f44e4836107de3802008c05715da1b9435784bb1392187c1768ad911b2454c24787a70f56158c35f833d00220b1c45441d780ae2bb43de898118fa319457583cb02422aa457889c915d215c44e384f7063202941b08197058e0fbc1fc84cb098e38042e7896b0c3e0bb42a48ad909161d7c2974127a1ca2bac1b683cb0fae048455483371576129c4c08c7d08c21d9c0938ae90cfa1bfc4648571138e075c368841309464afc7a78402824f015c57690e515d62aec25389810c322724573874700ba23fc26588a109922394262898b104e31f463c80a306da108433084bd14fe4df438c8a670baa049c0ff869909722b646cd8e14897320fc25c8b29099f0c7c31f44bd95ce2aec2be820521ce049c22f85c7097911860de8ccc8843015c57682510dbe108453f40af894e0f2c2308ae90e822b9c872805715da27244c588270c321d1426588a1015e1b943738abb23b609dc25f40af9302272430c8745099e21dc428891f08c22ba43a08c7d12fe19a457390e50796015c57683191da646ac05788d688c31c7c3eb89790dea19d402b8aed0f7a260463e84608a7b14f431685ce8a7b25fc5ee845d0fd114560248aba8807350419883ab075205841548a4086db028c076432d8d061cda16fc0770e6d08ce41f8874841f204459a401d9392015c57680a3261e15ac1078aef04661ef44bf8c5b0aaa1ebc00e89791c52236437a87f28467189c31587bd1316209c30c86571c8a13142d387d905be48ca107c05715da35fc57881f1a28236aa051c0a31afe1452051c05715da1ef4577851503e21a141078ae7014614f455440a392fe2cec4c0805715da14540f883ef01462ba4342823306422a5459f836d065a085c53f8b25243a25da107c97f1676260402b8aed0a2a07c41f780a315d21a143308551155208cc54a832d164a2b64190840306da29fc4bb820f2439154628a81f10d0a14f6155942f0efa1ce228ac55103e111ce02b8aed18922b620f8c1f11c02015c576847315ce028c57486df0a2a2bbc3dd897f17ba2724578924f0a7a2a547ad930f2282323c7ed8835155114f602b8aed0dbe1eec4bf8bdd249e261c5b3898113921d1c05b86191552220c3178fda8a2b35fc2b091411f3e1454578805715da028c574847315ce1b7c342805715da0ff439e87390fc214f485983b30b1e172c3e28a668ac3158402b8aed01462ba42398d4915cd158628a8d7f15e21a144bf8bdd239a1ce228acd7f01462ba402b8aed08e6) (ReplayFast.packedGroup 6 0x33546d9882700fa017c00c83190796496c9088bbb014a411426b8b87047220c410582b10466433a00cc01901760ff4017803115322a4c0b1929104ee29d486f8b5680bf02fc4cc88b319aa01f400c80bb0062269c02f8f3108a5017e00c80bb006202fc4cc88b319aa01f44d3805327560cac017813d11a6046c05f8999006222cc66a807d003202ec00889611b6600644d38cd50fca00bc03689af1d02017a036ccd50dd201b203ec019017618541fe87e5005e00c49cb89c1159e191410988311522554c00c80311b8e4e5c017807d12c9017e018802f00320cac4d3813d00be4eac22993450caa0e640b08de114d5046e2b681f30f6a354408d86791b0902fe01780be82c32bd44d38a6c827b03d44f68362805f0064017841082233bcc9d1402f805e044433c846f20a104462b58d510b9215ac08895450b2504462e4856b00622e242e0853f218a12ca018c031018a19d401786f70d264134237811102270cc459241118cea04f2062c0190821023e18c883a80db296c7078a7c806300bc036856b1a9e00fc00c8031017501b66a7803f003202ec01787050d26190c018c705068600be04187d70921007e964810c8033353c00c8490803b080c12393708033044400f874f005e15542b6801d01da1e140a380191a8e01148a080308033044401780ed0ada0bac036803f00c200bc2b6801d022203b43c2814709b2155400f874f00321ff402280318fd2265c46e81690be50066088802f01da35041eb806d007e01842b6801d0f0a061c00c808f028e15bc3d985550f5e294421784f70be624a466a80310ba6175c2c587c70f8612c458b835d10661b5c2d493288063044401780ed0f0a15b45288d41030e006404790b3003e16641aa8112805f007c88f802f0062058458d4031805e3d5c34183a70e7a111c88b802f1eae0e9c341873d088e0cac1a6402f8222007c1d18f57005e03142cb846b006201c2062c111003e0e8c0178f5706563e0c2eb80c5054630bc03840c58d061cf4223858e805f044400f83a30d06447c03681cf01e2062401780c5036d073e088801f0746073c2238596839f044400f83a30d06447c39e829d00223d5c1cd87e105f106de3b3864b03762c6a089c7870fa101b600f81110ad6447c0db806d02b60e8a036c56b0b92163c036868308ce11bc2238445183a55042e085bd1422287408985430ca106de2b5911f003e04440db80711d46073c17a83a386621cc410142f5836e01c4235925e839f02f47ab86830a0e24820dbc56b223e172408882a30b1e3a8c17a80318f620cc422394ce803f398c076801f066200c42e481b1964e163a018c1b1003e0e9c19887b10222398c14e82a9054603b439b8b270a0e143403880310b1e175c06283a30c9606ec0c48596803f044473181b1054603b47ab8cbb199a0eb41d5801f0742163c19d928f1e9e04447318cbb0cfa3d5c1f681b10546007c19d88c7096a03b42c99545125a33342c7928f0a3a0eb439a829d055232fc32581cf0a8a06ec018401f9a9e04447318f57075a03b400f844f0195007e2e481111cc606c414e80111eae0fb415180fd023606dc4008045126e007a227c7e3034d0eb60888e63197619f40768f57017a06c4151815b00e23a8c154816100261cd414e82570b2e174c28e84b50a8a192c1d1c8070ff50a7615482a303e64cfc009853b239e24c41d38d128363044473181b1053a0bd67ab80bd07610a760d881111cc603b43d8832b06621cfc223858f0bae3e0c88383ac8363398c07685930b2e174c6f6879282230a741d183a503623d5c08880ed017a32ec66682f504ae165c2e98792889342cc2cb4111853a0e8c7ab83a5223e1a142b681111c150a7614e84279a9e108601f837d8c16004217cc60b007d0bd63bf9260853b00840f9841d053a0be452a927d0a124faa14ec56d223e00849e78cf10c0a144410183ed0cfa15b488f829d03e6008432688c70b920bd41be84488823353c05d803e87db03b42eb8e1487ab318c26243cd8a8a004a1dbc6452aa50dfe0e1840108590d362c789690b2d0c1e0348ab0850b0114586427989f622a2020c7bd12fe2f744c088bd004e081c0ff8205181e01044db8c19156a010c6d38b092016052a020c97f17ba010446b8661160655ac60c40419316209c4bf8bdd130231f42ac87830aca159c44e864f0cda214c0208ab5076a476c19f81c9038e0372020c62518321fa4ab5875b008109ae79784c484b70a1426241e39cc61ce4217873700ee31420b5c7bd0c3225fc632874517ba205c2638f3507fe14f202bc6770e7238a439b92492729004600883fd0022015c54a84a712fe2f7462a898b104e22d479a8b3b130231f44e4831905b6048682286c280af015c5768bc100222f741fe80111e6a05ac53381210fda1fac12d81e315dd096e0e4805715da00444e487bd2466262c1e6882708620b8441141e38392015c57683370fae1ef44c58827086210b444282c1118a06041ea416b82422aa4654816a815b02b4135416b8ec6015c576801107fa4e24239403b87ee1dc42138869098e0adc87f400598aa0c8401d80050d1d048602b8aed00220fdc623805715da01341dc83b707ee272431786570f7a25fc4c58bdd104e2cd45018430809b0fdc17f401180220484577805715da27241dd816a8023004454a81e3003a))) (q (q (ReplayFast.packedGroup 6 0x35fc03480890122008400881150f7a260463c811d0dbe329c330898b104e25fc59d824f15664c14190836b12120f0411c85590f062b5444e80c50232049649f84ae818b4e24048c0191afe0312044cd7f0ece00840448091011a0a9c363812505521ce439d87b10d06497405e84490ec504960348d7f0042004400c860b29e1022600c80691afe01543b3802105da20040448125002606d409d871d18c2321209dc76705da20040448125002606d4010813b257e01bc28c90e282771d9c400897b00d21cdc39d92c50f5e275c1658ba50f3d049600c806900aa1d9c25285390a661c7439d879f05962752044c76705da200409280891cc62d8c4bd85770b8a04ec341957d2a8a3bcc0e6813f0e7615141cb82a30a9a063c038413f82761ec43b385310e6a1e7c76889d482771d9c39b92ad027d0226092876705da20046bf8415281a022498887af0aee0a8439b8315027643e43cf413f8a622752092c0190ece01a46bf80550e3a0494731813b85da20040108f7d17461d8a092c0190e3a0bb401085770b7a171c3b140698ece04fc73189c700d22d8c9af813b024901a63b3813f1cc619f44e3857100d204148b0813b8e02091c706412b87aa0542034c019027e271c3b38e630ae219f46bf802111922e5c37f8f710276128c4bd90b3257e0cc40348801126a3d3c28c812b167206b4138826f108a09142ef80e51e29041608286d0827f15c43b3867d0e72008409f8a4905ee07ac03792bf10263a0a09fc0190ae219f46bf805500422e5c7068b8f089a14e425880b900420044305802115662be45628a890ffe260463e876313962a7c5ca8b24824b19f4092413d95c62b144d4890113121ffc57c4125938e304c00940c3818604763058b008187030c08acc5d15f1030e33086df017f0c6459440af9602060c57c409f8cca199c178407780322b845618a9d17f62bda02ac0bf015e164415487671cc619dc39b802100aa104c009850d040603b43b14055803202fc06185910ece398c33b873700ee027c08a8e6d0d561c2c3868055275a31441a983d906ae47b40f185da822b1d9c33b8737004242cc29d935a818700643b380bf1cc619dc04f80c31c5203b42f081b1121d030e05f80af044902fe33b87670e6e164401080bf0e161a9409f8e6c817f19dc3b387370b22492411486dd0ece19dc39b809f017e492408a8591272a201406187b912fe316c08dc02100224ca42af860b29e5030e01080110c162dba04fc6770ece1cdc0108373100a030c04f8091011a42cc153902d0449027e3b385910cee1cdc04f802105da200408d90b31401046e3b388010b2219dc39b940d013f2d8c73182a9002615dc176809e81871d9c33b87370b22008408d88011f7e030c2098e63074a0e5c00981cd0aee143429c85030b8a1354646818e81871d9c08d88011f7e19dc39b859114721a94355905b0e16030ca49411b8ece19dc1b98805022a1cdc2c8802100220bb432382a91c960bdc859823f02361c2c736411ba4921e7c36e870d0f7225fc59d860b09022c0208ac6770ece1cdc01081150a3214c492485130e16076208ac0f90b221d9c402939481f30064062c021017102fe09786f5020902e67cc8b0a813f143429c839c810700649fd4075863e09e2036c1a7019501a6198807480c70b7c39c405f8a4a25b2022cb0f14e60114550831900c2260463e910d00bd01863de828480bf277c5394045a7120a1201fc14b12190066036801900d2017c03d80451a9e00fc30a801900d2017c0318a91016e0fdc46689970c16130c66d801100c215cc2e8824880c7018c59e80450032353c01f87f70105018e00c8d4f007e017c05f806d008a018c07c90350106172448b81251e89020e02f801900d201840ce816280c701b408d805f8172017c1bc8d4f19ea1f4c02f81450bae03cc0b4405f810602e404f806300a64eac02f80ba81830084008409f9a9e00fc0178d4f007e02e403180c50229018e031809f0181018e06080b9066e353c08e804508a6018c09e411d9a9e008499a813c8183104402fc0b900be02fe0608c6680bf02e402f811d1e6202fc6a7803f266a04560308114817f017c2e9811d017e353c01f84211a26119205fcb95033212844a68ba280bf353c02f8161017e3b040c44161817e02e46138377018902fe01f811d0172201c0b080bf044e031205fc807008a00fc08e80bf003201a401f8807008a02e4030811d00a606249d58cdb132e22f44cc88b307ee27fc19082370c320f0c4d684c71032335424783690b5a1d6c3ae810b0b9d062601f80610172047408ac045003226dc08a4161808a006405c8377018a26dc03081159ad6045208ec11d028a175c079816102d3015458b80ed0b25058607985d706f234540a284e70b3104764fa80450172047468080110c4a336c4cc8cd51a9e011405c8d01002218948428379007e101430a85d10bae0eda08ec3790172353c67a811d0fa504f601f861513f104b66eb87b48237006459140c59a9e00fc06280c121c9031603680c4822b0064034832123fe3fcc83691f4818b006403488c7023a01ea05fca65003201a41dd806100fb54446c1406d8042109a02fc01919ca201c3b38115025900c60f282cc8033006434480c48033353c01f87b700320a14017c02106f9006604183fd017e26644cf88a71166) (ReplayFast.packedGroup 6 0x545c00843e7a0aa3a6cace837887230a143f083b30362165c2c98291060e0fdc1144291a0aa146c877908706f2555c7c681871d5908a60d880110452051c98387ec80eb1f841d981b1050a1a240b08ca9262e0f7c03a80b90522046c119829702760e0c1c885970b2643bc235837d0022471c9f2816502ce4ea40e7870104820c0a1c8c285019a06dc1c4cc4b070f363c061438382c2022413883e724510a5e2ea8c6a852306c414286630d12058c2e5918713be163c09d90ef08d60df411480e706c60da400982d90522022477f86e1133e39a40db8827038610b2148c681299101d60db807484e7110410dca0706f101d608f81b1050a401c6c0811b1196461c5ee87ed0c3e08a41bc851b220e01aa01fc689010603140b084150e8600fc1398075052d01e631281630186238400088b50f06132203ac2850c4a0ffc3f78997108223744cc830702c2058c3068ca909ba1324061886d0c1a198c03c85eb234201d446f407980f21cb41488783121a086c46f429784e61a2404180c5007e0c1c20a82850c4a05843a1866302c60e0c27c87e91332265c45388410e5a18343f08ca909960ecc0618897052e0c740ea833c870709cc1c141c3838e070c36143838d12020c20a828502c21d0c31281630c1a1f8426383b30b9e10040e1929884e71a240418415050a18940b0874302c61d5c3ac82730c1a1fb43f084c7133e0ecc2e7882706fd09ce14281630802204430684c4807f10541428273082a0a141fb86890106058445e803f0e5217bc3f083b3072100fe20a828507ee18940b181610e86109c3f789991082237445e83850d12020c331872d05260a54306803f121a1f842638435029a0e241c385cf08321084290800d02760e0ca3f442791ba22f431287570eb21c94391860d098e173c0a685f30f560e52210c7430992131c331838d071e1ca41498295029a052c3c185cf08b212144374419850a0c1c1fb866301860c6c20c88bd071a369c39285ed229910661398284882b1a246bf80828823182406044058f0204bc29985f90dea38644ea43ed86a629c21ecc669001e4e7a1ebc6690ea62f321eac0c11afe324218bc3170d450ede8df8012875b1ef406143a78dfe15dc03943a584860c0a1cec02101750e6e3758450813f1e9c04f40098dc60022000c31d00010e663d485aa865f123c19740639cc6018a00dc5e500350e5e2f285128707179428b43818bca192a008c60500210df62fe801086f318040084377aa6200420b3c167002105760ae801082b30564008415f82be00420b2c16500210dce282801086d3190400843678a1e00421b1c63d00210d5e2888010851f1424008415582aa00420efc573002106c62b68010813f1ea404f404b86360a3a011c023009505f62b781b0801300240ef4001800205f21aacb8d205d04f609e813e815f02bc09f41938bca1d8a085c10b032506ae0d5902480e70124039435396fe04fa129c25301890d361538d6686871c341b34141804a050218ac02710950c26014884885f3009c42142f780de5232179c59b05e50bd62b5864285e319dc18442ed8cfe4dc2169c76f05a5082633a820885d71b744b842df8ad612720cfc375033d0b363b6823e8597372414240438042010a158d273027d0a9e7c0828485472ffc0b142a1888a2dc214ec607002109e60ed89aa84eb05143cd4041876a529200cc019008109c600c90d48493006420c4245803213ca119c019122508a600c8966844f00649fc406b803201aa112c0192a85084e00c84de83e7006413a408b8032022a0f5c0190e05079600c91288087006402141e380322d120e7c01927b1073600c947a836f00648c441ad803250020d0c019174d067600c949083330064a78418f80324c2a0c4c01919d5060e00c838282d300645434163803227620b0c0191609054600c8380828b0064405413f80322c2a09dc0191585047600c85e08237006457040c580322b4a061c019153902e600c8a6e8113006457f406980322bda02cc0190e39015600c95b0804300846bf876300d202246bf80550ece0084008871f00b21a0c9808737089a03e43058021265200444ee8af9160204f436f80c5028a1c645c94059803200846bf80b900b2008400880551afe01a404493290abe030c64840598042004402a8d7f00d2022408e8b95027604fc0a880f300b2013c90e8abd03ee1ee44c0897f18f2316c08d413da9f604f208dc0210236165c7e484571795054601080111afe01540448069023a04fc994860b028b0084008855f15f22dbc5388d8d1a9104fe00c80b88277006401080b90042004408e871f25fa1ee44c08c79194e4ca430580c58f7225fc62d86310abe262c413898716ce30d457c8a890c1a26a40328661092a2ca40598769034224fc41c4089940a0314044832b0ece398c2bb8b6300aa3d5c3f1813b0742165c23d90ef0f26147415482ed002620042a283a50b6d04ee73185c709e102260488089049e01a46bf80550042004438f802f13ba2be45808a9f0dbe198418c87bb1302262c63e890909d6209c7648115079220e208ac5670ab20c6476981ff0f0622748ed81c7039220ea062c09100d235fc02a802100221c7c0629035005e27745598af916024c1454f83b50dbe19843dd8ed3130225fc0ff88bd12122cec3c1838d0782330a062c02f00aa)) (q (ReplayFast.packedGroup 6 0x209c26b842b18a604fa07cc00b00d200b403a86fb0fca020c07c874f03b21e940a2905b03ee01a43eb85f901861f940b181b70fd62664453822906790766034878d0bf2030c37d86750fca058c35281f7036e1e543ed813e81f31bec33a879f0d460a840974075805a0314041800b00d205840448271059201d414a80f9085e077c334870d197a0af430f82651dfe0c444cb8841061a1f84008931709ee076428c872d06621e7c145830107610c361868166857b1c3465e837902ce07641be42958016020c0168271011203140b083070cd2058c2178b350fae26644cb88df117a362c203838d057a0a54379895b0e990b463eb86170fc20ecc1c682bd129101d60b0808900ea0312164c2710112020c149c1690fca06dc82940f9823608cc9fe40d7846a34b2016c00b02c2035c07c802d011234cc4cf8827133222cc14980b8853715ac816429380d21f940b181b705360c1c917816912320a4a14dc7e5036e04fc0b18ca90527030c45a893f129100b607c80b901ae04fc0058069005a06767089318805b0c1c0ce80c3076a0fdc3f08ecf20b607dc21f89df023600b464742118276058c08d9153029506760798d9e81f3002c04180d701f2030c0e4813f00d2058c114819d12920b1c6418e44833b07240b087e502ea1f840ce93171c220a6a0cec0c3060e44941fb88cd117a067207cc13f19520c1c1fb80f902ea060488740f982c603e4164894881f30fdc0b189491b060af494040d7801601a43f2808302c2058c3eb8745028a1f6430586190992131442880f90392084406180d7053508460e481b10fca058410880cd0b2e11d409d8293067a07dc82d829b884e0222149c1c9115631f449988cd1c5e30c46c0825187fe169a108c163069503e62be816100d2058c05c80f90186084404486691a66266446f8d310695084605c82770fca1f5c0a2857d02c619d470886f520b61a8c6ff846f05a2154c10880a701ba0d2a07cc27702761f943eb814502c2246406b8169011209c437481b716d5037e386825081af1a4c2fc83948107020c19b80d70afa0a6c05c829302d203e4142800b00d205840b18445060e0fdc22388cb01be2f7402385b102761a4c04444478392391487b894b0859037e0e488cf1196217c5ee8129029205fc42680de888b002c034829b0106035c05c829301f20584654813f028a1f6422280890d260e5682d8e110dea0e52222c2850392109e0db8dfa84530f1c1e4894881af0a6c05c81c90016031411480c301ae109c16382c919423912213c61502c6109a114c0c5045210be30a813e884f185c4a442938526109c30a80c4884f002c034870d03e6020c128c21d180e094435644219c8a252220acca9027d0d661ad835922be00c21c8c609018903e607c81f31952020a14dc29b018a002c034816103e60c641918325018624640798ca9027e1d1413b813b01f20a140a283bf270a0e421dfc47716821a841cac21f0aa50e460b1811b0466337c30c8999099233548a9863e86c7077c4e9429b8c2a0a4e18c80c3027e08a665481f281070c64061403f963a0212005c03f06321a24041800b060e32a406141eb8fd61d640f0403194aa0b8c01841e19e6a054e62a85ce80eb18942ac8ff0807f1a24041800b060e105465481b7007e105414281610e86030c03a88cf1332030c0b187eb18aa05243ac81c3206213120a4cf3510221faa03ac7430cc6058c30b84c5114e237c2c089db0de501ce37f807280bb03f46fb400b807e058420a82850e86198c0b182290292187c11986250c5e18b40f080c307ee0a6c45381eb0d8a173c14988df0cc615742ad800b00ba137447f886d09fa054c03a89588017156c2ae8663077e20941c681ff1182002c4ab88ff09f907ae45386630eb2237c83c855d03d50a6e06181df02c2058c45f895507220e341b183bf05350e460b0816305260e421b1c3950e5a051c27b829c83d7058c2e781eb098e07fc41241e1850a18b4317862504520584331816307ee078404482710b6226644cb88df20f222f4420855d06c60a4c14a81ea86c70e3427e83b911f5078614283f7046618940ef862d0c5e187ca8f8363172a12b42e280fd03c21d3c3f589991166345a0f0c4ad086a198c7a982ed0e0208ac1238169148e0b640f0855d03d50d8e0ef951f0afa058c3da867f06c6022c2e280e501960ddc9af82d907231b142e7436383be1ed433f951f2afa0de20a4c1610d12020c20a803f04520522132c36906c6004a0a4c14905090106203804119b505263a1866302920a542038cdb132e22f413e4149880e09943ab87590e4a3f640b1855d0ab61bcc31f84c502920ee4a8d426582c645343798617098908a61c281f280eb230c1ca403f8d12020c0628161082a0a143a1803f03621f841d98075060e0fdc03e82650b2e164c148822884cb0a1418383f702c202242d8899f104e0ecc0d8841907ce163c13285cb0841099614283f702c202242d8899f104e046c1c1813b0baa108203ec285060e0fdc3f083b303621a241c8818d08320f9c2c7807d06f2051c7b182650236323c4cb899f117a209c0ce80f3084d09962e585c5220e12b4132407d860e0ecc142861f0a7610bc32685cb00fa02e2217c0cd050a0c1c1fb83b306d2046c6478999133e229c413842701e60e1a213c3b30843360c05c441986fa) (q (ReplayFast.packedGroup 6 0xecc98b83df03160e041428233073e03342cb90ef2a4a01dc044439f801a0e561c3858511450e060c583810f7a25fc62d8395158e2b9422889af0abe2c0c3b295251cc60f34a3190ef01ce165a1cac7bd12fe2f740c58c1908ae0fbc3a78e63079a0cc41ca85930b2e0474877851d0f265494154839f096a032c2a283b6872b398c0738394879b1a0c4794395823a02648838f8322ea163c0dd90ef0a3a1e4ca9282a9096a0f320c5c28f002201961ca816516350006005800d0f7a26044bf8c7d18b6062c55089e116122bec5638ae50cc61bac3a1800108a201942af8d7d22a602cc8cf863f09920f240bf8d8e8003062c584800d15421ef44c08afb158e1d0c57289e112fe316c63e857d0fc20ecc6c780cd0b26165c08e90ef023e0df4000861f22a605fc86c88a8831734bc0c543738f561e5a0e7c3e108ad062e00687bd12fe0f8c3f083730b26165c08e90ef08a60fa41be818b02ca059c9f28b692752073c22482418e0209021b9c3e30fc24c5c1ee83b30fb60034066840306e643bc22983e906fa0594073861f140e004c5b4853f0f7a25fc21f86dd08c20aea1b9c4030b1e04dc09a80cd0f7a25fc202843f0dba0aec6e187990f1e147c8b0837301ce1186120844987fa532a120c2410db110fe3de898118fa39246c7826c880b22ec2364403823a441c229858e87c7057c22985970b1e03c408e43e18fce336a0f3ca97151e2a4c54686eb1385079614280c302360c1c0f2831b03cd0b0e3198aa720fe0ed41fb82c30be210fa0c6c18d030e0f6e2cb90ef002102fe05f8b08869f0a5c98c4291a1de4a3c39e41db836243f41be41d7a1de050e605837c818f441c229409f836206340c384530b2d00366bf87e1001a031c0ed938903ae0f841ed83b3136e050c14887bd130225fc4c588bd17ba2cec62d8827183210ac4f08afb156a2b941658321032e0e342af860d16520adc04f429183620a3c1be8011140e06cc58d934282871f841ed89b7001a031c22481db2712075c0a18fa115f62ad45638ae516120c84375855f2541050e3f0800d018e076c07981d707b60ecc0d881430b2e0a441be861f0f7a25fc5ee8cdb13c202c455a42b38a92188c32e4211930225fc4c4898b117a2f7463988271d4e10ac2168d39005607240e3803b14bd050e0d883e70422164a063cd7f0fc200341ed81db018e0acc8c3947f02860a3a159c0c70fc20f6c4db81d70766076c159844f15f629cc16587c4828726dc3de897f17ba2cec60c81428567031c3f0800d07b626dc0eb83e30766076c0d8828f083210141be80110b2e164c30f81b3028e147408e844d1cb609941458225269a1b743de898b104e11cca8d945d0859031e3f083db136e00341d981db018e461c3de897f13162f7441382b3241a29ca159cc8f1b022992063c7e107b626dc0eb83b303b60acc063844f08c1031e3e280c68567076c3f083db001a075c201856b082e0f8c1f083b307ce1194a8f82b3069e165c148845308d610141be8377044a099447183111691119618787bd131231cc753898b104e25fc5ee8981117a26dc23284738f8a29ca232ccdb0fd618bc772842b085a071c01d4403936e04743de897f17ba316c1f38c190806118656386eb15f50f9e0d883e70b25050e5398ab502862b921a7c34f0259115e31287e888ab1b7c57d4453802241541bc43e7836210641f3858e8827104c00d44518c4218945724403936e30640638e0f15c90b7616e84c90f0608b4201444f936e3e82224c0f30891075e00683db19de11dc0eb825f929e165a108c28f0831076e005871f1afe0a140db844f01e632a4aab87e113be07cc18384490766046c1198cfb04be26644cb899f021222cc66a88bd104e0dac76d838d085a10ac0ed81c7056e08444d5444f9afe06dc142800b0172195408d856b1952555c3f081f3060e0ecc6c188cd119622f45ee838f2272051c1478010818f031c539444d96361cea224c471128502fe57d8663050a155405f43f9821e0a1206ec0ad01b903561fc80d4888f262c41388b506c11116038942b0b2510fe6e5838f154d10be23388d08853187426e892a884f0d9c1be44158cbe062439c440d851e1cf2202c01106fa06cc7304395865a398c0b3432d86ae0cb211dc40d0eba08ec49d435f8d0238f21a5c6751c350c0678183010cd618fa180cf030d7a1aec11d848c85a31cdc956828f00e10b260d89381197a08a20acc15906f10a8665e8154852b19d46094105820a1cda123c28f06f908a60b3837884071f840eccc870b2d002e0058091050903e62b5938681470d6c1af821d0305020e00582850722030203ac5f90cea1bd482d82cd0eda1a8c10b8247025e10145c1879f099a408a016c6750dea10a4351400b8016020c01680c500ea03e406181d9060e01a40b18615027e555c3f080a307ee416c1688217117a2c4c4cb8cfb0235076607c80c3005a031430a841481f301d400580690dea19d40b08083005a03e40b481d9060e0a841148555131a080a114c0690dea19d40b482a1045218944c681df040508a611488a302d20a5406242a1818a046c11985570452228c14ac61702c6185469e894884532f7446b87210fd1076600180f980ea002c03486fb0cea03e40ec86d304d2416a0ecc30500d217e406186af0fca058c3a7878f036e1fac4cc899f114e) (ReplayFast.packedGroup 6 0x23c34487d700ee189403c8a8f1c5209dc33b90ab1cfa1fa44cf88270c1a108203ccaa115321b9471b4077800200340478a99154206c402587e11cfa2a6c1d980bf151e38a413b80790f6242ac03b83ef1bf502fe55086e50f8225fc5ee826d0fd5023e000905b03ee023c0548087077a34bc55a40a9833a0002047c0011c2200345509319151a0fdc7d080878dea4e0482d8e110cea1a4c0d887e114120b5404f8187088a21743b2837927ca292436c4061829a0fd200fc1c71a5500661da84470f7900066bf8000800f0fec0818944800300340008007003e2a841428bbf156a2bec030898118fa348404380190361021e0068bbf15422ad41da8061130231f419f80cd050a3b24690801913c215f43eb85930baa29cc6948428803f001c006857d003e06c42b5914103e2058c0618069060e046c66d83f7076a0c6c6ed8999132e2d9445388bd0c1a19946d3814f011d007e003800d0afa021c054859b003e000405485c7001a021c0618007060e0ed41fb8593019a02fc30f8388817f452c23385c70b260f9c8c38379028e02f46ab8b791ea102a600680870186001c18383b507ee0004119811b19b6401c4cc80b9114e175400680c3060e0ed42c980cd070d021e5e291391b5a000404385c70b26001c006837928a20a3488340878f7a25fc5ee9139001a1ef44c08007003b25fc5ee88bd003901f61ab842e803b336c30f846d2ada0de41fb859e800f000425d800d070a00740d8856b01da45040e8800715420a144f08afb15ca1ef44c0897f1312262c62d8933104e26a405f8b0905961f8473183b30e9e1d9458d83f9048a2c0c0c890d9001e1c9a003c01d0ad645042aa8385000212ec0068007018601a408d8087000212ec1c2801d2282002c003c1b101da07442aa930f0f7a26044bf88dd17ba316c5f7825d0fda1fa46a58f2b1f4a173c2d780071112193c47580b309361ad4484401d803a01f40004079809601e200ec01d15f601844c48c7312fe316c4c08c7d000202a42288ae50abe0d3ca3140bf9f4a26a42af88dd15f62784331919f12120c7c05f8b030c6212543a1864f0c0624142a5825a817f2bec4f086af0a4e17cc3a1860d033604aa054cae513c20034550857d0fae0d3c5398319020e3b240e28428803b000400e807da30e4c6203cc5c7001a0d3c03c401d803a01a400680c30002046c119807d0096157c043c65511c202e432f81890baa4ab4731833a80fb002c00ecbc522720072003c007087a1e5a00ec001001a012c1a7801d0b8e01e68a580c70b25007600087bd12fe2f7400e4077809600343f0931707be11c414b8597220e4a5c139401d803a336a025c7e103164c5a00ec00d0fc24c5c238847e8003003400081b1003a01f42b58555009604ec08d830707ee01ec66c80890e020bd2025cd2f03610076000856b228203b42aa87af001a0074550828515f62b1c57287bd0dd625fc05f8c5b0556343c131401d803a00042b5811b001a030c09d80ed03a206c40b181b7191e14a40438319021226644cf8487114e209c31f9045116a132200ec1f100030034000801d00962a841428bbf156a2bec56383b500c21bac4c0916f18fa3484764801913c22a842be87d700ee29cc069842880970074000804b00f215f4006859b003f189418383f701860ed466d83951bb626644cf88fd1166183441380a901ba3ccc00f40799a5e012a03bc9df053643bc20c404b801a0004025861f003a40d44db807701860c1c1da8cdb170e266405c88a71e3a277a00ec001001a1f5c07380791542011408e8b09050a2b1c0e487bd131224cc159897f1676260463e8afb13c20c64764801d16060f0413581710e9100763b2867d0086271c731801c823b01e400087d7008a039c0068aa1050a1ef44c08ac715f61d0c0e4898912660acc4c5882712fe2cec63e89e10632183413584c70e920354081811c81ef198c4bf831911ae1d0c4c58827167610c445a82dd242101e6000800d01ce04dc07b8069026a172c08f81b7018644e44cf8827116a0c644cc88a7208a058c2be8079098a062440a8e6302fa029a09ac00d018604ec09a80b8826f03dc0054135839218940b181b722720c6447e8103170e26644ce899f078e229c4598933104e38bc135811d88623c842d340f781ee36aa087ce45098903de31280e7800200342be87d700960da413280e701ee2c24550828513c22bec56386eb0e8610a40bf8181021d03de000800d00960da413280e700ee002a073c2a9089a0a3c98c4077800200346d6804a80d70c64093404b83b60de41be85cb220e43bc0354001801a0004025807700fb2a841428bbf156a2bec3de83b513020064491407780960004006807700fa030c08d8069060e08cc18d83b507ee336c5b289971c3e105203ec04b0002113a03bc001001a012c0f287bd12fe2f740f38981117a0b0c66d404b8002003403e807715420a144f08bbf156a2c2457d8ac715ca1ef41da86630dd64f7c4c08b2922de31f445e80f70ac634840ff817f009501f6000800d0fb61f841d98ecf031a0f9475682cf05aa0a442cb858f019a106408e8357026a04dc07386850e721e1c144807b1ffe0c1c6bc8a8c80ef000403b813b023601a403e838280ef00043de897f17ba01dc0eb859680ef00341f3858d19b611b4ab6831b024d000600680010fc2))))) (q (q (q (ReplayFast.packedGroup 6 0x2fb4484832901b5034e6548ab513022b5c5848afb066e185c4c58827117a27840e480d30ab615742bf93c3058a1dac26288290fc2318c1d98be081a72604059cb0915f6198c091890880bb2b5c5848afb0cc6279c5728d9700be2bec3318981121202cc19b8ad713c21f5c1c2867106ca034a004c0bf15f6017458186df13022fb40008ad71612198c4f080091542332c30b874309fe04363798909063e0c242c383392785002605f8b0900ba047c2cd800115ae25fc59d89e1023a15746548ab50012345c05881a3021a108c42a4009817e2c2402e811f000204742cd8ad715f62c0c36f866313c21d0c0958a8b0c2e15742ad898716ce260463c84c50ed623a43798b8b001104ae05f8b0915f6017458186df039232a41278ab51316209c4c38b6713c226dc96380b1024a108c44d4127812a132c9bf411d96122bec331898112120c8408e411f80022b5c57d8b030dbe198c4f089e715ca18ac084c9811212261c5b3897f073226fc33884f480bb187c4c48c731302000405f8ad715f62c2433189e1137e04240ef81231212047c5508617111e2b1c25480730b8a0174539411f83be166c30f898b104e25fc59d898719da000456b89e11952547c55a89b71a2e03f40d185c501161224241811f158e4acc086837b10a9048e18c8321154204766548ab48213000405f8ad715f62c243318ae505fa017c6548aa081a726045f6898b104e477c3a18095241a095205fcdab0c4a02fa067c3191f8d02fe05f8001019e034c73840ff80fe070c450812481a7153c71387e70c5e18b40698afd0f7a1d744c585cf104e039e49f86c481a718bc3168759005300a42e740cf959a2b3c6e386df1cb102fe05f862f0c52187c00080cf15ea034c3de897f17ba339c566862f0c5a1f9c3ac87bd13022a5c63e86171316209c4e691d50241034e00081df19522aaca7f87bd12fe031c83140cf9ce21abc05f81df0c5e18b4314861f00021f9c06780d30f7a25fc5ee8b3b01ce007416d8a9a81cf1ef44bf8bdd0fce07ac054802881a72b4433187590a0221643de80b592fe2cec4c08a91273a03f418c808b1212047c05a40cf83be000465480d3019e2aba069c7590b9e00040ef80d30f7a031c4dc802881a72a94067c7bd018f26044bf8bdd16763fcc00280fd023e022a05fc62915be18a456d87bd130618b431787590b9e18a44e28001159200a63a186c4804f00a40128027250a26d2054c2a31369029e61e89c4813f0c6c1da91731a41023e37984c4810f2f7459d86370a6d01de3de897f17ba2cec67384ab06d50186380824a80bf107c55a400d956a0bc40068cc4809731e45f689091fca2e2a022c5570441007602f8760801b40ac550400782aa08a2000cd7f0002001c00e86771c51001e0038285001a030c000801d0fb619dc022830706360ed41fb804b2272265c45e838d05161cf439c81850f0e4e043518477072d012e00680070186011418383b50636000400e8677050a06c404387e11d9e097c237804b00c205a404483f703c60a4c035c8b10e9e13a2030c6770e1a0d0c6628cbd02ba4cec1bc9249269a0992025c285060e0fdc06183b50236323c4cc88a700f61c344408cc4808b000400e8677000e0a1400680c301520224022831913d605a4386931b0d4501160d8804a803b001c005401987e20062003cd7f0002001c00e84751c52460c3d78202803b001c03b8001011e00342be801d1a5e27845638ab523ce2efc58186e5076a093c3868cbd18f645bc9c080a71302261c4c58c7d117a13ac5b388271a4201840fb8cc5161225cc1ec83d70b5e01fc428863f1142007c0fe91b0803b001c03b8001011e003434481b10fc20ecc76787bd1302261c4c5801d18fa22f45b38827158e2ad48f38bbf16061b946908f33049e1c3409381f7198a027c2298b0900e2051c1ec83d7056a0e4c2d781d524e10076006808f000e06c43f0801d12fe2f7460581b106f20df40c39592803b1ef400e8980800f01dc000800708ea38a438587af0f7a260463e82fa800f01ac03b808f001a00043eb80bf0f7a261c4bf898916ce2cec6398933018e27845638b03008a1b940e482b301a60c641e080cf000e16bc03f84ed0601033e06780ff0245034e0068001011e01dc03580bf0f7a262449980c7158e1f5c02281c905662c0c372898b104e261c5b3898111ba31f42b5838501a619742a387e107664c5c1ec918f0f8a11dc0d4812709ee0dca069c08f018e2c0c03b806b0f7a260418c85e712e5031e3de897f17ba44e403540bf88a21ef44c0897f18fa2f7462d80bf018e034c33b87ed08ae1f847ed83ef0e9e0ecc1ee931707be06f464e8f3f0e1a239a063c0bf0f7a25fc62d8bdd08a22c0c4e88abf15ba3cd422b87e11fb6157c622915304ba4c5c07685af08ee01e409340bf8f7a25fc62d8bdd08a202fc0638c3f01a72b1c4d78ae4818f2b7c7198ac0817f1ef44bf8c5b17ba260463e84511606274457e8abf15ba3cd422b87570c1a454c12e8c410b5e0f1c3f0931708ee01e419e867303ee4c7203cc31d099d01ae03b800103621f8498b847700d501de0068aa11a5e01dc000800d011e06c43f083b300f211d40ec918280f306c45508a8d07ee2a6454786e50f821f144bf8a5d17ba32e430f846d06f20df42e589df28a206bc52285c280ef00040068aa1136a) (ReplayFast.packedGroup 6 0x2fc1838249076a02cc45f88cf13320e342158b3505ce0adc44284da817f01941bc40b580121d9433e80d303961ce439b8307249201ec3808b1906be1e7c18982ac8107001c142800919520c1c0348083011219840f981b7000203140b1871f016a1fb47ec8999132e267c2ad855d116622f441389031fe60f0430b82390c7e21ac449803921e20e2c14c40b5800e002430f823303be02d2059c8b311be1f54481409b8cc21b7c3de897f17ba261c5b3898118f232dc08585af0d8601e4103845a81170a3c0c58a5102a9001e004871f00021f5c00389e115ae2bec3de898b104e022c4db8ab5127e20e4047c1c7077210b2045c9e10e3e1f5c6548aa106321ef44c08c7d1d92185c41c400780121c7c00080bf01ce001c4db808b206a1ef44bf8b3b17ba26040548ce71e6a3154047809b016624243ea836a8217198436f87bd12fe2f744c0924f19962ca438385ce81ff18b4317807f1142195c092400780121ef44bf8bdd07fa1fac3f6874f0c3e0cb4731800681cf02fc3de897f16762f74004871f0d5e034c4db903501b7339c79a8f371039034e00487650cfa1cdc147832d00ca271c7318331262e0eac62b800681a318b431780fe817f1ef44c0897f17ba336c0008083001232a404589b70e3e023c04d8ce70166187c19089090aaa02d6123955681671adc3588e7a81372aac4dc87bd0dbe25fc4c5823b17ba209c07381e0811f2ab43de83210a8236aa045cacf04a60ff44c0897f13162f7459d8827154a3a3466d922f19f61024205852d000a169c045408380121d9433e873700bf0a3caab400980020024041401d9a5e017a004c0090002007402fc60915ad0076697800980be2c241fe87bd130225fc4c58bdd1676209c6478009155e339c62a8f3506423cdc00285a7003a2cfc045c1c9005b2264092400980be2c241fe87bd12fe2f746478adf130231f4004802d15fa32a454d831901b652c2016c36319520cc454d80db0059017e02f86690f521e9c00480b3011e26dc0458b030f7a1bd404d898112fe0da459d88e30381022e04780b300be19a4004808b0f7a26044bf88bd17ba339c66d872b0c3e026c54c8f61076a2ab204dc1df0dea384c14a8e9b06f9022e4db86690cbe301c3de898112fe22f45ee8ce718aa1d64395808b13a23d845568f350135022e37a808a811f017c334800919521ef44c08c7d016a2c0c0478aa0816b002402f8ca90f7a262c413897f16762f744c08c7d015202cc33487a9016a336c54c83fd1e6a18b475d80be816b1bd41b1808f066209b471d8c9e8167017c33480090166278458187bd20b626040fb8c7d0fc20ecc8d180b127362a82059c05f001202cc05a87bd136e1ea44c0897f117a2f746738cdb0e5609f4ab640b599521ef44c0897f18fa2f74039808fa0b607dc6c591a280e711b466d405f80e6002404789e10f7a02d40698aa10c2e017c08580d11569042e58187bd12fe2cec18c83c1130e2d9c4c08c7d13c2036c54586e7167e34f46de83fb0ea61b0a06dc1df0e1a32f418687e10766377c2298f1e80bf2c0c3de897f16760c641e08c5b130e2d9c4f08ae5092e017c06d9073053e35cc24a810b158e20ac0e8870b07de055408687b50cf2059c2208a07000d04363d88ef70661036e581861f01b62a2c11a86e70fea168c95c40db857a1c3415040d3816a1ef44bf8b3b0012034c0ef80db03be09946548ab50d4e3b1c68b870d043a254c188822b01fa0a0c140805309ca134c2e040db8f7a25fc59d8981117a00246548ab50d4e26dc190870d180e087465e83790cf2051c05e85f7071d02d63de898118fa002482d86f503ee02d45508d8b1bbd02d62fc808b01a5023e04780b50f7a25fc5ee8cdb0c5e18b405487bd1316209c4bf8bdd130231f41fe8d330fd62a643ac8319017f22d409040b58f7a25fc5ee8cdb0f7a023c03980b30b36262c413897f16762604317862d07fa34cc4df87eb029207ac4e88759113202d43d587070d1e4a2c0e48124816b2604484832119523b92059cdab27a22f14699408f80e6002482d86f51c2607dc04787bd130225fc5ee8b3b0166077c14a8e9b028502ce66d8f3518fa18a4316846d07fa26fc18c87890d1e1faa047c6f50bf2022c3de897f16762f744c08cdb17da029c3148a7d07fa4a2c0f58707121232a43f8408b98720d8a039c00900022b5c03983fd0f5201dca03407380022b5c00483fd0f7a25fc5ee947919b63cd466f87eb18aa1bd430f8ac90e9e1d6428081df06c6327c42c8b950169002600080090105017637f84a90db100263de8001017e2b5c3048981000202fc56b8afb1612278430b80091542017458186df09fe1d0c5f686631996043202ec0bf00122a840008ad713022bec02e81df0166262430b8c73130231f44f087ab111e2b1c0398a731b7e1b04417405d817e0024550800115ae2c24572844b15f5002600080bf15ae185c4c5882712fe2cec57d8b0913c200245818ca9156a01744db8903127e08e4047405d878a2602004c00912fe2cec00080bf15f62c24331805d0dba0a9c3758ac701b6077c65484a900922ad468b890301fa08ac04583690605036e56b80d395ca32a402f405d866e2b5c30b8981117a2bec584866313c201740ef8ca92a3e2ad40698a73074e2b1c285881f0e86131426e8c6310a6036c12c86f281b7)) (q (ReplayFast.packedGroup 6 0xde41ab8367066201e413280130ca606e43c2806c80f300044c08b0f016e2ad41e582a907620fbc1b0404b80021b7c3dd897f17ba261c5b3804b153e016e3a38f350c3208f2025c04b01b21b7c3dd897f17ba261c5b3909b0cc232dc79a85a71132173c48585af1316209c4c08c7d18f2016c1e481c723b60814873833d0e9601e421b8b6081b31b7c3dd897f17ba261c5b3909b0cc232dc79a85cf109e262c413898118fa15f406c8ec913660c7c8aa8e4481b31b7c3dd897f17ba261c5b3909b0cc232dc79a86c2804f0004a7c85b1004d012e06c86df0f76260463e802b040a012a06cc6df0f761d1c4bf8b3b17ba261c5b3811c815700041ce8b0080571b7c3dd897f17ba261c5b3909b0e8e262c41380ab00561004a8480c5834a0492055c6df0cc232dc84d823d00fe0f3c0bd409f8f7625fc5ee82870c26131202fc32506461c9a011c7831139007e01180210002235400f839d0045007e000802307aa003401088f100be00043b680c10afa007c3758ac5063237947f68ae2803f00040108b070e86093c4ee80c10f7626044c4898b18f231f449988270632402c48481150792137426484c710a623943c181ff13b61a6c00f845f01ee0acc06a405f8002008c1ea8e510562017c1e48ed280bf000415883d5004223c47288a89101a260463c869b18fa25fc583874313ba0304006857d09ba132442988e5063232d480588d71a62117c3c1822d173d009e0008ab329f2027a012cb3b17ba0382011c00100462c3c0628001004604b45874023800200940118af92896039c05d804d02462aaa011c001004e0094011800d0e0202ac0a2805f017619f43b2809c80bf03643de898112fe02dc5ee80d1017619f43b280418082017c3b2867d03620b4c16880631cc60de4496865301950346ab68cda815700040138701004a008c00680ab158a1ffc4bf8b3b01a2138443140d180021ffc4bf8bdd1316209c59d8b070e8600044ee824f169e336c16d80d08157000406c810a807700044ee8ab329f20c6c1da8177166a336c62a80ab2336229421682e1110a2264185805b208a332401d4027804e000457c812d828a04aa013c001028a009c095c0bb0cfa1d9439c8737054a1bfc92485690495009e08f800105621eec4c5882712fe2cec5ee898118fa31e47288a8913ba00340118027158a118c5a78cb505b602b40f088b50f59048e4e380d2823f0004085d3d51279036638085bb1c0612a45db8173074a0992013c6ff0b8e06ac5db8cc104ad00960008027004a2c3c062c043017500963de80b3004626046328c7d03f600948d540b38f7a00044bf8bdd169e3062013c0270002182c57c4027804e026e000860b161d01ce31b8072804f008c04d80bb004e1bb415d868b1362072c53e855f106d009e3dd898118ca31e463e802703f5026e0008023056239443dd898112fe262c63e8bdd104e02cc025809a816700045a7893e8137000431b89dd10721314039c8111e8e221a025c17f03020d12011caa1152e008c136804b0dd62a3c0008a9f0176072c0398bdf0759012e0008a97136a2a7c3dd897f2a122f743a38cdb0fd6315430f800d03622cec5ee86af01761d0426289630ec20b6475d80b32069008e0008c90801b000402a800100460004a77800d0246185400087bd130231f44ee8ac512de1bac30b8ccb111e0e6c02587a90cca3b240a0404580022c3c5ee8f3513ba4f540228ae2801b0004006802395aa2a444e087bd0216319401081fb15ad003600094ef0002048c3de8981001a03040108559017623c47e5400d8246003430a80010f7a25fc5ee89dd161e2c045bd8f350c2e026a006c0010f7a260463e812300461d1c05d81cb018a003497d957a818b1ef44c08bed0396029c63287a9023e07ec165402380021ef44c48c73130231f409184bb13ba0c6401180c5049e01244178a70801b199c00640c580022c3c3de897f27aa0314571400d8cca0032011c0010f7a260463e9433130e30d41588a891ca2332c098833d02f236fc66880d90cca205401182c10281048e00090ae82430f4c0bf916e823f1eec4c08ccb0e8e186c26286f31f9504763308cb71a16220a086c6eb156d042e000937882131324231863e81ff18b43ab8de281cf4f4c6d540d383be099405940c78ad604b2062c55717ba3cd411040b586ae0a72059c42701170de40b2801280fb166c4bf8bdd1b562cd4203861f018d017e0d8807c80830cc42518d1e803b131c26580d50b9e21e41b58231041500360a083410d1a074a004c32b03060d62003ca352a8a0bdc9dd40038cd20422000cd7f0006000400e83908007002400386770002022c020800d01860a1418383b500061c3465e9347198a1a8c0aa8bb903ee11a41a18e8f02ba228c2fd8378801b000400480070116010402f807b0e1a32f40aa93470cee1a8c2348bb9068605741bc861f1b562ff4006405fa06a26dc0048ab50f7a25fc5ee8b3b242e08ac02f8aad167e0f04041ccdb0f7a262c41380fe80bf1d9411f40418cee1f6c178805f1cf1001e00380690002031414280090e3e06dc04180c3063202cc0458307076a1fb40208999132e267c14588a7117a209c20a8ddf1f5e411476d89bf21ad022e004808b263102ce003808301860c640db80690002031414281630012187c119862d0c5e077c05a80890cc2) (ReplayFast.packedGroup 6 0x7b40be89e50fd61d3c43040418026003400e86f50cea1a4c020803b15422a2c56386f105ad01060d8807b01b235b408f403b801a0074009804b0f7a25fc6328bdd0152009c06e4013802605dc0098079023e00740098079025a093c01d800d0dea19d4020407993fa1ef463280a903f5010660981df163209940454013801a007433a8e1103620d0c00981151542010c3de8981069602dc0208ab48027003400e8e110cea0d0c0d8824f002604b401d815f1b5a0de2009c00d003a384433a834303621a4c00987bd12fe2f7403c80b507c501e63de897f17ba260403c80b701a1004e0068e110cea0d0c0d886f5002501b60ef807c8027304c58c826502b2004a025c85d132a416a00ec01d00aa00740bb800d0d120074036804b0c2a05f40b8406d803a015400e8177001a0074344804b0c2a047412787bd12fe2f745bd817d0105012e3de898b104e25fc5ee898118fa2a4409189c1159e186492783cb02d62dec79a85a7112a213472282c7039228b200ec00d003a04c40b180c3050a022402585e302d1012e142806d00960c1a036c131016e0fdc4cb8c8f0159012e025800a804f1864036401d801a009c04e8b03022a27845508a8b0796138c3738981130e25fc30c860b18fa2d9c62d81b1003a2b940528b092742247c0558ac7091e0f5c95c85a7045e18ac41f8d0e815711d43858be50b2e07dc0668d78814b04544f081350d121c7c33b8057112a38a43a78dbb19a62b1a00ec115130225fc59d898716ce31f45818a8b0dce0f2c4f0868905e62b1c18c80a50402065c0fc889507ae007204ec02700f60034055809d0f7a25fc5ee8449016b04d405a80ed22823f6a04ec02700f602ac00687bd0ad604d44bf8bdd016a454404e811d1a6604da04ec97f17ba319466d80a901ba23d404e897f17ba261c5b386690ea216c437286bb281618643a282e90e2503760fd8a9a816b015c3a78dcd0fd6187c31283ef00ca02d41d140ab81b20afc1a4409d8c322bf4036c74503221312013c00d026a009c0368aa115263d0c3a78057255101b601387bd130231f4006870d00da045405b83cb156a182c16481b1197a4e040de8167002214ec3268653037205ec065406d804e01b408f404b8e1a012c9c08330804f04d4006870d05e6009c5478aa1153231ec4bf8bdd00f202746998e6d153501e60968a8d057e0132013c00d026a0bcc38680ab022a04740858c7b130225fc63e88bd17ba493c5bd8f3500fe225c013817d013a01e2055c00d05e615f4344806d1606278456386e518f60c641e58ed30242261c1638b67098e111c44a83d701a90276179847708de02742b5870d1bfe0c4c0388d2f00810276198856b0e1a19dc04e8343197a2c6c0ad892d124d01e67368137178a16c2025c70d13263332020c15f08a5007e3868343197a0442007c5cb062d003600f8091001e04d400f8131050a030c034800d009601e44cb80b7030a0c1c0b0860b0336010203cc00d003e01a4142800f009601e41198cda80f30a1409a80c30b360672025c131035a030c0b1857d01121b8c03c8999133e229c41387470c32012c26e86951136214c19e834523b60c7c8aa4079811204c40b180ab046601e2055c0890186166c05683070ad604c40b181990015003e09a801f026206b414280c300d2058c00680ab0466046c007808901ba265c05b8185060e058430580418cfa1d9403080410255037608d8285036e323a007c66100f226644cf8db3104e557c025837f0b9e0ffc3ae800f25a502ae09a801f018602ac06e89970345037609880b7030a0c1c06e81608347007c09a80ab0b360a14061819d815a0c1c0cdc00b01bb072c030c7650cfa271c39b809d24920182056cf350262058c18d80b7166a0fdc66d88b1119a14b489186c9015a1a3a055c01f050a01a400680890156002c09881ad02c615f40cd8999133e229c45988270e8e186426e8853036e0e1c6c080dc833715ac142813102c6066603c861f0c4a02fa03ccf35249e4f2403c419390223d1c2d341919e6a11746e687eb0c5a0942000c00107d90636000827480ab000402a413d800204f20c4c001260902be00080ae830f00040c941858002089a0c0c00106a50466000811882ff00041a3417d80022d3a0bdc001034d05e6000949a82ef00049de4173800223c20b8c0010399059600093d482bb0004a38414f800252620a6c0010331051e00094e2828b0004a7c414380020ac20a0c00113d104fe00089dc826f0004583413580020512098c001027d04b60008a9e824b0004538412380022b5208ec001160104560008b0e8217000456240f780022b8a073c00115f103860008a8881b3000455940ab80021984061813f02c60c1c05b8947132e32dc84d840b00f3173c025c61900471d1c263401f8002007c57c80bb17f2000438f801f152e2be44e68c7d191602940bf82c71129007e00f804b0156000402580210cc21b7c1ea80c1003e1eec4c08987131631e463e8b67104e329c05d8b0701d61d0c3d580790792071c1ec833d086608140ff8023061501e600080c10dbe1eec330802101d61eac5838743130e2d9c4bf84c90f0607fc11c8f030e4a20f2025c01f00962a645818001160201b61e583488097000400f800d0afa1b7c3dd898118f2329c0258b0f154202dc30c93e7156a182c03281b10022))) (q (q (ReplayFast.packedGroup 6 0x2a92040c765001a15ac33e951f0e7211e408b82ec80ff01fc002808100461d9433e87370e72458408b86da810704d40954081800a0304011841701021d94380867d0209020600687010eca19f40ef8c4d193e2c641af935f172a099494f83770b7e06ec0658133013100ce006807b0eca19f439b8739065a45845ca82410066021412184d1149101fe006800503be1d9433e832d0d6501f6190840701b501ee00681df0eca19f47ad847905da327c1ab8701022e2e0203cc5f9001901ce00686751c31014e8f78ac8804700340028023004201d405d404b83060822011c00d000a1bfc4db802300961ef44c0897f13162fb45ee882700e601e403d86750bf238645dc805300e242ec0a3816d18aa0eec48f88a5032501ee3de897f17ba01e44c58827136e04d400294e70eca1e741828f908097008c00286ff0952072ca7386750bfe1b5c3a7822b0f7a25fc5ee8b3b19ce240c55a4023800a1a4c05d800d00461ef44bf8bdd00f2262463980050d2626dc03d804f00863a9c647804a80f704d4095800480f3034455a402380460012029c6ff0eca21747368117027213340c6404b8f7a25fc59d8bdd15ca2b6c3f88747081618642038ebb098e054a011c6930835003e091807b0f7d0016002800f02990016006800f023a0014025811900f2087438680230216014c37287c112fe262c59d8827031212dc0a040238e1a0494010813701b20304190807d004603dc2af8b5880fb048c3de807b8ab219ba03cc00f009604641278005004204dc08e80e70f7a1b7c4c3898b0e862d9c41380d9027e0624963808f0189012e006800f000a030402589190031012e006800f023a001406c80c1009604f49c481868097003402781230ab202ba01cc00d043a1c341ba83af0d49003e0178005801a003c08a8005029a331c0ae8e70801f182c0074025801a19dc1968737172a1ed40aa82171fde4f04352400f807205dc09a8039000a012c03c81df001e1b9c7fe8135000a1ef44bf8bdd004a339a007c005007204d4025807903be1eec4bf8bdd1676339c0078025801a1d3c663870d1812254c772879b0cf24ee4012400f8c2a003a03cc00d0f7a25fc5ee94ad0e9e1d44a8e8677198e1ce439b82a5272a1c2c9244039801a001401c8b03156a26dc1909521167e29cc48c8a8a8073001402589b700721b7403c802308ea39b43de897f17ba16c4a8e4079801a012c37282eb1c6a2f1a01cc04b136e04d400286890f7625fc5ee87eb0e9e015c772854f0071012e556956b009501ce05389c08047003458a89ed05bd007600e8abf0de22a0a007cacf18222d0a002c005001e047408a80e70dbe1eec4bf8bdd02ca336a007c00f00462ad202dc3290c05008e57d8b030dbe1eec1dd89e10c1602c2007c00f15e61ef4a7f89cd00462aaa01cc7bb004725fc4c5803917ba209c2d8893f1129003e00789d1155a55ac1dd87bd241225fc4c5803900462f744138771085500e61fb9508800b00144db803915f62aac025c3bb05fd00e600289b70072012c5818ad7156a198436f83bb0642183c3dd898112fe262ca8488bd137e2cec41387470e820e341c782791f39012e00289b70072012c03c89d100b601ca03cc005001f012c36f87bb1302261c4bf8c7916ce2f74653800e809726dc55689b90dbe012c3dd874704ce261c4bf950916ce2f748ee823c800b166c002407387761eec4bf898b2a122f74413874719b62cd44528a030855016e36f8e76809b115458140398b360014026860b25fa08644c08c79194e25fc59d898716ce00e402d8b0309322a2c1a68661064218643a38dbd16ae131c295881a80b74bf410c898118f2329c4bf8b3b17ba261c5b3805b15e60204540405b8e8e003c0f4861908160c8475d862d0d85003e3a3800e80734bf410c898118f2329c4bf8bdd130e2d9c5568ab500b62aaa002c13f023a036408a80e7028a1b7c330832104761eec4c0897f117a2f7459d8c190fd631542d8840b201a3fcc03f8501000a10ec44b886d087200e415c8bd2809b093c025804d0c1601ca026c00d061e013c03c86df009a2c0a03cd52114d101361dd804c80e700341dd89b70f764e24108404b955a26e455a802b155500ee19b800c803f184c262814b2ac5004e3a78f42801f1864205823c801b00340488012801b004c060800d001e1db40978483003e1ef44bf8c5b005e26a407b401f801a004c00782cd04561bd43b680c1193e1ef44bf8b3b00e61824091856b1b42050200cc6090245003e00983d50042030400787bd0c16030407b8137023a157c01d400f80260f5401080c1001a003c039813f026e047409286690f7a03ac4c085550f5615642b3856518fa048c0a8801901b2354417980530216183400f804b01c208d418a8b9e80971c34126401f83ee28c4237869f0225003e00983d5004203040078073026e047407083190cd21b9c11a84e301d6261c4bf855916ce2cec091804b2571003e00983d5004203040068073026e0474334800f02461564067400f8e1a09dc2e5800f08ee11bc00f80f113bd01ce017801280970dbc24180fd17410106039891e807719a4075401d8dce1b9453c401380260a1406181630262003400e86f50cea06dc18c90010f29004e009809b1a5e004e0208177003a1ef44bf8bdd0026003401d811f026a1bd433a8c1303be) (ReplayFast.packedGroup 6 0x19a411a87c11856261c4bf801502162d9c62d87530eaa09dc35f847d0b5e003c24a8034801b00ec0934007800e0032063c0c700190026004800c806300c400640f59fde003206fc0df0019028e051800c81e7331c00640f19c720032077c27b001903b6a8f800c81d70894006404f809e003201bc037001903a6106800c81cb27b400640dd96ea0032042c0850019036e1a8800c81b3295400640d180760be2067c1f50019032e130800c8193063c006409580760252062d27d0019030e93f800c817f314400640b581ea0032057c0f3001902ae1ad800c80fb0cac006406d843e003202dc2170019012e01780108047001400880210182008c09f80e7026e05cc02480f70f7a157c4c0898712fe24243388b6718b60c944d4847d0c1a120c025811d0eda30dc036805b140901b631080e7027e07bc3a186ff0216454c454405b801a1db4195804f130a48740ab870124fa1b640368b5480971b7c27a4049801a004406080f9030d008e1ce80118092004401c80e10046012c08e86750dea01cc03e80490022008c13b801880970034373801904ee03e408580f70f82364c4d74023800a004401c802301560014008803900920384011810b0de21f044bf8bdd130e2d9c09a811502fa053c3f586770e9e012a024c0110072012402d80ab8cea1bd405a405b815e27845818049158e004401c805b0f762a2c1978ae5026a02ac0bb40af802200e402480af003a02de33a86dd016b01cc03e40b3801a0cac33b849e815f38dc0068049002200e405786750dea386403e40b181620032052cadd014a155c6a540a597ba2b745678afd0aae2fbc05240af801a02bc00880050f7225fc22480b180ee055471c40af802200e43dd898b104e25fc5ee80490d1204d405583fd18aa1fac3a780ad1b8e50d42a7861b1e6a1b340b78894815b19dc02540ab801a001401c80f3077e4e12052c74502dd027e53d86e7159d0126008800504ee008c48d8005002234bc011c00d026a067c19580230cee01dc032801f00960554072899b1635008e006832b00461ebc33c867b07a2059c06591bf1de6086c89f4023801a1c2c5dc8e1924fa01c40af80ef01924eea008c03b0022027c09180e700460384406898b104e045409f8005070a05f4024409f801a0044073802301c220344bf8bdd022a05f4647938901ed027608a817d1831016697e860f138229ec5668acf0e8e085404f40118c16008c09a8011013a05da008c00d000a008c0528135065604ac0068059036204d407c81a121de1ed41be8011251e06cc32685351431029605281770c160112052c1350046029405586ff05de02ea055c21912fe2f740e78fa0815303e400640a5826a008c022809d8256026e97e80bb0133001403b805c808b00340d888668047011408a80b30045022e304808a808b182c011c08f01ce00ec08a813f000a0e14022810b0dd61ffc4c5882702fa39240b280230246012649f8617012a0d22022c00d022a0014027812302fa1ef44bf8bdd008a336c3f5804903be187c05f815c811704345664077801a0194045405d801a1ee44bf8bdd000a0194195815500ee29541718c5107de315c20e87eb053a06d43a7805c811f02ec040c00d000a0194045800d000a01941958155010229541718c5118ae107414e81b50e66017639a835700ba0b42045c2ab09de1a14206927c81030034002927d0316001203bc00d000a49f40c594e6807f00fc006406d801a14740d0405d81d20032025c7370e720a94147836701f64e52011d3890019007e3858ef6800b003400f805d0216008c002804b0cea0b3437a822b028222e44c58d911812038202ec023003e017407b804b000a1ef44bf8c5b0cea03043b68aa31ee10176002801f0046012c036810b059a08ac03c80e100ba3642036c005009619d400f86f909521b5c3de822b00bb25fc59d81408097007c06c800500460c8407380c1027e008409b81730096042c3758d7d0f7626044bf898b12122cec413805d01c21d0c0a08189045a1e0c04784c880bb0034060802102e60364190898112121564091898b104e25fc59d80f7026e1db4073813f0e020db464f8141074206243a185cb011e0b7408c8430809700840b98fc7001a1db406085590abe048c07b92511bca012c8544023803e0364002811500460c840a280768047001400f80d901ce017408586eb0046048c08a87bb12fe2f7466d860902ca3cd40364023803e036408a80e700ba042c37587bb12fe2f744c58827028a001408a8cdb01ce04fc0b286251e6a023c03d81370e86008a02ec01f022a036400287bd12fe2f7459d8b3519b61d3c0b2805d04560502011c20f0989007e0028023003e01d603a800c8047003400f8023000a1bd403986750bf201f203fc4dd286d01f609a8b850aa5019e09a855280b72a2c3788ac6803f02ec040802100fe1c7c011807d05761eec4c0898712fe22f462d806713c22ad457d8ac715ca0eec2af8747064e007c3328459090e454c2f48442803f184c262805b003d019e010802300fe020403e82bb0f7625fc38f89b700cd01f6010871f000a010c4db8bc100cf00143578bdd1676019c03e8aa681030204010807f0e3e1ef44bf8bdd1676183c0454081800a020400680210eca1c04431835f193e04d43ce8b95010a09bc134835c811700143578ad700fa)) (q (ReplayFast.packedGroup 6 0x2ec0038d2f0101001e02680008007000407386df02390006000800300ea001a001c0170006048c20880008007005c0028003023a001c00780df01c2004c0c18235018a11dc07a8021003603da010c007000a000c06f8013018a11dc00b811d0002038411a800f00a204dc33481250182157c08384252382042c241870b12a1006e0078125000e00140779187010a06040fb80dc802f00bc0004013800a001c000800f030600ac060807d0146032405a805b002600c420980bc8027030403e83a907560abc05e808d0035000e010800180061efc4bf8bdd022a44e400380030002003c09287bf12fe04545ee817d0fd61d3c37a800500fa0d8c45780f68003003c00181250002048c3df898b104e2624639897f16762f744c38b6713022fb408e8115027e001c002807d02fa2dec6998cdb004e1fac62a85af0b9e04dc3a7867701e6018c73180e1046a4a2c59f8267002e024c3d48325006a03f41aa80f707e610d42bb8ce88003001c0238003023a0454003800f000a037c0c18013023a001406f80e1046a003c33b81951c52033c00081f7007e0372009c1370d3a053a001c0030092004c00787bb131231cc753897f17ba184c48d80410c1e2b42024c0492176000e0038047000501260018013000e001403e83630091012e3a7822b1a6d01263dd897f17ba01243dd897f17ba008c007898918e63a9c79a80ff00bd011e007800500fa1bd406f803d9c2201cc0c180c500e202d40554013800e000c33a86f501e604d4172400d81ca036a001c7bb1316209c4c48c7313022fb4003800f001a15f400980a7007a011c5818a7316122b944f380270005011e3dd898117da029c2be897f18b62f7402380a50f7626045f680a712fe2cec5ee804b15be0ff411b81070fd60e6435c837080971eec4bf8bdd0046186c02c403d801a001c002860f0161004e00687bb1316209c4c48c73130e2d9c4c08007001e00f400989e1160629cc58486690c364b1c4df8027081e1d4c5ec8f0309262852013c00f000a01f40df83fb0a46012c21640138f76262c413898918e625fc5ee800f1d4e009c009405f8e8a038a02cc98716ce222a009c00f1d4e011c0098afc80970ecc06680a2808f003c5358d3314d900f6002860f002319dc19a80d2801b1eec4bf8bdd001a00a4008800d0f7625fc62d8b3b130e2d9c003800f000a037c023803d13c22c0c5398a8b16124e8411a80d72572025c02f403d8f7625fc5ee803d19b5011e56e8e81268900f69e887bb12fe2f7401e800f131231cc753898b104e004a01ec00f14d629b49148a64802300343dd897f17ba0044014402b80de01b4061402995ae0ff4a3c40118f7626246398007001e00148a880df030600445398a8b158e084c0e4804703ee04a406680dc8023003c3dd898918e63a9c4c5882712fe2f7466d8f350c5a00441fe8a8315fa1b3401180e28023003c3dd898918e63a9c4c5882712fe2f744c38b670022004e5bd924f03923cd472280e2802329b47398a5a801b1eec4bf8c5b17ba260446e8007000a03cc00680b30cee03cc0078acf15ae298c5648b7b0c72004409a80130159004600283851ad24b840ee855f0c661d3c0808e310f2d003600380f30f76262c413898918e625fc5ee898716ce003c753804b159e2b5c5318a7b16f64cb41fe803d2a121b3413381030d85001e0088007024610440088115000e048c3de897f17ba003409b802301ce04fc79a80ff0051008e1ff904e801b001438f8011000e048c00787bd1316209c4bf8bdd022a04643048f3500ca003408e802307de02fc062828f2a49008e3f58cf7103900360088115000e048c00787bd131224cc4bf8bdd0232320479a898b104e261c5b380e7027e426c2d38617021d001e00880e7001e0494002807d070a008c09b802b000e04643dd897f1316316c4138e0f01ee4c3c06380ed01d6093c3a1813f0019001e00780110056008c00380c102fd00ae008802302e604dc073811d00561ef402c8743130e03845b38dbd0ea6003c0088125027e00141c2860d098e025406a87c480b300440028023005604dc00787bb1316209c12780e7027e0e1408c8743001b1834006402b8022008c060811502ba3962011c0110f7625fc5ee8021013a008a008c39d0055001e0d88005001e01640768011176e461c33f80c5000d00ae01580ba8093337c56f402b8092020c0154049801e00ac02487b9131231cc4bf8bdd130231e438f86af049e010c75380770c1e2b341fe80530e8e542404381cb06460c9455b80d1021101de015809900850126002802b0cfa1d949568049001e060c002807d0e6e398c0758223010a141c061405d8cfa1bfc1724049804600ac71b804280470014011804880b315ac03e8011018e03b433f8167002900ae1ce80bb00ba00ac03b8059123501de02e817700ba00ac04d405d800a00ac305804980fa06c40c58065018a012406c404b800a182c01d404997aa032201dc56b00fa062c03280c505c6034a015c0bb004202ec01c824f00761eec4c08c79194e183c56b8acd00562b3a01dc005007201dc02e81768073182c05d802383620014007807d0196062c03280c500e20eac05a9320802b06c41ed401180fa06c43da400f8096008c008800f00ea0472007c0110182012c02480f70abe1884011803901c2008409b813f0dce) (q (ReplayFast.packedGroup 5 0x2e400281350caa066c08d40038006000418380070172001472e860b023601ec0054007800202440018007026a04ac0024007800200140278135000e018400540078006013c00280bb0c1600ca002c0010122000402a8001001600040448013001a037c0b486771c5204ec3748005050a005c31289eb0e9e1ea4004400580020154000800b001a00140d880f0800b00040068285060e001c0798169000a1d3c0078b34800b001400a8006800b0004142830707ee004408d800d0112006459a8999132e36cc45e800b0002000c00283bb0d121c7c33b80f31c5205a409d83330f520f0c1c78175112900660008285001a1d3c1388017826a015a00ac02500190046000800d0026004400540138002002c0018001050a0c1c1fb83bb001a022433b80f302d207cc0f1823500d609fa006c00d0c16000a006c00100aa0004142800d0026046c00a8655017100560008069015e011400a813b00ca0e0a009c0030c16000402a8001001a00ec005400d800200140018307050a02240348055001a05a43a38215002602e4411943a802700040b48307050a0fdc054811b191e003e4cc88b303c50036000828500d200340008003000a02e418383f703e6208446788cb0e8e18644598bdd098e0f040f0400d8002000c0028307050a182c1fb83bb00d2013c09d80a90236323c2478cd90c32265c05087ab0e8e01fc8634009944a3732003c001001500160008162800704c4000c003000a01d400380050006003c3b680c1024a000436e814301ce1ef41af86eb12fe042c59d8c5b1c1e03dc1f5880f091208ac40080fd1a3900160038009001a006400380030002001434980df02161bc4070400d801e000c0048007022a049400086dd000a01f41b180f702fa011c0bc87bd020e25fc5ee8b3b18b61fac02583708013000c00380010286039c375810b02fa093c08a800f023205fc0e587bd026e25fc4c58bdd104e0524011802c800f004c0018075000e000c009801b001a004c0018675177200140628017000e003c004400d8026001c006401b816e000200bc013000e000c00086dd001e001403e803c80270e7405d800700020aec001813500b9001e0018079073a02ec04780030072000402180070396022a003c7bd12fe2f743048052800700040028003000e0304009811d0dce038406f8018802700bc003c0030002001c08e81150dce0384079815d02fa2f1a006c0010dba003c002867701d22ee400f80c500e2060c01b4007801a001c0008615013d003600180f3000e1ef44bf8bdd0c2a00a2003c00300021b7400280df003a11d4003860b0362165a003c0b50019000e001839d0006) (ReplayFast.packedGroup 1 0x402a8005000601d400180050dea01cc708869300f2019a001c001012200040018285000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2454613 : (runProg 6 (evenMask 217) (s2454613,get4 s2454613 0) p2454613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  intro h27 h28 h32 h44 h46 h48 h54 h58 h59 h61 h64 h91 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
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
  have u96 := (R u32 Z1587 32)
  have u38 := (R u54 (R u46 (R u6 Z1925 6) 46) 54)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2454613 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3263 u123 123) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z856,Z3958,Z856,Z856⟩,(R u32 Z1544 32),(R (R Z2325 u110 110) u125 125)⟩,⟨⟨(R u71 Z301 71),Z3505,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z999,Z4041,Z999,Z999⟩,Z1745,(R u121 Z2529 121)⟩,⟨⟨Z478,Z3683,Z478,Z478⟩,⟨(R u71 Z1156 71),Z4156,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1880,(R u120 Z2680 120)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3859,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R (R Z1424 u91 91) u96 96),(R u46 Z2124 46),Z2849⟩⟩,⟨⟨⟨Z35,Z3333,Z35,Z35⟩,⟨Z892,Z3978,Z892,Z892⟩,(R u32 Z1589 32),(R u48 Z2383 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3550,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,Z4062,Z1037,Z1037⟩,Z1774,Z2583⟩,⟨⟨Z528,Z3721,Z528,Z528⟩,(R u57 (R u27 Z1229 27) 57),Z1958,(R u54 Z2701 54)⟩,⟨⟨(R u7 Z703 7),Z3896,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1465,Z2185,(R u120 (R Z2909 u118 118) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3384,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,Z3998,Z928,Z928⟩,(R u1 Z1656 1),Z2421⟩,⟨⟨(R u65 Z405 65),Z3594,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1071 6),Z4108,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1812,(R Z2619 u59 59)⟩,⟨⟨Z577,Z3782,Z577,Z577⟩,(R (R Z1293 u28 28) u58 58),(R u71 Z2003 71),(R u54 Z2758 54)⟩,⟨⟨(R u48 Z746 48),Z3917,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1488,(R Z2220 u123 123),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3436,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z973 u28 28),Z4020,(R Z973 u28 28),(R Z973 u28 28)⟩,(R Z1716 u38 38),(R u57 Z2490 57)⟩,⟨⟨Z447,Z3629,Z447,Z447⟩,⟨(R u7 Z1120 7),Z4129,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1838,Z2650⟩,⟨⟨Z618,Z3817,Z618,Z618⟩,(R Z1321 u122 122),(R u57 Z2078 57),(R Z2829 u56 56)⟩,⟨⟨Z814,Z3937,Z814,Z814⟩,Z1525,(R Z2274 u112 112),(R (R (R (R Z3209 u110 110) u118 118) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z3301 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,Z3962,Z866,Z866⟩,Z1549,(R u48 (R u46 Z2330 46) 48)⟩,⟨⟨(R u71 Z309 71),Z3512,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1003,Z4046,Z1003,Z1003⟩,Z1749,Z2541⟩,⟨⟨(R u27 Z490 27),Z3697,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u32 Z1174 32),Z4161,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1886,(R u120 Z2684 120)⟩,⟨⟨(R u70 Z670 70),Z3863,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1445,Z2145,(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3341,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z897,Z3982,Z897,Z897⟩,(R u32 (R Z1608 u28 28) 32),(R u48 Z2388 48)⟩,⟨⟨(R u1 Z370 1),Z3568,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,Z4081,Z1045,Z1045⟩,Z1780,(R Z2591 u122 122)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3737,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u57 Z1235 57),(R u7 Z1976 7),(R u54 Z2710 54)⟩,⟨⟨(R u71 Z717 71),Z3901,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1476 u125 125),(R (R Z2193 u44 44) u59 59),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z162,Z3390,Z162,Z162⟩,⟨(R Z948 u91 91),Z4004,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u65 Z1675 65),Z2427⟩,⟨⟨(R u65 Z412 65),Z3613,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4113,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R Z1824 u44 44),Z2630⟩,⟨⟨Z583,Z3787,Z583,Z583⟩,Z1297,(R u48 Z2016 48),(R (R u54 (R Z2776 u38 38) 54) u56 56)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3921,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1493 32),Z2252,Z3098⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3443,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z978,Z4025,Z978,Z978⟩,Z1722,(R u57 Z2499 57)⟩,⟨⟨Z453,Z3642,Z453,Z453⟩,⟨(R u7 Z1127 7),Z4134,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1842,Z2657⟩,⟨⟨(R Z627 u69 69),Z3823,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1339 27),Z2086,(R u120 Z2835 120)⟩,⟨⟨(R u65 Z828 65),Z3942,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1530 u96 96),(R u46 Z2278 46),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z3968,Z875,Z875⟩,Z1575,(R u46 Z2336 46)⟩,⟨⟨(R u71 Z313 71),Z3519,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1017,Z4052,Z1017,Z1017⟩,Z1757,Z2551⟩,⟨⟨Z504,Z3708,Z504,Z504⟩,(R u120 Z1196 120),Z1895,Z2688⟩,⟨⟨Z686,Z3875,Z686,Z686⟩,(R Z1452 u61 61),(R Z2165 u110 110),(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3355,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z903 27),Z3988,(R u27 Z903 27),(R u27 Z903 27)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2393⟩,⟨⟨(R u1 Z379 1),Z3574,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1054 u69 69),Z4087,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1794,Z2595⟩,⟨⟨Z563,Z3760,Z563,Z563⟩,(R u121 Z1260 121),(R u71 Z1988 71),Z2739⟩,⟨⟨(R u71 Z726 71),Z3905,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1480 u125 125),Z2197,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z188,Z3415,Z188,Z188⟩,⟨Z952,Z4010,Z952,Z952⟩,(R u65 Z1684 65),(R Z2432 u112 112)⟩,⟨⟨Z431,Z3617,Z431,Z431⟩,⟨(R u70 Z1095 70),Z4118,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1828,(R Z2641 u123 123)⟩,⟨⟨(R Z601 u5 5),Z3794,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1303,(R u120 Z2049 120),Z2817⟩,⟨⟨Z792,Z3927,Z792,Z792⟩,Z1499,Z2259,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3479,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z983,Z4030,Z983,Z983⟩,Z1730,(R u57 Z2506 57)⟩,⟨⟨Z460,Z3653,Z460,Z460⟩,⟨(R u71 Z1142 71),Z4139,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1849,Z2667⟩,⟨⟨(R u6 Z638 6),Z3833,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u121 Z2100 121),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z835 65),Z3946,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 (R u27 Z1535 27) 32),Z2289,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3325,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z3974,Z882,Z882⟩,(R (R Z1583 u91 91) u96 96),(R u48 (R u46 Z2345 46) 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3545,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1027 u5 5),Z4057,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1768,(R u54 Z2560 54)⟩,⟨⟨(R Z524 u91 91),Z3715,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u57 (R u27 Z1220 27) 57),(R u70 Z1935 70),(R u120 Z2692 120)⟩,⟨⟨(R u7 Z695 7),Z3883,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1457,(R (R Z2169 u110 110) u122 122),(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3376,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z913 27),Z3994,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u1 Z1649 1),Z2399⟩,⟨⟨Z391,Z3579,Z391,Z391⟩,⟨(R u6 Z1063 6),Z4103,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1798,Z2613⟩,⟨⟨Z572,Z3775,Z572,Z572⟩,Z1277,(R u71 Z1997 71),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u71 Z732 71),Z3911,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1484 32),Z2209,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3427,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z963,Z4014,Z963,Z963⟩,Z1696,(R u48 Z2444 48)⟩,⟨⟨Z440,Z3621,Z440,Z440⟩,⟨Z1110,Z4123,Z1110,Z1110⟩,Z1833,(R Z2645 u123 123)⟩,⟨⟨Z610,Z3809,Z610,Z610⟩,(R Z1317 u122 122),(R u57 Z2070 57),Z2821⟩,⟨⟨(R u1 Z802 1),Z3933,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,Z2269,(R u54 (R u46 Z3178 46) 54)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3495,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z988,Z4036,Z988,Z988⟩,Z1741,(R u121 Z2522 121)⟩,⟨⟨Z469,Z3660,Z469,Z469⟩,⟨(R u71 Z1150 71),Z4151,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1866,Z2676⟩,⟨⟨(R u6 Z647 6),Z3840,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1417,(R u121 Z2107 121),Z2844⟩,⟨⟨Z847,Z3952,Z847,Z847⟩,(R u32 (R u27 Z1539 27) 32),Z2317,(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3291,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z858,Z3959,Z858,Z858⟩,(R u27 Z1545 27),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R u71 Z302 71),Z3508,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1000,Z4042,Z1000,Z1000⟩,Z1746,(R u121 Z2531 121)⟩,⟨⟨(R u27 Z480 27),Z3689,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1158,Z4157,Z1158,Z1158⟩,Z1881,Z2681⟩,⟨⟨(R u70 Z661 70),Z3860,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1426 u91 91) u96 96),Z2126,Z2850⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3335,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z3979,Z894,Z894⟩,(R u32 Z1590 32),(R u48 Z2384 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3563,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,Z4078,Z1039,Z1039⟩,Z1775,(R (R Z2588 u118 118) u122 122)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3722,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1965 7),(R u54 Z2703 54)⟩,⟨⟨(R u7 Z704 7),Z3897,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1466,Z2188,(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3385,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z931,Z4001,Z931,Z931⟩,Z1661,Z2422⟩,⟨⟨(R u65 Z408 65),Z3596,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4110,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R Z1820 u44 44),(R Z2620 u59 59)⟩,⟨⟨Z578,Z3783,Z578,Z578⟩,(R Z1294 u58 58),(R u71 Z2004 71),(R u54 Z2760 54)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3918,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1490,(R Z2221 u123 123),Z3095⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3437,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z975 u28 28),Z4021,(R Z975 u28 28),(R Z975 u28 28)⟩,(R Z1718 u38 38),(R u57 Z2493 57)⟩,⟨⟨Z448,Z3632,Z448,Z448⟩,⟨(R u7 Z1122 7),Z4130,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1839,Z2651⟩,⟨⟨Z619,Z3818,Z619,Z619⟩,(R u27 Z1333 27),(R u57 Z2080 57),(R Z2830 u56 56)⟩,⟨⟨(R u65 Z821 65),Z3938,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,(R Z2275 u112 112),(R (R (R Z3210 u110 110) u118 118) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3313 u96 96) u112 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z3965,Z868,Z868⟩,Z1550,(R u48 (R u46 Z2332 46) 48)⟩,⟨⟨(R u71 Z310 71),Z3514,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1004,Z4047,Z1004,Z1004⟩,Z1751,(R u54 Z2542 54)⟩,⟨⟨(R u27 Z493 27),Z3701,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R Z1186 u56 56),Z4165,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1889,(R u120 Z2685 120)⟩,⟨⟨(R u70 Z673 70),Z3864,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1449,Z2147,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3351,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z3983,Z898,Z898⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u48 Z2389 48)⟩,⟨⟨(R u1 Z373 1),Z3569,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1048,Z4083,Z1048,Z1048⟩,Z1784,(R (R Z2592 u118 118) u122 122)⟩,⟨⟨Z556,Z3746,Z556,Z556⟩,(R u121 Z1249 121),(R u7 Z1977 7),Z2713⟩,⟨⟨(R u71 Z720 71),Z3902,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1477 u125 125),(R (R Z2194 u44 44) u59 59),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z163,Z3405,Z163,Z163⟩,⟨(R Z949 u91 91),Z4005,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u65 Z1676 65),(R Z2429 u112 112)⟩,⟨⟨Z417,Z3614,Z417,Z417⟩,⟨(R u70 Z1086 70),Z4114,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1825 u44 44),Z2632⟩,⟨⟨Z590,Z3789,Z590,Z590⟩,Z1298,(R (R Z2034 u38 38) u56 56),(R (R u54 (R Z2777 u38 38) 54) u56 56)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3922,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1494 32),Z2253,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3445,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z979,Z4026,Z979,Z979⟩,Z1724,(R u57 Z2502 57)⟩,⟨⟨Z454,Z3645,Z454,Z454⟩,⟨(R u7 Z1129 7),Z4135,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1846,Z2661⟩,⟨⟨(R Z628 u69 69),Z3824,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u121 Z2093 121),(R u120 Z2836 120)⟩,⟨⟨(R u65 Z830 65),Z3943,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1531 u96 96),(R u46 Z2281 46),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z3969,Z876,Z876⟩,Z1576,(R u46 Z2339 46)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3521,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1019,Z4053,Z1019,Z1019⟩,Z1758,(R u54 Z2553 54)⟩,⟨⟨Z507,Z3710,Z507,Z507⟩,(R u120 Z1202 120),(R Z1900 u69 69),Z2689⟩,⟨⟨(R u7 Z688 7),Z3880,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1453 u61 61),(R (R Z2166 u110 110) u122 122),(R u120 Z2902 120)⟩⟩,⟨⟨⟨Z88,Z3372,Z88,Z88⟩,⟨Z905,Z3991,Z905,Z905⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2394⟩,⟨⟨(R u1 Z382 1),Z3575,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1055 u69 69),Z4088,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1795,Z2604⟩,⟨⟨Z566,Z3762,Z566,Z566⟩,(R u121 Z1261 121),(R u71 Z1991 71),Z2742⟩,⟨⟨(R u71 Z727 71),Z3906,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,Z2201,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z189,Z3417,Z189,Z189⟩,⟨Z954,Z4011,Z954,Z954⟩,(R u65 Z1685 65),(R Z2433 u112 112)⟩,⟨⟨Z433,Z3618,Z433,Z433⟩,⟨(R u70 Z1097 70),Z4120,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1829,(R Z2642 u123 123)⟩,⟨⟨(R Z602 u5 5),Z3803,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1306,(R Z2059 u112 112),Z2818⟩,⟨⟨(R u1 Z795 1),Z3928,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1500,Z2263,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3483,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z985,Z4031,Z985,Z985⟩,Z1731,Z2511⟩,⟨⟨Z463,Z3654,Z463,Z463⟩,⟨(R u71 Z1144 71),Z4147,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1850,(R Z2673 u56 56)⟩,⟨⟨(R u6 Z641 6),Z3835,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u27 Z1348 27) u59 59),(R u121 Z2102 121),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z837 65),Z3947,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1536 32),(R Z2302 u61 61),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3327,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z3975,Z884,Z884⟩,(R Z1584 u96 96),(R u46 Z2348 46)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3546,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z4058,Z1032,Z1032⟩,Z1769,(R Z2565 u58 58)⟩,⟨⟨(R Z525 u91 91),Z3716,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u57 Z1223 57),(R u70 Z1938 70),Z2693⟩,⟨⟨(R u7 Z697 7),Z3884,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1459,Z2170,(R u120 (R Z2906 u118 118) 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3378,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z916 27),Z3995,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u1 Z1650 1),Z2401⟩,⟨⟨(R u65 Z396 65),Z3589,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),Z4104,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1799,(R Z2615 u59 59)⟩,⟨⟨Z574,Z3776,Z574,Z574⟩,Z1286,(R u71 Z1999 71),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z735,Z3912,Z735,Z735⟩,(R u32 Z1485 32),Z2214,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3432,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z964,Z4015,Z964,Z964⟩,Z1701,(R u48 (R u46 Z2450 46) 48)⟩,⟨⟨Z442,Z3623,Z442,Z442⟩,⟨(R u7 Z1113 7),Z4125,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1834,(R Z2646 u123 123)⟩,⟨⟨Z612,Z3810,Z612,Z612⟩,(R Z1318 u122 122),(R u57 Z2072 57),Z2823⟩,⟨⟨(R u1 Z804 1),Z3934,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1514,(R Z2270 u112 112),(R (R (R (R Z3205 u110 110) u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3498,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z993,Z4037,Z993,Z993⟩,Z1742,(R u121 Z2523 121)⟩,⟨⟨Z472,Z3661,Z472,Z472⟩,⟨(R u71 Z1152 71),Z4152,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1869,Z2677⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3841,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1421,(R u121 Z2109 121),Z2845⟩,⟨⟨Z849,Z3955,Z849,Z849⟩,(R u32 (R u27 Z1540 27) 32),Z2320,(R (R Z3259 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z3292 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z3960,Z860,Z860⟩,(R u27 Z1546 27),(R (R Z2327 u110 110) u125 125)⟩,⟨⟨(R u71 Z303 71),Z3509,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1001,Z4043,Z1001,Z1001⟩,Z1747,(R u121 Z2532 121)⟩,⟨⟨Z481,Z3690,Z481,Z481⟩,⟨Z1163,Z4159,Z1163,Z1163⟩,Z1883,Z2682⟩,⟨⟨(R u70 Z664 70),Z3861,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,(R u46 Z2135 46),Z2858⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3337,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z895,Z3980,Z895,Z895⟩,(R u32 Z1595 32),(R u48 Z2385 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3564,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z4079,Z1041,Z1041⟩,Z1777,(R (R Z2589 u118 118) u122 122)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3724,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1968 7),(R u54 Z2704 54)⟩,⟨⟨(R u7 Z706 7),Z3898,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,(R (R Z2191 u44 44) u59 59),(R u120 (R Z2911 u118 118) 120)⟩⟩,⟨⟨⟨Z141,Z3386,Z141,Z141⟩,⟨Z937,Z4002,Z937,Z937⟩,(R u65 Z1670 65),Z2424⟩,⟨⟨(R u65 Z409 65),Z3598,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1074 6),Z4111,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1821 u44 44),Z2623⟩,⟨⟨Z579,Z3784,Z579,Z579⟩,(R (R Z1295 u28 28) u58 58),Z2005,(R u54 Z2762 54)⟩,⟨⟨(R u32 Z751 32),Z3919,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1491,(R Z2222 u123 123),Z3096⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3439,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z976 u28 28),Z4022,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1720,(R u57 Z2496 57)⟩,⟨⟨Z450,Z3635,Z450,Z450⟩,⟨(R u7 Z1124 7),Z4131,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1840,Z2655⟩,⟨⟨Z622,Z3820,Z622,Z622⟩,(R u27 Z1334 27),(R u57 Z2081 57),(R u120 Z2833 120)⟩,⟨⟨(R u65 Z824 65),Z3940,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1528 u96 96),Z2276,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z3966,Z872,Z872⟩,(R u27 Z1552 27),(R u48 (R u46 Z2333 46) 48)⟩,⟨⟨(R u71 Z311 71),Z3515,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1011,Z4049,Z1011,Z1011⟩,Z1752,Z2545⟩,⟨⟨Z496,Z3703,Z496,Z496⟩,⟨Z1190,Z4166,Z1190,Z1190⟩,Z1890,(R u120 Z2686 120)⟩,⟨⟨(R u70 Z676 70),Z3866,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1450 u61 61),Z2158,(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3352,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z900 27),Z3984,(R u27 Z900 27),(R u27 Z900 27)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u48 Z2390 48)⟩,⟨⟨(R u1 Z376 1),Z3570,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1051 u69 69),Z4084,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1786,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z557,Z3756,Z557,Z557⟩,(R u121 Z1251 121),(R u7 Z1978 7),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z721 71),Z3903,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1478 u125 125),(R (R Z2195 u44 44) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z164,Z3412,Z164,Z164⟩,⟨(R Z950 u91 91),Z4006,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u65 Z1679 65),(R Z2430 u112 112)⟩,⟨⟨Z421,Z3615,Z421,Z421⟩,⟨(R u70 Z1089 70),Z4116,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1826,Z2633⟩,⟨⟨Z596,Z3791,Z596,Z596⟩,Z1300,(R u120 Z2040 120),(R (R u54 (R Z2779 u38 38) 54) u56 56)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3925,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1496 32),Z2257,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3446,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z981,Z4027,Z981,Z981⟩,Z1725,(R u57 Z2503 57)⟩,⟨⟨Z457,Z3651,Z457,Z457⟩,⟨(R u7 Z1130 7),Z4137,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1847,Z2662⟩,⟨⟨Z633,Z3825,Z633,Z633⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u121 Z2096 121),(R u120 Z2837 120)⟩,⟨⟨(R u65 Z832 65),Z3944,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1533 u96 96),(R u46 Z2283 46),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3321,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3970,Z878,Z878⟩,(R (R Z1581 u91 91) u96 96),(R u48 (R u46 Z2341 46) 48)⟩,⟨⟨Z315,Z3522,Z315,Z315⟩,⟨Z1022,Z4054,Z1022,Z1022⟩,Z1760,(R u54 Z2554 54)⟩,⟨⟨Z513,Z3712,Z513,Z513⟩,(R Z1210 u96 96),(R Z1901 u69 69),(R u120 Z2690 120)⟩,⟨⟨(R u7 Z691 7),Z3881,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1454 u61 61),(R Z2167 u122 122),(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3373,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z907 27),Z3992,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1640,Z2396⟩,⟨⟨(R u1 Z383 1),Z3577,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1057,Z4089,Z1057,Z1057⟩,Z1796,Z2606⟩,⟨⟨Z568,Z3763,Z568,Z568⟩,(R Z1263 u91 91),(R u71 Z1993 71),Z2745⟩,⟨⟨(R u71 Z729 71),Z3907,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1482 32),Z2203,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z190,Z3424,Z190,Z190⟩,⟨Z957,Z4012,Z957,Z957⟩,Z1687,(R u48 (R u46 Z2437 46) 48)⟩,⟨⟨Z434,Z3619,Z434,Z434⟩,⟨(R u70 Z1100 70),Z4121,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1830,Z2643⟩,⟨⟨Z607,Z3805,Z607,Z607⟩,Z1307,Z2064,Z2819⟩,⟨⟨(R u1 Z798 1),Z3929,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1506,Z2264,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3488,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z986,Z4032,Z986,Z986⟩,Z1733,(R u121 Z2516 121)⟩,⟨⟨Z466,Z3656,Z466,Z466⟩,⟨(R u71 Z1146 71),Z4148,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1851,(R u120 Z2674 120)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3837,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1415,(R u121 Z2104 121),(R u120 Z2841 120)⟩,⟨⟨Z840,Z3948,Z840,Z840⟩,(R u32 Z1537 32),Z2313,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3328,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z3976,Z886,Z886⟩,(R (R Z1585 u91 91) u96 96),(R u46 (R Z2354 u38 38) 46)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3547,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z4060,Z1034,Z1034⟩,Z1772,Z2570⟩,⟨⟨(R Z526 u91 91),Z3718,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u57 Z1225 57),(R u70 Z1944 70),Z2697⟩,⟨⟨(R u7 Z700 7),Z3885,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1460,Z2181,(R u120 (R Z2907 u118 118) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3380,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z921,Z3996,Z921,Z921⟩,(R u1 Z1653 1),Z2419⟩,⟨⟨(R u65 Z399 65),Z3591,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4106,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1803,(R Z2616 u59 59)⟩,⟨⟨Z575,Z3778,Z575,Z575⟩,(R (R Z1291 u28 28) u58 58),(R u71 Z2000 71),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨Z739,Z3915,Z739,Z739⟩,Z1486,(R Z2217 u123 123),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R u6 (R Z264 u5 5) 6) u38 38),Z3433,(R (R u6 (R Z264 u5 5) 6) u38 38),(R (R u6 (R Z264 u5 5) 6) u38 38)⟩,⟨Z970,Z4016,Z970,Z970⟩,Z1707,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z443,Z3625,Z443,Z443⟩,⟨(R u7 Z1116 7),Z4126,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1836,Z2647⟩,⟨⟨Z613,Z3811,Z613,Z613⟩,(R Z1319 u122 122),(R u57 Z2074 57),Z2824⟩,⟨⟨(R u1 Z806 1),Z3935,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1516,(R Z2271 u112 112),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3500,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z995,Z4038,Z995,Z995⟩,Z1743,(R u121 Z2525 121)⟩,⟨⟨Z474,Z3663,Z474,Z474⟩,⟨(R u71 Z1153 71),Z4153,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1874 u5 5) u38 38),(R u120 Z2678 120)⟩,⟨⟨(R u6 Z650 6),Z3854,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1422 u91 91) u96 96),Z2117,Z2846⟩,⟨⟨Z850,Z3956,Z850,Z850⟩,(R u32 (R u27 Z1541 27) 32),(R (R Z2323 u110 110) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z3295 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z3961,Z863,Z863⟩,(R u27 Z1547 27),(R Z2328 u125 125)⟩,⟨⟨(R u71 Z308 71),Z3510,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1002,Z4045,Z1002,Z1002⟩,Z1748,Z2537⟩,⟨⟨(R u27 Z484 27),Z3696,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u32 Z1168 32),Z4160,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1884,Z2683⟩,⟨⟨(R u70 Z667 70),Z3862,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1436,(R (R Z2141 u44 44) u58 58),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3339,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,Z3981,Z896,Z896⟩,(R u32 Z1601 32),(R u48 Z2387 48)⟩,⟨⟨Z368,Z3566,Z368,Z368⟩,⟨Z1043,Z4080,Z1043,Z1043⟩,Z1778,(R Z2590 u118 118)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3735,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u57 Z1234 57),(R u7 Z1971 7),(R u54 Z2707 54)⟩,⟨⟨(R u71 Z714 71),Z3900,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1471,(R Z2192 u44 44),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z161,Z3388,Z161,Z161⟩,⟨(R Z945 u91 91),Z4003,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u65 Z1673 65),Z2425⟩,⟨⟨(R u65 Z411 65),Z3602,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4112,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R Z1823 u44 44),Z2624⟩,⟨⟨Z580,Z3786,Z580,Z580⟩,Z1296,Z2011,(R u54 Z2771 54)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3920,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1492 32),Z2251,Z3097⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3441,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z977 u28 28),Z4023,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1721,(R u57 Z2497 57)⟩,⟨⟨Z451,Z3637,Z451,Z451⟩,⟨(R u7 Z1126 7),Z4133,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1841,Z2656⟩,⟨⟨Z625,Z3821,Z625,Z625⟩,(R u27 Z1336 27),(R u57 Z2083 57),(R u120 Z2834 120)⟩,⟨⟨(R u65 Z826 65),Z3941,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1529 u96 96),(R u46 Z2277 46),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3318,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z3967,Z873,Z873⟩,(R u27 Z1553 27),(R u46 Z2335 46)⟩,⟨⟨(R u71 Z312 71),Z3517,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1013,Z4051,Z1013,Z1013⟩,Z1754,(R u54 Z2548 54)⟩,⟨⟨Z501,Z3707,Z501,Z501⟩,⟨(R u120 Z1193 120),Z4167,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1892,Z2687⟩,⟨⟨(R Z682 u110 110),Z3868,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1451 u61 61),(R (R Z2164 u110 110) u122 122),(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3353,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,Z3987,Z902,Z902⟩,(R (R u32 Z1611 32) u64 64),(R u48 Z2392 48)⟩,⟨⟨(R u1 Z377 1),Z3572,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1053 u69 69),Z4085,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1789,Z2594⟩,⟨⟨Z562,Z3758,Z562,Z562⟩,(R u121 Z1252 121),Z1979,Z2738⟩,⟨⟨(R u71 Z723 71),Z3904,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1479 u125 125),(R Z2196 u59 59),(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z187,Z3413,Z187,Z187⟩,⟨Z951,Z4009,Z951,Z951⟩,(R u65 Z1682 65),(R Z2431 u112 112)⟩,⟨⟨Z424,Z3616,Z424,Z424⟩,⟨(R u70 Z1091 70),Z4117,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1827,Z2639⟩,⟨⟨Z599,Z3792,Z599,Z599⟩,Z1301,(R u120 Z2043 120),Z2806⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3926,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 Z1497 32),Z2258,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3477,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z982,Z4029,Z982,Z982⟩,Z1727,(R u57 Z2505 57)⟩,⟨⟨Z459,Z3652,Z459,Z459⟩,⟨(R u71 Z1139 71),Z4138,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1848,Z2663⟩,⟨⟨(R u6 Z635 6),Z3830,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u121 Z2098 121),(R u120 Z2838 120)⟩,⟨⟨(R u65 Z834 65),Z3945,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1534,(R u46 Z2285 46),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3323,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z3973,Z880,Z880⟩,(R (R Z1582 u91 91) u96 96),(R u48 (R u46 Z2342 46) 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3524,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1025 u5 5),Z4056,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1763,Z2557⟩,⟨⟨(R Z521 u91 91),Z3713,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1216,(R Z1904 u69 69),(R u120 Z2691 120)⟩,⟨⟨(R u7 Z694 7),Z3882,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1456,(R (R Z2168 u110 110) u122 122),(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3375,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z909 27),Z3993,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u1 Z1644 1),Z2398⟩,⟨⟨(R u1 Z386 1),Z3578,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1060 6),Z4102,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1797,Z2607⟩,⟨⟨Z569,Z3773,Z569,Z569⟩,Z1269,(R u71 Z1994 71),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u71 Z730 71),Z3908,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1483 32),Z2205,Z3052⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3425,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z958,Z4013,Z958,Z958⟩,Z1693,(R u48 (R u46 Z2439 46) 48)⟩,⟨⟨Z437,Z3620,Z437,Z437⟩,⟨(R Z1105 u118 118),Z4122,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1832,(R Z2644 u123 123)⟩,⟨⟨Z609,Z3806,Z609,Z609⟩,Z1312,(R u57 Z2067 57),Z2820⟩,⟨⟨(R u1 Z800 1),Z3930,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1512,Z2265,Z3158⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3491,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z987,Z4034,Z987,Z987⟩,Z1736,(R u121 Z2519 121)⟩,⟨⟨Z468,Z3658,Z468,Z468⟩,⟨(R u71 Z1148 71),Z4150,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1852,Z2675⟩,⟨⟨(R u6 Z644 6),Z3839,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1416,(R u121 Z2106 121),Z2843⟩,⟨⟨Z845,Z3951,Z845,Z845⟩,(R u32 Z1538 32),Z2315,Z3257⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3331,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z3977,Z889,Z889⟩,(R Z1586 u91 91),Z2382⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3548,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,Z4061,Z1035,Z1035⟩,Z1773,Z2577⟩,⟨⟨Z527,Z3719,Z527,Z527⟩,(R u57 Z1226 57),(R (R Z1952 u110 110) u118 118),Z2700⟩,⟨⟨(R u7 Z701 7),Z3886,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1462,Z2183,(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3382,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z925,Z3997,Z925,Z925⟩,(R u1 Z1655 1),Z2420⟩,⟨⟨(R u65 Z402 65),Z3593,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1069 6),Z4107,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1806,(R Z2618 u59 59)⟩,⟨⟨Z576,Z3780,Z576,Z576⟩,(R (R Z1292 u28 28) u58 58),(R u71 Z2002 71),(R Z2752 u125 125)⟩,⟨⟨(R u32 Z745 32),Z3916,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1487,(R Z2219 u123 123),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3434,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z972 u28 28),Z4018,(R Z972 u28 28),(R Z972 u28 28)⟩,(R Z1715 u38 38),Z2488⟩,⟨⟨Z446,Z3627,Z446,Z446⟩,⟨(R u7 Z1118 7),Z4127,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1837,Z2649⟩,⟨⟨Z616,Z3816,Z616,Z616⟩,(R Z1320 u122 122),(R u57 Z2076 57),(R Z2828 u56 56)⟩,⟨⟨(R u1 Z811 1),Z3936,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1517,(R Z2272 u112 112),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3501,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z998,Z4039,Z998,Z998⟩,Z1744,(R u121 Z2528 121)⟩,⟨⟨(R u27 Z477 27),Z3670,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1155 71),Z4155,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1876 u5 5) u38 38),(R u120 Z2679 120)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3858,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R (R Z1423 u91 91) u96 96),(R u46 Z2122 46),Z2847⟩,⟨⟨Z854,Z3957,Z854,Z854⟩,(R u32 Z1543 32),(R Z2324 u110 110),(R Z3261 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454613 ok2454613)
