import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2462270 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 69826438225983) (lf 155653) (lf 155653)) (node (lf 12148056227) (lf 12214255623) (lf 12148056227) (lf 12148056227)) (lf 12685058205) (lf 12765570287955625001034)) (node (node (lf 1433745) (lf 3195163) (lf 1433745) (lf 1433745)) (node (lf 7315234859) (lf 119858847760436) (lf 7315234859) (lf 7315234859)) (lf 55530236715075) (lf 14967087321)) (node (node (lf 1677910035) (lf 3539273) (lf 1677910035) (lf 1677910035)) (lf 12550824099) (lf 12175328519692063694914) (lf 15638241481)) (node (node (lf 10805813397) (lf 3375481) (lf 10805813397) (lf 10805813397)) (lf 1405189058262908952) (lf 14027448521) (lf 8523735147))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 12282290339) (lf 16643981319) (lf 12282290339) (lf 12282290339)) (lf 11732696719070832541726) (lf 999920078253801626)) (node (node (lf 1450129) (lf 3195179) (lf 1450129) (lf 1450129)) (node (lf 15906349229) (lf 139650191573046) (lf 15906349229) (lf 15906349229)) (lf 125908377215173) (lf 827491)) (node (node (lf 31337759301653) (lf 3408215) (lf 31337759301653) (lf 31337759301653)) (lf 11363446580124630417428) (lf 6241755211) (lf 130307900137643)) (node (node (lf 6375858207) (lf 3359103) (lf 6375858207) (lf 6375858207)) (lf 136901614280857) (lf 14698569923) (lf 1657386792662171696))) (node (node (node (lf 1368199) (lf 3211529) (lf 1368199) (lf 1368199)) (node (lf 15637815433) (lf 14227767313) (lf 15637815433) (lf 15637815433)) (lf 140200551833775) (lf 16980353243)) (node (node (lf 10403111059) (lf 3408183) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 138551887888456) (lf 11745452199) (lf 11745452199)) (lf 109964519030918) (lf 59930162520133)) (node (node (lf 32437539397651) (lf 3514795) (lf 32437539397651) (lf 32437539397651)) (lf 34638441930775) (lf 14832738501) (lf 68726792478797)) (node (node (lf 10805829785) (lf 12080021509) (lf 10805829785) (lf 10805829785)) (lf 105016045559987) (lf 990910679573217476) (lf 17114800375))) (node (node (node (lf 1679505) (lf 3391763) (lf 1679505) (lf 1679505)) (node (lf 102815948431523) (lf 98966247473176) (lf 102815948431523) (lf 102815948431523)) (lf 4765294659) (lf 6376087631)) (node (node (lf 99516071190675) (lf 3211583) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959857203) (lf 15301738596) (lf 3959857203) (lf 3959857203)) (lf 128106595131529) (lf 130307497435301)) (node (node (lf 120409073901723) (lf 3342701) (lf 120409073901723) (lf 120409073901723)) (lf 105015642841239) (lf 14027448519) (lf 139104127590573)) (node (node (lf 11208532131) (lf 917509) (lf 11208532131) (lf 11208532131)) (lf 68723570860085) (lf 16711885013) (lf 1121531562716496056)))) (node (node (node (node (lf 548899) (lf 1720444884026638398) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 13422362631) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971885) (lf 122610379350227)) (node (node (lf 1695879) (lf 3178785) (lf 1695879) (lf 1695879)) (node (lf 4094009381) (lf 136351522422836) (lf 4094009381) (lf 4094009381)) (lf 55531042054213) (lf 14967054497)) (node (node (lf 3691175955) (lf 3293515) (lf 3691175955) (lf 3691175955)) (lf 33538930286643) (lf 120410282221763) (lf 61030211084363)) (node (node (lf 14832345237) (lf 3473785) (lf 14832345237) (lf 14832345237)) (lf 136901614297269) (lf 696403) (lf 69826438324271))) (node (node (node (lf 565253) (lf 3260675) (lf 565253) (lf 565253)) (node (lf 11879637157) (lf 17046683655) (lf 11879637157) (lf 11879637157)) (lf 12819325087) (lf 51133398294605)) (node (node (lf 1812111379) (lf 3178801) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 125356808634426) (lf 3288719399) (lf 3288719399)) (lf 8412670170696942895236) (lf 876643)) (node (node (lf 10330428900450345598984) (lf 3539287) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103915996995749) (lf 7315529805) (lf 1071986469458690250)) (node (node (lf 12819112095) (lf 3473791) (lf 12819112095) (lf 12819112095)) (lf 16711622809) (lf 51132995624981) (lf 1657386792527724592))) (node (node (node (lf 9740205138888510980100) (lf 3195149) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044936279761125512) (lf 15301640209) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 12819341473) (lf 121510733455517)) (node (node (lf 1220629) (lf 3522871) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 128657088397396) (lf 16040452263) (lf 16040452263)) (lf 44535120453701) (lf 1603340847750594628)) (node (node (lf 50031738740763) (lf 3457381) (lf 50031738740763) (lf 50031738740763)) (lf 30239992635415) (lf 1695823) (lf 62129722662957)) (node (node (lf 1319069) (lf 12482723845) (lf 1319069) (lf 1319069)) (lf 103916399583387) (lf 990909030104334484) (lf 2039929))) (node (node (node (lf 1417373) (lf 3195157) (lf 1417373) (lf 1417373)) (node (lf 129204361715875) (lf 116558433779736) (lf 129204361715875) (lf 129204361715875)) (lf 5033746499) (lf 69825364451359)) (node (node (lf 117110136283283) (lf 3547567) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691405347) (lf 15704391786) (lf 3691405347) (lf 3691405347)) (lf 8560226109437932765320) (lf 1062975421309026468)) (node (node (lf 1286173) (lf 3408241) (lf 1286173) (lf 1286173)) (lf 7010591510958326464662) (lf 16040714443) (lf 1135037413930401964)) (node (node (lf 11476983971) (lf 16912449541) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 136903762026649) (lf 208915598770268)))) (node (node (node (node (lf 1597573) (lf 140204310257855) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 14630469639) (lf 125906229502117) (lf 125906229502117)) (lf 34638576148527) (lf 121510733439131)) (node (node (lf 927837191354318982) (lf 3178789) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234469) (lf 109963377180726) (lf 11611234469) (lf 11611234469)) (lf 112713432342723) (lf 14832771233)) (node (node (lf 100615985504407) (lf 3211601) (lf 100615985504407) (lf 100615985504407)) (lf 33538661834773) (lf 129206509461699) (lf 13355938164705535475786)) (node (node (lf 2214846487) (lf 3219847) (lf 2214846487) (lf 2214846487)) (lf 12416639129) (lf 745555) (lf 140203773485263))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 15637815463) (lf 12080021521) (lf 15637815463) (lf 15637815463)) (lf 17114325175) (lf 68725718605853)) (node (node (lf 3422740499) (lf 3277107) (lf 3422740499) (lf 3422740499)) (node (lf 7449468971) (lf 138550948364346) (lf 7449468971) (lf 7449468971)) (lf 4899528771) (lf 7181459491)) (node (node (lf 119307280490633) (lf 3490139) (lf 119307280490633) (lf 119307280490633)) (lf 846777897163571348) (lf 100344827939109294114947140) (lf 1071985919098699946)) (node (node (lf 14966579355) (lf 1089543) (lf 14966579355) (lf 14966579355)) (lf 33539064487963) (lf 1531274456545771540) (lf 203416228479026))) (node (node (node (lf 368657) (lf 3326221) (lf 368657) (lf 368657)) (node (lf 32438747504683) (lf 917521) (lf 32438747504683) (lf 32438747504683)) (lf 12685090977) (lf 16980353237)) (node (node (lf 46732801122323) (lf 3309881) (lf 46732801122323) (lf 46732801122323)) (node (lf 1369121227842879504) (lf 139652204838996) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1477220814650114056) (lf 1603340847750348836)) (node (node (lf 10404369013426501156891) (lf 3408231) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11437233557518980268054) (lf 7449747535) (lf 68726792429613)) (node (node (lf 2885984291) (lf 14227767301) (lf 2885984291) (lf 2885984291)) (lf 855787295844221098) (lf 5570617367) (lf 25233924152))) (node (node (node (lf 253969) (lf 3211543) (lf 253969) (lf 253969)) (node (lf 1053937981860438178) (lf 10201464856) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624713411) (lf 14967070927)) (node (node (lf 117110136348821) (lf 3227973) (lf 117110136348821) (lf 117110136348821)) (node (lf 92484965266054652776169490) (lf 16643981424) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1663051) (lf 7449665575)) (node (node (lf 6241394717) (lf 3506545) (lf 6241394717) (lf 6241394717)) (lf 9076653869361651826838) (lf 8781650092566125297862) (lf 7584211051)) (node (node (lf 15235113123) (lf 139271) (lf 15235113123) (lf 15235113123)) (lf 12685107357) (lf 136903761928345) (lf 1711436585126035516)))) (node (node (node (node (lf 1335443) (lf 140204243140798) (lf 1335443) (lf 1335443)) (node (lf 3691307043) (lf 15704342535) (lf 3691307043) (lf 3691307043)) (lf 69823216705567) (lf 122610245001371)) (node (node (lf 401425) (lf 3227943) (lf 401425) (lf 401425)) (node (lf 12685025453) (lf 128655075131446) (lf 12685025453) (lf 12685025453)) (lf 125907840311491) (lf 122060556337312)) (node (node (lf 819742003801809030) (lf 3424597) (lf 819742003801809030) (lf 819742003801809030)) (lf 31339638464533) (lf 1053955576194228418) (lf 13355938164155175485482)) (node (node (lf 4228112411) (lf 3441021) (lf 4228112411) (lf 4228112411)) (lf 12416622745) (lf 6107586579) (lf 131407344681134))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (node (lf 11879620745) (lf 12482723857) (lf 11879620745) (lf 11879620745)) (lf 105015911309471) (lf 12839492372788973043740)) (node (node (lf 10134659219) (lf 3473717) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 125357748158536) (lf 11879702699) (lf 11879702699)) (lf 598087) (lf 15772442819)) (node (node (lf 7969822186296669536392) (lf 3342685) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1499191) (lf 15906480331) (lf 62129722712141)) (node (node (lf 8191210140627843104918) (lf 1089553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834534455804051482) (lf 121510599237829) (lf 1859795))) (node (node (node (lf 630813) (lf 3260687) (lf 630813) (lf 630813)) (node (lf 10994520702001000833058) (lf 16912449553) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 104466222547104) (lf 139103053717709)) (node (node (lf 46732801187861) (lf 3522875) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450159) (lf 136354072559706) (lf 1450159) (lf 1450159)) (lf 128107132035271) (lf 130307497681093)) (node (node (lf 120407060603027) (lf 3359083) (lf 120407060603027) (lf 120407060603027)) (lf 135802505339063) (lf 6375989319) (lf 130307900350637)) (node (node (lf 3422871587) (lf 15301640197) (lf 3422871587) (lf 3422871587)) (lf 855786745484361882) (lf 188021991850006) (lf 136904835801273))) (node (node (node (lf 647199) (lf 3424537) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 100067638165556) (lf 1417261) (lf 1417261)) (lf 15235342531) (lf 17114587295)) (node (node (lf 7822230220957683957892) (lf 3408201) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 139654620758136) (lf 12148170899) (lf 12148170899)) (lf 58829979607107) (lf 196819963920422)) (node (node (lf 10805813403) (lf 3473779) (lf 10805813403) (lf 10805813403)) (lf 66524279136309) (lf 12396576851988690042896) (lf 7584211023)) (node (node (lf 55528894341157) (lf 10200743943) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021045) (lf 52233044189211) (lf 139104060407996))))) (node (node (node (node (node (lf 548869) (lf 210015244632158) (lf 548869) (lf 548869)) (node (lf 15369281699) (lf 12214919222) (lf 15369281699) (lf 15369281699)) (lf 16980091061) (lf 12765570287955625000986)) (node (node (lf 1695889) (lf 3244315) (lf 1695889) (lf 1695889)) (node (lf 3288703013) (lf 125356405981236) (lf 3288703013) (lf 3288703013)) (lf 55531042021443) (lf 14967087313)) (node (node (lf 30238650343447) (lf 3162443) (lf 30238650343447) (lf 30238650343447)) (lf 12550824083) (lf 113813212455107) (lf 16712016073)) (node (node (lf 12684894365) (lf 3408249) (lf 12684894365) (lf 12684894365)) (lf 12416639157) (lf 14027432137) (lf 7449960527))) (node (node (node (lf 73733) (lf 3195139) (lf 73733) (lf 73733)) (node (lf 12282355879) (lf 16644104312) (lf 12282355879) (lf 12282355879)) (lf 11732696719070832476190) (lf 990912328639266970)) (node (node (lf 1712273) (lf 3244331) (lf 1712273) (lf 1712273)) (node (lf 8707709976289488486564) (lf 109963645616186) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377247941) (lf 7181475939)) (node (node (lf 10330320810210796666888) (lf 3424599) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11363464594523139899412) (lf 7315497035) (lf 131407411962059)) (node (node (lf 86441664369572614550798358) (lf 3383707) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1515673) (lf 14698569875) (lf 13577312605488510795824))) (node (node (node (lf 1630343) (lf 3227913) (lf 1630343) (lf 1630343)) (node (lf 828759099600830600) (lf 14228267092) (lf 828759099600830600) (lf 828759099600830600)) (lf 140200551833759) (lf 14832853149)) (node (node (lf 12013756563) (lf 3424567) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 139651399532616) (lf 12819226795) (lf 12819226795)) (lf 113263121064070) (lf 59930162520101)) (node (node (lf 50031738724379) (lf 3375461) (lf 50031738724379) (lf 50031738724379)) (lf 31339772698647) (lf 15906480325) (lf 68726792478765)) (node (node (lf 1319071) (lf 12080685108) (lf 1319071) (lf 1319071)) (lf 105016045559963) (lf 8117540287063797563540) (lf 16712130743))) (node (node (node (lf 1286277) (lf 3490067) (lf 1286277) (lf 1286277)) (node (lf 129204227498147) (lf 100065759117336) (lf 129204227498147) (lf 129204227498147)) (lf 5033730115) (lf 8523604059)) (node (node (lf 117108257235091) (lf 3277119) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187619) (lf 136354743648356) (lf 3557187619) (lf 3557187619)) (lf 128107668971721) (lf 1062977070778040516)) (node (node (lf 120409073868947) (lf 3285391) (lf 120409073868947) (lf 120409073868947)) (lf 105015642742935) (lf 14966989007) (lf 1135037413930598604)) (node (node (lf 11476967587) (lf 1089648) (lf 11476967587) (lf 11476967587)) (lf 68723570860077) (lf 14564368537) (lf 136904768684216)))) (node (node (node (node (lf 9518817198302440767492) (lf 1720444884026638398) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12148121765) (lf 13422878792) (lf 12148121765) (lf 12148121765)) (lf 139100905971869) (lf 122610379350219)) (node (node (lf 1433759) (lf 3211553) (lf 1433759) (lf 1433759)) (node (lf 7315234853) (lf 138550545711156) (lf 7315234853) (lf 7315234853)) (lf 55531042086981) (lf 14966988961)) (node (node (lf 3691241495) (lf 3342667) (lf 3691241495) (lf 3691241495)) (lf 31339638579237) (lf 129206375243971) (lf 59930565173323)) (node (node (lf 14832607389) (lf 3506553) (lf 14832607389) (lf 14832607389)) (lf 1515703) (lf 6107603027) (lf 8523735119))) (node (node (node (lf 1122437) (lf 3293443) (lf 1122437) (lf 1122437)) (node (lf 11208532105) (lf 17046757502) (lf 11208532105) (lf 11208532105)) (lf 17114325179) (lf 68725718605909)) (node (node (lf 3422724115) (lf 3211569) (lf 3422724115) (lf 3422724115)) (node (lf 4228259887) (lf 128655343566906) (lf 4228259887) (lf 4228259887)) (lf 8412670172895966150788) (lf 811075)) (node (node (lf 10330428900450345582600) (lf 3359067) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103915996995733) (lf 6241755205) (lf 1071986469458690218)) (node (node (lf 14966595743) (lf 3506559) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 46734814781461) (lf 811091))) (node (node (node (lf 13490135177) (lf 3244301) (lf 13490135177) (lf 13490135177)) (node (lf 1044936280432230536) (lf 15302008932) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 12819308721) (lf 139103053766861)) (node (node (lf 29138736029715) (lf 3211577) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040583343) (lf 14227996756) (lf 16040583343) (lf 16040583343)) (lf 40136939708425) (lf 1603340847750594596)) (node (node (lf 50031738707987) (lf 3506533) (lf 50031738707987) (lf 50031738707987)) (lf 34638307581975) (lf 5436465227) (lf 68727060930637)) (node (node (lf 1319065) (lf 12483338298) (lf 1319065) (lf 1319065)) (lf 105015911276715) (lf 990910679573102740) (lf 3080313))) (node (node (node (lf 1679517) (lf 3227925) (lf 1679517) (lf 1679517)) (node (lf 129205167055019) (lf 119856968712216) (lf 129205167055019) (lf 129205167055019)) (lf 6644392003) (lf 8523604047)) (node (node (lf 99516339658901) (lf 3457347) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691405331) (lf 136355146301546) (lf 3691405331) (lf 3691405331)) (lf 8560262138234951729288) (lf 1062977070777794724)) (node (node (lf 1946378261) (lf 3441009) (lf 1946378261) (lf 1946378261)) (lf 9076653869361651925158) (lf 14966972615) (lf 9298226494919463764140)) (node (node (lf 12013854883) (lf 16912523388) (lf 12013854883) (lf 12013854883)) (lf 11658617006051033448476) (lf 16711885001) (lf 208915598770236)))) (node (node (node (node (lf 1204359) (lf 140203773386943) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 14630838362) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 34638576148511) (lf 121510733373595)) (node (node (lf 1187857) (lf 3195173) (lf 1187857) (lf 1187857)) (node (lf 12684992683) (lf 116560447045686) (lf 12684992683) (lf 12684992683)) (lf 117111478853827) (lf 122060556402896)) (node (node (lf 100615985488019) (lf 3342673) (lf 100615985488019) (lf 100615985488019)) (lf 29140480991253) (lf 129207314800843) (lf 13355938164705535475754)) (node (node (lf 4228128799) (lf 3375485) (lf 4228128799) (lf 4228128799)) (lf 16711622839) (lf 680003) (lf 140203773485231))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 15637880999) (lf 12080783412) (lf 15637880999) (lf 15637880999)) (lf 17114325167) (lf 68725718556749)) (node (node (lf 3422773267) (lf 3375413) (lf 3422773267) (lf 3422773267)) (node (lf 4228243495) (lf 139650460008506) (lf 4228243495) (lf 4228243495)) (lf 4899528771) (lf 15772459235)) (node (node (lf 6789122479188201341064) (lf 3195229) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 828761849185206420) (lf 14027432139) (lf 1941613)) (node (node (lf 12819095703) (lf 1106053) (lf 12819095703) (lf 12819095703)) (lf 34638576115755) (lf 1531270608053633044) (lf 2023651))) (node (node (node (lf 630801) (lf 3162383) (lf 630801) (lf 630801)) (node (lf 58827831877675) (lf 1187952) (lf 58827831877675) (lf 58827831877675)) (lf 855787295642878112) (lf 14832803997)) (node (node (lf 29139004497941) (lf 3359035) (lf 29139004497941) (lf 29139004497941)) (node (lf 1369155862660481040) (lf 125358956118106) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 1477224663142154248) (lf 130307766132963)) (node (node (lf 102815008792731) (lf 3424615) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579666835849238) (lf 5302214727) (lf 110016382146554406048989228)) (node (node (lf 3422855203) (lf 14228168788) (lf 3422855203) (lf 3422855203)) (lf 855787295844221082) (lf 6375923735) (lf 25233924152))) (node (node (node (lf 385041) (lf 3277079) (lf 385041) (lf 385041)) (node (lf 1053944579064430763) (lf 136349643374616) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14161584323) (lf 17114587355)) (node (node (lf 6641530511650192507012) (lf 3293509) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282405043) (lf 16912449648) (lf 12282405043) (lf 12282405043)) (lf 50033081294923) (lf 196819964149830)) (node (node (lf 4093878293) (lf 3359091) (lf 4093878293) (lf 4093878293)) (lf 9076653868811560468630) (lf 1712209) (lf 69826572574827)) (node (node (lf 8338730055520019054755) (lf 1187847) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16980091067) (lf 1117012018828214424) (lf 16980476124)))) (node (node (node (node (lf 1597587) (lf 140203706269886) (lf 1597587) (lf 1597587)) (node (lf 3691372583) (lf 15704580202) (lf 3691372583) (lf 3691372583)) (lf 69823216672815) (lf 120410684874907)) (node (node (lf 663569) (lf 3309863) (lf 663569) (lf 663569)) (node (lf 15906250925) (lf 12214730806) (lf 15906250925) (lf 15906250925)) (lf 125908377182403) (lf 122060287901856)) (node (node (lf 819742003734659206) (lf 3473749) (lf 819742003734659206) (lf 819742003734659206)) (lf 33538661720085) (lf 1679437) (lf 131407546245323)) (node (node (lf 6375596059) (lf 3473789) (lf 6375596059) (lf 6375596059)) (lf 16711622837) (lf 14698586323) (lf 139654017433774))) (node (node (node (lf 581639) (lf 3547567) (lf 581639) (lf 581639)) (node (lf 15637815461) (lf 12483436602) (lf 15637815461) (lf 15637815461)) (lf 140200551866551) (lf 12839492372788972978204)) (node (node (lf 10403094675) (lf 3506485) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 128656283091016) (lf 11879702695) (lf 11879702695)) (lf 581699) (lf 15772442787)) (node (node (lf 7969822190145161576584) (lf 3162463) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638441930803) (lf 14027432133) (lf 68726792478821)) (node (node (lf 1318945) (lf 1187973) (lf 1318945) (lf 1318945)) (lf 11584834534455803985946) (lf 121510599237781) (lf 1859763))) (node (node (node (lf 9887797121271134814212) (lf 3293455) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736874783114616866) (lf 16912621692) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 104465954111648) (lf 139103053717661)) (node (node (lf 83417800140907063963435012) (lf 3195197) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450157) (lf 138553095848026) (lf 1450157) (lf 1450157)) (lf 119311039013061) (lf 130307766132933)) (node (node (lf 120409073885339) (lf 3391851) (lf 120409073885339) (lf 120409073885339)) (lf 135802102669479) (lf 7449731143) (lf 139104127639757)) (node (node (lf 6644097059) (lf 15301910628) (lf 6644097059) (lf 6644097059)) (lf 1548349) (lf 188022797156374) (lf 136905708339416))) (node (node (node (lf 647215) (lf 3490073) (lf 647215) (lf 647215)) (node (lf 3288703019) (lf 102266661453876) (lf 3288703019) (lf 3288703019)) (lf 8338874188302428700867) (lf 140202699612367)) (node (node (lf 7822230220957885309060) (lf 3424585) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550856883) (lf 139654889193596) (lf 12550856883) (lf 12550856883)) (lf 12175256455500821782594) (lf 1612349146315407398)) (node (node (lf 10537361557) (lf 3506547) (lf 10537361557) (lf 10537361557)) (lf 66524279136281) (lf 12396716465226540220432) (lf 7584210991)) (node (node (lf 10773132750418740527108) (lf 10201653272) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 139100906021037) (lf 51133398278219) (lf 139104060407996))))) (node (node (node (node (node (lf 286739) (lf 210015244632126) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 12482723847) (lf 99517413499043) (lf 99517413499043)) (lf 16980091053) (lf 12765561280206010400794)) (node (node (lf 1302663) (lf 3277083) (lf 1302663) (lf 1302663)) (node (lf 4094042157) (lf 128654940913716) (lf 4094042157) (lf 4094042157)) (lf 46734412161093) (lf 14967087265)) (node (node (lf 2080579607) (lf 3195211) (lf 2080579607) (lf 2080579607)) (lf 6863008549520194945170) (lf 120410416455883) (lf 136355080077512)) (node (node (lf 14832378013) (lf 3424633) (lf 14832378013) (lf 14832378013)) (lf 12416639157) (lf 941365585509941392) (lf 7449960495))) (node (node (node (lf 172037) (lf 3219847) (lf 172037) (lf 172037)) (node (lf 100617059360931) (lf 16912449543) (lf 100617059360931) (lf 100617059360931)) (lf 12819325111) (lf 999919527894007962)) (node (node (lf 1204243) (lf 3309867) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 116560715481146) (lf 1433647) (lf 1433647)) (lf 7822338331541218279556) (lf 6778806339)) (node (node (lf 10330428900450345598996) (lf 3473751) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363464596172608667668) (lf 5436448837) (lf 131407411765419)) (node (node (lf 10805829787) (lf 3408255) (lf 10805829787) (lf 10805829787)) (lf 2039993) (lf 1744981) (lf 13577312605488510795824))) (node (node (node (lf 1122313) (lf 3326217) (lf 1122313) (lf 1122313)) (node (lf 1044936280432230564) (lf 14630469649) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 9371806279240076607646) (lf 121510733455565)) (node (node (lf 14161240211) (lf 3473719) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 119860995244116) (lf 16040452267) (lf 16040452267)) (lf 113263053914246) (lf 55531981545509)) (node (node (lf 32437673615379) (lf 3391845) (lf 32437673615379) (lf 32437673615379)) (lf 34638307680295) (lf 15906611405) (lf 68727060930661)) (node (node (lf 10805813401) (lf 12214255621) (lf 10805813401) (lf 10805813401)) (lf 103916399648939) (lf 990910679573217428) (lf 17114783927))) (node (node (node (lf 1417349) (lf 3522835) (lf 1417349) (lf 1417349)) (node (lf 129205167038635) (lf 102264782405656) (lf 129205167038635) (lf 129205167038635)) (lf 5570601027) (lf 6376087583)) (node (node (lf 99516339626131) (lf 3309887) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187603) (lf 138553766936676) (lf 3557187603) (lf 3557187603)) (lf 119311039013001) (lf 1062977070778040484)) (node (node (lf 837756402579759250) (lf 3342703) (lf 837756402579759250) (lf 837756402579759250)) (lf 135802505322663) (lf 16040730831) (lf 1135037413930598572)) (node (node (lf 12013838499) (lf 16643981317) (lf 12013838499) (lf 12013838499)) (lf 68723570860061) (lf 136903762026697) (lf 2072701)))) (node (node (node (node (lf 1204357) (lf 140204310388959) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 14227767303) (lf 15369347237) (lf 15369347237)) (lf 9298010295745849426076) (lf 122610379350171)) (node (node (lf 1695903) (lf 3277089) (lf 1695903) (lf 1695903)) (node (lf 7315365933) (lf 139650057355316) (lf 7315365933) (lf 7315365933)) (lf 97926090784102505085681668) (lf 14832836817)) (node (node (lf 84022336846697872777953286) (lf 3457357) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 31339638579221) (lf 129207314784459) (lf 59930565173291)) (node (node (lf 8117414157133615939732) (lf 3539321) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416639129) (lf 5704933443) (lf 8523735087))) (node (node (node (lf 1220741) (lf 3318163) (lf 1220741) (lf 1220741)) (node (lf 15637733541) (lf 10200743953) (lf 15637733541) (lf 15637733541)) (lf 12819292335) (lf 51133398294557)) (node (node (lf 5570207763) (lf 3309873) (lf 5570207763) (lf 5570207763)) (node (lf 3154468903) (lf 12483166266) (lf 3154468903) (lf 3154468903)) (lf 8412670172896167501956) (lf 811043)) (node (node (lf 88520954929301) (lf 3391835) (lf 88520954929301) (lf 88520954929301)) (lf 103916265447573) (lf 7315497029) (lf 1071986469458493610)) (node (node (lf 10671579287) (lf 57349) (lf 10671579287) (lf 10671579287)) (lf 34638710399019) (lf 51132995510293) (lf 811059))) (node (node (node (lf 7379382255801213173892) (lf 3260685) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044936280432214152) (lf 15704342545) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 12819308705) (lf 139103053766813)) (node (node (lf 46730922074131) (lf 3227961) (lf 46730922074131) (lf 46730922074131)) (node (lf 8781505959783715651750) (lf 136353669906516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1477224663142154308) (lf 1603336999258325028)) (node (node (lf 10404224882845128286226) (lf 3539301) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437260579666835947558) (lf 5436465223) (lf 68727060930605)) (node (node (lf 1335331) (lf 13422362629) (lf 1335331) (lf 1335331)) (lf 105015911276699) (lf 6376022087) (lf 25233924152))) (node (node (node (lf 1679533) (lf 3277077) (lf 1679533) (lf 1679533)) (node (lf 129205167022243) (lf 125354526933016) (lf 129205167022243) (lf 129205167022243)) (lf 97322144410151951708749891) (lf 8523603999)) (node (node (lf 117108525703317) (lf 3178821) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959840803) (lf 138554169589866) (lf 3959840803) (lf 3959840803)) (lf 8560262142083443769480) (lf 7449894951)) (node (node (lf 4093878299) (lf 3457393) (lf 4093878299) (lf 4093878299)) (lf 9076653869361651925142) (lf 16040714439) (lf 1135037413527748780)) (node (node (lf 15235080355) (lf 17046683653) (lf 15235080355) (lf 15235080355)) (lf 12685107381) (lf 14564270233) (lf 208915598639164)))) (node (node (node (node (lf 1335431) (lf 140204243271902) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 15301640199) (lf 1368103) (lf 1368103)) (lf 69823216705591) (lf 122610245066955)) (node (node (lf 139273) (lf 3227941) (lf 139273) (lf 139273)) (node (lf 15906218155) (lf 119858981978166) (lf 15906218155) (lf 15906218155)) (lf 125907571876035) (lf 999920078052524192)) (node (node (lf 711652314142883974) (lf 3375445) (lf 711652314142883974) (lf 711652314142883974)) (lf 33538930286629) (lf 129207314768067) (lf 13355938164705535279146)) (node (node (lf 6375612447) (lf 3391869) (lf 6375612447) (lf 6375612447)) (lf 136901614297241) (lf 679955) (lf 139654017663182))) (node (node (node (lf 73735) (lf 3449251) (lf 73735) (lf 73735)) (node (lf 15637733513) (lf 12214255633) (lf 15637733513) (lf 15637733513)) (lf 17114325151) (lf 68725718556701)) (node (node (lf 5570256915) (lf 3391797) (lf 5570256915) (lf 5570256915)) (node (lf 7449468967) (lf 116561655005256) (lf 7449468967) (lf 7449468967)) (lf 5302198343) (lf 15369789635)) (node (node (lf 7969714099905612644488) (lf 3244381) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846776247694688404) (lf 13758980293) (lf 62129722712165)) (node (node (lf 14966579351) (lf 139269) (lf 14966579351) (lf 14966579351)) (lf 34638576115739) (lf 12544200348022960848916) (lf 2023635))) (node (node (node (lf 237573) (lf 3211535) (lf 237573) (lf 237573)) (node (lf 58827831894059) (lf 16643981329) (lf 58827831894059) (lf 58827831894059)) (lf 104466222612656) (lf 16980353229)) (node (node (lf 46731190542357) (lf 3391803) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702701) (lf 128657491050586) (lf 11879702701) (lf 11879702701)) (lf 1477224663142137864) (lf 128108474425541)) (node (node (lf 120407194837147) (lf 3457383) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579116744491030) (lf 6375989323) (lf 139104127639781)) (node (node (lf 6644080675) (lf 14630469637) (lf 6644080675) (lf 6644080675)) (lf 855787295844155546) (lf 188022797254726) (lf 136905775456473))) (node (node (node (lf 647185) (lf 3375385) (lf 647185) (lf 647185)) (node (lf 1053944578930204834) (lf 138548666662936) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15235326147) (lf 14967070879)) (node (node (lf 7822122132367603810436) (lf 3342661) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550840499) (lf 17046683760) (lf 12550840499) (lf 12550840499)) (lf 58829979623499) (lf 196819964149798)) (node (node (lf 6241361941) (lf 3391859) (lf 6241361941) (lf 6241361941)) (lf 1515577) (lf 62127843434569) (lf 62129856929839)) (node (node (lf 1351717) (lf 1105937) (lf 1351717) (lf 1351717)) (lf 103916399665325) (lf 1794139) (lf 16980476092)))) (node (node (node (node (lf 1597603) (lf 1148553160883421374) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 917511) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 69823216672799) (lf 999920078253867210)) (node (node (lf 1187977) (lf 3326247) (lf 1187977) (lf 1187977)) (node (lf 12684992677) (lf 136351656640566) (lf 12684992677) (lf 12684992677)) (lf 117111747322053) (lf 120960776274080)) (node (node (lf 1253401) (lf 3490133) (lf 1253401) (lf 1253401)) (lf 11363464596172608782372) (lf 5436448843) (lf 131407546245291)) (node (node (lf 4228112407) (lf 3506557) (lf 4228112407) (lf 4228112407)) (lf 12416622745) (lf 14295916739) (lf 62129856946257))) (node (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (node (lf 15637880997) (lf 13422362641) (lf 15637880997) (lf 15637880997)) (lf 140200551866543) (lf 14832853205)) (node (node (lf 12013707411) (lf 3522869) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 13422690376) (lf 12819243183) (lf 12819243183)) (lf 647239) (lf 1053967672365564066)) (node (node (lf 7969822190145161560200) (lf 3277151) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772796951) (lf 14832771277) (lf 59930565189709)) (node (node (lf 1297054836638056464) (lf 10200743941) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 11584825526706189451290) (lf 119311307415701) (lf 1728691))) (node (node (node (lf 1286289) (lf 3326223) (lf 1286289) (lf 1286289)) (node (lf 102816082665643) (lf 17046683665) (lf 102816082665643) (lf 102816082665643)) (lf 103366442483872) (lf 9298154428528259072156)) (node (node (lf 83418980732527781374738436) (lf 3277117) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466419) (lf 139652607492186) (lf 1466419) (lf 1466419)) (lf 128107132035269) (lf 130307766132901)) (node (node (lf 102815008776339) (lf 3441003) (lf 102815008776339) (lf 102815008776339)) (lf 135802102669463) (lf 7449862223) (lf 139104127639725)) (node (node (lf 3422904355) (lf 15704342533) (lf 3422904355) (lf 3422904355)) (lf 33539064504365) (lf 1540282755110715414) (lf 136905708339384))) (node (node (node (lf 9961593105864873607174) (lf 3522841) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3020251173) (lf 109963242962996) (lf 3020251173) (lf 3020251173)) (lf 1613893) (lf 140202699612319)) (node (node (lf 1237015) (lf 3457353) (lf 1237015) (lf 1237015)) (lf 12282388643) (lf 12175328513094859710530) (lf 136904835899593)) (node (node (lf 12684861595) (lf 3539315) (lf 12684861595) (lf 12684861595)) (lf 66524279119897) (lf 114912858317001) (lf 69826572574799)) (node (node (lf 10773348923200854310916) (lf 12080021511) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 139100906021021) (lf 51133398278171) (lf 139104060407996))))) (node (node (node (node (node (lf 548883) (lf 210015244501054) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 12483354682) (lf 125905692565667) (lf 125905692565667)) (lf 16980091037) (lf 12765570287405265141786)) (node (node (lf 1433735) (lf 3490079) (lf 1433735) (lf 1433735)) (node (lf 7315267629) (lf 12080513076) (lf 7315267629) (lf 7315267629)) (lf 55530505183301) (lf 14967054545)) (node (node (lf 3691192343) (lf 3244363) (lf 3691192343) (lf 3691192343)) (lf 1482805) (lf 129206509478091) (lf 1925227)) (node (node (lf 12684861589) (lf 3449251) (lf 12684861589) (lf 12684861589)) (lf 101717107974297) (lf 1728595) (lf 69826438324303))) (node (node (node (lf 303109) (lf 3227907) (lf 303109) (lf 303109)) (node (lf 819750800901554310) (lf 16912539772) (lf 819750800901554310) (lf 819750800901554310)) (lf 12819325103) (lf 1810525)) (node (node (lf 1543675923) (lf 3326251) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 119859250413626) (lf 3288719403) (lf 3288719403)) (lf 8412634141899923931268) (lf 6778806307)) (node (node (lf 10330428896601853558792) (lf 3490135) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 101716973740197) (lf 6241787981) (lf 129207851638955)) (node (node (lf 10805829783) (lf 3441023) (lf 10805829783) (lf 10805829783)) (lf 16711622809) (lf 51132995625029) (lf 1657386792661942320))) (node (node (node (lf 9739988966106397196292) (lf 3178765) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044931881714614408) (lf 14630920282) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 12819341497) (lf 139103053766869)) (node (node (lf 7748434236364146507923) (lf 3506487) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 125358553464916) (lf 12819226791) (lf 12819226791)) (lf 1646665) (lf 59930162274341)) (node (node (lf 50029859659795) (lf 3424613) (lf 50029859659795) (lf 50029859659795)) (lf 34638307680279) (lf 8707854109071898132676) (lf 62129722662989)) (node (node (lf 10805813401) (lf 12214902838) (lf 10805813401) (lf 10805813401)) (lf 103916399648923) (lf 972894631594852500) (lf 139654621749430))) (node (node (node (lf 1679493) (lf 3178773) (lf 1679493) (lf 1679493)) (node (lf 102816082649251) (lf 109961363914776) (lf 102816082649251) (lf 102816082649251)) (lf 6644342851) (lf 69825364451407)) (node (node (lf 117108525670547) (lf 3350935) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959873587) (lf 139653278580836) (lf 3959873587) (lf 3959873587)) (lf 7969930299079227113608) (lf 1044961022799544484)) (node (node (lf 981871590655615122) (lf 3375473) (lf 981871590655615122) (lf 981871590655615122)) (lf 135802505322647) (lf 14966972619) (lf 1067481769849749676)) (node (node (lf 15235063971) (lf 16644087928) (lf 15235063971) (lf 15235063971)) (lf 68723570810925) (lf 119311307448473) (lf 68726792364093)))) (node (node (node (node (lf 1335429) (lf 140204310388927) (lf 1335429) (lf 1335429)) (node (lf 15369412773) (lf 14228185172) (lf 15369412773) (lf 15369412773)) (lf 1564735) (lf 121510733439179)) (node (node (lf 1695919) (lf 3326241) (lf 1695919) (lf 1695919)) (node (lf 11879686315) (lf 102266795671606) (lf 11879686315) (lf 11879686315)) (lf 97926681079912863791333380) (lf 14832836769)) (node (node (lf 100615582834835) (lf 3178833) (lf 100615582834835) (lf 100615582834835)) (lf 33538661834789) (lf 120410416439491) (lf 61030076801099)) (node (node (lf 1302559) (lf 3187075) (lf 1302559) (lf 1302559)) (lf 16711622839) (lf 5704933395) (lf 110621361578709332567638062))) (node (node (node (lf 1351813) (lf 3326211) (lf 1351813) (lf 1351813)) (node (lf 11879637129) (lf 10201735192) (lf 11879637129) (lf 11879637129)) (lf 12819292319) (lf 68725718605901)) (node (node (lf 1812127763) (lf 3326257) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 136351925076026) (lf 4228243499) (lf 4228243499)) (lf 1630279) (lf 7181459523)) (node (node (lf 119309428007063) (lf 3440987) (lf 119309428007063) (lf 119309428007063)) (lf 846777897163571364) (lf 7315628109) (lf 1062978719843958954)) (node (node (lf 12819095707) (lf 1105925) (lf 12819095707) (lf 12819095707)) (lf 33539064487979) (lf 1531274456545771588) (lf 679987))) (node (node (node (lf 237585) (lf 3293453) (lf 237585) (lf 237585)) (node (lf 1400875) (lf 15704662122) (lf 1400875) (lf 1400875)) (lf 12819243169) (lf 14832804045)) (node (node (lf 46731190509587) (lf 3277113) (lf 46731190509587) (lf 46731190509587)) (node (lf 1450033) (lf 138552693194836) (lf 1450033) (lf 1450033)) (lf 12101424440460528091144) (lf 13134568224772871192612)) (node (node (lf 10404368998033204142098) (lf 3359079) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437260579666835947542) (lf 6376005711) (lf 68726792429645)) (node (node (lf 2617548835) (lf 13422862408) (lf 2617548835) (lf 2617548835)) (lf 105015911211163) (lf 6376022039) (lf 25233924152))) (node (node (node (lf 918828892453732484) (lf 3162391) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 837765199746654370) (lf 128653061865496) (lf 837765199746654370) (lf 837765199746654370)) (lf 13356277955) (lf 12913288357382577569822)) (node (node (lf 117110136316053) (lf 3195205) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840787) (lf 139653681234026) (lf 3959840787) (lf 3959840787)) (lf 8560262142083443753096) (lf 6644359207)) (node (node (lf 6241361947) (lf 3482023) (lf 6241361947) (lf 6241361947)) (lf 9076626847213796245654) (lf 16040845519) (lf 1957999)) (node (node (lf 12013887651) (lf 17046741118) (lf 12013887651) (lf 12013887651)) (lf 12685107373) (lf 16711884953) (lf 1711436585126035516)))) (node (node (node (node (lf 1597575) (lf 140204243271870) (lf 1597575) (lf 1597575)) (node (lf 3154436131) (lf 15301927012) (lf 3154436131) (lf 3154436131)) (lf 69823216705583) (lf 122610245066907)) (node (node (lf 270353) (lf 3309861) (lf 270353) (lf 270353)) (node (lf 11879686309) (lf 125356540198966) (lf 11879686309) (lf 11879686309)) (lf 117111747289283) (lf 122060556402848)) (node (node (lf 819738705199775878) (lf 3391829) (lf 819738705199775878) (lf 819738705199775878)) (lf 33538930286613) (lf 981897982156300482) (lf 13355929156955920744490)) (node (node (lf 2080595991) (lf 3416479) (lf 2080595991) (lf 2080595991)) (lf 1515701) (lf 6107586627) (lf 139654017663150))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 12416589989) (lf 12215001142) (lf 12416589989) (lf 12416589989)) (lf 105015911309487) (lf 12839352759550854397980)) (node (node (lf 82814444134824463330082835) (lf 3424565) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449600047) (lf 119860189937736) (lf 7449600047) (lf 7449600047)) (lf 5302198343) (lf 15369789603)) (node (node (lf 7969822190145161576596) (lf 3277149) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163456660) (lf 14832738507) (lf 68727060930667)) (node (node (lf 14966841503) (lf 1187845) (lf 14966841503) (lf 14966841503)) (lf 11584834534455804051498) (lf 1531274456545656852) (lf 2023603))) (node (node (node (lf 368669) (lf 3244303) (lf 368669) (lf 368669)) (node (lf 58827831861283) (lf 16644186232) (lf 58827831861283) (lf 58827831861283)) (lf 104466222612640) (lf 16980353181)) (node (node (lf 46732801155093) (lf 3440955) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702701) (lf 14630649946) (lf 11879702701) (lf 11879702701)) (lf 128106595147973) (lf 128108474425509)) (node (node (lf 102814874558611) (lf 3506535) (lf 102814874558611) (lf 102814874558611)) (lf 105015777091763) (lf 7449731147) (lf 130307900350669)) (node (node (lf 2886000675) (lf 14630821978) (lf 2886000675) (lf 2886000675)) (lf 846779546229620890) (lf 188022797254678) (lf 136905775456441))) (node (node (node (lf 385055) (lf 3408153) (lf 385055) (lf 385055)) (node (lf 1053944579064422562) (lf 139648178307096) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14161600707) (lf 17114587343)) (node (node (lf 7822230218758660702340) (lf 3375433) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170915) (lf 138555109113976) (lf 12148170915) (lf 12148170915)) (lf 58829979639883) (lf 196819158614054)) (node (node (lf 6241624093) (lf 3424627) (lf 6241624093) (lf 6241624093)) (lf 31339772813337) (lf 62127843418185) (lf 8523751535)) (node (node (lf 55528894275619) (lf 1187975) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665309) (lf 52233044189259) (lf 16980345020)))) (node (node (node (node (lf 873787397950718084) (lf 3162371) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745419427) (lf 1106032) (lf 11745419427) (lf 11745419427)) (lf 11732412989545260630046) (lf 999920078253867162)) (node (node (lf 1319057) (lf 3162411) (lf 1319057) (lf 1319057)) (node (lf 15906218149) (lf 138550679928886) (lf 15906218149) (lf 15906218149)) (lf 125907840344261) (lf 1859683)) (node (node (lf 13745439023113) (lf 3359063) (lf 13745439023113) (lf 13745439023113)) (lf 11363464596172608782356) (lf 5167996997) (lf 130307900334283)) (node (node (lf 6375596055) (lf 3539325) (lf 6375596055) (lf 6375596055)) (lf 16711622837) (lf 14295916691) (lf 1657386792662171728))) (node (node (node (lf 1237127) (lf 3178761) (lf 1237127) (lf 1237127)) (node (lf 15637881009) (lf 13422960712) (lf 15637881009) (lf 15637881009)) (lf 140200551866527) (lf 14832853197)) (node (node (lf 14161191059) (lf 3359031) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 136352864600136) (lf 16040468655) (lf 16040468655)) (lf 113812943986883) (lf 1876069)) (node (node (lf 1269787) (lf 3318163) (lf 1269787) (lf 1269787)) (lf 34638441930791) (lf 15906513101) (lf 59930565189677)) (node (node (lf 10805829785) (lf 10201636888) (lf 10805829785) (lf 10805829785)) (lf 11584834533905444192282) (lf 121510330671253) (lf 135255098540210))) (node (node (node (lf 1417361) (lf 3358995) (lf 1417361) (lf 1417361)) (node (lf 129204361732267) (lf 17046839422) (lf 129204361732267) (lf 129204361732267)) (lf 1597507) (lf 1826911)) (node (node (lf 86321931657363) (lf 3162431) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691421747) (lf 128658162139236) (lf 3691421747) (lf 3691421747)) (lf 128107668906181) (lf 128108474179749)) (node (node (lf 120407194820755) (lf 3457387) (lf 120407194820755) (lf 120407194820755)) (lf 105015642841255) (lf 14027448523) (lf 139104127590605)) (node (node (lf 6644129827) (lf 15704563818) (lf 6644129827) (lf 6644129827)) (lf 33539064504349) (lf 14564368585) (lf 136905708208312))) (node (node (node (lf 1302673) (lf 3162395) (lf 1302673) (lf 1302673)) (node (lf 4094009387) (lf 116560312827956) (lf 4094009387) (lf 4094009387)) (lf 46734143692867) (lf 1144036915530023070)) (node (node (lf 30238247673875) (lf 3490121) (lf 30238247673875) (lf 30238247673875)) (lf 12282388627) (lf 12175328519692063703115) (lf 16712016101)) (node (node (lf 14832345243) (lf 3252619) (lf 14832345243) (lf 14832345243)) (lf 1405154423445291032) (lf 14027448525) (lf 69826572574767)) (node (node (lf 11611185315) (lf 12080701492) (lf 11611185315) (lf 11611185315)) (lf 12685058221) (lf 52232909905995) (lf 2089087))))))
set_option maxRecDepth 524288 in
private def p2462270 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22f64d1891e91132e3c4a1405581fa2e8c4f28107138a01541be89c1117a2ffc4448bae917b0bcc1ba87b318f61f2c1ed8983065e20cc1078945190d22265ff840f186501565d189e5193627040838105135a27143e289ed00aa26d4013802500461f3c4c08983131620f44198839129e268445a887b06422edc09587ad037a2224410885311be22f420f82b3056e1bec2e98802993b01f420f88e390b2258c4714c9b9746041c4d689c507061f144f687b713ca1f3c4c0883d129e26844f080fd0eee2f54401840f0ba60da464cc2150df1325e2b98698935b041c4e28ba313ca041407e89ad13da1f3c2188bff1382009c0128983106622d419082dd191f0e2c1b648db9322236a4d6c02500461f3c4c1898b106620e445a887b025626b464789c0935b01544da81bd1112208442989ac992b1aa4649c4b90de5324635987be991f2edc4e48c8d8716308a5f4c027004a0b7c5f44c338f96260441e89a1100a1ddc4f045518a9e15424d6c2f3117a103c4d6493b931e24ea5f2c2d908a5217617a83ed065d20c603e883110b92e8e08389c50f8630cc1ba8029004e1f745d186ff11f2276441986a117c931be1f083b898cf253c4d188f6986703f408389c518ce27041c787c3184627241708027004a0c8445a88bb106620e447c891d1865319e08389c501fa0e3c3e18bff18ce10c441e89ed129e31ba645c7bb0e5532260b18624990f2f044ec4c8585be0c82641c4030fed32065e7894298ff1e2c4014c7d97c62e3263dc3750f96260c4198917128a26544db8021183e27445e089d9041e0cbc1ff840100de100c25189e90dd231e639987ea978300a40138bc098ef12843714c758f8a10c45ff4c73961622da638cb0b123131be3ee87030dfe27344f089d9097231b63bb8c6b8d421bca634c6a10ded319e47b87c30fba2e8e01480230e062e8a632cc1f13a1318e35087770de9308e2128c2298c30bec21d83d297671f0c5d94c5f900a2c6e58d89a098bb0b1c0484c5b87121f7a62cc83913161f3a2a8c5511005315e1cd87de98ab265c45a4c538cbe31465f58802989f265c4a24c4d9316312e4a0887a9893193c623c49d0b81311641a898490ff263c43f4c438eee2012620c9850f9930fe3818bd8987b0f6c3fb4c3b8c4e187a61cc2f507a530de03e814f10aa30d64c88880985f0bec6174c338052008c60f87df13a217945d14c318e8a2e2a617c3f307a530b641e89a118571ddc4014c298baa156c4014c278efa200a612c83d1342201a611c2fb06d930864d0883d12ce1e8260fc029004a306a60ec4a300dd306e2c485b298331f0c179838906d9305e2898624982b125c2e04c138ec201ba608c3a50fb9303e41e89a1100530363e887ed1817260c604c9971329301e41989950fd92e7601480251739301658f88b2980710ac58b4c01906625425ffc2f3135b0e0c1b648bd936a26b43e78981107a268440388050aba22f25fecbbb117d2fce2cd8bf297f72e6c18e4bf9907a26844024bf78a2a18925fac65700dd2fce31e861e917b1e3403e483b907622f25f8c91710662fbe4c187ce97db10140374beb97a21f3a5f4c7d11306265c45a832097cf20e448e4be5928a1b325f1c5b317c325244b7891a97bf24745eec94111752f6e4cb891697b30e7c3f048b996a222e25ebc78b10092f563bb87d317a720145e8c981179f268c4d04bcd8de62f2e5c7898097932d8c3e84bc78f4e2f164c2898712d52f0e25b86f297831a84366489992fe22625dfc38f0fb9234e41e88d2977b01f42a48090977720f45dcc9810fa12ede1708bb5804e00941904bb3871e1f7a47fc83911fd2ec63aa87f4975f10c44f64bad897a17542ae86f29757248c5d4c987134d2e9e1cd87dc974b1aa43d84ba3939a12e42684ba18b22198425e85d4973f0e0c5cc4b9d8b1616ca5cdc7d116c32d8445a4b99880611725cbc2f30f860e241b74b9588061fd25c9c2e107c20c725c8c6ab0b261ec25c7c9a3129d2e3624486cc97171a843654b898f8217bc3ef4b878e961d3402d4b8581d217125c1c3ff00dd2e062c587b096cf14dc5b34b7f854e0962476c4630a3e13ec2478903131e23b25bec6e70dca150c2524b7b84da1cc25bcc6a30e6a1c4a5bbc6a30e761c425bac99316e7268c4ac4b718f8220525b7c51504da007a5b6c6a30e312dae10a81f296d3099c1ec4b678a721fca5b2c7bd078e187a5b1c94516c3265c4c14b5f821604245894b5d92de25525adc0c90b612d6618e8b5783ea1ba25aac1630c3d2d4e3648b51906e25225a7c107069d2d3606b8b4b8bae16c45a1cb43123d2d261e987b7102d2d1e33e867b01212d1641988b5063d2d0e41e891496831bfc3714b23801607e45914b3f8b46168400f4b3d8c9601ba59dc3fd0eb52ce63958731054214e40374b37858e07ca59ac7930f220242599c8551663016c597c82510912cb63b886f49657207c0054b298d7214543974b2781b22c960058b2380b6207c4c788469643260458fc9a3117d2c7648f8b1b907a26043e5475b8eba1d6c0374b198a2619ec30e4b1785ea0fb41e94b15882a2012589c21904362c46005807d1046264442a4b0f90aa01f2586c7e9161720d44cc4b098f621f344b989a313012c1e23a84710e512c161c8813a960703a42e34b0184020cca57fc20f0dcd2bf60b2800d00dd) (q (ReplayFast.packedGroup 6 0x261c4a94d9597ce16ba6c9c0d719db33b43e84d918142027c1ba8b98973f028404f8b9e9b1f20f44b987b09b1b006400d86bc9b1724844cb89749aff162425c84890baa2d0c2d74d518146027404189f700c226ec6a84b4b8d022d2a5a6c4b9147d2d2e5218b4d14ae2d2c32f86271afe28bc3e58d898b12028404f8981130620f4419891f122e26546bd8d67146e035c519838308ba0f6c20187ed14b5361663a8a3299e3028404f837506f633c26bfc09f013a04ec09a8375019235fa5a6ca43013a2d2c04f8b4d027628bc6c287de9b0f103c4034d858b12197c313808300fe1edc3e187c1146e19fc6bd8641123e296c41e89151326359c6be8d8387b61fb25a6ca430cbe189c5a683a7145d344625c89ad935a359a5a6c39b1466162406b8d67122a20f448f8d7b072628da5a5c0fd1486162432f8627013e02746c18a33169a295c2eb8b4b123e032406b883d145e26046884b4d9486189c32f8d83146603f42c48d85169a28ba6c2c09f013a01744dd8d85021e0e5407c813c9b0b027c04e807f13ee046c05c83a90279360e04f809d00fe27dc6c18d8514ae316c08c83a10279361607e85890bae247c41e8915130236142d74d119a2204f26c2c47d1b0a0be400d8d111b0e28fc2448a4b041e0cca6c3c0a3013a020c4fb84c509cd361604f809d00fe27dc08a811b070e04f26c1c0fd01922d2a62dc7c318b52d2e2c48b4a9b0322f44c04d7f97e2359a6bec0c901ae0cc45194d7b820e175a6bcc5d718b331644934d77922a041c41e891f0bad35b66b6831e9aeb12242d74d738c4e18ac5238d718ce61a626b7c5890b5d35b645e88b29ad7294c6b4c773100535963b788148d9f293c41086cf145e178c52180c90d4617b451f8589091231f245cc999106a24646b346cf8192208445c8d650d9e295a6b3c5890b61359652786a31ac732dc3654d618fa62d8c3654d5f8b122c226aec6410fed356e3e78981107a26846acc7811005355635186ca9a63146431248b991721ccc527873b0fea296a45cca4f11721cec52d84031aaa295c1ed80c9104228cc1be8b9b064922e66aa8a5707b603244108a4f0d4634c4519837d11720c92698c3db149e1a8c3658947106a26646984d579a0612245f14d55949e355439a8a529aab0324367c821149e1a8c3674d5392861b2a6a8c4ab098a13a26a7c7810de51b3e2f585e1147e290c2c4848917c61b3a6a5cc710fdd32c65858d2e904332c452b83a5149e07d43518821106625446a54d4d820e28ba6a5c0a1013a090c10a8b2d14a52c2e58589469a93028404e8393049932c665888209a8f0fcc51d4d458f021bd26a1c59119e9350624386c89a7f164c5954d3d8cbe187269dc5df147d34e62018a329a63100c6988a4e9a6f100c19a4b218fa22c841a7473d8d461cf424586c89a6b22fc4d188749a6712e42ec4d3194b634be39d87ea9a5b17ac51f4d2b93e626dc04980cd01aa2c92693c7c10f7d346617387b09a2f1fcc52d4b338d4623ce39a86c8912717642658126904726444114839966601f2416c1070bb1209608383509043293c3518a530e6a1dc44a281f513e626dc050809d01261b2468b8a570f9626044c2898b107a20d441c894f12d621ec37a86f30f3e1e8410a81cf08c21494264854d0506090c6938375146607ec1ce83851122224c44b8a2f146e2084412882d1a32207c42088f30016012424680cd024d345e23e8d17147e1224694c5e11485345e05180a1013a020c04089f70e06091c1268d1709d1349e48b88b513e626dc050809d01261f2c4c08985107a20d44a7896b0dea1bcc3cf87a1042a118429284c904860dd4693882510462124477800b00b6123417280cf0b1e0c7c0bb85b09a4f0aa404988ab05a1349616f834e9a471c64389852309f53486050809f06f233c268fc0d3063d347606b8c1a9a3710c440b4d1993e626dc04980ff02062c4a68bc393044e00742624d158cbe187a689c84700b534461ba87d09a1f197c34c4d0d87b6342e67087ec9a13302c3e74d078f9e1cdc586cb0d130934162c480d70b61340e24486c89a0332dc3644cff86fa1f3a67ecbe30d912cae4108b2a99f7103c1ed845899f31f2c67bc981107a247c67ac4b90ba933ce39d87e899e333ac51b4cef8f96035c676c98b17ce16c2675c43108b533a62448ce78d922c344a34ce58e6e338e3f48ce1996226525f0c4890d922f842d74cdf84a6095c30186010286052c27c84f5164922e645c86ca99bb263c4814cdb88e214d42554cd98b36187a66bc7ed1326335641e89a11629334e1ed845c97db101c5f64cd187160daa666cccd199f19543af87f2999b304c665c7f30fea195c5f64cc996ce145a3b5c54500de195c3b54cc78a821292662c54109552cf659e875f0ec225640378cc3880e1fda59ec7f30fea10144acc64d167917fe3f78993107a25644b987110bfe1ec2660c431103132fe1d181cb027532f6201833099770bcc1b64cb9892a1b9a65bcb630f952fa61bc8be8996727446598c1e996b16cc659c917196320cc657c9830f9532b662287ca91fb25bc47e4cab89a220de47e883713121f2a654c7330dc5329e25085ca994b1f3c60f8ca397b6260a650c29d00dd327e1d087de99372f6c2db4c7b8fd230ce5e7899297ff20cc45a8b92975f2eac2ea4ba3930e248a4d6cb430ba9) (ReplayFast.packedGroup 6 0x2e0617082df151d2d4e2448b53170138e61f987f69c6f05f43114d8b9a32362c6bd4c0189721ec460086f29c6b263c4294b5396a625e2719c4710a31222637988890d9138c63d88d8b0ba938be01680310b9121ce03e810d10b2258c4394db5932e36d2716c2e1063938ae21d83729c4f07d45c543279c3a0c9a712c3e113321fba6edc7330fd10d4e31e835292931a846a6432786a618f419349178fb21172193ca5b06a620cc051809f0c4e290c2c4869b0bde17ac5178a3f097225245258a531c4a389c379869f0d561ab448b8997124217640838a370f860c9c6ed8a5e9c530f6c3f74ddb820e376c51b48b981ae22e2193ce270b12028c04f869b0bd628fc4a48a4b0dfe0c9a48bc917132a16bc2d887e9090a1d346954e278ede1ddc5b88a5e9c4b16244a88955132e25bc48b89250b62176406b8107146628dc3e183891c2b1bfc3ee4949891216bc48d896f1292383452949a18c1e1efa48cc9a3123e1762193c0a30142027c34d85ef145e1f7419389151232268c4c389a113323852193c9bb13ee16c42d780d708fa0c9c5194e238e8a1224710c7e918e216ba70fc9871231387632083529c37261c4a343278dce0c9c1048b3f967e1efa43cc98710f137d66fa89a89bfb1d146fe48fb930e23ea464c8e9119138664d388049c2f006c0608d309c2b1fb467d88049c271c9c1ec4e11841e090a707c0c302c9383635087451a05382e3b7872a9c13103c4024e078de61dc45274e0596ba24925ddcbbb129d380e5e888029c031e045274ba98f62200c5d489769bff1d146714dfd8fd226644c3895318d937ee3bb86f29be31dbc4024deb881e0daa1a9c83301460d4c6f54ded814637ae04f869a9b9725bc4b64bdd8f96328c2d7491d923a2f7418f4d8988fa16ba688c8150ede33c625c8c6a97331ddc25c83b5975e200a1a9c35314ae018402e85e10cba17ac51f85ef145e290c52385910c4e0ed452f8663173216e62dc8a329733035c68843b586a6295c2f78a2f00c201742f0865d148620cc31387c11032103c6ed8a370b7228cc1bb83b48b73028404f839b17310ed608380d705be359c1a78b1f12290d4e523883300ba018431383b50cc6297c2dc8a430cba37c4523866314be199433085911b121f3c4c189891302265c4b789a3122e255445f891f1ace16bc6c48353081e206c3b78cf10ba636461a586f899e327cc04989b70bb212e425d8a3f0bda28bc0668b131b950d4e4f98093136e33c42ec8353069e12ec1758b1299e327cc04989b70ba6041c51785ed147e11fc5af86f70f5a0d32669c7d1130626044cb89a312ea22fc5c88903869e2d7c1a6485790ae01f22dcc6270b72194452d8a5319ca1f2c5278983132e26543f487330e8a292c35986e312061ba25e6c1071a65240e3e58983132e265411e8cd2910312e4387cbcd0f950ed6523859113e6024c4db86271206297c67887cf130626144c08997130e268c48b8995125a25d44d3891f0c02180c40188070baa175c15b855b033a11a4057807d10aa26444408849120a0ed4521865114b61fa43f68a5302da2e1a1dacd670b5e05ac28f814d09fa0ed438787b099e3240c52f83750142027c6f68987134e37ac4034b9f86f60df451b8b9f1465240e02e80611206362432e85e319e228ba6c4c3751a4236445194b4d81fa04ca481ca470b22189c3e789811346247c2ea89030ca236242f68b4c9b13290c6c48a2e9207291c2c889811346247c2eb85d51306265c4ba892d132a27cc049805d136e01843138a5b0cba178c3f487ed0c02180c517852307b605b4146855308d204fc0578d7b00b628dc4238c61131e28ec40f89030762002c27e86b10f6133de67b87d09bf312e46fbc5d5124a37d64b789550de537ce67887d29be3330451b4def85e61efa6f6c9850f9533063e28cc09bd7103c22d4de98e6e1fa26f2c01b02c634c26f1c7350d95374e5ba87129ba3124c3824d4d8e8a1b225a5c7e90e8a292a41ec5911af520ce6e8883314ae376c51b87c11ba6296c5a586271bca103c2158a3b05ce20f46ee87ed14660f6c1cd8de2907b264c41e88bf1a9a379e2f087de9a9b0dd41d38d4d069d37964198a570142027c1d2845a9bc3189c3f64ddb8142027c2188835871e116a419cdd314b6374431388330f96261441a89991bc2376c51b4de19ba6296c6f08a2f0f96260441e891f117e261441a89990cbe189c050809f1af60dec08387af0fda33ec1a74ddb8142027c21883831bb5378e050809f08b937864198b4b013e027407783990d0204f2419ca331ba2189c6e98a5b0f96260c41989951bba28ec21580a1013e377e6c184589bbb0f843f64ddb9b06114a6ecc3751a11375e3548a4e9bab1ccc6df4dd38ca22d2a6e8cb4b010601fc31e867e961b1f343a28b0c9b9f0f6c6064dcd971e264a6e5c3510f5a1bd26e4c79f1b8f26846e2c9a312cd36f66de87e89b8730cc3f64dc18fd230cc4014dbf961a1f326decc2d1325334e050809f19a61fb26ddc65f1b731ddc6d44db7884a28ea6dac945171536ce050809f19d536c63b886a90de52dee35d8b7a9b5f1ccc3fa4dad881e205a6d5c0e9066936366c687be9b532c6c4014da78e521dbc4014da592a620d44d388029b471e6c3944da18e661b226cfc0d70641300660089749b3b0d344d38d9b930e230a6ccc9a71b2f))) (q (ReplayFast.packedGroup 6 0x274c59f87011cda29fc16f888114d20ddc60282db177a1ecc7478acd0fa2260c4cb88b5189a0f6c1f8831d00de07d424f86e6989b044c549888114d2041c59f8e6d14fe0ddc16f8701180a0b6c5de8e8f159a1f444c089a3117e0d4410a87b70f660b6452189d308ae0f4c1e881bb02f231340378249093e080c371875704e12ef60898a93167e39b453f888114d20ddc16f87011c2a2b343e88983132e265445a8bbd189a06ec73d8456977b131c5208a0d13a222045348b3f1c2a2b340898a931cda29fc1bb87d11316250443d810705be260c4cb88b50e0226044d188bf06a2085412481f5063a0f6c22b81bb0252012441f898f10a60d3c159891f131225bc4aa896d180a2b2c16c82cf141e290c7328ad1083a070c5de4e6590321a247454c0582262a4c59f8e6d14fe22045348377020e1c0422a845b07b606ec6028c4d1d1e2b32626c7d1189a3a1261dc3db01920c7a59fcac71cca044c5498c3b14d2041c74c8acd06f61f444c18997116a26044d188bf1316250443d8b3f15963a5c16c82cf123e26244b7896d07561e843e3876f1036197c5a387af1af523be4c888ee967f044c549845508b60f6c1f681bb14fe3a1416f831d167e0d4274cc7031d1f17ac3f14c3b9cca1edc3d98ac70226012c7378acd1d1e0b645658e971d3225165078a4313a61f2c61d89830ede1dc44cb8ac9128a1d945c5826d03ea089c1244e999cca39bc5638e8f15963a5c16c82cf159a044c54983ab04761f1c42e8a7f05be0de43e88989130225bc4d1896d117e247c3d08b478ffe283c5208a0d14861dbc40d865f168e2b142c885d70baa042c3788e7706993a5e3998745159e3a461f987f49d1f39bc566804b158e044c54983ab1482283422a83db07da29fc16f8e8e9cdf1c0c2f887e29ccb2b1c4408e9105b22b2c7328e6e9d2b0fcc5fa87f89cdf2b345078a431cea2b4440b88190cf239ba749c9871246175a748c11315262204534810708aa116c1ed83ed037629fc16f83771cca2b343e889831302262c4cb89a3128222d445f887b063a0d447428b3f83ea2cfa732c7030fb92206440804b13a617b40e5813d1cca115a747c3790f96260c4c48981132e25bc4d188b512aa22fc18e81f504860854565835118c60d34350810b1cee1bd2746c1e304253a2e3ff8701075629045068e8b0f4e39742b984af09d93a2e73b86f10342176a744c1eb03d20f42602c2df049a092c0fa8215063a30141a84e87820e29a2742c045009629a4083837b02513a0e4cb89950fd5399605c8e649d030a441e84e7f842a0d4273ec2190d5a1bd273dca4313a60f6c1f983f107de0c74567806f03ea127c3f58e798e661baa73bc7790ef6238e03e88e3084539d6534811315260dec3bb87cd130626244cb896f132a25b47308acf07e611541678daf0f4139ce286861c9ce309b41e84e6f8ade0242736c20f10b939ae4b689550f421bd416782150495398e3bb8e618e8a1e843f582cf19130f6c22a4c3b8d42260c4c4899712de25144b689550d961e8437a81f5059e2cfe10a824282270e2c0898369042a2cfc3e18acd0f8a2b4461d8ab509721f2c4c4896f12aa2dbc37c4c3b8716044c1b4822104462cfc3e18acd0f8a2b443da8b6f0f9626244b7895506d208545078a430dea36a437c865f0cc612bc5628c3b0122070c0b081b898771aa45648a0f13a6398c2898c89003d220602581cb0bda04ea089cacb022603f459f87c3159a1f1456887b50eee22047358ab509721f2c4c4898112de268c4aa891f1cb922063bb8a0f1486274c3e58da91306197c3318997158a265459e8c3b1cc22b3a089cac715962cfc35087c3159a1f1456887b50eee044c73588811569044e3bb82fb141e274c3e58da91306197c3318997158a26544ad8c3b035a044c1ec8ac9049e2de261dc2fb141e045461d80c1185e2b3a735c38b13a6043c02581cb0bda115c732813c9cc306b4089861f1592189c6f44c3b941e290c73081151592030461d8de882270bec0894e61822a03041ec862504d6144c0484e5d9cba1bca59fc38b167e2b3470a8acb05f60e2c611836b042a2cfc5668a43141e088c7308ad1158e318c4a88997132a1f74563838b05f60dac118845507b60fcc56787450fd537166e2894e9cd308c422d4e678e061f82732c3ed07e203e2731c69f0d421aa45638ac9092a144423d4e61902e20642b781b501212cfe59f8ad107160bec1b58223042a308c07e87cb131226044b789a312aa247c73081b5103139865078a430122398440e876f166a1bd43548ac89cc3197c33d85d71cbf16445624e5d8f56176259fcb3f16df1ddc5654b3f87160bec1b5822105f60dac10a8a0f13a61f2c6d489890cc625bc56289550dea1a7c59f411382c2044c1ec8b6f0c49396e3d08e598fd62ce660489688ecb0f641e8817d16711d8e3b1806d0ec936360628d8c9caf0b9c20a83b89cab01ac03487669ca7166c32387f719b20dc630e82a102fa2d9c037436986e21edc1b44e5189721f2c6c085da9c9f1074726c66d100d392e6e48b149beb1eb46fa88049c93196c32c806e97eb19545fa4e478a9a1752722c7cd17961bda721c333065e061c07a4b7d96fa00c43734be18d422f82720c9970b1634664ba87b092e7268c4b98d1898bb010462e4e3f805a00c42e34e3d8b1635d271dc4431031) (q (ReplayFast.packedGroup 6 0x2d4a73bc7771ced2226350888896bf00dc5af4b1380722c4a6c6c0c31b19385e2d18e169bcb168c6f2481f804e207a722c6a11c89212635988489ceb1dc464a4e6f875239ba608c6ff182134861ba8d2085a7026416941bd812e06f206ec02501b90b4604c82d083f7009c0fd41fd804e07f2086c0370219087601c821c891f00a424748ed805223b2246c029091915e604d8578808f008c023457b813615ea024c0230091036e01280da9cdb0a447464e6187362172663c3971cd933160188cc6898b00c4662404380861312260c0430981130e02184c2895300c4254458581461612079c02d01e503de01680f681eb00b407a40f9805a03e2026c03d00992dfe13d8b7e822b00fc08a4119807e046208bc03f022d046e01f811a894b00c425240fb805a03ea113c041044d12ae01884aa894f00c425344ad806212b2109c02f042538ce29a8e3299b700c466d4daf8dfe1f8240fc6a10d561ab400581fd103e263c4484ba5809604ea5c8c5130c39044e0898aca9187144c3974113822610ac568877711862b344a9c40f18bd15f62be84e6928f0fcc6ae48c3822610ac5688acb0eee0e942128a93141e290c2138429012215242078a4113a2283440289a7130e251c461895312ee2e9453f82df1722240c1bb8a691cde17bc55a87e309721bfc6368ac6974b0e94736885d158e07d43508e970d952e1e34c8693039617ca4bac99712ea2e924cac5130e5126160e2845c92db144c2b8495f86ee2d3a4adc96f12bd211e42387ce9247012c09e491f979e35a245bc987116d22fe3318ac4916b265c4ad487b82f2115a429c7c1102d21263ab87290a6a1b8a423ce8313051fe60d883d282272b2c4918acd10f62ad442483a314d20e5c53f8113152633fc4c089a3117e26144c389a7131225bc4b68983132e22d41ba891f148227445068a4313a639fc4238acf07e6214c56488550392195c22c87f9059e1ccc3d04853948228346b48805034236bc16f87a10f3e2cfc2ba807d10a6263c45482d1050a0a0c18e48558eb61fd2427c26507a1211e67f8985130e269c4c4896f12da260c4cb88b5132a0b7c42348499596248c566891f02262a4c43d8ab5148227445068a4313a639d453f83790f9a260c4c48985132e25bc4c38995116a25b44d38e7f109e0b3c16d87a70f4215d43998e9506f20b7c402841b083a01f442a8991109239ec5c3495582ea1fb2427ce7f02262a4c4918acd1cea29fc1bc87cd131225bc4aa896d1306265c45a899505be29044e8845507b60fcc5678e610fd639f44274e7592462b3448f83ed1cda115c56381cb1ce938d671a807c9cff1ddc48f4c058eee1e9a4a2c29504e1247e4918acd10f62ad45688945074629a41cb8a7f02262a4c67f89811346247c4c4896f12aa0dd416f8c05168f041c59ac4b91cb925160898a9312462b3443d894514fe0de43e68983131226044cb896f134622d44b688bf123e39fc16782d905b62b2c16f8a4313a62d1c3d387a10ae61ccc59a8e959d2a2b3a59ac733141e290c4e987450e6e2b1c5648e9b0386024459a867710353a6e359845707b60fc418e806f03ea3a6c59a86790d3215043744b4787562d1a73fc2df141e290c4e9845508b60f6c0e5831d14d201340fa81071cfe090a74dc6b30e5214d4374494592462b34089887b141e290c4e983ed05ea39b458b845508ae2b1c0d282d9159602440e58677009a20643d98e970e0a2512747c3e90fd92cbe15b82b50699211e402841b083a2cbc3a68e8b170e211c424898f1322214c455807d05a215d43d34e8b81a60fa418f4e7b87d21fb4731c175063d213e3a687ed063a0c7c0fe8175112e213c5c34b2f8fd61e7c73183e907ce15dc5974e7380b6213e49f884e9cd7198c2c885d49883261c1bc8c409cb31ccc374494f8e6e1faa491cacb14823a2c56889d314860e9472c8acf1d1e1ddc0898a931cf61f8c43d8ab509721ecc2f78a69020e248c4c389a7100619ac50688050836393c03e8853131e22a442a89911092198c562865f133225ac507804d0f6a27444a78ac71cda29fc73187330e6e2e1c3728ac902d20fa410687ed00de189c7394e638f421fac1f382d09247248c4a98e5c929f1ddc3a286a118da39ac4a7896f1346266c7314e9988fa1332747c3a51cf61f72745ce7b074a3a163e087dc9cf7274c52183a51cb22b3c43d8ab50dfe2b1c56584b91cf62b446368951129e265c4d189951cc7259c7314e7b8d421f0440b88190ede197c25c8df70ce6397a72cc3f30fea1fdc22a8457053615140c2806e96df39643cf48e39ad222066198de890f7044c5498a4113a22834263888106ea0e941d18397159a29a453f82df11c62b4408387d11302262c4d18941117e21ec1a7841b083a39ec5b78e029cf719ac03e885910a6258c4c7888d107e0124093812901a606f2732c1c908b1322e3508ac696df044c54984c711020dd41d28acd074629a41cb8a7f11c62dbc56848e385be0eac52089d1141a1ffc60281070fa226244c0898b12de268c4a08955117e247c43d8351069e0acc73e8e5d097a12ec645819311c5322e09481250092032c42088239046002a602c76f1036197c08387d11302268c45f891f180a0d42626c2d1165f016c59788aa980b1bc42ed4bbd99160f42478c97f11e12cfe15582a9069922060898a931486) (ReplayFast.packedGroup 6 0x15442ad84d29de70b9c7794f7f81ce06327beca330026005c00a89409ef730246ee4f798d56209a7bbc983130223545e783b90bf2201a7bacc33100d065e0cb80af029d3dce25c84d2926f18dc41789369ee305d47b7cb9b063d3db600a89789ed72fa44e24f698d661ba27b3c78115d53d96386825a804700940118055024d3d8e0eb83bc9ec312843754f5f89aa28f27aec4a10b813d6e2ca80af0bad3d6624d85c09eaf03440a74f558b1e03442d84f5396ba217a614c66b18513d462ad85d4975f19ac5d78c7e9e2b191c3f987f70b363c527a7c6a315093d365428773150d3d2e3bb8a869e931fdc3fa876112b13d1e35386a510453d162c6858f10453d0e35986e49e8307a41374f3f923a359a6a9cd8f1aa53cf617e82ff12ed3cee58d88069e731a845c64f378b123b3279ac13f0c3d3cce23388ea9e63161c6c74f2f8632359a796c4890da13cae4ed875513be1dcc4f14f29891216da661c64d19853c9e2c686af10c13c9635d82630e553c8e2c485d69e4316244304f1f85c20f7c06c831e9e3b005c00980409e371ab447547198e26148c38c4f198d661d643744d6b8eaa35ac5274f1586e2101c5f68b670a86188c78a85c89ca71ddc5794c37856230da1b8c7f70fe60dc430f4ccb9d8a192c3268cca9c6f191c3fb87f30542166c7178e531c6e1d543af806f02fa061c31185c91e2f159c7194e378c8e1fdc3f982a10b3638bc7298e37030e01bc5b386231e2b02ec74d4e378542166c3238e2f0b8a17242f28543094e01bc2388e369e271ab45884f118d52363a787c77316293c3623e85b28b570c843d585ab0d993c2e3bb8b149e13119c2474f078b1a163c5954f058f022012781c599104d3c063578eff8b2e23aa77ec7610fe933263aa8cc91c921fca77dc5990b2e05245884cc98ec21acc3fa829d05261ba4395872f093615a46644ef99756200a77bc6a91bf13bd61d387e2977f1f0c5df4ef3882a0d3a5d4c6a90f022ea2778c9a510053bbe2ce849b08f53bb62c88eeb91d632ba774c6a915bd3b9e3c08ade9dcb106420b88389dc71eec1b64ee193ce295c7688aea872b1f0c1ca4edf8f8617a41cac3950fbd3b7607e836c9db7052c5924ed990463b5e438810c9dab17a4764486b90d6212a769c9ef14be2bbc768cec50cb61964665c75b1995291e5238017002600544964ecf891e002c47a4ecd8d42363a765c2e111d53b261d387de9d8f1f0440c4eb19d620532762c7f30fee101c3ad4ec39a323b0647589a49d7f1ccc3f94ebd924233d275dc6270fe53ae624585ae9d6f209c4834eb58f9e260c759c6a111d53ac661a8b0e9d5f16442eb4ead84be1cb22b5c5630ad613b2755c26d0ec93aa6078840106613a9e08385da9d4b0b1416481f29d47023c2b38731132e09ba750c56b0ace11ea6a2c6a91a893a5e74b8aef0e762b9a74fcaef15ea3a763b887109d3706c40b24e9795de39b45734e958d9e292a746c6a10e761b2273fc96f126639b635186c8942f285c574873b15c1346620a8806985f00bc016833294571aec513c2f70f7d288e2ce86b90f7d287e0da8114943706d408d4a178e6e1d1456f4a1393ce295c0374a0f801a003c1824a0b94d6041c54a4a078b8e06242e04a0385f2167c3df49ff88e2125c4d949fb9bba1fa43a28a8293ef31cc3f549f5860a00fc020836893d701ac0b249d7805e00b419b45d18ba20d424d9c729132e1db24d7c59b0a2a143430584a70b81268e28a847a932f1ca414a873093232c1c35984a30a2e1ca200fc9e3003d25fe4e9897e92fb271c4be497b93d625ea4bcc9e712f125de4f7897692df277c4b74963939e258a4a0c9c3128124fe4df893e9267276c4994931939624c2496c9d71259263e2128c2e812326ec048492b937624aa493c9b9124d00f6015803c806726c401948e78042239a4c3c02f1cd90136015804c808f02540234049812a0122023c035008d012601a8048812326cc0484017802e024200ac0150121004e0098090803f287c00f497f941e007a4beca03003d25ee513801e92f3288c00f49779456007a4b7ca1b003d258e505801e928327fc00f493f93f6007a499ca17003d24c6503801e925b284c00f492b93ee007a493c9f5003d021e043801e810b021400f40418082007a01ec03d003d00ce019801e91cf26bc00f40898112007a01fc03f003d016e473805a8017239c00548af91ce22ba447c8e7111d229e47388a6913b239c44e484591ce211203ec93f00f920ae49f882a921324fc484484d92c62132417c963105d20a64b18828904f25fc41348cd92fe233244ac97f112921ae4bf886a908725fc421490d932224ca482c991120922864c888a090d3264443448df931e237a44fc98f113d21be4c7886e90c3261c43048eb932e346205bc997016d23a64cb892c91ab265c46a48519346214246cc9a31255216e474885a916323a446c487d91d221f20d1c941034521664a08858910f250449848659282249a298c96f0a6111b64b7846c8f6325f43d8486392f61ec2430c9770f61217e4bc87b08a632434298446d91d611b2178c8b105e1068e44381a2816f218405b485b90ca02da42cc863016d214642f80b680fb216c03e484d90b201f202dc85100b5212e425805a905f213402d400b905e002a415c82b001520a6414800a904f209c0054e7b8d46)))) (q (q (ReplayFast.packedGroup 6 0x21944164ffb801a003c00890bf12f61edc16e83752192270c62b85e10bd6274c4e785891c2a276c7fd801ea1930dd4016802b219226fc869c5ef20ad434637f90cf9b8a276a864c00d001e004485f897b06ea1edc16e837712fa41445df8e150e06274c4ed89cf003e16247fdc6a11ff6383285fc7b70f7a0044007800d217e38bc3f989d30e66162486487df0bde17ac49f89cf219625f4179894101ae38544ed84890d4233f2866ce7513bd432e3fb8339214d35b62c480d71ada35ea864d0bf0fee0e3c85350bf8f6e0044007800d217e258c2f587030fb542fe32889d3218e276c31390bf0cbe35fa85fc6270ca2274c0068011001e190449690c713b61edc2c484890b5e24545c786a1097235fc3798663217d431e3dd8031005e1bfc37350c5a0363412861c7b7218310ac40c50bf8ede20544f750bd8cbe206285dc745003d42e66e2801ea16f3d540fc81f701b242d624590b389062c92858c7330e8a1ba44ed50af9b1e264a856c6a91bed42ae2b38622a15300b401581bf022204ca853c00f001a100c1f98304a14b26ec008800f001a041c1a788c710ca35ec791859112fe38dc49650a390ca2f32850c1f91aa9427e3ac875700dd42760778330a137176484cce050ded319e63384d288ef11dc2b08042a12f12ec25e8b10a12b1024205806e99431fd43f986e503163282849ce370c8e1fdc3f983fb07fa150c03750918bb2423e4758920a11b162406b8bdb0b65422e4cc87eaa113162406b891d0b65421e2378042a10b16444305083869e2d165a288c0a1030f4c14983d8a0ff1e7c5e287cca0fb069434a42ad855a075c12c507b98720f5c1618944a0f3083c37250778d9626be3d6831c8ac7166c809863d1f16187c4d78622830719443f987f70542060c037853f08a21a720c1c183030e158a83ac51f091941ce7fd86c8a0e3083c3ac8757065e0ccc0c3806e964707dc591506f98c6201410a8deaa0d70f9c834c7510fd537f635382e311d537163a286a10eee41a44028dc520d61bcc4448dfd12a2365c014852b189e30244b58b8b0fd63e8c3d0817705123132835c77720d220146e2840f10061a843a2906b12d625a470d8d97188a30245c586c91782318c3f487eb042a14ac0bb828920ce17343e5886114aa0b741a2830f146a28c43e1906d87120daa833c03b20cd41ae3bb90691006156425c803b100a37140d086a10e8a3e8c3cf8e35121e41ac3648b5113361fa42938578a0d715642928578a0d31ddc3508745134e26944d48e1b1b2e30246e58b8b0d922f0463187e90fd63e8c3d082890a560aa40bb8c4ca0cf2cc48314dc58eee1d1415982ab18c637143d04bdf87c218ac18f8bdf0b6141961cc885ca0c71564830c1a1161d417e1a782b306a141762c984b10bb1416e06582e5063d30762e285c7031630725c1cea917052cb63548b2ca0b3005400b803ea0af072c09e50538b22414a82ac02d0062172a829c66319e941462f08bb2a09f1a844ed4f5f813602547af504d8cce200a825c66b18fd41263318ad2a08f072c1c6813ca08b25d45f750438b16180a820c0b901e540fe3318adaa07b03247b7503b8396115a5b0c0d719fe2d8418f44b583a209f412d43b58efa12d41da4f5786463d5c1de4ff99ff2266a81cc1d503f935e62c48d78a06f05bc49b50358ae61a4a298c5770a6140ce26485b2a063153437c502f81b23b92816c7450f3d40ae2e290298c4e3772813c25b054a1e6a812c62f0c623b92811c99311b21802810c8b1133d407e3558860a03b052c0a180dca0372f9c431501983961a5a2b1c6510b96171434e86970f6a158c29d87db09ba161280bc55f0b09405626b846f094d40468088b0ea027166c31e85c4a0233d1c6c7500f8cae1fda806c6970d3a158c2c2500b9b2e2e8c7e6500997be16ca803cfd50eaa401619387f2a007243c2bc4fe39d8a195c7f1500196663ffe6408d689ffb0eb44024ffb96a2217a7fccdcb0f3d3e8e04d8fa29fef178c2e24ff5882e3fce3bf880498271d7c6094ff189122cca7f7cfd515aa277c59e4fed83021a727f5c48509993f567ea8fe78d661d5401780310dd137b67f38dec9fd300b401889d30ca2172a7f3c09f014620cc34e4fe5894616127f1cec510aa10145fa4fe18b160b84068814b10b13f7e32887f69fbb00ec01b85d89fb71dcc4024fd98b1625d27ebc57900b6244a7eacbb1080e33327e9c1c308b13e6e4c08bcf1f353f463d383db059e114a7e7c5df0c7a166c7ae4fcd89723f2e37987ab0ba93f261f287ec9f8f0f8c7e2c74d0fd53f0e14587ea9f832a1c3bb8a8c9f7f10545ea4fbd8f9e30b661689809f7711c47dcc535094d3ede2c48cf491ef23dc2664f1185c23c427dac4b11f493d960ef8f649f6714d43114fb18dca1ba437e84a49f5f31cc6ee4fad98e60c7a7d5c8611e1216d27d4c4b70df13e9e25085c69f4b164c2ea4fa381321e9a7d0cba30bb923de45e88f69f3f16444754f9d8b1217527cdcc2b15e53e6674d86229f2f17947ae4f8d9f1a18727cac2930e553e4e57586a315c51ce62bb87390f3d3e4627e86069f1f1e045764f8d8362188a7c5c17b017603ca7c4c77715ad3e1e1708f86986f0b8418f83b9076e03440cd8c369f0f0f7c7314d1f85c20f7c68f4f8593122d7437c4f8387c61fac14083b69f03106420b8b0e8ab7) (q (ReplayFast.packedGroup 6 0x258c016802b039617b409a4f2b8022003c00689d721ca26245ae90a9003e1eec018802f0912276c3748755219934564eb90fa967f14942938d6e941f05dc0b98d6686af283c4f783570f6e103c40c4a0f881e0044007800d13ae106c20a841d12620bd44a08a0f21f625fa507c011001e00344eb90e51306315462789812152007c3dd89b9136200c40178b3f0efa2c3c71a8a0f13b63cac3744a0f8022003c0068d15003e0b744dc89b10042283c7a387490e8e363c6898f4501b207dc1904b3fa1520ce485387f50022003c0068c7912f2275c8728b3f0c4e42a419c89891b96007c39987a1059e441432081cb125a24fc865c58b19dd2cfe86590a8941f345416e89b100423d1c6c786cb03ee3d121abc65f13ae43944c08bcf06ae27bc4038011001e0034854865f003e275c8728981179e0d5c4f78d6912de283c3aa89db0e66260c6278d1505ba26e44d880210836105420e893105ea250459f877d161e215c7a38d8f0d961b2423281f7104d2cfe1ab89ef0cbe275c70190e486af275c1ab8733141f0ce485490a70fe9275e19c90a90022003c0068c7912f20dd41bc89c3214e275a1abc339167e204c8548a0f214e0d5c4eb4b3f8022003c00690e5130222f458f898916ba372c00f87b705ba205c3b787a1167e43d2882d0a9214e116287ac76f0cbe0044007800d1a2a26e44d8802121f619cc4e9892d0b16175c2ea810b1cfa425a854c00d0022003c4bd90a912620bec4e382f5128231e44bc837921f6274c00f90e513022f3c4c18c0921ea26e44d880210fd21fac0bb86330c560f9c598892d21f227bc882865f1006201c3bf877d083a2c3a1dac66b076944364dc80210b12041c6bd834f20be442e83385d8a20b0034008800f215224c417d89c705ea250463c897906f243ec4e990f5003e43944c18c090fd218ac49686270f7a187c1e6861d0fd60f6c4c58c4b1312372c0339017127e035c88281bb020e0492884c2d90599441622c91038d3243f616785730f51405e0e586970d3217b480b50f98f6e10ac879c673103142a685490f31332311487250f3a1520eac87a8011001e00343db87bd00c61fa43f5862707c238bc4e189d305e618ac4e3892d21f227bc33988190c3e10d40b250a9a1ea0dd486e898318121fac1ed83e121e534568818011001e003463c897917de42a44e98011001a003c68a893f21fa25f417989410196440c17d89cb05ba2f6c62a8f55063e189c1ed83e10fee25ea854c011001a003c8818c7912f243f44be82f312820bec4e587bd006200b42e4865112f643d47f0c3e1108d34568818011001e003463c897921fa25f4179894105f6272c3de89bb00ca018c016802b00ce0e340e590a9027a04cc57e85e301fa16543e889d3130626044c580d11fc22f6c45e8d67125a34542eb5103801a004400790fd12fa44144dd806300ca019c17d837518f225e4179894106fa26fc8548afd13961ef4016802b0f96260c4c0898b17b622f40e585e30266274c07e8f551fc2440c7915107844610b41b451059376018c0328067001a004400790fd12fa0bec1ba8c7912f20bcc4a0837d137e42a457e89cb05ba1ef4018802d0056171c09c89d301fa163c06887cb130626044c58bdb016e22f47f08d671eb6440e4968d158c4e345287ec011001e003463c8979067243f41ba83791386275c1ed90a712f643d4880cce10fd543f608490fca1ff072c09a50fda1ca0b74008800f001a260458f834f081e22f44c18c5517b6263487d89d30b1e43f44f78415083a24c417a894101a2216c2d98321063e05b414483db1eaa26e4008800f00420034313852b1a261fdc43f897b0c56054287ec7b71032197c2eb50fb8022003c0068c7912f21ef4018802d0b92189c328897b21ea36fa87cc011001e00348728983181243d43f487bd0c4e38bc4e986330fd605dc4c08b1f179e235400f82dd137226c401084151f0634647fa8bd7069e43de598819f161d43d6008800f001a007c3dd90b1806200bc85850f393ae270a597cb2f161d43c620d8b2f100943be3de8031005a0044007800d0b221624496897f0c8e1722590c59116110d5e3db8011001e003440b840f06ae283c4e38399164224fa360cc090d821fa2876c5a711d543ae1ba89b9136200440078021001a0e5c1d18941127e41ac06b8d13064207dc7838d8f21d31b142d950e78b5a0c82360cbdb11d61b042d750e58022003c0068c790f9e25e2871c6631259283e2158431141d43860e5845aa1bf072c22e50dd8022003c0068c7921b71f2c4bc50d5836e06c41ea50c78f7a00c401686510b912c86008800f001a31e44bc82dd020e0dec59050bf8d4a1a9c595500989122e3419087ab20113fee3bb8e5a98f3431c4ed89e3001e00340088c79128243544e990db127e035c85f897b1ff60b743a290dd13ef27dc18f50dd801a004400790bf12f631e44a083e112620f6c6e289ef218610ac1d286790cee115416c8090a1b70e9c2f790d98f6e1f7a63cc02d005631e44df85ef0742415a86ac7bd0bc238fa63cc39b001a003c00890bf12f60bcc4e38ffb0f6e0b743dd8067005e275c3ef83db0bc217ac4e989cf0b1243644c990d513b631e47d850d58b12435286cc2f3138e041c17a89cb0f6e0b7458f88bd069e35ec20784150cbe435e40c89eea1ab1a8425c90c990c6) (ReplayFast.packedGroup 6 0x194486589d2986f0e8c5fe83f3005a00ac00681cb08ae04cc214811a97fb271c03189cb186e334c80389bf13de0044007800d12f225ec69b894106f22ff40e5800f001a004469b894106f21054173802d005631e41a750078022003c006897906f627bc20a8bd5003d334e006800f002230dc4bd806313de334c4e34fe98d4238c2669c00f001a004469b8941139610541738cd31c7e3fa480385ef214a24fc496810701ae35741a783db1689401e007800d002234dc4a08cd321a224fc80390d391d6413e4608b4ea00f003c00680110d5225bc803904ea14b272c20a82e70022003c00685ef127e198c85250d1874e415a841c011001e00342f785eb127e273c24490889fd3162471fc011001e00344bf85e11fd130de4e589c700c630dc71f4f838e9e3dde31987e8986f27bc008800f001a334c841897907c2105417389b91362008442387cf130626046048c5511aa2f3c6ee8f83100a34645eb8f771f0e14bc61b8936a107334c1f089ef082a0b9c008800f001a43442f085ef13a624fc08380d7210543461d287e313de0044007800d21a2007a82bc02d0056415a669c02d00560dd41bb8379137e434c4f3406399a6444403144478666111c19a50cd88c613ea863cd8307a5018e006800f0022271c0318cd310a625e48638a1b0fa2260445e865f0022003c0068673125a16446bd8cf5219a26fa889c6a31611444621984350cee0242854c4490fed334e03189c7001e003400890a91282334c1bc837713ce2e244df4cd39036003c00680112152250421984350122152420782df137226c401088150f82334c4bc4bdf8b162f7a887c44d0d2d2e261d38b88a20b1ed440a50ef8e661fc2872c59b1c5d42a61ab802d005e0ccc19a84471035018e0318e3f938623761ab802d005e0d861cb8332835720bc46e83ea826b19f430e41178de61be43558b5e80c7271c03183610022003c00681ab12f20de421a876f0cf220643da87d1130222f408b897f1c7e178c2ef893f179a273a08bc9c706f21f444c48b5d1cfa260445e8b1f1316070c16f818f137226c4008800f0042003409a90a9127e045c08380d70372417c2ec813f10b2425a854c02d005617b44e784b90bb231e607e83a3026504d61bc87d1130222f458f898317b60b7c4dc89b1005a00ac01086970c4e33bc7aa89bf026a03f482f90970bb126ee33c8818835710d4008800f001a1f0440c865f036a06ac63c893f1af624944948b5d1192041c3e0876f00560044007800d005e26ec4a082df06ee0d4410a8c11074a09244ed87030d421bcc853c4b9139d31e6016802b074e04ca5efc0d717bd26ee1ab802d005e429a1b0c9c70ede018c0c789bb06c22bf621a881893771eac4dc8011001e008400687c112f2431c2ca85930f9e26245ae86f30dea12f458943618022003c006867d18f1018e4e389bb011e0b143c9836115fa0044033851900c6161c018802d0022003c006858912fe38fc34085c89947363c4c04afd93be328c877880d15fa30444f34afd8d5243921b0c9c713760b1421982c900221e4c033808f0a32277c00786bd15fa328c3b789db00220034007801f06c242a44f34afd93b60044006800f003e0d5c2c38afd0f7d440e1ed884695fb0044007800d0f82203457e89789377271c032800f012215bc2b4879104e226ec03190ef93be328c008800d001e1aa400f8031005e43bc40c87b30dce1c044e790fb91d643d64a88e74a1df0044007800d101e30444bc90e5a18e2c2286ec42b21af0fcc1e84d3786ae00b40178d36a18f0d5c1ba8379185e270a853c39b0665328e008800f001a0b9c853842b1261018e1ab806500c600c4033800d005e328c0b2842b10320f443d983f30ed21ba24ddc0910f22277c00782270022003400f85690ade1dbc4e3806313b626ec4f387c1218e2064651842b02c9431e3e088190856272c17390a98e6a1aa4015802f10c223ac839896b12a20e9437982490e06090c4e782cf09921e8a4ddc0910f22277c008800f001a007c4ed8065138e09c411385690ade1dbc4dd8afd138e0d84853c3570022003c00682e705be24c44e18d1587da0f4257ec58706ae018c018802d0022003c00685890b2225fc49685c90c8e1894313897b02ca2c341e8837907da270a4ddc0910f22019c0328011001e276c4ef8227001a007c2b4856f0ede271c4dd80630856272c57e82e706c2328e2c38011001e00343128c798b2224b21b0c7350d5200ac01788611b1e25ac4c087a10f9a0b3c1ba824286af0044007800d18f225e41ab897d05e6250485482dd1a2a274c65187f707b60d8449f8f2b86fa2d821b0c00d0022003c1ab897d2152328c3f9873321ba260445e89891b9634544e9801f005a00ac1c681cb026603f41b08f2308b6197c8814ca3801a0044007835712fa328c4df802d00563cac07e838d039604ca795c00d0022003c1ab897d21ba328c4df8981117a0034008800f215219044968d1513a61edc016802b071a072c099813d1e460d84340866321ad328e68a89d30022003c0068c7912f20d5c4be82f3128242a41be80d70fa6328c4eb4d15a18e42a24ebc011001e00343138641125a162c2d84357a1520ce485383570c4e1fda1abc00f0022003485482dd18f225e44eb90e513022c7c1ab834f020e26fc87780fd1a2a274c5ee8f2b219b))) (q (q (ReplayFast.packedGroup 6 0x260c62a8c090062276c031835713720084611836d1396103c2188d1f13de0c6449690a512f641ac1f087ed1bc23f825b0c02d16c1448e0318357001a420e1b5836f085e04525b0c03113b6003c00680111d7625044e7806316c224fc82889d30912035c841894b17ce306a841c011001a003c75d894100c641444e9803113b6122400f86a11c1a1b244bd87331d221f7c4e582e10fea0f6c84151218c821fca88ec6630bad446641f804680cb189c032506f8876205a6f0c74f126d26fe35086f48633198c403402d801a0044007802d12fe37844bc83751d7625041be89bf0bc64462016c3750062276c03183570022003c006802d13ce1f0c18c8951134a44744f7801f0eee41ba88ec31912420dd401689e700c61f0c1ab843106da03f488e511f8ade024218cc063005a279c3e1837506321f7288ed0bd1e453aee1ab8c2e863300c44ed8011001a003c3508bdb189e0dd41ab8703003e273c7068489171a25ec3648733185e250418c8ebb0b6d00b601687ca938700c44ed806306ae0da41b682150f8a318c4f7402d930222f43e485a506ea0d5c0168011001e00340178139127e0df44e1511b8b1217624e1c333138504e682b85ed027143f62f69056a1631aac3568826a14f18747f3c56f0e5139660c98195100d38be1c681149a3738142ec40318062279c0318b4d8f860e4c70a49df8c2a145a4ebc38d0396114a46ec69f1cb1019e656896a8063018c0188011001e0034017838b003e1f2c4c189891812372c5ae89df0e02273c03384b91cea25bc3598fe70dd225ec39988dd0f6a38bc31387e891bb018c1c5802b005e446c12182151a361be2033c063001e0044006838b003e1f2c4c48dcb13be1c044c088bd0f92274c033813993a6273c016802b0be6162425c81cb169a1762033c00f001a004400f87cb130222f44c48dcb00c60e2c016802b00ce26fc09c80fd21fa162485385d880cf0044007800d003e018c1c588dd1282019c67f80d7130626244c08bdb1b962d7445e90fd139e162425c8cf51a0a39d42ec865f0c4e25bc07e8fe7220e25ec82a892d13ae1ed430e85130b0a0244819c1c30d29275e0078011001a23744a08cff13122d746e5898317b60df406b8063071643f44e789df1a3640cc39990b112f6275c3f9503380c60e2c015802f2236090c10a86f520fe1be43d590329a37018c3b787771a3627ba88dc06306ae0b3c11887a119a21ddc21889ee93bf00c4015802f0dd61b9c12687330d660b3c4ef87710f4143f6018802b005e1c04375824d09de1ccc87e511185d6163c475510d8d421b22875c47f1649438e2448d030f5616ca858c011001e003485850d1820e3c8a687c1bb1a1d42c639b8745216225bc35989daa19f18ac3f6486b90d6036a82ac58b0c5616c281ac65f19e9402621e83d09d7f034442d4e79912a07f271fc5590de538666cd8e1897fb09ac21e83d8965f260445e898911fa12e467a84cd0cbe40d24e3c6a910c5224e06b858921120c7c45988bb117a312c449491d81ae247468240659d7e1b22031c9c70022003c006802f00c627bc5fe806513ce39844a08b2f12f60fcc3fb86271c7e35745b0892d127e35de2c58d050cc635da597c00f001a004403289e7165e25fc6f0c031005a17842e387b5186f0e943ef4b2f80ca279c59789db0dfe30da69ac1271a6a0d4261bcc370b4a00440178b7d0f66304261bc031005e1bf42f586e70f661f6a5b0c5ef21a12cbe0318a1b93de278e6e289e280cb2ff41ab802d005e01944e183ed066926c61ed8de08f0f1e1c71a45518aa215e226ac41d069e067c40341038a561fa2032d1110c4e018c4f78c37138e0de4008800f001a040c3e78981117a01942f1893f1c5e161c2cd90e31af501964e3806313de30dc888810309aa276c1bc87cf130639e431382df0f920044007800d13a618ac49685f317fa0d5c0328031005a00ac007800d005e0e8c0e581330236286c0d985890116058447583d90c421a7c13887210dd113561bc87cf13022c7c5e7898911fa260c62a8c0917b6313c73c89cf05be26e44d8802d005600848358b6113a618cc31a848921d62cc45978841137e011c0e584d50266154407e8e4f20be2c3a5b0ce79139e0de43e78981163e26245ae82df0022003c00685e3127e041c1a786a10972394440086f2820739e44e78011001e003488c893f0206278a597c9b91362008431980d72012122468981f71e0e16ca081c2df06f21f3c4c08b1f0206260c62a8e8b179e26246e58c090c4e26e44d880211f8a41544e9863316c22cc43f390cf0efa2cba7e2c3e71f89040e20e8103069d121e24385270999433e4dc89b10042200c402879f0342106c2ba8577107139e6008800f001a007c8868e790e02433a73cc379006200ac01784ef0ae637143bb89db1cf241fa88cc3a320ad445e3e791159b021762886c37905be0044007800d0bda177c3e7893f13a626045b086330c6a2c7c45e83e72219444661b89c706f200c4008800f001a00bc00f8b0d13b61f344c18c091bd21fa44b787331ed131e66e68d44986f2ff4008800f001a25ec61b8c79127d432e4e9800d0022003c496858b0c4e33ba63cc00d001e00444bd83f318f14296018802d0c8e401e2cd85c898f30034007801118f225ea669c6c511d531e6008800f001a35743fb892d0c4e) (ReplayFast.packedGroup 6 0x4f409d80b90235454e37c82b31009454607785c4a29f1b343d68320a10f13b484384ee913701f444d821ca29b1f344c48b5d18c6294a8a5c75709321ca42b6847a962f10948a4817b162d45261c18330a28f101c3ad51458e6a1c422e8c7af0ba13ee65838fb8861b1fb44cc8e1f188a21842d8830d0f9d450e136872ea2770ccc19781872275450617a832f07ef0fd41fb806ea27f0bdc35b913d86660cbc37286e7030e150c89dc2a100dd2cde35d871b053e2cdc3b2513986020c0c4be51378f661caa899d1330c3a187c2898161224a44d613583d105961caa899d13304d644d430c851307a606dc89251358e52188c2b78161224944ce1eb86190e5d3fce1558ff2a2631fa43f6874b07ca344a897c7b707a60f640c5829300dd3f2e5c788bd1f9526ae145831300b6344c47589610d8607543a986af1655221e44389aaa25b168c2d0897c9e0715140c5806e8b2f165c7814eb18c0e18040cc816f1d6144ae2c58b08a2531d6c20587f6a24f172437083349a831d3c6a05125946e0054009801712f9448e01480270da1447e88882e9104d447602d89610ea543f63e68b63166542ae2cd90ab19b143965178015002e004c49f4fe985be3fa2841c7bd0f6a420a23bc4ef08ee13aa05fc0bf01ed436e0c380f2a13f29f454384b91bee424e3b88a8493bf085437f8a4b0e0628fc3ec87d52126017c03086ff0ece1f54040808316e2205c2188227003a07ac35d81e90e62277c3df50938e661a843b79092a12b0ccc05f8ceea1271bd44a88c4f0d9212246f38a42a0e3028404e82470fb2090a7d2c4611f4900360069092970700345c15059801a42527a4c00d20b1304e0068c129e3b003484f4855801a2152768c00d1da13c560069070994300346504c1d801a30720c1c00d03050dc600683709d8b00347a44ccb801a332a755c00d1e3939260068f149c8700347624cc9801a33226b8c00d1d55021e0068086810b0034042403f801a00fa4fac00d13e902260068088808300340204d21801a39225fac00d17e91d96006876499df0034721476b801a1daa59ec00d167933360068ccc97db00345f64959801a2562037c00d00dd1d6e006875a9677003459d4c3d9bda262c6258981117a260c5ed85891a42028c04f808100fe020c2f68a2f01ae34143138a130d32270c523865f020230f42ea4a138146027c6b848338b4a018402f805d1426020c03f8081148e1644419865f1a4217cc5178c590baa175c0808c3d81ae131c2c88d210fa233bc4c186290c5a2f6c62a85b308c230f44f98093136e0c7c19282e313a63b3a865c18b02fe0f5285bd0b71acd431e2a184a69def1dc477b50bd92de42963e5898916ba39d2830c6631005415e3518eeaa05311f48864fe39cea258a7d7c5350a2d3aee0be81649c23269c62290da9b0f2c6c58a4d37852209ba68fc40f1885278e1cb800d1a3e100c4958c830fea278c14d854500de1d9c0c4820f066d347e20187f7001a100c1cb892b1a3e2154020803d0fea304c2a28767053e090a68fc00d125601a45fa8c829a1f1e6440d4cd38f9a1dcc61dc6631c0530be0c08458985705fc0b34b6186f20b7c5fd4b23872e384250dc54f20c127be3b98c5e93cf0e7c19849e39256276e0068fe293a7122c2418b22939f191c2cd87fb187617224e5c5d90ab2175a0cac1050bae065409249c38bae343c09245cf8cc630aa1abc00d008200fc16e82df05c225f449887c51c5504e60fb82e306410246218806387160da2018cfaf172500be0d68114805b198c6b4402b820a199479140218c621fb2008c669100d0036006838b00c5003e21887c52179003601889db00c60d5c008800f001a00843e287c3185e27bc4bc89410f961a844c1898118122f3c45e802b081e10944e582e1100e363c2c485cf1a3e25fa015c011001a003c03180210062276c3e189790f96260445e898916ba372c3e289ef005600bc016897b003e318c3bb89c3042a03f412189b9059e24b43d08733224100b603180210062276c3e28a1a8043018c1ab8021027227ba010c03113b6278c0168011001e00344bd89cf13de00843ee89790f9e26245ae803113b600ac008800f001a00bc124821518c6007a010c02101221c0c4f34091939e02444f749cf80c60d5c09cc431198204e40da836c812300b43e98981179e273c4c1806306ae024421781c31cd20daa048c011001a003c49f8c5517b600c44ed8d371282008401680630122177c4e981150b12035c61185b313960b84669832081230044006800f127e008403183571b0e2d84007800d002234dc4a08063085a02442c086930ca219048654d878cbe361c0318357001a2d8608a836c965f0aec22d49cfa1fa008209cc06306ae10c4660836b102e0b2488f402180420044007800d16c225e401687d3130222f409c802113a600c44ed89cf09120044007800d16c225e401687d313062f6c6b786270b1217cc5974de18b16287e3158bdc804300842f1905680430044007800d16c225e401687d3130222f44c18c0900c60d5c49f9123004203f408a8a1f06c606b46f0898f12f620644f789b9125a439431390c69bc3003c00680111d76250403189cb1a3e33044f74d1f8022003c00689b9125a4294872902912f526e62c8911c80430044007800d16c225e475d89410b4a00b43e98981179e)) (q (ReplayFast.packedGroup 6 0x28dc68b8f7d216e274c16f85ad02ee0c7a68bc05f14b638746414d019356292c41086bb0d7224ac05281f51a0228cc050809d072e090a680c6cf148626ac52589f3012626dc85b89d30b5a05dc6db831e939f26ac525805d14ae1eec3d98081042a07b41138233229a273c1b64b4b86e608cc1b646cf8d9e11f402e8a571356292c02f8a5b1c3a1a7c3f987331a011c7e3e58b630d991b3e03f808101061c7c52389ab1496017452b87b900be296c70e85c10b921b3c3e58981117a26245ae86bb0d7224ac0718a2f01721eec3d9869f0bbe28fc25c85910dee175441682150cc628dc1b989cf8862297a38fc05f14b626ac70e87b90b92292c2e086cf0d761ae449580e3145e017452b8083010201fc0748f7d06fa1f2c4c18c550176188c38f89cf0ff60b846a349ab81061acc35a8a4f00be296c02e8a57014602745a586271356294c02190a5147e13a436c87f296971ad404180430d6626ac529805d14ae293c051809d0f96260c4c48bdb16ba39d451f84e908fa12846b78a429357017c52d8e1d0da6345c02fc05d14ae33844d5805f0d66293c3138de914a526ae02e8a5700be26ac52186270b12292c5ee87cb130630243f486c71c4126ae1a9805e90d7058c1eb405f9696027c051805f0d290c3639d86ca80bf2d2c02e8a570f72020403f808300c226ac35986b50d6e1464495861d148e017c517830d1486038c2e48d3b17763522186ca2f0b221ad435b892b014a1acc527805d14ae024c4db862b061a34ec3e78ced13062f6c60489751ade433c3f4852d141e0c443a1886a9a77028404f809d01020dd4099810f146e089c1bc8b2314650c36315805d14ae1a7c040807f01060324070905519da3df448a830d0612363a02fc9ab0d6a1adc495805d14ae1eec050809d023a017c1ba837d1466083c12683330e0203a42f9405f80fe020404187b9169601844d586b30d6a146430e8a470b22017452b86b71256017c1388a4f0f761f3c69d89831312290c4ba8b5d1a92172405d80e91efa0b7c1708a37147610941ec4d498d66293c2508a3f1cea294a69dc58b0c56017452b87bb0f9e33b44c180c901ae302451990cf07b6083c19a49ab80ba295c040807f0106292c6f186bb0d7224ac3e580a51306302470083751d2a3df469d8a431f06017452b87cb13062f6c62a8c0920d6352406c858913e6024c4db89ab13a638824d5c0d9189e1a7c4f98093136e1b243668745135535262c489f3012626dc09c8d670b6618d431990b29a77020c040807f1d2a3df46f186bb1a92017452b87cb1306260445e898916ba1ae44958b4b0f721a7c2e480bb01723364523859111d60b8451d87bb0f661a7c2c888eb05be28dc69d86f70baa085433183730876297a69dc4b91a753a566f183971c01388602e8a570f96260c6278e949c03292c02e8a570f96260c5ed8c4f0d721aec49587bb1c02388419981f51d2b30c45294e2196961ee4040807f0106032405d80e90c3e290c82a8a469c03292c35d808100fe017c0418f7d042638043a28a5292ab315460483e912aa0c92700c05d14ae1f2c4c48b5d1306302462786b90d7624ac0528b4b0f721a7c4f980a1013a024c040807f136e020c3f48d630d9207e40fb847d0a56090c10a86f708c22cac68986350c62290c52385c90176187a6f1ca4b00ba295c34f8a4f10421cec6b14b4b9696297c6f18a4b1b8a294a647c7bb0f66323a6f1c05d14ae297c32f8da90d6638026a1c59119f134b63e5898913022d7445e8fcc969734b4529805d14ae1ee46a185c114862d2c6a8c08100fe020c3158673148d350e32f805d14ae020403f80831aa228fc3e58981117a19cc6a18a46969733846f48a4f0d662d2a6a8c05d14ae020403f80831aa2292c3598a4f0f9619cc2ef8983148e290c604862b1bd1354602e8a57010201fc04187450f96260c60487e90ce6177c8ac8a4699cf1d146734d2d9a5a35265258a5300ba295c23e869f0e8a3402696c05d14ae11f432f869f010201fc04186b3149e294c3b88673148e16446fc8a3f0942287c521405d9bda01746964d298e6e38824efcd971ce9017602e8a4b0d66293c52987711bda1a7c2f089df148533a66048c1b8c561fa202ec05d14a5277e19380a3013e1a642f8c65f0b7316246fc405d8d7e37b419387b900c2017451985f122ca16e452185c91d2a03a435d86b9125516e62dc8a5b0e8a371452f85f1147e0c9c34f808100fe020c674862b1426291a2f8c5eb1bd916e62dc805d9bda1a7c02e85f1149e20846f145f180ba1afc6f680610d7217c451f916513be401452d8e0d1a511fc66e687f093bf12e435d86b91256017c18386bf042637b419387bb0f721ecc34f808100fe020c399871f0d92122452190710bd2172410a82271f1602e437b8d4907260db43118b5d13be103c52389a90632297a2f8c6bf1bda17943818d5080bb37b46968ded00ba17bc517405d80c20c9c6f686bf00ba17c4521848912962f9c68e45f18f7217948b285c880bb252c5f38ded0bc2017418385f1147e03245218489183517c62f885e501f545ae23a84aaa2d3058c3115167897222228b2c475094d458e2f085eb148628fc2c49161897212242ea86c922bf313c490515d88ea431a6dbc2df05c236dc51b515b8b223b0418c51598c56290a8abcbcf184d0bc641482f0a2ab) (ReplayFast.packedGroup 6 0x1a642f08a570bbe28fc193c65f19f101760158353148500ae2c483271bda17bc52b87cb13062f6c015862700b902864038093833a175a02ec3271bda17bc52b85ed147e1f2c4c088bd0b4a028c81a8b868057017452f8ded19f619ac3368a5300ba297c19385ef14ae30a40158a5b13e6028404989b70f96260c4c08c09179e1fa43f6828d07b6283c6898e3519d23fd451b8a3b084a275a67dcded00ba297c19385ef14ae00ac52d87cb0142027c4c1898118122f3c3f68cfb100d30a60158a5b0c6630a43f489991c3e0c9c0158a5b0b12284c51f85ed1bd930a60158a5b0c660c9c2968ded0bde027452b4a4b8c6a1fb2509c633090a16ba04ec58917b90176193802b14b6027c04e8ded0bde17b42c48a57147e284c5ee87cb08fa12244c1898114962f6c60488bd0b62032425c85d901fa04cc02e8ddb14671b8c11e86e8945f18043f484f10e661ca2509c02b14b6028c04f8d72864f30a452f8a2f14660c9c6f98a56864f30a452f8ded0b1228bc0158a5b0146027c040807f01060c9c2f58699142628fc32f8d51148e3af42c4805d17b630242d885af219e1fa423e8489090a11fc1ed8733051a292c69586e30fb235f425c86ad05ba38c2519c0a3013e340432f8699064e00ac52d8c2914be260c6048d010cbe028c04f86990c4e330451b858917b628bc2d78981117a34145198d170bb211842d880d51bda169404989b70be6131c3f687e90a5a0a3402d8d2b11ea0ba4360c6c1091d345e07e810718ea28da680c981117a260c5ed8c2914be162451780a3013e35ec2eb8a3701fa345c34c86271a01345e5ed8c2914be28bc0158a5b1aa234066828d849853294c6808c291465340651785890056296c6808a570f96260445e8c7116aa2f3c4c18c0917b627cc051809f012626dc6828fc50c4e18d43198b310d322c3c32f877f100530a651785890056296c6808a570f96260445e8c7116aa260c6048bdb0b4a37b42f984c70146027c68b865f0d32189c3f487ed0e960a3450787771851345e45e8bcf0142027c4038d7b081e28dc1c1845a9a0337b42c480a3013e0c9c2f58699147e197c5cc4cf781fa3062674c77f1953106c4024c71820a19b42eb4c3d8e9a1fac616c2850f4130a64c08bcf1312372c4f98093136e016c5988913161e15447f987a6973f15747a84b55917a2f3c6144a4f8b462d524e7c209066926ae3c68804926b1f2c483c6631859208623e8ca88d9f31c482a463999d2260a298c54f0aba1e7a280d0e91b3d034e28a861c80573874051809f1bda1a6432f86cf1356295c0158a5f01a60dd45cf8a2f0bda178c51f8a430f961ccc04f809d130626046278bdb179e22f479180fd026603248718d6b1495034e06989ab14ae00ac52f86cf0146027c70e86990cbe1d545298a4f17d635a2069ce1d0fee34e44d58a571496028c04f8e1d0d3200ac041807f0cfe1fdc1ed85f514be1b3c399865f1bda2ee44e78a430bc6177c2cd8a2f147e1f444c189891316313c62a8c4b20ee416c45e8fb5179e1ccc3f289f3012626dc41081f703f21c1c411882714a6241c8ab850101a60c7c3d78803032a1dfc58740d3926a290c04989b70192034c2e4884b0c7211f429849cf9356295c3e885890146027c70e86990cbe37b445e85d70fee0f6c36787331306313c4e786a11a05273e4c58c4b130631545ed858913e6024c4db8a3f0bda28bc08080d71a0a16cc19281390906274c4118171108220ce024812a805738743fb86cf00fe02040418e1d1426291c2c889ab14ae1ccc051809f0d32197c6f689f3012626dc4e78a4b0eaa294c52786a90ee237dc6fc8a3f0bbe17b45218a2f10662e7c51987d107f2260c4c48981147622d44758dcb117a1c4c17782ed0f4200ac1539096939f26ac52b807f0102020c70e8a13148e1644051809f0d32197c6f689cf0bc6177c5178a3f173e33da4e7c6a100fe02040418e1d1426291c2c886cf0e66028c04f86990cbe37b452189cf0bda458451f49cf948626ac52b807f0102020c70e8a13148e1644051809f0d321b3c399865f1bda017451785f3173e1f444c18981187a313c45e8a33171635ec0fa8a370f8a0bcc3df8385212926ae36787330146027c70e86990cbe37b42f085eb148628fc2c489ab19ea24945ae89cf22c6292a4e7c4b90eaa381c52949ab8d42292c3aa8dd68d9f38743f946c78f361caa274c24f090f1aa438940618eee317a02fc333017233ba02ec9ab1496017452b86cf14861a7c4f98093136e16243e58983131226046278bdb11fa2d7445e8bad00be28fc5c68d03091212e467a828b1ade16cc37986f70bb2121c0ba82b521ed017e04184791356017452b86cf0f96260445e806122d6028c04e84e909ce1b1c07e805e9257030430f405f8d9e290c2c485d70cbe017c52d8e1d0146027c34c447988f2010a363c9ab1496017452b87cb13122d743dd87b30d8e0dd4495836f042a294c6318db314bd24ae02e8a57146e0de468b8a328d8f017c52d8e1d139e24ac39987fb1a72017c52d8e1d0e661fec1ed805d14ae1f2c4c18c550d8e38b46a346c79356292c02e8a570d9e290c3e5898317b6162436385b301ae17b4517492b9356292c02e8a570d9e290c3e5898318aa2f6c62787bb0f661a7c4f98093010201fc4db80830d922e2c41086bb0d7224ac0528d0106e6))))) (q (q (q (ReplayFast.packedGroup 6 0x48061048332a3ff084489d86e8828319d40a051fd8746072c09b51fb83d6079412351f985f20bdc4bb47898b1238c20f8c72d0e5207c413747878f121e1a7f5cb3f1fd547de21a8816a22b162488a87caa3eb03ac19851f38c5618128f8c40107fe01ba8f6d1ed0c3d47be2cd8cd923db18740ad91eb8a1a01ba481cd9b10c21aac48151e9a10608840204b25852609ca1dfc1c1088604440dc43bb877e0eec17682ef07ca0f8c59251e788061edc19787f523cb320c14f876aa3c7080c3734da58f0236946a2504d84020cba812c2090dd12f5e4d389a5116a21841d787128103260c4c08c09179e3fd40408bd70efa41325ebc4191f8e409471a9130810326045e78ff5130630247e3880717ae19a471a8b0f010244c24ddc43513754786670894e84d309a400a51df886600528eec4270029476e3cc881ca3b30fc48ebc3ef00dd475616f8974a3a70ff41fd806ea3a31fdc3f983fd1825473e27a8838a39b12e43318ab6a39712e471851c991aa395a8a3c26107a135ce0718d72805700ac8a34b3780562cda781c02b1e0544be015912ea27700ac89d51418056450289fc02b227d276e01589da801b00ac0064b8380562e0a82cc02b20b13d260158f48982700ac6094fef80563fba78ec02b1e39215601588549da300ac7684fd580563f5278ac02b1e2932860158ca0983b00ac60e41838056060a1b8c02b06e13b160158ec49c6f00ac71b4e4980563922721c02b1c8533260158cc89ae300ac6b8401580560052009c02b0025005e01580169a4300ac6904bf580562fd23b2c02b0ec91dae015876a967b00ac59e4ccd805633325f6c02b17d925660158958809b00ac026406f805601ba3adc02b0eb52cee0158b3aa38f0a340d54c2b87ae0f440d78c2aa38b16342c78b128c9300ac324864500dd470e3de859d0b3e0ccc100803e861b1a8c18651c18d6a1adc4bc51bf805641643fa91bd853e0cd27b6c02b002e3db28ddc81720ea0dca89ec02b041e44f28dcc7b30f6a469229ec6970d3614f42c251b797d60c621fbc02b07ed46d6150829f066d46ce015875b0e551fe60db87f891ef23dc2ec51b18b8a17242ef84a6a35f00ac327865300dd20264048d99137d46b63978729058a09ba8d5c02b002a004c00b8930a3531ca439686bb058609ba894c02b22521fca665c02b1995468e1d291a314fa469e38187e2a34b00ac2508f5d0dc61b9c5038545053e01ba8d1c3a5233e2a3454384b90eee468c379802b074a467c5468a8712a2313c3f187df0dfe1ed45418dc51516276c5428ff114fe19442e087f30fee150c5f651a3874a1a8454191a18dfe1f8a8cfc7c10fbd381625c8e750bb738142ed485b803a1444138414180561434037864302aa187a067cb311046033c0a0885aa33b080c752519b86060c044a05199803604528a5c1ad2295465e39b8a84a32b05e434c519384ca1caa8c8d0011509463e5438a831b8a2a2a8c6c37b14f139061738e40a31708640fd419b83360efa8c4c1cb0d35461e21a84331ef946161738b08994716241738ca2a30706dc34c51818366031a8bfc9a5162945f620a82e706a945ee1278712a2f312244445177882a45d647589a5101545ce0f091089e9b3d3454651718cda201c0ce85dca2df1e04444516d8912459a8b1ca7b05ce29e28b0c5370a31457685787e8a2b3189430e817f02c9453655687451551452e0608164a28b2a1c53f8e0d14f9450e01580131e91424e8498a86a23f099c1e851078906240a87bcf531b6143a6111836aa16f110485050b38f222052850c793102d270e1658798918f0b7c2c4810701ae0ddc5a788c1118e2f6c62588650b62189c4e14b45968a2d3a276c02b002a005c009897a8087010c27584ed0a7612aa84bc1f5186141de025824ca0eb0b24755c02b1d55140e35c85029adb0b7c6b6473f8e7e42823cbc02b02f601ba3cac795011e1e5a838c7ad223d274e01389d2a0db00ec84b45038a06452a5efc2e117bd35b61bb8d6c80ff11d403f50698d464512751c56f1d45353e3548d4e9437026c50d50638076418a81ac6bb2285379e3e08de6a0530e2c883500b88c641d27b2c2811ec93bbe35a8eee9e830b047a046d98db2457269bc1e31a6d00be060802e98bb00ac62e4eab802a3aaa802c6ab09761bca7e6c2e706a136161c18d849f6b00641048cee9f070f6c5b04f5186021efa75ecbdb1add3a5606583209c47019c3cf4e21803203ca70ecb311435381e1f089f69c03035c1bb831e9be703bc6f6c39d0665378e1f087ea9baf083c6ddc397065d36de3e08ed49b6b16247114db38b122f826c2c43106d535f61fc87fa9ae7179c2e24d6b81920cda6a8c26d0e5535261ed91009a8f08841b54d3b873a179c07789229a7310ac40b4d2b915e0b4268bc2df06a1340635381cf0d9533ee2188cd098531a8c39a8d6296af0fcc3fd4a5f8f1a201415989be94b70f8c8344a57a0521702529c7cb1b6a260a4afc2df12bd290e00d80f2947f370c4024a3b89162f7251bc2f320d927fe1ed81f5065d27ce3a48d12936f089c12143538e662d5a051c7770107020c68c409f9006020e80589a6810318c43178b3080ff126c4ff405d80320592015ca530146027c02e869900fe19cc52f802b148637b42f08dbb14ad01fe0158a431bda01fc0408083148e1644051809f00ba) (q (ReplayFast.packedGroup 6 0x4b4296bc2f319794b4666d929325a2111496b89eb25a649ba96bcc2519b6188c3da87bd0b42168c254803f0082137c964836ea5a3336c96a89eb25a14b5633d861d25a716842d18088a5a319cc31049eb802e004c4f584aa9903448464052cf95f232dc966cae715de2ccc57a4c818116336c1b292cb0c46320430e84330e06103c23e9284a57f2be495f8a8ca54302ec95052cb8b42168c04352c9889a1a72479cae515da23cc57952b9942e1faa958cdc515e1477674b8afa990312a4256801b13d5309626e853b0959245e32f8f3a8897135c23784a886cb112c1b28c8125824772225c36519024b0400a82bd05860b2c2cd92b90d6e1b7c250872b256238cc91c861d089604fc0be81790ff6245c61252c595822bb45798a75258e2a7a612cc5d002a0b0c35b81f305960bf417b82dd0e56103c339865f0bc64b243e592c51302309457d52c995e22afc5758a9d14e64b1e0838e04a58b1f2c4c1898111aa2f3c4038ab318de2a32961cac115da429457952c1836e06bc66c52bf95ce2bbc57a8aa106f243f295ec1c900dd4ac62cd8019256248e2931ca1724c62b9295dca170da21fac55483e115054ae695c86bb24bd4ae60458c810b36007400c923902ca4a8495bc06b1f334aac2534c8186ca3e6464086b70dbe477c95b801502c206dc3108e3304da1b1a95bc301058e4ace13381f2a3bf10f421f801499033e641b2801d08fa336c25491df1901498e576873515e5477e0db91dc990340d4180840f24c6188430e8161079e1ee400a8c5d087a07cc0fa870319013e6600e801923be1ee436a84ab19b601ac7cc861ca3bf0d94959870123bd497e16582c30e55477e1b292b3003a11f42558cdb252601ac225801505961ca48ef87030fe607d42078c819dd2320438f925e9903320457c525fa4be2b9a95ac94316a22f3c4c488070f9a2be2959c01d0952129435b86df00d614d4225c44b252706dc0d786208897006400a8c5d02ca0b0c31187bd03e50d96225929306ca137c046859b003242ac958d2a10b894ab65598aa91b8a2ab2102c2fd253203c4102806ea54305ec0b2436588964a8494992ad0dbe19c42cd8b910b36023404784450d6e0bf400c90ab0f7e05943e1806904e60d92957cbcf1e094ab6046844b2526007400c84a700d6059485552a1a526166c225808f011a006433d8b190c3a42ac282856902ca01a40bd817d02f209cc95092ab89be1712951cae525462bca954c2e118dd4a8e5998aeca543007425386b70dbe4a8495152a7950a4a9673a8a7c99572bc455e84b919554a8e0f9823304621172950c7b710294a4e00e92930a0a157c2b3929f894a137c349529d8d521bd294dc58915954a4e225867125254a668f8929787060cba94ac58915494a3e17e801d094a08849475293811a007400c92918c4205940358179094a137c26e8694a51f07cc0368272a51b19ec31052858cbe4a12945cadf157212e46a75285a50a3cec640528995d62b8c7468af6a50f0e6484e4c8195d62b8c57b8f0519023a32942caf915f61f2c5b18e96a4bf3ba492f8ee70e3e3d9a92fc805134e386c62286cd24bb1f2c57143658f7e07cc1b287c6a0cb0cd483280f48897497437f8671089545be1cf904c889f285c57a8ae915c24a048b7444ba4ba497c2cd90ab0786056c1e7801d0032187428284a700de137c27085c50896081480b80f288970234151844b089e1094730915501e54a0e37c84b9157542b657a8ae925021e04856528189722af293ccac315ea3bdc5774ee98d423ba292ed25d0dbe497c85584a3079e0f0c0ad927900dd497e338925f24ff137c93ec4dd0d2549ee81a87950ae1497e215801d094a497c29a90350f29497692e90ab0786056c1e78705093a01bc0ff927985b60a8a93bcaf515d22b843519275900e3204364527392862d445e789890f962bac7ed8af8a4bb19c492e5271844207ca92ec42b19b6007481a879524b949be338861ca4db1f1c3df526b865e0cd41ce80f4a4d31a8c38f526795e62bec576900115c949965638ad11592400456552638c420f0c3fd5261897243da92fc01d094a14d429d84c10ae1497630e859b095612a429d84d70ae1136e26d853b0949496e1ba837906de449292cc7a10f3e1fac3f4857702ee0a1449b52578a4e24da92acb130699494e85c8932a4a31514394524f836606b41ec524d8e6a1a8c839524b8972162426688ff10c54926035806d0819491e5dd89be81a7168406952458822104c5875243841e49061cb8336a47f0bdc1808a8d201f0f845594ccda01e333290ac015242948f629d85410d3943de35490f6a4770b64216845aa473166c8558e330c4540f681e85c8a46f191c2cd8ec50fe61d54609817d030e42ac3118e330b9147d603791f123e948d6045808d0f3148ce1778d8ea4631eec199522f84062df2410cdcb11fa1e7c41084cca45b082c19b4edb82863b6a915c4430cf22072914c3e11bc640841dc522785fa0212912c7f30fee101c609522387c2253a910c04d0485487e33b8814a42f484c90b521d884a0f4a90dc5850d3948665f687fca42f06dc2b782cb242b004c00b8976a42715bc0db82cb002948462178c5d05e60e0c216914306dd483e44a884aa41b189c79a520b8a8a01ba904c2f3070a43a2903c06f09461702902c5850d29480e2f191af0b89) (ReplayFast.packedGroup 6 0xca436686d524be0d9475681b71d46005c48f86fd036e004c00b865f081e19cc9484ead86521b3436a836501a649fc48f4b918b462e4400949eb835e02142d1861e923f4bcc48f84a48d9b1b341b2832913d64b042cd8d731f72006c00990ab0ade4a849558eac9f73197c3668365065227ac9608fb9088a166c2079165092602244bb90511e763db28b2cfbb0c460594035806922ca46b27dcc365065227ac96086731ae53ab67dc8ead094d35ce2cd861d0c3e3eec95092aa8d9b0d9419489eb2582166c23e82cb24be0d645838fb90d3e143404384df09c213746b985c52542336432f84330e06166c2e2921901d20af4163840f085a4b2412181f50d9a49d65718af925622bda366c6cd134e201c93a46cd9c36311436687cd255f2a5c1bd8a6ca4eb2b9c97592b50d9945a65e78d1893d7336c949835913d64b4c30e8ea30ade45ac756c06d235127ae66d89eb002e188c25587b9123f01b48d6435985963ab48d4432986ca0ca41ac86d5081e247c24d859b247247540b183cd0f7e204437f8e1192ee197c708491f86521bfc48f4c819b323c1248fc36506521b7c1ac91691902103c48f92750cbe3f8c970929192f23cec4bb5275949e47542d0897912ee25bc3e592af130138467088806a3ab293c5c2861ca2d3023c16182bd259638cc6d58623010e0f0c0ad8499256d3f8e00985671b57168c8b4491f8ce610ec21e8c8108fa293c5c292d50c3a188489280171eda161c3de83c312fe25bc3e58983196a032419a91d51ef90d663f98c8106b2166c973832906b2128c24d929119021b7c1b2840f1fc611140438dab24ea197c48f9277100e269460487cb24472abc5758af715e2488c544527795f24bac3e6527586520d641b29291190249dc7f1c4a109363204207842d24ea197c939929f100e19c44d380131b2e007c7f1896ea4eb1b7c2518b830942103c939929f24ea178c97887cb13024ba45e78f050eee2ba294fcaef1586429457a4daba3e20be46d55277a5b61112807c7cb24e52e0e179838317060cba1acc3290dfe0d62223c2e124510d6694883590f8e111a48fc983130230245e788070e772acc9668afa888f4a441ac832906ca103c39d865f123e0d94194929106b23204222808f1c664b2c36f844709be137424f91f12592403a223d2cb057a0b1c36f83971646403c02691f10932021c17c80e1088d403e19b92a10c451cee640844525961b5439d4359a522320419486df081e403c3da87c306b24a7c38092f30c4604fc95092ef0cbe49cc3e58983130223545e7880715662bec9548a8ca01f0ca437f92910652103c976865f25ee247e38092730f96403c4c08aed15f6247c579500f8f9649dc4c092e9179e424c403900ea5ef19c490852f58b1232d293bd2770f954bb664083290dbe0d9497a87bd0b42168c976893112f225fc4bd8041007e25041f082e106de3cac1c6893ea5eb0ca436a83650e754bce29a847109494bc657d8af715e62a2c53a837d17a94bb694c83830a6a4bbc9508620a5d3260c4c08c09179e201455992cd95de2bd49118a8ca5230ca436f8365086609dc948859b094648e496688110c3a38cc2af8b8502b201bc16d82a308921a62966c3290daa0d94966529199021b5494892cd10224a7e30e8e330a6a11c42af929ea5c747c419a52918b42168c5c2867325214b36339873aa57f406c6b752bb955e2a2417083b8a56f0a8c037528995de2b0c57a84b90b121aa43b88df6a4ef260c4c08c09179e1fac4039000a4e72be45758abf1e0a12e46cc8d4e8047008c4de519195561cdc556500195de1cdc57a4ec195922a4c55a8a69258e2b2a640c08d1c664a4a5dbc6a91d823c125b1cbb713911cee3df861f0c3a030c5c2432986ca103c23e8b630b364b04194923902c60f0c3fd8b850c3a197c213842b0ce2485400b873a970b38cc238808886531fcc5b192c10b360d942078c812002111416382bd25c64b9c32f926308fa49dc19484df0926021c5c29191257d0ca623e865f24c6499c93b92e924e6464496685bd0bc61a2495b804d08ba0ca41215191a4ce201c4d28c09134e386c94492bb25720c548c88a82a59b45442e2804d01d203c412180870416125c0375273a4e64b32800d2c108fa10b4976865f0ce24002977c2f306654bb682892d924eb4b0493a8e330abe1a4a93ac59b24ea1882975caa106f22a32974c375251149d695085c48e7713b4499896f0d461cec93a52e78bc24b9a703caad1c0e2a1a973c5c525cb4a8491c52e396c64b6e2cd808f1c66187296cc4df0e094ade1cb833106660f6c0fa8a172572266470d8c450da249727ccc0c1022932065b1859b247206bc9508c810cf610cc00b8013256e059273fcab9152e2b7c9638a6c99032d8c91c81af2542166c30e853508e23e625b1cc8116ae4b646408cdb25260d9473f8b6325b64b7c970c671002d4b7e38184a8a5bb004c00f52db99b6293c30e85a1250b25ec929897696c739fc2078b62a003485400b801312de24cc800801e96c711f49428cdb08fa293c30e85a112f625e44b789330f962d8c7464e7f99b64a4c23e92d5002e004c27684a912de24cc39d8e7f16a226243e587031ed94b662138c809a4b366c62287cd1a4a2a72968caef15ea47745618943171e39d2944d2b523ba201c4d38c450f9a4a22640c3651902))) (q (q (ReplayFast.packedGroup 6 0x4d4e4c18981189e2f3c4018d4ca4a7004c9294d4d95ce1a846a6525389da00549299214a6a3097c9a78086996f32dc4a4534f843e07ca4a4c01312914d369988086929313b400a89331292007a9a5cacf1516347453a534983fe07ca9a3c37508b54d16045879b1e494b663c9825f0e55489e17f9226a4bb1d146f14e69846639a26c6c47d24c636342cd85a3098a12ac2548c2519b601ac26f8ee92646197c339925c9e933d24955c22306d60dcc1c88f989b1b11f49558d8d25b20d629a1c20b065d4d0654b8dc515354ce616c84549b1b4ce42558cdb00d618743118f8d1d36452c6c6867125c240a43e3525da59e374440189a71c363114364925ca67f3714565533988fa4ce4955c62725554ce699f92d926714cfe262933d99b619cc30e435986b248e498f85c4a67715a4719533986b248e42e2867d25414cde1f08a78a66b2acc57d8a8d26670f841de53318d7609a4395532f8d76098c3974f2582aa057c792806ea65b01bc13780e7010d4cae30e931f0c453c967928084a6534a8419a532799ea2b028b1cb8122c54c961b6836b007e08948a153238c4241f40b25321882a2a4a98fc1b125414c761c292f1045a0da27a4c0131e923aac1b9531b882a2a728eecab1082a2a7a585cae715de2bec8ee8b0b19e54c665588aed153e1e0458a53179f76129c2a0861ca60f191c26252e1802605921acc61d1ae60234719432986b21bfc1944dd18eee37428b2cabd192a2ba26e8c78115d127ae9748dcd25fd0ca6194863d06b20ca42a0870309590f3633885708783150431e84aa86b34c1c6e886df06b216844f5916508ea11c419485410c8601bc21584250f8e1efc1e683c10c4a4b8416182bd054534a65668aeb15e234a457b4dd186b24c1c4f58dd1262d27ae23a84710b421cbc92f8b07079e18940db89eaa62f0ca4313847d1eea4c5c5638acb16662b2298bcf751f7202745758b3315e142e65718aeb0d4642e298ac6c916a2313c4cd89690f422bcc6798ae8a6272a5c1bc8a82a62309943975307865218f49834d4d95ce2bd46a68afaa2cb06dc8b2530f95d62afc5788af7261b37a4985cdcd1ce94c265458a9f12be29d27d9c2f51f654c1e1949305998a1312981d25f04ca1cac39785130f354b5654c873715353b164ac83fb1d891b3604e897e86b30ca41ac86d50d9a497c96a801d242e3a8c0db80169723182c5c88728a5ef1f0462b52ef955e377454452cd865e0cdc17c80f4a42f168490b52b18f7e28ac17c8084a42f006c28a92168d9b0d6437f86cd06b24b5424d849525620ca436f854108fa190400d81b70c4e103c96692ef088a0e5c8f882bd0d0a1172977c62705e64bdc97753018c8601ba366d2d50d9a4ac28c8d30123221fa297cc589159d4ac619492d5003616849584d298b1234a2966d27319c24b3497c93019bba4bfe5438de915094bf619a832f070e03d297dcacd155e2bac54485891ade1aa4170901aa5df49cc97780f5070e0cbc6708d8325f3027456752efa5de0cd41ba87cd130626046048bcf1b062bb47828afaa5ef06240c58334a5ab0ca431e92d4a56b023495a52f1870a4bba976c10714c94ba69538a86a5cf2bb45608e7515e54b6e8f89242a5ab0d641948cc58e023312966caa5252a2f72964c44d0d354a6617992989f6307cc0434bf197e235ba4f5c56f002d0d664f583291f62182c1ac81b70c7a1504262916b003a3a8c00b4fb1865218f47d852c195c61a8485c48c384c6005435d88c293d70ca431e89eaa56f47c419852b5811e1112958c471242d4aae77490b9195e0f2e93183caa42f0d943125165811a06bc7198624a1732b8c57b8ce715e127ae194864113d53ee6563809d15c53dd64a58b5117ce26243e58d6f159927ae1948541095a131466d847d13d63ee43818f749fdb0b9c8394f758cbe499c32f8627081e498c3f48f75259d3ee61948fb199b6131400d83650b421892756cacf013a2bda4f5c01b06ca168431286cd836e19ec21980168797313c60487e911e50d960bf81af02c90ca6207836506521b3475686d524be27ac24d859b2582128425188111f623f8c04490ab0b0a1e6c3958265079601bc64887d51fda17127d8c81124be293c8f7808904ca1b1a408c59b1f62204c408872b07961efa7d8c59b23de336413283cd0e56203c64849eb86523ab436a925f0d9a0d94207916513d606dc7f18fb10dfa12547084fb193d61b341948ead0daa497c8b292f31f722e462b7879a93d745941948ead0daa497c36f86cd06ca103c0698a4f172227ac04489770a1a3ec47b68061003d3ece1fb83349d5b1b34756859b21721fec1fd83fd07863ecc03750b9a2ca3ab496086cd21724aac7f1832906ca485c2499284a42f4b047f1865f0b36103c7dd8fb90c461dbc2b79217079e005c39789630d3e202c4d38d9719254aae21386cca1733ab496086cd06520d940698a4f19b2021c499808907861fec2769165217225da8b2c42b0d993ab6366832906ca336c9498dab17223ab47dc88130ade005c044879a9f731ca439687b9079e188a756c2cb160e021a5c8c61d0c421ee41e7872e8d9b1b34756849b06ca128496083290daa497c2518b911d46103c7dc844520a242ae0098e109f733ab496083290d9a1b5425084a30ce62e462cd925f19b22e440b281790c3a144c2c286989d5b) (ReplayFast.packedGroup 6 0x4d631081650b461872099ceab22860da2041c083026a1c8c09982249b77253c54d4c798e6e1e825c1d1f11b7524c61ba8336844b1c044984133826a04cc04187230dbe0ca499282250b362e0c97285c50bc63e6491c4b838e460ca436f8135010604cc992822509462e0c2cd8b4708fa17d4814806324720854118822100824a8413b81590b8a01bc13c82a307b631e42d285e3206d31e65758c79244540de3e589831312262c6048c5511fa2d746258f5f25ce4ba43f687eb0a5e40dc48f837d14e21cdc537491f8046247a81bcd4515550896260879525e61294035853b206e452c1e69369044a188a81bc53b25e640a403183cd1d5540ce060803e9f0b465c543497191fe25c2655c6750c4104ce041808d1c6604d439183290266166c7c64931968e3494139cdd126de1f2c4c4898116ba2f3c58a825f95562a8c73a8aac846b06d44984133811a38cc04586df0daa11f412f8701094a01b429d82730cea070c8198621027e057c0d680851f1a161c3de81f30be608cc11882350266114c06483db168e32ac692caaf263649ca655c7cb26de32d44c191c915492d1e94f8af8926306b431047278b122b42182d3551005097e0468e3301161b7c36a8701251e02142d18f8c81872be456187cb09723e12051c6750c42069434c4083826a4d6c05187230dbe1b54194847d264a1c9c251859b1c224d140618cd90f8e1efc853859b0f8e1efc32f8e1112620c1499880150ede0afc12f806f0392496422980c906ea2d1c5578abf15f2020c54e4b4785ba3144655923f15f524c6515893123f1030e2cd8e110b4a17d495092db0b8a1f1c2f187bf009a030c707830502d207ac99880150ede0afc1218375168e2abc57c8a89153a29cc20a8b15020e34944d34b47a2c61f2c4c189891302302462a88fd16ba2f3c45e8def1ebe4dcc40291dd206e2d1c9bac3e1162a29e29b9cafb247e40da9a2c59b2689429e05e80130b8a1a2492c4e118a26429a498c93112fa10547084e2f84d238ba9adc1350e461b7c36a8329264a1c9c2cd84a324de4d149b492bb05fa088413481f2a57700fc02080629fcf144c7f35259a6c618640c6806f04bf097c8b4c2d505453ec6179929693eb0a6420640a393ea04d439186d5065211f499287270946028a655cc511ede2a32051d1f10b36169493793450f8e1efc7d88cd90cbe32ac05e80130b8a0b64344845b06ea45a45578abf15f22bc40518a9ca2d3458c1ed85f50f96260c4c489811812315447e8bcf1bde3d7c8b4876f0e560a4c0378169206e2ac457d8d19153d40de3f587ed0a5e24dc3a6828b15362d845434cab9f62336432f859b24de16941ed85f5060a4cc400a876f057e32ac4f28a55155e2afc57b8af915e22a74401841519ae26944d48c0911aa372c7e39259257614bc81b4cab8cbe32ac34487cb08b626041ba916998a22b0c25c8fca9957046c2d283db0b8a061c079840d197e09e402287cb195626045588afb22d22a7a655c7cb1956260c4c48981181231546e58bcf0fd61fb47d188030a5e27b45598a8d25d6247e7c389368e4f4bcc252891f0e521cbc9b1806b00321c9c046879a9f6305f470749f5826a1c8c36f86d506524c949ad9249094a166c937934526d23ec43db82fd13e94da61c58013044640a416c810f24414d169378675268a187a9add1f107fe0bcc978853526561cbc8d687b503d23342992c7010e4549be289926e9f6338bc134829326b538be39590751f621e6a112c7bd0f6a4c947178224a06719d481951db8c3e188c33d8e32a32b0edc0cc814e844b1ef43da83731d5608940204e6994e22a6c940882c850f1e9c143879e826b0ca48ca867d26d604d2392c3bd07720abc12d41358652465433e872323b61b7c36a81350c3e14d40d2815f1e4a021439293690f6e39a40f9537189721be29b4d1950cfa0ca440c4b4795462a3c5a38a64a3b719f4045808d1c6618743da91daa32b1c8c36a832926d2166c25184a10ce633649b88b190b0a4b648ca8164a5b3004c0ac92d900dd4dc633993530c394dbe5488a9b214a2a626f7cbb5138127d66f782ff071627d243dc17d10f54db667a8a90a6d30ca4339936926d71ed440c53698ce6187493f92f2844b1ef43da822506e54d9e1738e30a6cb4a7457653618f7a3a949654c2f830e30ba9adc08704dd4d5e06b8cb4a6a738cc99d867b103507ee90781faa60f32d40ba8bdc8e471c8c98387f2a6470b9c54e526d85ce23aa83ec10920d9363605c803e8e47363439187b90b36168c26284ab0952309466d806b00da137c394872f235a1c9c33a93228e4f0594134856f0c411c8e1e087230cea4c5c30f84df09ba41f2391cd8d26b60f04194847d26c2197c338870524ea494c26f84e124da1ecc3dd86bb010e4d5c24e85c52656039c391872700de0b54166822326a54d5e32f847d19b6188c9559353a6ae1f2a99fcac7265b4cfc567526da4a60f0423e936319b6494c9b1850d24ea1714996876f05920afc9a987cd06ea090c9b2806f03fe021c05c80bd06d249b29b2c181030e114a996d3630a1a4cc4395825f26594d8e39482c50e5d4d861e0861d1ae6336a9afc37906fa298a9aecaa9162a2a5a9adc3c10ce64c5c30e861f09be137466d8695034a35ca9acc9a51a314d5e4c1898126a6313c5e78d4d26ab1ddc54d8d191559)) (q (ReplayFast.packedGroup 6 0x308625c876f11112d9678b8f8d16ca2f2678b8dab0dfe4a125b2c30123ad24fe5b4811701060ca45e48c21149e187430f91ed127e2d940b083c9053a3b1c2898e130d7638ba709c513010e1e6c39586d5250930863f9832917922da485383290106466c7448e131842020a744c083022e1b548328c218a6a47625e4c11701060ca473887fb1792293c8f68087011209941e88bbd21861e6a5e4c32916d2429c19480831ce22f246108e139b564a12610c61907a60c0c9424bc98dfe2da65b48117010608d4194847d17923a248cd926724f6384c6d58f8d12f22504043808918421f344c18c4f0fe6252293dc47d20ca14d48e9919b1ab632c465b52679d120ca40418b691792466c23e92671b561ff465b526796d23a2419480831792466c23e86190ff60f4c1818cb6a33740d430c8d7c9f7b2d844be4e138f7618647094e71860239c2744cbc916d2045c11a808306521b5436f8e111d12419429a86731ab7419430c8d7d1c22197c1e283d904ca09ac03781870d8e356c7f146c792f23ef44a043c586060f1404386c69d133a2433991418cbe4c6c30c83d30606466c4bc8fbd803e25dc6108fbc9d130c041368e8903e5419631183c90e5d35f61808d7c9ab706d40634cb18cfa0c0c0b18bfd1fc52f265b48117010608d4194847d149e187430f91ed127e144c0b0826519620fbc1e88301233625e40438c2117922522658c08316d2045c8f682650daa1cac36f861d0a260ca465883d105460afc87c879a99632da4041811707de47b2655cae715de32c457d4b699ab641940418cab022e0ca45b48f171f1a450493387fa9c07374470152678106045c1948d5b195641945b48f171f1a0fcc8a051db84420dac11e81f2a283197c180847d24ce450495c83db23af0f441338671002945064cc89931c362f3c74b90ff9ba2200a832c083022e32ac6ad83290e0a0c048ed816116d219ec00a826707a2056c99e849d23ad3e6616f8f2a96d30c045b48e7e9ab7020c08b8cab0652356c36a83010f7e1b7c6e98e7f1e2e3e347cc867125653e6611087c69cff187430f853502b601ba6e9c30116d1356e04181170daa32ac18086df0652476c0b08d5b0c3a19ec9474d5ba3b6056c18085351cfd32ae08b8083046a0ca48ea865f1e2e36ac4bc894112de356c610c03f00820dd41bc836912f924fe08b808323da0fee1fd87fa8c2f35a43b98c20822f166c08b92df0dfe045a270c7371ba6253a254c5a30f7a1ed42c389410082258c01f801f12de0dcc25c912d05be43da08bc08316ae045a225c22d0599045e2cd81170952137c2258cdb184a168c3dc808306524d6c94293250f2a32ac1e692530c2e099c10f823b0599136e2d187bd0f6a161c4bc8941008200fc043808906ae25bc92d9044822f020c2cd84e109be4bcc65585a30f7a1ed42c387b9046a0ca423e84db12f225040208963007e021c47389270112496c25c83730fa244b44c1898913020b7c47e8b5d117a25d42668cf51a6625bc2a787290ede045a26dc0830dbe138426f859b09b64bcc655859b25e6020c26087b50652185c338881924f5138636f85a30b361ef43da8235010611f427084a525e601ac07c8cab1f3225e401e897f1282010401f80870112496c3e8898317b6347449f4f998b364bcc0418cab094a14ec7cc86169f6722d43894e81a68a185e3de87b9251d13862cd85a30b0e11f430b84e112f24da44bf4e7f80de2da61f7914689c313842d18587046a11f430b897912fe250401f8cb501ae24fe87f893e8c2f1ef4041832924fa19c433a861716d200526bec26d07b108d6041832905ea419411a85410b7e19241fb8e811f651f5e73f8ae0846b419411a85e1202603a40788329214e166c04187d71afa45047dd93171f1a19c494282f526ed450617a849d07ee01bc8a392848faf0bd436a86df09461efc3eb91408b7b0bd41f69286846b0ca4832859b01064dcc26f85bd26fa0bd41128fbb1b5608d498e931726fe08041b0537f8cbe25e44b1893f12fa041c728537d8dbe128c7d9537b8ee21cdc83f5373a0ca020c6be8329260b166c2e2930501d203c42cd82f50e0a12741fb806f07a2099413092850ce64752982c0e901e2166c17a86df094645041fb806f06ea0f44132826112f225bc8ea865f1ab719cc6ad8976a0cb4c14832534592f242f64b190bd003d4a3e00a821f256541960418329251e4d14612844b20ca36ac6be82f5214e32ac94290350f2a0f349b99252a6f3302495c5377802a4dce1338d14996332c47465065a68a12ac03580831afa0ca49478dab08fa32dc1008dab20c932de4bc80870112021465b536f94be20e2655c16119554da60648cb49b9b37344a752b3a5660052832c2f507da41929adc6730d254d166638082a64b40d4044931b8e524d8c3cd52e5a6de2a72947c2f50a6a336c1fb86df07a230e47d981630f2e09941308b84846b08d408a52898b364cac2e2523f8f6e1f5c91f829d0661020e04192890bc2404c8cb83c10b364a3c7dd932aa51f1c0c04152898106465c96f5259a5122b4291fc7b70fae0cca8e4c59b265648e4719808d2541368e9b18e111b45465e37f8082a29717bc62b50f38f7a188c7c68e0ea14f1f048794cc585ee1c8e17c89788107020c391863d1989020e3f98082a06f041c7794f998ce21a4a112c5e322a1) (ReplayFast.packedGroup 6 0x13ec0eb8eb691030bd46e88fff110131ee63d88049fff1b5c17a8fff06ea21727ffcdd10f9a26043808bcf1d3620142078b849eeb2c2c7b6c0831e2f083c3744e7f8c921722585c701161639fc3dd8dd11e2e22065788af715d647045c28a4f081e189c44088049e2f1eec6e88e9b12a62e1274dc6b70d6a42f2585c7011ba239fc585840f1d1b20144d38c45201d3a2661287109cff197c87f89a71b2e31143e58cab957e2bc473a8aea8ff7197c3fd4b0b8e02020c58587bd06020c0c374820d195625e42558d0c99571ef46558cdb8956187a655c30306021ef40ad806f19b642f2585c083161632ac37482030956293c4bc8d298b42343630f861d02b614240374b0b8e0232ac58581f5040634341ec83d102c6056c1ed806f1c5e168469492c29c5f250495d8fbc9a1b09c496587bf170a343430f86250a6e44ba686c27125963432694c5090c3a189c6854d0d82b601bc138808719b71424255861c9957020c10686e8984b189c278861c979329444f08abd15d2007c54d86a91a8a353c22f9111096e2c4a5c2c163149e42042554b298956138a585c0830dd123ce604894e89c71a6427186968dbf0e648fa46118366184236ac0131ed91b3625591ec8c230624063453d8b1234ca26fc7bd07b1135e17d9138895718fc98043cb8c7a17021acc42506d10ca63c08df684ef30e41eb82c304e107b66a78aea822f168400b81610c49020e08b8641065209dc85383cb06b2045c2a081ed095a12ac2d0801b09be309466d80830c4a190c26b43cb86b2045c2a081ed09561684612916b19b640540418627065211f4312864302c201bc98887950ae2005c12e879524c63ba458583cb1ba225444b486f5042a0b3416793150f422b8213bc1170a820d640f684ab0b42020c3218cdb0c4a006c25684df184a09dc26bc165034a1a6a13bc1170a820d640f6916b19b6190c03793110c4e11f47568f751f723a3436341ed822e150404181ed232e1684238849504ee006c194862502fe0594037808d034a14f43ec846f88ae0a6422d43c18faa14f213bcb3d03da465c23885a10036020c08b8541065218940bf816500de023404581a504ee343c5948293051e116213bc1ed232e11c42d080830c4a006c08b817f02ca022c046854100de0d6424a801d0dbe1b54313847d263609dc9878ead05b6343415141ed865207b48538b3d07810f1e3de861121010f0638083c0878b0a3c22a43c18daa0d6404181170a82189c194847d25e612942d0862502fe01bc98891d902260b6c22a837517e24c3a0f6c6ff06b2020c08b85410c4e0ca423e81ed00de056c0c590cb07a61ef418083030c4a2e1428a851304d6021436641ed8daa020c08b832908de135c26e8495078a1e540f685710c1e184c1e041ed8652045c36a846f092a0f1403483590dbe020c2a0862708fa37941e386cd02c207b404246cd9eda0054366446f86b2045c2a086d501060ca497984a5262216843ca83c102c211bc034854123b232ac16d80170ae21a4422c46c795d60274564460da53a4a0a2edc20b06650f5698886130c110f1698882650c26144c0f69081078a0f5223ad1d907a10f0631281ed21020c0c5c242d5992a12e42ed408385aa0ca4853808285ab448416a81170c16197c313847d078211d4708936316163ba487f83cb13490b5637f8083822e1904041423585e64bf2041c359046a197c08b862708fa19cc0419265013a42e2041c47d022e189c33983590a82190c03786850106384411a865f0652125469492591ba2314416a93468c1347641ea43598c7a045a11ac08308ea045c30593631c21020e08b8329010608d42a0860d225e182432f863d095638bc18183010ce61b1a0f6c30104c20f6208bc1170b4211c43f9861d11e6045c238847503ce07b4194835908e2168400d8e7f184a2f2273fce1108e2168400d84950932023c2c28bc99792188a736c39b065d2f2674d8bc902f21f6434e4359893616842f08358946f1f0c51b4e118ce219d400b4e0395962a6c6b68a7099130bd41f6839b1a4d23ce08b85a108e23e34338801708ea079c19481ed214e188c0ad865f08fa32ac1d282d9191223ca693c3d105721152655c6df09320f1e8ec83c700dd2f2643d8e9a83db045c23885a103da18725b4cff3050a3872412cebb265109d62c48acc84672a4c4128a6883db19cc08b847103da11d40f38329003a006c23885a10c463a6c034827502f23e3475d87950ce2005c16c845304660b32225caeb15c62bc439a844a8ff7380c3e541ed83da0fcc3fd81ed8ce607b25b2c1071a2d24fe1ed82a288972bac5718af11ffe39b21e3c25d22d107b608b847108ea079c32f847d03da49d465689a721fe4b3a0f6c11708e211d40f387950b42188c0ad8f8d06521264338806f002e0b548ec825d08960a8a0f3c5a11f1a38449b18016822f2da408b81e70dfe1c0c98b41e781063a440418b65022e24fc78b8623078e3e345b48329179232ac3e0867b002a38bc69381e703da4b7c3818db705b20e949104e2f8daa1efa655cb6916ca24fc1ed865f08fa1bfc479cee91956374440189a7134a386c60492b911e5384e54c8d6d14dd2f2678b8dab0112384c5e44b65927e2da408b808306521fec5b291d51cfe0c048a34b659e2e36ac7c68b650cf6384c180911f0029384e043879910a5)))) (q (q (ReplayFast.packedGroup 6 0x374c30887b50f7a16842d18b4b007e08846684dd393022f3c5128a5915822bcc3bb904b1ba5376e4c08bcf100a394c1708f4a8c232c2c0db82cd1b2238bc4c088bd179e260c62a8c0906721acc2078ddb10063d2c1c582e107c2378c6ee83530e66189c1be8f690dd207d4101822d064618441b480c9021e03f42e48f2314d1376e207898318121acc32f88011bb63adc1f08de31bba0d4c399862706ea1ba430e861f03ea080c106850d1d36184275bca3113fa3b1453e435398aa30246f18353172538be55187cb155a1ddc51c8a05067226244c08b5d179e201440181a10972324c33586f90d5a0acc44d4ddb81a63adc3138dda9b230b3435981b71616458c6c88e2f0f96161c7298415140228d454d8a9117321ddc762c66b1ba538be8b186b30f96260c4c08c09179e394c20791dd082a2a6c53c877707c2378c6ee88030e66189c32f8f690dd2187430f81f5040608342868e2f1d3705640374e5393022f3c4028f4b1ca6260c6048c4507c2378c6ddc7331bdd36460db8aa3155a29ec547877706f21f345e9c98913022d745e788bd12572014254c4b91b222cd2166c1b70f2a1c046dd8e7f12560dd43e587011ba22c2c4c1898913022f4c60488d516ba2f3c20792e925ce43fc17083e11bba378c32f86270e660b343dc85a10dd2080c25442cd8e022c2c30e861f027e0ef412782cd0dd23a6c0608c8e859b07d4101822d0476018c16681ad018204cc2878610925737443e68981179e2014207898916ba260c62a8c0918a2197c3808b0b25d24b9c6ee8de31726189c39981f50dd21ee474d892b191d36ee73f87cb1ba2260c4c08c09179e4c649ba8b151b762a62746ca7d06f22a42740ca7f06f22a4a73fcaa3155a42945554e0b89724452704c59b01e239fa2bdc831122615ea49ec829127937be46b89a7076e20141278e0a9ba712e44c48b5d17a6324c37c841708321ab444d4dc187c20b841db4d5b871a2982655c52f123d15ee26884d30a4a15ea5e4c66d10151c662cd863d04490eb61f183e5075a1c647724b578f2e187a585c6db0105220629789368ff70f8466b43cda3b221aa0dbc1b7079a3c743ac875702b6476425587fb0cbe220439085130a2a18241eb90d5081e109c18090aa910336ac31187bd0b420f5c1e9826d1c111fee8f686210f7a1c841eb43cd998e0f3236ecdd110090f3638083cc879f0fbc14a83d0879b06dc36983cf084a22045a387690a72151429f83cd0ff62c2a1e6c2fb079a18743da85a123b612a21e7c3cf0dba2c2e32f8af115f22bac6b489a71b2e32aa36ec65f0dba2bec5458a9f1ba20de462846dd87561fec58543cf8f2a06dc36e83cf0ed214e42a2853f1b56188430e81610b4213042b88e80879f06dc36d873300d20fbc14a860b079e2a2454e82df16ae2bac5788a9d15ee2be452a89e502262f243138d5b081e49ca6adc6a915e21dc455f83d10f7a187427889df8e22277c4ae4bc98d521dc46f48dc122ba26644cd89930b1a163c6cb8dcb179e35142988805083a2c4a1e7c3ef036e0a5430580690db60f3c5abc59b0c7a17242e085e301e50f3e0db873302260f3c4f48a5915f62bb45458a9f15e637441bc82df20fe1f2c6288bd5208a153c4c481a1238a2d7459643cf836e0a5439983ab1616044c1f7860b04f2374497287cb13122f4c5ae840f25d2374c16f8dd1130626245e98c0918aa372c5ae841d08361fac3f492e9179205dc31983791f461e846f78c4c879b0bec3ca86210c3a05843da85a1079e13041e68f4891030a54150888096172c2c546488185f60f445a3840f1ba23a32435c2fb2439186e3248cd88c2b12e456041b7836e3b145ab461181120214043894102663ef2305c30310d506de04188810d66356c30d860b1ed225dc18185a302c618447f3931b0a1a185492f81b724293da62d08eb68c37186c7f3931b0a1a186428a897906063da430ac61507ee0f4a7b4d25f036e1b526adc6b3060240d41368e9f0a1a144c395820700de1e6c0ad925f1af9186e30d85a10b4625e230dceb70c2225e2305c8810d66020c6ad82f50dd20844104861b1d6e1b3432f8fe726361434305861907ee44d43fc8c391fc6382620792908c3716842d19325003e1f2c286861b0eee26041fb8bcf1c1230e26adc8810d663da47f3931b0a2a1854207925f036e005485546159fce4c6c28a86190c2a182c2868d7d1ab645027b4c7cb11021acc0418981179e3da47b685a10b464c94289861b1eea09b46be872b24be1e6a7bac5a10b464c9430d87bd0f6a07d44a0803f003e1ddc402840f16960f4c7c1912c9edb020c4408f690d663adc30893251eda1434289826d040e1cac8f6806f0f36497c86546118606058c5c28a4f0c4a4c0c92f850d0a2601bc30880129edb020c75b8089010e1e6c39582650d993ade28a847b0e5215b498d4e9fa06a09b40f985130e560b243cd488191022be457d8eb70d6a1adc4bb8caf15de1aa48008af5181222d46f48e9f0c4e13c46d54eb787562be45858f6d15192c2e5778af50ee21aa480089ed14ba32bc60488b51bd2253c7e28e9f0e2605dc2908e73114a22b41568b2d1b2e25ac3d082a705a122062fa8dd116163dd434f88810cbe43fc4d389a51352365c45a8dcb0ff627945108af115ee2bac8e081ed1b4a1cdc05287110e261e7c2a5851d08d2) (q (ReplayFast.packedGroup 6 0x16243bb8bcf100a103c52489d9152e4d740838e7d19d20fb461c911520da04fc17580cd10a11c661cb8719039617b40258ac7027a04ec3e58589019203f44c48981196a44546e58bcf08fa12bc40284e71d6e103c2c1823123e2114a70ec62713521a546e585730f3d0cf60bb87a10f3e20141428ff30a4e3872058c0c324ea02c419e8f9b0f950cf606192750e0a0cf476251e9885a4aaa762c0c324ea1f2c99680b115e61ddc52c8a2513d21a844c1898913022d745e78c6d18c61564762519780b63cf649c863a9d8b162433684bb1d8a226a78ac5a10b4647a275bc5ed1d6d226e40288eb0566076444d4ec5a2222c4a75bc3970396012c09e84e701d615cc2c187a700de0b3c8e040b1818649d438280b1067b0cf43e54e9b893a0f2a19ec6a11e7902c606192751d361f2c4c1898913022d745e788bd14be201c63f932d1b8a28744f08a510d424a6c79185d51e2a23ac19e819d01623b1274dc0c324ea1f2c9968dc514a2030c93a8983131226045ed8c0902062d745e78a5f1d3626045e7898318121a8440291971d6d3a6e6e28a1d13c22944350878b232e3a6a919c26d03e53436105820109563434527928486b30e2c1ac40ad815a0372910c5e722a148767839233165547fe24185a711d60bbc1768b2aa3eb0c041eb42c385860f4a8f7c2e11b1d47ae0648d66a033178c80c51e18b122a4a8edd1d9084e11622d5cc4f18aa16ac47551d7866e089c8eac01901e9326e67f80d71936260a8e0c3970416090a8cdc3131969465e3a88d6305121faa6a3c2fd1a8d3dce04d80951ee5460625c8ea6a2f747643a7516b934e2e8c7db4d419a821eac5095169862616ca8a3c0f5066d45062cd85c087eb0fd410582f5065d44e6036820b05ea2e0a88fc4ab223d186e324861b0c3a14343cb90069ad707d46b5512d840249aa88fc6930d32071c2f950df83fe098c15150d58b1229fa861c3a321bd42f635c8515132d37b60708deca157143481a4b8586062e148c080129ae31aec1808d70a0cb40d4738850d23b1409e1818b84a02b1e2c25e86f2a01f19248f74fff85de41b27f3c54d0de53f2631a8fc89fc747c422b4fbd87ee0bd43a7c3d307a2056c3a749b193621a624d1c6b913453ab6567848b1d5a3ee629786c89f0747c41798425162e0f443a7c26500dd040e6048c4f0e9e040c8864eb78d42260c6278e4b13022f3c4c48b5d14be2f046048bdb100226fc37980391d6d3dd62f691889edb14342a34f6998122f6c5638a151492276474d86331f723d2629687e882a321fc59581511d7d292e1f48a4a9e7b260c6278da10797166c2ef83ca9b4311f46d080829e6b166c2ef863d0b82124c9824f159e46357c2c4819d016217541a38ec580fa41b447282ed083d3ade2ac8e9b8cda2c3c5988e538c6a283c3f64e4b89161d3c3644e2f8aaa43326e9cd4f0ab235143e689831302313c62a8bcf0e7e1cf478281a10566419c03e8b0f1e3e03644728139083e3d146e6c2df11d52f5e45a8c0919e630945bb48f3934a2f5c4794d259bc64ba2656c06d23fd2d5e6708de2946703a480340c3967a030a39dcaad162a2a6a166c95b135106de45a917a81872c2c1668af915f62bd45ab80c3041e0bcc1c28fb11bb60f6c8f08aee81870b343808b5715f606dc5598af515f228a44f68a5d16162a3439d82e10d661f2c4c189891302302446a8b5d1f8e378c6ee87330e96189c5198f691e7a030c3b7877b0ef21cac12793351b8206640b78838818722f456184b901863f2c59a82150cbe03f41b4836f081e1ed479a92a896af0b3457d81b715662be45858b570d6632b410783970dd2376c3ab8f1d0f7a47e496d851503124caa656caf9151a4bac93b835313052d5e380929e936f32b44ae473b99c21cea467c6350c66344a166cb0b136e349416682f3070a376a166c2cd0e022afc4db8af10eee06dc1c584b9119e269c4d28ba31b2e302446a8c930df21ab410a8b57081e0da407e8b34919f0b343808abf16162bdc0db8aaf15e21ddc4db8d25151212e419c8a55144227944028ff5209610647c0884d00fa233c4568dcd07c20b843bb87eb1ff6266416888b71746365c1418b930646397409083809b9b1acc399874d0e961ba45988203041a05a48f591ac9a4b26dc1668af115ee06dc5758701157e349410782f3070a0cbc1ed8dcd1ce9349655f8aeb15e24c2c91143ad981222d41d6894e936f0b345788777036e2abc57b8a5513ca2c2c54e8415162a269c4d289a91b2e302446a8dcb1cfa1c0455f8b57041e349435986e90e663c7472587a102d215dc1678fc70fd639cc1ed88ad072e490c1688ddb01d60a9417b804d136d2d5e5578af715e229544f2922315124bbc7e387070d66378c9548dc10a5e1ccc0b7824f0e561cbc7398513114a409a166c2cd16ae0bcc58583851bb6374c3e54ddb841e1acc78a86e89ba726045e7898916ba260c604820f1f620f6c978870116161b7420792e70fd61ccc37486b50d6e3634647403f821e00fa5abc70116ad3646075833699a314c42ac896b1b2e353a5abc2cd036e2c2c1398b5715e647740304b57841e3c6435986e90f961d5c3998983130230245e787e90c4e2d5c3de83971e292d5e6688b5726a933464018b578cbe2d5c96d4611850a419a166c7010f9606dc1668d911c5e0ce43598ddb081e) (ReplayFast.packedGroup 6 0x2524892897f12660b9c3f485a71d99340602c88150f8a1ecc40d91050e0a170c0468d011dd2498c65187cb1dd2170c4c18981181222d495c87e907b6189c271861f0c3a113495084f113461c448b190931b1e378c94a4d01963218fc98045c38c7a2fcc93f84e3034a170a44ecae50d422d743b789bf15e617d42a4879124c62bb49518973018634043888339043a227486653058f962604350881b086225ca79ac7c510320b2c79a4ce3a4c6338a980c513136548ae915844109d94bf6099811105e62d2a97dc9cb0cdd06a60d481b30275211642282d0a5c3458c4ba50bb8026005485d8932a5bf0e5c1008336a56f0e5c95b5251a53649b454d50078a1a494266cc59b0c3a143466c80d3103a1edc68690070b823c943cb85e7053e2e0c7c552cf886610d427652cd85b6114a44ec89d121525ce5588acf153e16244b952ab95e62b946148aec8b87166c31e8bf30bbe4a842e1529f959e341454552918866206a947c7c508822062943c42b10354a0e21f9027010949f630f8699034a05e4970527b8a0a01ba93bc5370c4949ce2c48974a4cf18f4932ccd9200e06bc95040b98a2602e2883c6a1159a162455782e711d6254449088c114aa28844f292fb175a441a8ffc63d1871328e56487cb1556328c54c51c19ee628f28a3c015002e24ca75bc43b1d6d43b600d8518a16f1bdc1a48d8e9faf33c455a4d31a5c2005c6984f3d8882205a79ac44309d93ade3e288189c1319cc32181c90d31374e1d1845a9ae710f46b880869a7b1f1485b4d0d9ae630e62cd861f254217220f3c6b90a2a079a4d0c6bb0e561ca40f789a0978301a470449a38f6e0cc2280c42b1f7907b621a867d103506562d089a281872d746e5877b137e0aa43d040b181a2274a02cc0c300b22b9c3508af515f228a44f68a5d01621f9438285f50c823adc6418a77151a0df43e68983131226044c58c4f17b631546e58b5d117a312c6d083cb15a21c9c06b8d05032a04e40f68aef0e6a1dc46d88b2d0a021e840bb82a920b641b20f6c7e50bea07b4399875b02d2140244dce391c91112e323859b0fee1fcc1fc90590a8614e419ed32b200d01660618705016201645718ae10eee285452489db1dd22b7c75b8a6d18722a0c1be87cd18a2260c4c4898116ba2f3c6a78b2d1e0a15640d085cd113641120f6c64101060cf490c40599fae3cd468680b101861c1432090ed00b22bc47eb8aeb0e6a1ddc6868a89018617d456681ed089636946ac86170916269c4d289a90552386c45a8dcb0e7e41a43cf82d10a9621e68668845921222b20f6c0b11e6a01645398d0d15122b3406b864115e23f5c57587350eee1a8451080c30e0a17d432f8cd109c606ec2c48cfd091607b44ae896b134e41a45bc87a10f3e201486682a7108907b63508e1b10f2365c4308b8b03da0c2c2e9812496d71a845c589d30d9121164828a1a8a030df43e6898318aa2f6c06b88450f561eb428048458f9a260c5ed8c4f1ac21b240fc8f3c8a9b211447a405981861c140588d0d1e6a131c6e986411fae37445b587331a7a1f2c4c48bc11b962d7402b80590f421e7c6368c6305521534695c5791a56244a69ec6a11a7a177c80983cb1c7247225b5c6a116d543b62ef901307963e2c91c4fd793b602c25e0c777130626246278dcb16ba2f045c5910d1f461e7c63681f90a4a3f5a79ec48b13a6016c79e8f549faf15347eb4dd3a24202c269ecdd11ba62b2a5b5ca87150a1cd46b187cb03ea260c4c48d3d116a2d743dc87bd0b42168c5bc8c631282093c5b54dd394a2278450e8a7115d20df467f898918a22d746e94f9b8b9a200a44dc2df11353db653d837d14c93da6132860a9e6b02c40618eb70e090b0616081e9044d3bc67658ef09a7b260c4c088b5179e41a46b484f11a793b160b180889d6f0e8c0258641039617b465f84e30ce219d48aa923b22853a6e14e82990485353607690129a1b02c461cc4031ab92c5e1cb84030c96256410582db23824a6419782f7044e0b1c22a464d872e100c32389590c9a082c96647198e4207ca2a8c1c712450cf62c18f6c8173265c80740b1818649d43e580b115ea030c5738afb0e8a1a844f68a5d0bea260c6278d4d18620cf40588afb01862b9c57a8983189e30c46a687450d4228a44f68a5d0bea0c1c60487eb0fd20a240bb852b017224da19eca8d03f230243f587e907d20c3c29590ed126d02e660487eb0fd20a2431a81ab23fe344a058c0c324ea02c457087771b5202c4061870524ea2b945708777142a29244ec84c70cbe1c6454180b914da0df43e68983131226046048dcb179e15442cd863d0bbe187c7c585c301061ccc3f4833d0fd515461be87cd130630247e28981179e26246e58bdb0cd629244ec8ac71ed2292c6828ff30c661e9c59889110aa102e6572877716361f2c402840f074617b402581cb027a04ec05c865f162e166c31e8e9b01da01bc16d84530c3e47640d692a0962f2a0c4c18c091f8a26246e5866b0cbe03e47b486431fe61a54428c5730f4d1c6605880c30e0a49d457087770e321f2c4c08bcf100a103c42885df1e6a3a6c1e5901326ba081424980e912652146570877724ea2b9453687cb13022f3c402840f13122d744c18c09072e19b4335865f158e214478a8b1715523fd47e38f68962f0bcc1cb83ed162e3434813914690a3))) (q (q (ReplayFast.packedGroup 6 0x3c740aa92910da921e602c84db10f21e443c986d5031e1dbc3138aaf15ee11245858af1144227943ff85f50e02186c55f8acd0986162425c819516962a24977897905c226644c985751c3e21847e5866f1eaa1ab4355893c96971acc6ed87b7256125e62c48aaf14aa28844f28a8925de0b844cc899b1c3e21846e58d6714263d5435686ab050e2c9a43cc4db0892016443c897903da1b524bcd29100b121e635989730955152e4bc806f040e3c62224c4db155e01642fa870508922d2c91a887916ee1ed42a5862709c620640e48f368a972bdc5758af11bd22ce42a5487989b62b8c5788b4b15d61cd455784490ede1a8402c85f51982392454e8acd05ce16246c7886121ee217c839894312ce257425e80c309162e2c3d08b29050621e25a5c44909b601643c887930daa332c5a587b515f92d2e02c84db08921e443c986d5086a063c3b78ae30d422abc5788a5513ca2bdc3a28b8301a6187c30e815f02aa06b4286871b12f22d2c03781cd153a0b6c17390df07b61fac4cc899b1b2e385c4304b8389b62b8c5788af70e8a2abc22480590f221e4c36a818f0ede1a8452a89e50c4e1fa44cc899b1b2e401c5448b83159a3c8406186f305da3ffa5c1caf10e8a189c3f489991c3630c40fa8d97031e191494c8b83153a0b7473e8f2ea00f2bc43a287e91332386c618818f05c207dc797c7450fd226646cb899b0d4229544f2915d1c2f030c379859520d933666cd8b4e96971f149138b4a8893136c57186a1155e2bc402c844915d61cd466c8cc11c92441440d8a9d159a103c173858906e2385c6c786271512441c4a189151e5e2e2a66cd10516ef2bdc5718af115d61cd43b88aaf0bea2f5c4b487a1059e152c313861f0c3a13c45bb895d12b6386c4cd8c312446253c0fa839707b60cdc9508435034a114a2a5caf115d61dc457187350f421e7c57b90b91bd214944cc899b1c36256c6188b2916f20a0c2a540b181b202c2224cccb089133167928ddf0da9112602c9105089131be3dc860f200e26ca44ec433086a1b52224c4db155e1c1402c8c6f0c3e04fc44e8a9d05ce33145448815103607b42244cc589b62b8c5788af70e8a2abc350870500b2378c9148999081e386c7908da119b22b32637c4db15c62bc457b8745155e016431387e92582266470d8c3103ea31bc1cb90ed200e26cc8f88515198a0cba876c7b3102931be57b8ae315e21d1431387e9133211f4350870515120b841e58f211599136e26d805918de3a72788d29b15d23c445434ebb841e4bc274ec641195a48d47dc87b50b46357440c8ebb1d3a270a7dcc64106e13cde4e1856902693a762b486208a97152c12a887990f20b4270bc39723ce20526ecc7c508822072692c08d0036143c0b28624995b1904882837098df332c26d4c418a563ee24f5c6a1150524fe3508d5e8daf082c7d846d3870e0452224c61f09c64a84224844d1345170e1708c0911aa46449068c6e89b7170c380893f1616016479b923509b61ecc3da87b70f8a4b9473f92c31bb2385a26dc5c3127e1c04961893f1e6e48d42e187011616016436987b90f7a168c26d820f195a20949b086210ad21e6226dd23523fe330497285a10f7a1ee426d919d0f3215945c386271d3a27ac62089988da7170c585893f1e6e48d438086d70f7e39fc87692e51c2e083c17b82f90dd215b43cc84c3058a0afc043847b0a121da40348e0f0da6187a2b6c56d0ad211ec0444ca3955a2aac39b8b288daf24fc2e1870100b23cdc73f869f161647fc8768ca31a4a1b5c2b489c310311b5e36b87bb0c3a189431f92a125c534963e58983131230249288b5d0e6e3492876ccc100b13cde2e18701127e4b0c2e18701127e2c2c02c927f0f661ed43db87c51cfe4b9470b820f195a1ba430e8539072e44ea6ecc20f0dd232b430e85390c3e376487688249c2f1f2c4c1898916ba4ba41bc83529bb3083c3748cad0c3a187c28292a10ed20a8419a4cad8c4e12ac74e8dd919591b4e31386d2932b1e444ca493f8b861c0449f86b31616016475684ab01a6385c88f8ac10f9612e44c48b5d1e6e20543b787930df213b410a925b0f7a168c4bd820303e61c74374525b8956050430e4f3789561ed479b511f80b2170c3598b0b1d5a12ac0698e17223e1ed43de85a3260a1e4c92d808504061ba478e871b02aa188292dc6b320ea46ac3e5898324b6376c7be525ba286496c1a95305a23e4b663da927f902a016288fc0590b862c2c7568701095624fc70b8f378c3a14342c2911f00dd385e3c8910524dd24fe585861a8183030470b85378c4a14dc30f46d3841a1f2c4c18c091d3a1fb4369893e8c37166c30d8ead841a3c6274ec7e90e661ba410791909bbf4cc496c80869bb70e5c6ed4b298d523a724b9c513132d22763e284311039170e02c87050b862ca457286a11bbe1f2c4c189891302313c45a8ead113a3cd44b94ddfa60a2b92680c97313012ca602c87051a0249fc3e5876f0b86260c4c08c09116a330495188190f6a4c2c3c98f3703862ca427182db0c4e377a985cee924c6328c744ce890fd14a8e16584351e6f46ac00b8015002644944bf893305ce3cda93fc08d0f2215a493187cb130630243f4862709c64a340bcc1790269340602c87050b86206c40a87c51a021f2c4c18c09189e26040f68433002e46ac00a80132176) (ReplayFast.packedGroup 6 0x35942a542638c1e113c8b180fb0892098c5708ac7157212e42c4868fa1ee432456f426381f611243e0844f102a1dbc13187450d1e1af67f68aa48d1f113c07d84490f8220543b782630e8a3b1c21a84330c1e458c57e85690aca382409a86270d1b1a3435085891b6621847128a7c8d1b29fc7eb83e10fe1183e66080fa86cb004c49942638d422ab494d8abd150e33c41708f5281f7098c224870306ca18fc07d42c78c4e12ac6ee82791332264c70f88fb179e359c7f5902f1009098e22487030bea098c4b6868d2559098e163860f04c612aa346d263078a37443098adf15c237d455c46139b8a4cb455e928122f1183e2248703058e437c07dc4ad01f513064c987ee86cb113c2fa896d22c60d94222d2ad088a2b1c55c8a9715ce04642c4841509722a5c5248a1513b24d744d383b5120511163508dc50e8a2b445618727091241ca1b2cacb15c22af435084891e6e492c0e58c96858f034c22487030d1a0e4c3e190071e2a437c30f926f0b0a49f404591e881f7113c22485f50c4e03ec93182c722c61c0c1b2896c878b36ec57343659dd21fa48ae899325361c9c5e791671b8a4d72163c4490e060b1a1afc9e914b22bcc4618ae4858f0e4c3e186430c7e12ac16d90071766013478a868f2476117422d8e9b085e0d7c1108d310f7e349435e41eb8bd62eca07dc449074a1304255844f08921c0c16d864303d6489c07d87b30d761f7c2f7868f009a117422d8e9b058e089a0f2caf30eee2bea08ccae10eee2b9a07dc64308921c0c25582db03ca1edc1b285130c260f040e181cb24a6046407d80c7250a07fc9a843658c8618fc2558625088a0f14150836483cb12ac16d87bf0fbe17bc347804d08ba116c1508e9b24be079411341eb89561ee43de85a30b4231bc307928503fe4cbc9a8829b05421e6c95a845483cb07bc0f289a103d61cbc2b48243057e1e6a4b6c9e914b22bcc5728acf11872b0457d87770a951a3617e82ff2509098e3dc87bd0b461684942822104c64d22260c44907261f0c3818627089e12ac32182db0fbe401c346868f009a3c5407d923b08b61174913840f085e0a8474d84c124a6230c10a835f06c625b494287bf018e1dbc34f813f0dea25446278bdb11aa289c95692a9146745145414a27a53e29d22ddc5450ed90d961b28fd302c9111631289b302be0f1414d82a108aa0b2c22243c5a6361cbc95a82930789113e2dd844f1616451a2edc6b7144d16ee22784490e060e7c2ed87c1146616ec93288188b77113c2ed8449073e1914324820b233e47c42dd83369467166c51945db8892113c9068449073e1c0c2cd85db14673eec98b80830c3a125c3b685bf2369176e2248703073e166c5e092270bb64a1417b8a2b22de1f542e0864523e1176e51982f901d2176c3245227832a3494261520d8ec647fe041911ea2cf37443b88aeea28f112488fc59b0c7a441e2f085c0a1db005496e4c6798ce1bca7fec6930abe14cc2c24df58d5239d44a88b5d181222d44d4894f1ffa1c4a227cdf5089d3ed617b8fb49beb1bfc22449c389122b0a227c4490bea113c4f48a5915e62b9456789c30f8220543b7854b15822e5e2f58c5693872b945798a5913d211242fa8afb0eee152c3818ac08a9716242448cf122ce25443a487470a95113e2248b971dd2270c956844f13b228545708a49158e2b7c5738cc50b121c0c55c928b097225441da90f7075a37d24e1c4490f82429c40a9235138614142b28569073e1f7c8f88e0900de04d416d868f08b9113e5cb84490e0636ec6e2932d157a12242274dbb95a22b0c24492d0972f11245cb8ac7219216245548a4915c228544ec844915ce1ddc3818ab909720ed48768a9726ba105417389a712072e8c6cb89030bb20d0c37c4b9788921c0c6dd87c1214e20543c98791172e2bf27f6d16d15453cde556929b250229c454d882d24a2248257ecafd2546005c00a80131286007c4b18e0d12fd2e5e221907522862e5a6ddd2ad08920e7c38190ed0d4236ec3a28dc515a21c9c5618aa109123fb26ddc6a115ea2b2c94d8abd1536122479b8d6b082a0b9c86f83db0f7236ea876c39f0f860bcc8038f1514561efc35c928521be4a6495b820b01ca01ba86fc06b00da143431f925b02693fe67fc87e8a1931f047638815086610d43c890b98026451a80dc2e7152136ee83988611b75401e2f783949fff0b9c8644f37873647c46b54f2f85c2406c68e4d6b891231f416e8d8f128624545c68d6b0b6531f62448331065e03240fa8c7c80830784020454b97b6152a724d09b0bb20854490836b05ba23aa70bd3211549152e2d7854b0b6533167738ae697072b243c08ad08a0b0234035863f0a0a04d25bbc79111390a5e14b829d08b12d2e17386a10b12217c3d8907316ba122c24186f30dea39f425e821b16be033c58743718b36191c1b84979a4ce206a2a5c175232d136e91a81ec8893136c224854b15e22abc57589790e022afc57b87370ee21aa464a84b912a2302445a87110e2613c45a5859b0c7a18725a5caf7159a16244a783af21ed25e659e8448927b0834151487985c243da2a5c449167a136c02c854b0f6a21e43c8879315fa1b5243cd2d90a97136c2248b0b00b221e40698b190c3e1874286893d0f261b540af81550a9524f602c88790c3a143430f8b1901a6136c22486b3198a)) (q (ReplayFast.packedGroup 6 0x35c70082c7020e0ddc6b68b45116618cc31a89f7082222f43a6910a8503189c25585b11eaa09e459340a38376028c5718ccf0376028c5718aaf05c22b342c48af707c2363c3d88861132622cc4588c350d66433457c87eb0e660a02866c6b3155e0b842c48d8f1166264c1f0830719822a7470089a114e53d5e16d820d1be926860e587eb25de1ccc31389950d2e1a6444e85ed0b0a268440c4c35860e488a140c9a7155e0f841708a2114aa279418385f50fd64bbc525904b1bde18cc7728f8108320a2c1408c351ead028e0dd8aaf01464332890c95b10bd433635f82e1159a16245108a5513ca2bdc1f08d8f0f62217c4758943132623244588b5d12422bc493a87451c961d243f78cc10c6a2a745988b6b175a4914084835504364aa40a28b0e838317b40e086969de31ddc77850c981b216c23a4c74903f22e2a479c73711e542ee7e39130a0f7482483d4987930e084a5a2c2df16892cde1808b36a113162c8f94ebf85ca3afa664d2371991333e6668ccf17d93d161a7810b02124952067cf45019d252600b8948970b058c5c248118d662042841c7c5245541ee1ce92fc930f261c8b950778f8a46ea817c66b22ad060e2f08182975f12f45d74d27884e349a13bc2f504ed3ffe00b92529fdb01b48df4b3784da2cda7f5c2f520f5085e35682169fa7005c85d4c89884e32222dfc5bf23913ebe18092b29d7f163c75f4d4d8bc635326b9c7931ae532c66588a4e9ea70b849994f43a42e034a1dfc679077d3cfe1c5923a99f71f1467d4f378d6e4672656c67319593c0e32391409c5f147c7174ef387064b5a76cc2f72401216e047885a9c93147c8664e2588e23eba70cc2a11e0537d61d190769b771d547a142178ef6085c37a4d838ef22c3a224c7c508911e163c2821b2539359605487249a7f3ba44754b7d8f7216845be4d318a721d9a0ddc0a30375336e18f91ef1165327e45c820f088b093412482d9044d06ee22280fb03760e6c57e8ba70fc61ecc3da87b70bd6327c8f8863f0c3a4bcc29c86e2993f0cbc198821101ea336a4b8cd8312d923b61078fb09187165469f48b9841244fa449c6ef06a921de107913d0dce12548fc41bb81f62efc0dd42c7917237720ddc44501f617d48b18afd03762ac44f48a59159e2a2c54f8a7506ee041c6928afb23ba3bcc5a288c107ba0f7c5ed8d05269614ac8cb41bb81f62bf48b185f51a4a06ec2e182c7139228e45028ab314f62ab45478a6502a2327c5514151820e0ddc3bb8589173212e44498c010cda20b41f383e90d561ab4490892902a22f6c5098d12858f03ec57e85c30b120b1c5468a7914c23d2c8d18b150bd6269c53e8ba317990b1e07d8afd0b86162435991630bea0f8443b8d65074a30443f187b50bd6437c46189c5146a28045488777076a12e416380d324de2df42c2820d257a1a62461c3e10b1210545a28a2d137a2d6a43bc3e10d662bf455088c314ee11f406b8377020e1b8c79f88931e3a189c56181c90bd61a5a2e1cad114fe2a4c5658e1714d21ddc70c895e8377349407d8afd22c61afc2fa85c3154a4a545598a7b151e2aac532897501ae0ddc08388ed176e21dc09283db074a103c0dd84568b87349407d8afd22c634c42c489710b8629e45428415176d170e6e880fb15fa458c1f08d65074a30443f187b50bd6170c54c92d51bea2a422e1c4150b862c526b2ca9b1aca29c24b8cafd193e25c2698cd3115a1359620a8b4581ae0ddc5a24d31a2c627445208a0d14fe2a4c70b8ac9170629a41f0895f06ee23046cd8c5511aa25d44d3905b172637042c9880b03a20954335866d162134963e08c1096b71ddc20a8805134a235460489a707c2335c31a863316b5230e5688a8d1542230c53b497195de1aa44b84ca38bde0e843f148ed955a2aac4a789991336264c70f8d9712b62d5468e8e7511da328a5adcfc51bc6344c43f889f16b5170e2e189a49a1b4bcc3714cef8972162445b8ba310c20c8c7db85d90d561ab4068819f1db11a3e9b18d370e5d1a368f78992888b111456780fb0bea16243468c9f06bd1a3657286a10f82205464f8ba719821dbc56091631801111607d868d193e2efc55c84b915c22b1c2c48aa9152e0b9c34784448d1b03ec3468aa5229a4ab43e08815193e1dbc7f64afd8bde3bd2461c2e707c20ddc844468d81f62efc35080fb19de1a343f1839b074e458c79b84450f82429c40a84332592159457e468d8d4203ec2f78f371b8a1d144b887c1214e2054219876f15fa15a42b28e091186189c5d391630d1933be07d8c9f8bd631be1d287e296b7366c1738e5710c20edc0cb8f65043645f258bc7c307121f724d0c7b521bd25c63938ac314ee2a8425c8ffe80830bcc2d185a12106010467740f5817605ec07a496d85ba1ebc5ad833092071a844814959880206244d1490389124afa326ca7f150636cc53e413595061cd454240fb81f6028e32087f31aba19046618bed16ce14fc051813482630e7c8908c830c9a2c5c8f38959193e04c48da48c3a52604d23f8c29f236a0cbc05e80f4889320543c88f3481f7112437f80fa8c1f1aa460044dd92e2134a131cedd1c9103ee07d82630c7a0f2c26e869917e60694686444f9b42447a131c0fb0892166c31e911f1a1a3eec7c640fb88921c0c07d84490f8217d413189e914b22bcc5728acf1582) (ReplayFast.packedGroup 6 0x17d46c4835f0c4e18fc25591d91ed20f1c21484271ffe41943dc86bb095941962078d8926064c04399876f18f646721e3c4ab1ed239c41e384ac9d3f17d44a383d51b120d7c52780d3250a0c0435d8e9f22fa41942078429084e3ffc28993250c422dec39983c30ede15948ce86990396113407a90cd0662231c53e916d1505419652780d3250a09b435d83010bea36241af917b20ca1d94738853f0e661dbc1ed83ed0d2646742f790cd2116386c45b8a331c030b7c70050cd94e237145364e9f884a0e3c6a343d58d662e441ea80d3094a3a7c28985850d321a4c60881c90faa463c0374e9f81a6293c3599325219a18821eacb910d66190c2558f1d04ca4c0c1ea4b37949e187493791ed095a005459b9135053a3a7a256d2850d721454069863f095a26cc0ca856d0985469e31387e91332365c309928aa33b2b0c8b68ae6a32f2b3c560858918012d063908b40a31f1b9c14f86e2a2fb3a4c5505179875236ba8b9caf50e8a2b9a8b7d18f1519458603580690ed90b2616487309073277450c8a4d1071455e4ec8a15149220e28a3c5450ed136763bb8d9ca28b2a2c54f82df15162a7c53a914186ee367a89fc22304953ce679c8ae49ea31adc7a842c385860f5a898c6ff073e327a885c62522c2187a874c2fb086e43a2640cc811a9d442609a8a86a1e72a5c54c8735153542ae3598da3219a188a6cecd9d10093eb67d687ec98fb1a8463e4809881e20225c8d0ab172143360ad8f1c97231acc3ab850d17224b4c98d50ab8eae42aa850c2eb104d420625c89ad8b1226b208bcbfd002a477c08b507d8cfa4a0a7f7c06b00d21da213bc0f504ed25de6d5897697231acc3ab850d26c64c6c6d18b910a0618940b193249e4b1bfc1cf913c9c571ba404186e489af3aac00b9143224a135c7154ef1a10209c22a6c7c305f60daa024c0490a9a123a76ec67d087e2062761c03b006e00e484d4d7389da330e21f811686cb0d9408b90b917fb330c181816317f9045e0b08d7d022d0d9621e91df087e005c1b24117811619f49418515022d330e3c9826b1ae61ae428a873096ef201c401840f0ede35c2131c1bb0cea19c459786730cbe04c46618e931b1216245c1826316ed3a4e9a08a9e9bdf042c83e4cc38e4e2e0c6614d89a67e2b42597c39b0f862ecc179921106d61a24597813299872b9c5618aa10d42330a686c5ef22a933be0dd86730cbe29fc5468f4b1006269c5d18fb7170629f266cc39f0fc52dde1738ec2967b20645bb88148e47083c38086e7117244f424a872282632cf4665813099870b9c8e54c3585ee021a4b8cbdb181225c44754bbf86d62d1617f81148503083c02f40a38bea028c32f8065159a279452a8aaf0b1219d433886730daa2be414086a10d522b8c7f78af715e21ddc5ad8803153a40a44d380fd1d250a063398af90b12197c7788af080cb028c32f867300ca0a045528ab3155a1ddc40189a717463edc2e1cb8315450a0633986710cea197c5a2869f060e1aa42e182811706098c5df81e515823edc5d189a710162d348ee4bbf87c2304437f87c315fa380c61a87771006269460487eb0e66343498d42638d421eac1314b838bd62e061d291a685030c1c5a285c30d5a1aac35486a10f5628a44f68a5d15f648545738aef07c20b545618fb712422f6c509828117021d5c78e858503921a742f78a771ada3cfc5504b8185aa1a7c9b192f316810b562f586fd18dd098e5708b991571019605186730ce219d432f806515662a948d59295060e0b5455184b90f120b748b187c3071e10b413142d5a52a17ac556877710062ecc4d38b8110c1019605186730ce219d432f82e1177e19043f987f705422cf46658cc317da1e54698853f21e60b545c1858900ca218c42f88eb22ce21945ae895b134a3edc55d8ac312c62ae45bc880b18c6093c207821522112e0e2f5869d08a2469a16acad113422e0c5648cd90bd617bc55a8ec105aa1f0c1c7842d1db933665d9869d1526385c0e5880b14d2269c1bb8cd8977f028c18386730cbe170c6778703177d33be32f83a50fc617ac5dfc2e10b1238c425c92811de22b0a2e1cad1267e1bfc5df8afd0b8530d657683e11c252d1659e8ccb1dd12c9e21990a093ef341453b49a18026005c4d049638026005c00a896280cb2b8455e84891f6e35fc0328920934300544bf4065989e01924cac593097638c247dcd17119b1bbc2ec40a3837603ec0518af1155e17d43508ae30d523fbc57b83e115d61ab4355869f05c22b342c48a2114aa27944ca8af90eee2d6c54e89a1023a23ec3998de31332264c45b8bcf20963fd440284191f02215c41188cd01a20e0418f48fb87c227dc08e85f50b1229544f28b5b153a0e2c3bb82e114422c9c55f83b511f626646f787eb14963f143a58ee491f712e447d8d9719de1be40fa82150dd6092423e804509a12c9e06981cb071617b40258695124632fc2c081111b1a450c99882fd1e6d27de2c486270c8612ac3f68f1d041a26643758e1f1b1126861c58aaf14e63c5416390df0c4e034c937861f005e40a43cd86d51e4a055478e499595e22abc1f08acd0b1228844f2830719822a744fb811d039626844cc88fb1746265434b86990bda15cc55f84b90bb2134c0848b2b2231265632184ab1e3a265444e82970dc927de1f082e1159a162452a89e514e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf2c71985810d250f2e1e580b8903b083412241afa46a06bc40e481187462e9230dc06b0a1202140b2413182624022305c7b31031157e1068701231e1bac35b86b51c320a54305897a8a6b0b3c63c4501914e23d2226c2a10ecd0fee5798ae50ee2370a08bca85150e253c54540f388661e4c40d40b98ce603cc2cd80b921be18f458c8585022e022c93e411781e619cc2cd80b921be18f458c8585185e045c5f980d30daa1e4c22686b307f511362cd80f30c7a19cc06980b9262e25e205cc11701e630bc5fe80b906cb330c36a411781e619cc31e80d317e6166c1b28117089a03ec280863d089a166c07986730c3a14340698b1917e630e42af87930a69157e2cd80f30c7a2c64339861d0a1a161493e45358d66377c78e86e102b230d4412444d81e6166c339861d0a1a403c7de87591021045e1b280f30ce618f40698bf30b36045c07d844d0a03496c0af8759040e0212226c673022e03ec07983650d66166c31e861d16320dc45f992a12026178c22687930e3613b48d58f7d21ca1b9467f837d03ea2ffc4c1444d8b3619cc31e861d022e2fcc95090130bc60d941b880f3163214342c280d30b4a17d422687cb130626244c58c0918aa23f462591c10a02004c00a91ab1efa439400f8fc71bba378c1be8caa8a031acc2c283fa889b1acc27683fb9bbe382478e41178ce603cc1b286b30c7a034c2cd8b1917e6403c5fe8cb102c2045c22682650eb2258c7be892711ce0de439587cd0ede26244c084b911fa2d7445e8fcb1cba1be48028b5f0a9e3a6430d43658b3603cc31e8b190ce61874286858506ca022c661927c86cb166c33980f30c7a187428683650a02157a1b2c6730b3618f41b2853501e50d96617870501e619cc31e80d30b362c641b8900f17fa0fec658811712820d9422682651d56258c60b8fd3124e239c00f83570d421f2c1bc8d61130626244c081f5189e2d7458f8247129233c414c829b09021dbc3bc8bbd081e3d122afc59b0a6b034c98b8c3887f719cc079900f17fa02e41fd8d7281731e442898b7b01710fee323875d07f5135e3558994889b135c3e2912481e7166c339863d0c3a13c41b88c2f01e62afc5758af713be2bc2079c6731982166c31e861d06e22fcc61785a50bea136c0798e032542178c48f8c390a6a4d4c99d8e3323e220542af89a3089a1a6248fd2c31cfe4b945f48a4d15d22a143e5837907c22d847f0898313160a2c3a58c0918aa312c48f919097d34b0c73f87cb130626246048c5511fa2d748c891c125d20de41f08b611fc22fa47c3828b0e8224da079c59b0c7a18745f9842b02c643e440d93530ad21e642e085c902620afc2f183d107da03ca4efc6a90ee21cdc4ef4e038b3618f480985bf0b81081e35b82070dc937969bc89829b871cd471142d787de0b5c2294dab805e0dca33dc5e922f102e62cd867b0f22144c05c86250d723b1260bc013002e00f24a0cbfd20fa25047be8163182d34a635991a49a1b038c2e346d99f761cb47dd86d90e610fd61cf83f499df0034781444b8b36191c22587f7001a436c2e44c2f8c7a178433990a7221e379a079cc2f01e5305e33d8c1699132d9c6d54bb39b86200a5c8cef107b12e165468aa112be29da0ddc1bb15952d062448d0514cd27de4fb8ad08fab0c343ea4b2f957a1dcc55d4a3382c6293c93b8de48faf0b0c5c242cd8e220b3440247d59e5a2aea2a6ca8305be2a5a0ddc77315910196032867303761f0486044df80da18fc8f64065970601921ead0cd14e90f16161860b0602021a1afc7b70f6609de135876484c700bc1ec424d895634a20a8c13109be187a099c7b5225e187a098ca4f04ce0974694808680cb1f240998065037619c433a8cef165e05441318131032b2aa45598aad1b8a2ac20a8c7c900ca33bc30c804d226104ce0a886710cea04cc342863f0c8212ac0ca824d1ffd065616b91da8267054433886750266130c32f85f51c7209dc7ff8d8922fa109c644835f078a16241ea90cd1af624846278bdb18aa28cc68e82df01ae35b41bb847d11d60c841ed86c50fae09ac0ca8e710c1624ca1eacafd074e072c2f791550482116a13bce3902a219c433a81330cbe153430c87d51912109c1ea8277074a4ce23eac6750ce2197c7088013002a258c89290e5003e4b1c4b746198dfe2bf213bd25907b6044c37f8afd21fe269c4d28d97181209dc9744613874e072c686454d82a230445c891d90d661ed43db90ab25e618645a083d682672ecc212838f0d12116c2a682bb02650f1e35982651e3a1cba1e2c72715862bd45738cf522be383213bce03129e384a0a8c5f5128e0f1c3ea8d8924c60f141af8dd1234e17d44a387d51b120d7c1e383c5075609dc3da87c30c3e45f425680f502a20fb41cd89a2895b072c2f7869684ef1f5476485f5128e36241af83c7078a0eac1d28f1522fa054417a8e6107da082c198820104ed054686685891ba23ba49318613095a3b0c55c89d914922b8416f81509e2b3c54611802f0c3d3b262f78ec88fab30443ea84ab049b0e9437f82db041a2bf4026824c8fab1ed43d9861f0c3a056c9798f690faa3ff27b4d18f0dc614e40374e9f8b122b2259bc74b0aee3fe2256d2e914fa2984851895687ab2a7c54582df15f62bb47c786a9232d0f1e4a383d5078e3a7c3d987b50f6e187c0b08b36878f) (q (ReplayFast.packedGroup 6 0x29640678d011e3e2a2c0bcd1f105b611620b2c67302ca10ac9b584de82a3144c3c8867316f64b4c3668625217a3b12099c01721d904c66048fc717b6162460f8131119d033e59f80cf20fd04c649d889f10fe235447586ab0d5a2cac39281971eb6051497d40cf8a5a14bc5f840c1819e2bc43398cc1019e2a7405c80cf159a16240608aeb02662bdc39b87710d5219cc0988aaf05ce21848ae895d1332189c4b78179220904c605c80cf159a16240608aeb02662bdc39b87710ce610ac87c881910361ed42b4861d0262189c1278de916ea121a099c67302a23a72060c0cf0182136c36a40cf826619cc21e8549033602e41268ac91556330454c82e70b12293450c89dd15d21f2c4c18981131a30244758b1f119e3f1c21f86ab0d5a2cac0849115019e1bbc9228354849b19cc660843d033604cc060824d0b120d245478a9b25aa1dc43e58983181222d429b8974869303040cd80b9026610f41268673198203ec282834906ea0de41fb91f107f602343398179102a44141b989a287f71f9431384ab19c60b6c6e1881c87ef0fdc54343498d5219cc660850501721f3c6af898306920b748b1894107f616048f885a325a63824896424d8ce6330407d850501722b2c39b90a5049a2ad48f88581072e382403782db0416430c8eb824482f315942b4808d0ce64a340bc8698887b04cc060843c89d329947008a7a887b19cc21e87b509b619cc00b80150a3110f63cc8814852319cc660426193762682099c133018219cc05c82910abe10ac87c88191036409c3d987b50ad210f430e83ef0c4e0f44363826108fa15b221ec67308790a46060819b09d219cc4ca842b21f2206440d87b50ede15a4369861d0c7e12ac8ec83cf07a20a444b94995818204cc0cd801709d243b23a0c7410e86212a4b7c6731d1113a6339873712de10ac87c881910361ed43b785690c3a189c31f8de923b2266c1e8895b09d125be3cc92868abf005c009801512dd14de24383af129d11062bc879e887f1d2c7bb43c38ee241fa0cdc19b017219cc1e18cc108810f0e060819b078510f6255861d1962187a099c673087e058476e81330f6a14da1e1c0b9159e162433987cb0856136c87c89831032206c81384ed17b61ecc3da85690c3a189c31f84ab0b5e476423e83d104c215b20cdc0c10ce63a74656879902a319cc4ca88190c8232b42b4928d07863572098c6a90ce60f448ec83ed0c7e2a2430e82df09e221844ae8b28818319cc94780b902a204c40608acd15d6028c54e8aaf0b121aa454482e71b1e264c578894f07b60b641cb843308a903063398131033603021a4c5890d52260c4c4898112ea2d7445e82e7154612e41a4853c8337054409880b90ce60a94219881b0ede10f456489dd143229345558a9905ce16243e589831312260458c8c0911aa23ac5ae8b1f117a3f1c46786ad113e305c12d8413033510f63398151086620643da8caf07f71cdc3398c09116a37a46128b2887ef1cdc8b1824d24e632ba126caa514fe3a047f0413181720544339843d1032206c3da87b70f8a0b141e883db02622b345758af1153a162439b894f0d52266c4c98d8f12b60b7c5948a8909e20fdc31f861c826319cc21e881b058a20643db83d107b61f143da87b302a2409c05c91d907da0fbc31f824d0c3a021c2998ea50d262e1c0fa85ed07f604c45658a9b150e3e6453843fb95922a645428f9914dd04c639b8c2902623cdc98941518ce605441fd8af70abe02e4220455f811e3cd46ec43fb8ce63a720a8c673087a206440d87b30f6a1edc4ca8af715da1aa457980b9159e1dbc15292c3214a1f2c3878983131212f46278dcb02a2498c57292ab07f61e8439e82831a550546339808f146610f479b8701010e054412684950abd26563da86731f7125ce3d98e2a82631f3c4c18c090ce6211c3f4862707b604c233ec1bf1ba5186e3e2867d1c751466009910b22b2004c30d851884df144c3d987b512e61cc44ca801904dd233e7e388cf2175305e1738e7d200a230c60b8b2b043610440848354937f1dec4df41e19bea07841134dc39172089a6b9ca9b06f22a1a61ac379186934064258d13104e305c084905e996f053c1de4cb182b649ea655c29104e130e6107839d065d30d616f8d5e937f086c4df4c2f807600dc88d4c179c6a2cac08489ca97ff00ec01b91148797004c00b8015235642e47be8589079625ba5ebcabf09122b8a369cae117ae32ba220caed0d5234043e54373a542187a0a8c08f02a218740ad8e331ed10d261a486f681832ab43e58ae90d52022c04780b9130626049288f110f8a376422082f320ea1b4c1b985a301811b4e179836b0da60dca5f4c03710e52ef63e58b198b12260c4c088eb117a1ab47ce8def1e4525069288aac904b1f1479e43cb8d4647ba1b8cacb1cea2ad20d2c1591efd059621590f922f502e633980b917e6177c0b280bb20250596412867317e602e47e783710b3618f458c80d302ca30bc1e5847d128219cc31e80b90bbe2fcc0d286969283005465b416581161e4c0b280870d7625020ffc1ff05b6091a5d2c2f9256d2d9670c91bc96c331ac57249b394ea2a2c54f837d16c92656046851322b105960458bfd02c925e61118cfa928301ac03489b30eda14549a6491f8e02478a453d35f231a2982412c0b90b3618f433985df0c3a) (ReplayFast.packedGroup 6 0x5c00985e112fe16242f58963003e0194519ca470cc62e62109c017002a004c01e8eab0f822e9c60883a5042527ce218836893a720b416f908e938748f490d49a18ca217124cacafd19b23e2a4bbc5df0ca23d724b9c7b30eb2464a357c5930d5e23aa4b7c7c5102a205c33b9082928304245af894092c330245ed85890fd21fb43a68a0f109641c478d882692831be437b877b1e2524fe29d85410d31226e2f18f5891270bcc89e480f81aa16c23a9c3db219d1d1e3d7837d063d1c2e3db87b3072e44f2360c7b70f6a03c489343c18f862bf40e58613011a0f021ddc7c3072636ba1b3c59d0936172470c86e883cf079c4bb4311948a02e452e40db98122f6c2c590cf0fd216bc14681730a5a344c417805b10da23d44b0870b0d82036c1888367077623aa360c00701561b02385cbdb0b1616bc29688e9091211fc3a9836701b602ac05488eb0e1642221b3cbdb0b5e14b47aa836716551c9e00380a92112410c369c55509f91b365f687f48d8f17043f987f70a862fb234dc6630b222e62339cb0b223d186e0da813a8afb1784809456d8cc63e7229bc7270172137a28cd0550b661416560848915c913963158c7a89bf162472f44db8fd21fb4291816d238d13669a1806e898b17a42cf8d0c897f1d1c4f944b795a2162c248c06515b911be3fb875d17e91126108806e887b12cc25b8b108013212c0fd88f1001212321fdc37905be44aa1ddd0bf0d5e1d4a1b3cdfd05c61d4c1a4c6b111d50b267a082c884df2b4439385b28427092c12482db0425010e2f68042846b1f2c5e58c6883c30e8c02581e10495010e021804b197d089e569812d9b8a2b5a087caf1165a2baa021c0430e061c042f683a300960d24088810f05e60fec13780c901d604b411383bb06ce11f411a8d8925ea49d21ddc5810b06450c21683ba86cf012c1d185ed00860d2408782f307f609bc075812d044e1c0c38080fd09ce12bc1fb8235a3121f14218867720f5089e2018227046a3634105823b00de114c2488367242212fc2be43fb8bda0e8c07791c30b8e4adc2a09220869317b41d183491a7603bc8e181bf0b8e488408d854117490d262f683a300960d240e5915480b302e402c4349808617b41d1804b037e06d449180eb069213648c443f79b12445493a434983660eec1a48d8d0922160c273434983660eec0da8701003a160c27384c50d29089e10082f7080649aa021c5ed0746012c113808d022206fc64f8d3b0692007402143498bda0e8c11381bf124603ac088804b011a421c222820b0b0601ba113c5ed0746089c0e58922844f17b41d1804b01c203ac09683491b1a089c27584bf2286046c16c913e844f363424891f100de0b6c11343bba3e24b3403743638f962bda113c3730496114c1b1822686e7023c04582d9049631742294365a3e248b4037434982360a5e1008221049109be0e5826e8523006c08d426f874609862f6892284b70df41728e94849b313c18681f70e7e30243518cf31a5e310418783e911d6212c2cb893684671fcc29f869c83ff15942b7869a83db1bf42f291b88337195482c419793a616ca0c9c5a500c905e65538de31501057e0258701193d05460c98191069d0516320889a81f72b444e18ae681832f5c56640b98172019433980c1028a03ec33980c1017205e40a880a315121ed486f889d01e6057c36a417981f619cc59e80c082cb1acc83c415181f603045fe836481f7030433980fb028b023c3c8815104de205207dc0c101f619cc079814501722b2c54d8133198626ec21a81c3155a1ed417390df24b6057c0988297150e25cc1bc893f15c1051669e861b026504c614d82a108b103ee0608673052205943838197049a1ed486f80f3033607b43b7880f01f605140af87cb17fe1dbc4c48dcb1f46260445e8b1f16ba260c6048bdb22c6063c38387ff0bea307c72988cf0262305c99b415f8ce6496c0e18178828b005c0098015224a249c47380330b120b9c3e589831312260460488d511d62d7458f88bd1f8e233c21f86ab0d5a227c5958c1700ee104c0a240fb818202e412681ed101e19cc0b2829101e61ed486f89a10386057c3e68981188a2c7c4cc80fa82bf0dd47f18e8081f7030405c824d0f6a19cc0b280fb01e6268492d819703361ecc0af86271bba1fa45868a7f0e662b1c10886e482bf030405c824d0f6a19cc0b280fb052203cc4d0925b0386066c54982e721be034c7c6861f24fa1a5c80b815f0b0a1394119897f042a07fa0f6c197033619cc05c8165052203cc40d81ed081e3d0c4d08013002a449449388e70066162417387cb1306260460488eb163e233c35586ad165604244499114833719cc05c8165052203cc12687b5032e2a944e48a0514724a5454787cb130626244c08bdb18122d7458f88bd2356063c21a81c303da496c3b78279200a39f4729819b019e344c68082eb1655093605c867302ca0a440cb8707102a206459389bb0ede103c7a182610b1246ac0098015224a1f2c49388e700660b9c4c189891302363c60488d516ba2c7c45e86ab0d5a3f1c467843f113e305c5958077028b051412d83ba832f19cc0b28ccb01722b3c2248ab1153e4b3c40c881b0f6a1dbc3c990df09da063c0e1925b032e066e1ba846e832f09e43e5898916ba39f48028981117a2c7c4c18c5517b60b9c2c48a2513d2))) (q (q (ReplayFast.packedGroup 6 0x1ecc3db8f24878b19e400441ef878a0b0c0f7830386060212694c5e51a513b1671285690e5505060a08f8c9d87177c29b4eaba0461fa2752c7791fce1e7a74eca711536041c3244e9985ea0f5a74ac7b90e5615a43974e899f160f4a73fc0ed03161712481c2df150d239e173890287970e7c1e5419ba252066c47343cb8bc217bc6418bf50cae10243f883ca9a372b8455c8a6d15be2a5c25c8e75020e346a26cca6707f22a8c6c5866315862e5464189630806195426c4e5f957a2b046e28ab89c7b2af471e8ae09c773d2c8304e339caa1fd24e3ca63138e29ba708ca9b15d2271e16f89c6879f0f4c1e7817f00dd38262f08d0d0b8a3d64701c0e7010937d616f9140949f034c52780849bdf37149408c689bbf1b3c60d4bf78b1641542d78a1301aa033487545a18b422fda6ecc26d23e9370e3c68417100935763558efe9a9710d469dc433001134ae73f8aae9607167c2ce80850f72247e250891e894f129c58180849a1b46bc90341a7834e1a52665c4a300dd330e07886530b8932c63de9094995b26244c08dcb179e1e8439dc73b15e9328e89189d8994341543158d4a98bb06d48aa4c598f6e0cba214c429001130ae0358069080203ac921876c984b01bc16d90c297fb29dc1bd8aa097af168c2d0808497972a6c1bd8a7089b339543f88766810f070c8c18456810b02140434089872e3aa48f884d8810f02240438008979301341244bb38a8617225d5c5330e5105560aa86229023072c2f68810974b2b443158adc970f2b343158ad896eb3e045e48b0e96bf2fb422b4b3d95ee2ecc57c49f588ae116c43d89f49677177c7ae4b238cc2491258cc62f0fdd291e2c5915c8c930c645d589b882bf0e740af433d8c920cf2519c0370072345c50042b790060adc40349e39142208c0a5872492ff1c0463b497b8b2230024b1c7c112c326ec5938949801219dc85949479d9629e2499ce9118260ff632b83fd0fed0ca63318328925b418455049278f6a328c11280ef247e46ba47dc6b30eaa1fcc37185411941239e3fb865710a922ee2a185c090931224533455f87120cc2276cac515962a4c743877712c10fe61fc87f709da157c36ac64700c913b61fc87f50fee151417a801909da21540378feb01763fb22afc3f90fea1fdc2a282f518560a5403784ed8312279a237ca991fe22a5a1e5c4090fe90d8655c873515750d5e0808822826731fc3c585590df102462189076807b3164699403388de3a4200bc6050a461fa200ac8bd163e2d3c08387af05d60ba483685d88027083c1b0400984261b5400b80150026249c01e88e70066450c7558133242a02e40488a47224a164400f80091efa0d5c1bc87d1130626244c08c5511d62d7458f88bd0d561ab41e5824b03ea258c27690e5020e35ec12d85d920be199483644ed8bda32fa1e5c133242a005c00a801300123df41ab80b9148e164410986d522863aac048912506f21f444c188eb07961a8449943cb826648540048f7d04261b548a18eab012244941bc80150026005c00f87d113060d5c05c8a470b2223ac10986d506f21f444c088bd163e26245ae8591002e00540098927007a239c0198eab0d56092c4b1870104920e8c872810711f5092e5d0859119ea12e469986651281002600a8013002e007c05c8a470b22450c7558091224a084c36a8927007a239c019830713c60e5c27687cb131226045ae88bd04960b3c1e5824917420024380896319ea12e469986651282149635590b6801313b410986d5002a004c00b801f0f9626246e589831812313c49388e712663f4c38289491bfe30c43f587a9098e14940bb862b051200221e5c2130daa1f2c4c18c4f002a005c00981f5041e30c4499424b8026005c00a89e309da084c36a87cb1306313c1cb803d1d562c8c1219097126504ce10986d5002e0054009813312f6007c3e58db91302198c1e5892c82671ffc00a801700261f9494282130daa1f2c4c08bcf1176092c825813284971c0410986d50f9626045e789891b96260c62a8015002e004c2af8d590cc624b47e7897f04960b3c00f877318f104ce45d82130daa212452386631b7204ca424c70104261b543e589891b96260c62a8c09098e1ffc00b80150026249c4738fcf12fe092c16782db003e1e6c3bb843f0f4e21243d0857900de1d34488816916610f2e00b80150026278c4ed8145128e333c1e5897e92fb2c7482948bb92c6084c36a8017002a004c3e5898913022d745e788bd0266412c25c892711ce00cc3bb8db9166a4014402866d1282103c95d897c8497005c00a8013007a3aac125824706ea0e5c1c583a303ea3df489290e505be367a237cb3b08dd1f66170859102960404065905b10b222ea109c2130fb21f043ed86ff1706005c00a801312664bdc05c8a470b223df401e91431d56258c25c8cbf074a02448728de7224a20b44bf8921091242323ecc21318de084c3ec8c3692c326e43318ef88fb300540098017007a1f0c30987d91706258a3ecd215002a004c00b801f0fb21a6c496844b0ce64a123ecc0150026005c00f897f00ca162451942139632084c3ec8015002e004c2f0897f0b1217ac4b185ef21ca007c49388e70066450c75580b9148e27cc89284b9105a24844928bdb16ba39d42af89db09da18ac82a8a131ade033423f89608427084c58cd215002a) (ReplayFast.packedGroup 6 0x2be432f866d0cd6034c71a88cf13262f3c58a8a9d05e60e0c3eb45a384362a74220c20f2531033e2c487cf130626244c08bdb1812372c45e8c1f019e2acc57d8311087e3f1c4678b31127624442d185310cde067c2ec853d0881168e7ce8fb7097a11063788440819f1f3c4c0858916aa260c5ed88bd13122d746e580390eee2f546dc8fa3019e1e7c0d082b31c6a215c48788990af212a425c8f11043916864f085a08083060405c875503de3c740b487330082278450e85a194a22bcc57a8acb15e22ab468487eb0fd20f8c3198d130f9a26045e78dc30c363b947268e34869b056404240418eaa02e40c081ef0bea3c740b48733008203965668aa5159e2b444e88a410f9a1ddc4c1907f18121fa47e392568083060405c875503de3c740b487330082272451c8aaf15622acc3e68777130626244c08c511812372c5ae8bcf0fd610fc3d086f9100a0a147f9906680831ccc3aa8f1d02d217d405c81ef03020d3402c875909561d5c2d080e515f21f344c18c090fd6378c1ed80411519039639987550bea02e40f781810b423c740b4834d00b21d6425587570eee168c40289a7134a311460487cd0fd6378c1ed8a8900830bcc1c186df11720cc402080e51df24caa2d1c18101721ccc3aa85f503de16843bb8f1d02d20d3402c875909561d5c2d1861113262f3c401865f01a6028c54482f3070647c43ebc8b91de20cc2308ca5513ca28840b4843f1f8e3b942c48bae8b47105c3bb87cd13062624628907f18122d7404d843f1f8e1be465290668b432bec5128a5915ee07943e6907f130626244c08c5117b6372c5ae8bcf0a621be44028ff5083238d459f84b920050d362d085a315f62a7c8ee82e70699168e2d18a2915f20c444f68aa10f9a0b9c4c18989069a30245ae84130822233c71a8779206241fa2d1c5a3153a0b9c20a834c8b471ddc3e68983131226046568c5118122d745e780991fe610fc7e386f9100a2c544e290668b43272451c8aaf15622acc3e68777130626244c08c51195a30245ae8bcf1fe61fac21f86f90c2220121a6c34d119226343e68d9d15f1140e101934e867b166c28a849b067906063ac84ab030200642d18e0900c9060678e818100ca03c42be41818302166c03241819e3a01946a6857d1e3a06043ac84ab24de1d5c07b8f970bc2486a0f7c5030cea19c478e815b0eb212ac00485a10a2a1d5c8ec81ee8b43168496586228ed7189c6df46d58e6644022d0cd7d24262dea281cf1d02b61d5c28191d91bb1140e78e815b0b420c0c3ac8a4f0a06021470c81890b461f5a281ca4f25a6144c312817f02c601bc28180848c3716245aa430386020c0a309c1cb0bda1a522d3c2dd0c262a1c65e84030b4e0cba309c2e105be2ab454d860f884a0fcc71c84c50fe9169e2018c830fea0624609829f0eb61daa15dc7c506d60aec77f45418f561fa42d386c8898b151422b8455030a0a6c03743a7990615143fa434b895e125c23d400d8bde3bd4006806515ae3dfc57a834b1596162c5c18abd20a6198c856892117b6390c31386ff1c790d2e7bf800d00ca2b5c5658af317062af408e8af50c56294450e89e10972198c2b689ad01b6248203fc66322d60c6200fc6970d3a19dc2c2400d9daa2bf4006834b08fa2e0c55e801f15ae020c585873315c21d8c610807e803f007c543800d1b6e2bd41a58edf15360b7c5c18591098a1a8437f8ae087430e9c1d044c5957a1ecc600876f1ba21bfc481400d9b6e2bd41a58edf1536007c54382df17062af4768800d15d2374456b85910c1d129e25c83c18b220ca635483288743072c309861b07810d2e2f483a10b82281c1a585e90dfe45e43d9918f24161b8a1d0c3a90bd21ed46d7834a803f17a45c180ef094e0e842e387bd0b3a1b5400f43a19706129c1d085e921b203bc1d085e91be6427436a820b010a11cc24b8e7f00dd129e2f4801900360be42cf84c51bda45441078541094d0e567d089a686970e541a549039f763ee21cacdb715ea0e9c57086a117062af42f487df1da20e546778dd123ce2a6c56b890312f50d2e1a589271d910d2e5798db715ea2b843508b83157a17a45438f9905be3b543da84b90396270c56b86630b22456c475892112a217741a58dee9387322431e911f24de270a03fc08300fe431a7dcc07f218e1ca27ccd05115353dfe1d3919e9c6f10042294c8980ca191c3b191ff074a0194580c5e10fc5191e32380648dab0e7c58046479c6e191c71c444b8daa019467787f70bd2474c644844a9ed31bfc7b443d587aa29da7beca6b14ce2d4c5364f778f221e4c0044909950e24245414f698d6e48ba7adc4f7239d060e2f081830fbd3d3e25c909919e93d0e3f98f418caa2fb279ec59115293cde2c88adc9c2f385c56844e9951e13a45524f359e9e2a0a78dc43508b12f865518be1154938be55982e115191b3632a86cc921329f47f88a7e8aab155412c88a5121201f43348e2e879f151470c83ce9dff1f1466089bb1dfd3c563e28431198226ec40b8677057e0022789c1cb0bda1a72788c6ad11d6076437b4849909229a26c8c39d1b213c0e2b48e249c67102c7194eff8cee002277cc5150109221e4438600974f1bfc5d34ccd85ee0be40424409999a10242058c131dfd03ae0758ef89dff2fd43f94ef9870e0cc2778c0e501090f1633b83c49dbb)) (q (ReplayFast.packedGroup 6 0x1bc6553859115561dc44e48a3906f61f444c18989130234fc5ae88bd05d62cb4802883d0cca2c4a370cccf15522e243e08b711d8e29940c18565081e2a948b688c715462e5c53d46df878a352c68746c1988228ea337c6272251194e2c586030c021c9c0a6807909f918ee218838b08a918467748b088bb718d406a8cec8ba71f3c4c18c090c663d245f845ab82064dba06dcbdb01b641522d1c2e501a20c822d0c7ab0f5e16aa2cfcde320423702292c771090d081e686820701c5071e2f185c5038e038a28ecb290bee1fa2281c915132616c43f78ace89db03dc3df44e5821625021d6c773075912ae3508ea483cf02e40f343638172368a0d7c1b1035d056607b815885ff322402c4245803a3da20aac2f702a903ae17980ea838f16747ac40f78b3a071a074c2fd01ed0216074808482af055c042415d82ba021206fc0df0109038e071808481c30384042416382c6021205ec0bd010903160628084838f167c04240bb8176021207bc2ff0109029605280848037006c07b40f9803603e20b3c01b02cd006600c8166822b006408a411b8032046a020c97515d100f61018243048a1c0402640158eaa01fc57b81c714ea010456d859115e629644f48f1d06c626045e785cf15f622f42558a9f06f635ec083803d0cbe1994560801509ca194c274cb03167500563b7877b1036103c00a44e5839226246e5898317b61ccc3cf85730d32189c70c81892486289a255c75515e6010456d807f06c626045e785cf15f61644255800f0bad12ae3aa807f15ee1f2c3aa81c714ea0404082804115b62e842c88af314b228944f48733130626244c088e91b962d745e785cf15f613943cf900509d22c3c41186ad19261bcc2e984aa89d30a9477f44ab9062244c25544e58ede25ba255c5790a3a149c30041c78eaa010456d807f15ee2bcc78e8757038e12ac2f68ac109ca2a7c34d833d15f5139657987cb158212e42c88a59144a27a44c4898116ba22f4292824a895703f440891fd031207ba0e3c75515ee071c2f185ed159e382c560433d9a7a3bfa0e3cf1d038e1d545798af700822b6c19e84ab159e0e8c3e58981179e22f42e78f2315f6197c8c486970b0238646a58456895703b43298ca6867b164457b8ac1163a34ca134c04b16090396332810b1e4501fe0208f1d0eae1d5439986b301ca09a44b1807f15b62b3c57d81e50cc641844d38ba31f6e2e0c560407f8dfe2bf45c18b4d00fe031e2768ad080ff12ac37f807f081e137c1d281c908ae0f6c8ec87eb133222dc5d184e903b610543318a9480ff12ac063807f067912ae26f8add0c5612aa03fc4e514ce01fc53544e581ae377c54a8ab70eee231c16f8377169e12e42b9882111890cf619e8a8c89572a345508ac314ee27dc25c8915117a20b21aed145159d09a61ae826888870e946d7435d8dfe2c0c694435b801a29c21abc0c920a90cf65408f4b09ca29fa17cc62b1aed09a678e87570ca617840f7c1c92019076e9b685d719ea041c53341a59a7a110c4a441598ca638220aac20903e505063e08ec7102e1e4c1e240e79406288c04240c7818e2bd2072cedd174d033e5798afb15b61a6c56040c79d3a2b5a051cafb03ca317a020c755017207bc3ac8f1d0e6612ac0c080410b363f3c6a6833d24de028c06380e500120a940678a8915ee288457c89e514aa2abc55f8a731bc61ddc25c899913262e8c6cb8bcf205e401437c8c93166a2dd40ed8356819f1d6425580410b3649bc072800903021d5478e81ef067a3f3c6a680a3009a016405c8733019e02140ac80e717e61724809865f0d121b840d283db02823cfc1ba84448283211c6dc8afa819f1d6425580410b3649bc07280091e3a06047e78d4d00b2050478e8759095601042cd926f019e039400486b30a05050602682d923f503962558140819f1c840aa8268818f1d640f78041067a166c0c08059095602e478e87570d662f0407886e1018e021417b88b90bb60cd43e3817d06b61c6431140c781e2166c05c815905f2280c89d80c706ba1f1a051c59b0e662bcc5788aad0f96260c6048de30fd62a1c1ed81c90d8206942ed80848083060402c875503de3c7439986b30082028c5798af1155a033c5ab8a86819f0dd44498a9b06f630ac53840a380820dd40c080590eaa07bc78e86b3019e028c5448c2b11261c8c069c04d193d033e020818100b21d540f78f1d0eb21d5c35984ab0bea1ccc06980cf17fe2832069c37501722acc57d87cb130630246f18a8d041e4b6c43b86e716fa4bcc99540cf86ea05a4399877719c2034c52c8ab1159e4be43e58baf1b72260c4c48981019e19b45ed8dcb179e22f4486879f0f4220147fa8b15167e0b3c20781c9106218ec71b89131ace4a7c545857901a221cc69940d38eee05a439987eb01a6272451c8aa50f9610fc4c489811b72372c5e7879f0f422da440240d38e661fa43bb8fc701a6149c71140d38eee05a43998cb301a6019e0338fa281a72cc43e580cf931226046e58bcf0f3e3fd44018a1b100901060c080b90eaa07bc2fa8f1d02d21ccc02080390b42039439987551e3a05a405c81ef0302010401c85a100b21d6425585f50eae16240678af715f2279452a8aaf01461ddc54491f10b46034c40189a7134a26a45d18c091b963edc21f8fc7166224443cf8baf0af1034e52a89e50172) (ReplayFast.packedGroup 6 0x12c606e80051ac9047e258846720ba047c26845f189fa18022f7c77d0cce31422afc2f30abd0d9e3dd8367199916e635b86c68a071eec666849b0dd113663bd8d82899b01bc8d786930a761702062c7c1018a30da237c16706050dc625790f684c72a543158a9283e71ee40f980f6845b487c8fb8d3a818b03142188d25045a003c3ff85e10a6e17ac2f7826315722a5c53684b905ce20b449089631a7d098e2f785eb0bc21ffc29b822d001e098c350837108de0b9c475822d001e02e42f085ef0bd61ffc29b826306e211bc17381db0cbe1a84062840f0f82230447c895123822eb468889cd156a2adc5338665020e257c5a7886321220d5453e837517ce12ec26c8b13019a1462237c6a115262a4453184890972176423788f912a213342688cf1023e1e746ab446f89121a846278bdb11d638342378d6f22c619bc54f43718d4217842f58921124a313c47e8b5d06e22a4c5488389891212e467884cd0f3a1b221b8c921045a003c3ff85e10a6e49b2131ca9b1cd21a84173908e845b10ac062414186e22b22062c7ff0bc214dc2f585ef0f8202e40a0822d102e3b1c3b792350cbe0f1433b8681058a098c0ed8ec1124230241c483f905ea4b141ec83d102fa059c00c83db018a1efc34f85b91576253c55e43898ffe14dc763865f03b624945ae892117b62194760838925d24b9c4e391d10fee347468d83db091235b454843898ffe14dc0ed892117b6219476080b9140638444e38d050c56282c56a8e05156d098e17d826320ed08b60a087ff0bc214dc2f585ef0172003c2f88835045a0e244f9850313fa2a1495389c1146229fc53085ff14f9140e4f987e505c20f844298abb156a299c35487370c56035c6c7850290a727cc25c90f710a618ac5a689c293e72a0455b82e11409214e564887914fd17fe4f989508713003c3ff85370172458c42985ff071249844ee4a05a4c22b52429d163001e1ffc29b87c101720dd470a8ee9142e346c69f8d8f124225444c981db254e197c1f0881b0fde1dbc7eb8c010c562ada2ffcab714fa2ad45ef8a66845b20d42f8800f02821ffc2f085370bd617bc3e080b9045a0e247ee81db0cbe206c3b789dd0d521cdc42989511cea273451e8ab5156e299c548862b12de0b9c2ff8ba707c62d2c68d49dd957629bc5e68a9890a722d45ed86a90e6e25d438982e705da094c54a8a9114c628d44e28a930c562fda1c4c921124a2d741c48e75203625d21c4c92516ba24846048bdb143229344ee8ad515762b24537862b09723c445fb83e30e9a1fba116c5e10bde28dc58b838905e63064116805e906b003c0a087ff0bc214dc2f5883525ce2bb4560895112ae25d425c886505c20b9c2ec8a8b19ee2a7a41ac1410ffe178429b85eb0bde214c763865f078a1a0434482bf0fee0f6c41a81db1d8224846419163140623ac3548e1294072a14354909e8be317ac55e85e11596050457486a910a63b1c3b785f093e718ac5ed8c0912ea0bb45fb83e30e861fba4e1cadf142e36ca4d6ca6b01ae2b124c6cdc720c125be2c88665020a175a4a4c13f20850ad637b82b50de525061e290c092771f2c4c08bcf100e06747284927868a23aa488c6311d1d24368d79018918b162c2448a1e857b0af400448b998761f4a06dc62b01b50d261748348814319b40504877885a10bc0044873878a206a0d6c873035a0062439d033035a059a41ec7b5220d20963d98ee29043070c78d47d79a2612fc0fc86d08e4f31fc3c58e3e8e4339640de47198f96302c52546ef86f20b7c26a46e185be0de41f48e63181918663508c4f181223ac618830f0fd515b636290e684bf2c0c8d241a58bc21f6a08ac1b30229065e3358c26801f2e0c5568197001e18645478aa309721b845528065154e162c0cb8a65009a20b449086ff048a0e948988c55088a29ec0fa8df4801f2a8c25c86e1154a019455381a50ada3edc0078ab2834b1b840328aa7124a2e8c5ae89a704be06942e78ab2834b1f0c0d281408dc30e940cb86ff16011b7e4498ebb11721b1e35a8084832f1b1c0cb83a51bcd1b1e9568ab1032e1af60c185f98ca217843da86c68b87315c1cd91e6832f065c54786df00ca2a9c0f58ab3154a170c554419780ca2a9c36f8ab30d7a2aa45528a65032e4ab43778ab0832f0ce42c586a11472281453d91630dc2035c4308d8f0f6218b44d38915116637d40cb830501fe17e475f46ef93b62aa4552858b0d420e6c20191e71ad6315c2f584d88dc329ec8b190c48d7b019436f86bd15491b7e5c18065154e1b7c55889db08a11b7e552858b155245343158be08d7b2a9c5548ab31cde170e55186630d4216e43bb8aac86a31eb437783508b4307dc2d08dfc88a302e45538aab155a1af4219859108a22abc763865f1dee170a228c6bd0866022c04786e10dbe2a3c78a87c5104a41d43788f3f0d0a1fdc2288bbf13e51bc60e5838d08b51b7e370865f0d7a02e45568ccf08661bc453282d90dbd1bc6553859115522aac3b886a30de212f46fb46e1999e1af405c8aa70b222ab42198cc110362a3c15f86df14ca4bb41bd86f10fa236044e546df8396374a35ecccf15522aac55687351dfe0f1454786df0ee21b845578aab155a1dc42a48ccf15521cd405c8aa70b221bc453287190bda178c35e47198396333c55491890d2e1604313865117c1)))) (q (q (ReplayFast.packedGroup 6 0x2b5450c92b91bc61fb47e2852f1f0e2dc4386884b17ee416c6138abb11d61f3c0ea89891302209c47e88bd023d03ce62a83e105c230241df874317262ed405c820711aa03cc5748ad51432378c3f68fc50a5e3e1c4258353984e26d447540f3854a023c62a83e105c230241df8743176a02e41038d3d0f2603cc593865f0f661ed43f683530c562ef454a49f58396178c90185c7026226421a9c0b911aa30241f082e11bc61fb439986270e5a389481e835315961d14563474386ea0df43f68743078a10cc16c845b039629bc69e935e8e87189c1bc80b9060e33049af8a952032433c740470d8c4e2dc480c8a6e877f30241f087e5060e0eac4a7870d06ea0de41be8a9b14e210c40e586f113ea115c79f82db077e10341e2800910e61d060c585650d311c3605c83e11812253c56b8a1d13c231545c9820718120f846f187ed0c621d04297820711aa0f84170870d184e23aa386c6b10e861c32588ca2113ca2c42116c22d102d30ce05c8c0b98162b62610c40f086637041e2824f226e2052386c8d51e021c346104c278bfa165c0e88f528e5b1cb4394824f0f6636b41db4c219db60ef2605c59112e92d5e85f88ea93f703144fd4a37a0d61d3457049b58516483c5ff40c78d8e031c60483e1018a2b748678ad08d8f1b1c06380b9136927ee36380c7136b2b9c604925d15e91b1e51b86c70bc20192363ca37018e30241f080c515ba433c2f08ad083d3093c0f48deb076d031e62a8c0907c20b8406385e10d8e0c7c06489b50f6a40aa4dacc11018e178461b80c70bc231541f082e10d8e0c7c064901320a21ffc46a8c090fca1ecc3da85c50b8e45f431384150fde37043998a17049e2d5a363c0c720a217843ff88d518120f843f2830706ea1f8c3ef87b30d8e45f420a83771b820d6c12789fb1bc64ae431387330e5e1cac41e91ff1e051b1e2f08375234119ee03b814e818f01941038c550cf6031c5628ad3136a29ac3638b4d152926d64ea8ac5200e2a5426f8b5b15ad031e33d89b5158e1ffc60886ff0f862bf406349b598120f84867467b85c21a8426f88ea840f302c064820714aa26d45209051146a29444da8a41040e295462a8c0907c2378c3f6894f0e661d143138a4d14921acc33d8b9303ea1bfc3724c1d818a297233dc377145a17a433d8c198f6a1712605c9b51482081c52a8c5518120f84170831f06460dd40fa8a5120a228d41bb8a2d0bd236dc52e8dc51492378c37f8daf0e661ecc372420780a6013c039807500a201c410391571812378c4f8c74514a120de51e85bf906e3dca193c0c9064607d471586eb0d6616fa103cc0907c20c9c3f686271bc61ccc4da8a41148a166c3e489f106fa28b402c85e311363534103901293e326d45208327148a3f3c51e8311012a01d4039807100a6013c04d805113e21a7c359883909721e0463343278b2230246f182e111d61a7c4da8a410e663dec313832713e326d4520835308fa12843e6898911fa3d7a193c37d145a25fc51e8327203126d66048ddd0b4a18ac52289b500ca29524dac58905c20f843158c091bc61ccc3e48a4518aa2f6c47589b501a20c8c0fa86c31492016478686ea936b0b844758c091bc601cc038804f11aa26d444188a3029e3d947a949b585c223ac4f889b521612ffe361903897ef12842ef85c70b961ee431390ef0dd111962328f3297e714b429587ee97e318c46064be18926290c2e34bdf8c7a01925e2d245076d2f063e58bc50f512efe3538bad85da363a5acc7bb05ba2d625d3cf3120792e5e07185c6853b0a740c3806e9713412453690d1152d04b68248663025a2b6a5bec6030e8a1fa44c98bcf1332387c4018807056e1df40cc8b0f120a2df428f848309f92df667385b501523d1a17cc35b15962b5c17c8a9a96f730cc60d4b7195aa18ac5644b698b06127c2774b579d8a1cba58bc6b31b761d5434786e31c4a127c24a808f1a6e145a585c3030f7d134607784d0960b0f847d6455f8192157a527c47d0d7e124456187b31842240a36cc47d0d7e2b0c1358c210db1263601984908a2f1cac39785690a2d10e64c687a6886f0f4421c843700111af6047808b0cfd13363158de913262f3c0164491892226646cb8aef15ea39d45c18ac28923124456885e10d7a2c143da8cc30f6e293c6448f371706022493c806d0cbe1332582c6bd092227cc56846bd949e1af43b1849115a217845468aef18de47fc8288aa105be2b9c35189631e6e30043818ac28d7b124435e8ad0949f12445688a3b8bc228de37f8c6e820b04140808b108923124457d8aef15ea258c6678ae70e6a2e0c8b68ac289232bbc57a87370b4a1fa43158490944f3e7475e8920944b02141984a0b81ae355a502c915117a26e2501cad70ee62b524e1cabd13862b5a4fec0fd18e927ce2f08c56938f1dc455d49c38b223d3a4b1cdd112c6031457a49639ba21dc40628aee92bf2bcc3b88aec90a7459c57a4205840a021241aca9b1b622a62363c3e11c01087e047821f1f5d1a063b990688ab70f9c7e189ae808b1a0456b80b915ea2af40068af114a228742f186c701fa32fc02287cb1312260447e8bcf10060adc403855b033a4a042bd46c7957a39445784681801a2bc46a18abc8cdf1ef42e045ff90ee002496682231d3513461b38211183a171c198849b19990d9e1998367066d) (q (ReplayFast.packedGroup 6 0x1bc8d78c4683d30c2c3e741d5970607a41038afb03aa1bfc25b8ad115862bf45a68a7715420e9470a8edd00ca2a3425c8add01ae20b45a19054840f1bfc47d849083d3075407d8ae715a22b0c29b80650d422b7457a849103ce2bec019819b1c5e492c600879d16a5079e3158db482b31b8c37284a3040608340ac806e83ab07542f08ac303ce1f7c3ed839f0dfe2a3457386a11e6e12e40f441e783aa12440f385e115861ecc3da87c3074a2a8479b87e309721bfc57386a1040e2a3416f8c0110c61dbc43287290e5620b47dd8a770b8246bc149828f2185081e57386a115ea2b0c25c81d51e6e1f0c55087b503ce17845ca8afb0e8a084c52782e70b822acc1fa91ae83cf2b0c0ea8f37040e2a342f081e718b62a820f3c1e70d4212e435f87330bc2084c1738ab3131a0fd42dd876d0a8620f462b42139b1e41cc431894308fa2194365882d03ea29dc0778df30f7a171a103c1e70d4212e439985e103d21f7c3e18aa105be41cc431847d10ca20f441691af1c3229dc14d90c283d30ea41c98a7713a62a820eac1d503cf28ec57341d5a23e166c31e85e10d7e32247dd926f25123e3410986d90e6640d40f3418b85b601ba0a7c351105904862f18274823f30246f183e10fda14bc0a7811f004e02d410382e1143a04840c585a5149626d494d88ea831702d456b8a1d13f60eac6048de307c21fb4297811f05161ccc013820711aa31541708acb126e178c0b78f5303a2062c5708059064e404a0c5c28b004e23546048d2f0d861c9447588a50b2a164c415414f823e009c05a89fb040e315460483e105c22bc450e8a711bc61fb4090837d1e563a2c14588808243047c6048de305160f843f6852f004e081c31881d51095047e62a82e107c20c8c0128e2d016a27ec10388d518122bc450e8de30fda0df42978175023e285c5708a370e0e20bc7398d1310da229425885a901a22d5a08fc0b507c2315471689fb15e20df4538837915360b841918c09023e1fb43138a1d15ea0324012837511aa048456581cb0b5203444758261157a4a0435686ab19f24454411866d1dad04867fb87b90f6a1ef407b820303d249c205ac11f13f6081c46a8c5518120f843f282e1060e0eac6f187ed129e3f14399852f0e8a02d42d2814f0c62062c7168323004a2cc44178e7310da2294258837d0242288457c922315c61acc4bf8abf0b220ed47c086488317053c46a8c0907c2253c7e287ed1bc614bc1038631004e39cc452818b0bfa225c1708bff11d5053e14c814e848f1acc715414f87560c1c3f28c0913f6378c399874507c21fb405a85a50a5e3f141038c5505c2279456c922315c61acc02c86e503ea0c8c0ba8936816b302410389fb0592279408f8acd119e227c43f8a4b15f2091c1f087ed1bc6235462a82e1016a0c8c2d480d1029e23ac15c83b88593091c14ccc091bc61d147e283e1129e1fb446a82c9016a05bc7a9818b03a239e445140b5804e30246f1874507c21fb42978fc5129e081c46a82e1105e39cc4da8885112e229447581fd031602d40e89194829f302452583e10fda378c46a82e10b520344475814f03320a62164cc0907c2047c3f68de30a5e3f144a7820711aa31541708e2d06460df40128175105e39cc425888510da229425885a901a223ac14c82b9145242c215cc41708323d9465b42999b824aa433d8f64848f30241f089fb0fda378c2978fc5129e081c46a8c5505c217d48678631170e2744506882f1ce6212c43688a503aa38b4191837d0961075660483e10fda18c46f1852f040e2354170835283170f8417083b91ea60abc25a411f93f603cc05c8ad911aa30241f087e505c20eac08f859118662bac475869f0d422b8c19e8a9d06ee29cc0c5840f086622746e083c50f22093c61087310e661d5c3f78627202d062e1ba83070396116c22b9249053210340c582d9078a21cc34c86970f2217b42c2411f85c227ec07980b9181603cc4fd8aeb067a31545c980b913f603cc56c859105c223ac0ea8a9d15d62bc44f28a21040e23a446a8c0907c2357408f87ef05161d2c4f18edb07722c8c301411f81e627ec05c8ad90b220b8447586a115c61a7c62a83e1063e03245c981f518120eac3138b8717ee047c04784330f262c9c3da85c913ea38944c8804d132e1cc416486db0572091a08fc9fb01e60f8460480b915b2164417088eb0d422b8c62a8b9303ea0c7c0648b8717ee2afc25c8af10c4e35740ea8a9d13ca288410388d5078a1c3480c87b514e6172482d810708fa208c47b881f0aea09f45e240f38172081c47488d518aa30241f082e1077e1d0c5da8b93063e032407983c5023e330438687b30f6a18dc50e8ad7153635742c888eb03aa1a8457083bd0f22206c2078c211b824aa4399827d16323b6a1decad70b2228740fa8009038624e43f7873305161ba44f18e250e5e093c1db83bd248a3b6c33084f30c0124e6313862b0d321a5c56585df1fca1722386c22d13761e44004463798aa0b845da8c091f8a081c1f087ed1bc614bc7c3805b12722e4c05c870d0c6e2a544da8c348e1b0f8462a8c091f8a1fb47c388d505c22ed46f1852f040e20bc436831f1ce6229486784b120b6212c5c987cf13022c7c5198c2711d607547bc411f81e60f1462a83e105c230241df8743063e03245c981f5176a02e410388d515d2) (ReplayFast.packedGroup 6 0x1d3c94441818c8e0564032911f0f662e0c481415980ca1ecc0c0867302b105765728ac11006366467841279b2e2e8c8c08cf114d900de3e18037153e191c3e187c103aa2a543318127006e2a7c54d8777060a269c5d18d9702ba2a4425c8cf11f6e20d454b8cc9152505763e187c103aa2a543318f3d024e00dc54f85eb02ba102437e9163162e2ea454c415d8f861f040ea8a950cc6049c0078305134a3cf454b86a1128e1f0c01b8a9f0336170a093c7c3006e2a7c1fe87c3006e2a7c09386271c71049e01a87c3006e2a7c1fc8a7907562a6c4e287c103aa191c54a8f3d024e198c2e789a5116a057454c8ba909f20b94171882711463a4454d87770e66121c5bf861682bb1f0c01b8a9f0eb63a42093ca951e7a198c44385ce806f1f0c54d80370fca1f0c3e081d51d2607b454885e1024e29e434d8a950ce63362093c0370f861f040ea87e51d2617843bb87b5024e2a545ef857d0ce60574401865f132a187a0aec7c30fca1f040ea8e93006e07b45488127152a447c251857d17be12e43db87b50f66269c4d28d970d8e20d40078181048e0a748994127806e1f0c3e081d50fca3a4c0f6869b152100de3e1803717062a4201bc7c30f8207540328a950cc62a4c31584df138a12e46bf8fb72102289c4908ba3090a302447489a70c0605ac02786630d361fb43f48d59006d048e01a82f0822b0dbc08a836a81374c8c5574059872e16fa00ec01d235900ee02780350c56162c3a28eab0fd2264c5e788d91ad22df201cc1cb199a1edc1cc803b045a04dc0ff832b007100ee3db89bb052100e63db89bb08ba0af422b4037851a447201ac0351422164401c80370076016451081230bba24945ae86f9018a28a43bb8a1c812f0e542e74095812a469202cc097006b00d451080370076026c5048059222a283204dc039006e00ec3e5898913022d7445e86f70f5634ca02cc035144200e401d8fcf046a285201ac05915fa01942f087db0f86280458083750afa032401c8035006e00ec4fc8d35024e1ebc48c887480b300e401d80591442026c50a86a118d225444ab8c4f10ca30bc506815d089e28420aec059144200ec01c809b142a31a44ab8865006e16442ee81238cc603140ea409b80b21bfc51040598f92016404bca110b222c747ee40958d6e1ad45cb407585d24282039c04f117a3c8c0848bcf0c36201c15b8347202101c6536882d152d019e136826502ba054c285806e80a73d540848a0480a318cc75c404f80a2013c029807100e601d40338a55077a29642978a450622019404a8a3d1f9e12da04ac52f148a019c52a8065223e11f42be80c90bc20e4c038807300a201d40278053012a025c04d84b9099e23e44808c4f10fa048c095810706ea28d43e183bb0fc2455c3508da08727019c52a8a2d072601942978a448727019c52a8c1d0726019c52a85e907520ef452c807100e6014403a804f00a60c443f186ff096d0ef60338a55077a14be528806714aa03145c18a5d0d3628f225bd1571b8a29420b2cf130cae3092033c067106d04a639a907e813316e42e44067825212dc04c809b00ce28e452887cd1312372c3d3876f0eee34e452e406780ce296452884b70132026c3e689831312047c6e58a310f4e1ea43b887330e8a2934524870102c9019e29783db17da2d9c5288067146a0b9c25b809901361f344c1898911aa372c3d48fa30e661dbc3bb877114ba1cb4526452f8132026c3fa87330a5e26246e587a914a116fe380820f065e1eec65c8ccc825304a42df8a3d0bfa29741888a390b2202e40338a3505ce12dc3e6898312ea23ac52686a114921c043858b17146203cc52c45fd80ce1f243ff87c68ad7012c1d181cb102245540da81b3121a0b6c33e4129825210ac03387c90f8d12d638091b8825304a462584b4825304a425ac98b0a5d0c2e1e9815782ae01ba094c067146a23fc25b807500e601c4029804f00a20dcc52c87cf1306302462a812907b60fb43f58a310e660b7c18e81f5061627c48ab430b8f661b943748701061512c63da85e3240603b4686412982520f3e1d1903a8253019c51a84b7012a025c0948a2c86e71edc1f98e91079e1fda033c067096a28c425b8095012e12c451688370fa2262c625812b0192035c5208b030942177c2e3414583960e2c2f687011022012c4918f5702222da4037818703120dcc00485810ad6184a033c4b5146212dc03a807300e2014c027805122ae019c17d8a390fa2260c4c0811f14b2276c41c86a323de16442c48a45028a29022d4ca0717c1019e2d4806714b916a64bc8efe8a5f12dc3e744f3870a1c0436f420b8922082a25bc4b7146a0de41bd8a31145a010c41b406794a21ddc03344b7896228b41be8a31096b12d40338a50896b2944179876f096a1ddc52e44b5886225e443944b1839629443e589891b963e8c3b7877714ba10c479f887289271c0444944919be6080407b420b81de37cc1059202887303a4249866e87eb0bcc2019296877f1f141798d84877b191c522439394a21ddc04c809b08710d4e24985c0864f100c736430b88fa3d7a094c10702510b2643d81ac8573201440181a10cd60ae4587906114890ae68308a1085333fcc16842938fd62e2c2a083e507c62efc0fd428f85e6452213ac11f195d06460938191025509861cb885c8427177c3da8c48840f))) (q (q (ReplayFast.packedGroup 6 0x26c54e8aaf15d62bc43b880b915b22fd432b8ccf1fbe09e45718acd0b1625d4612892114e62b344f2896f0cf506be5758af10ee21aa405c8ad90a8a1ccc4f28bf50cae333c7ef8279052a04c45718acd09be06140e5868508a229cc6608a9d0cf619946c541858172031c30483d1035e11ba0bfc7f70c4e1fd43998ed117622154571816902fe06142b08a890bee10ac865871d169117de35080b915b22b342c58aaf0bf210c40ac85f68bf30b8405c8ad90b16115c35090c5074629ca2fbc943122a3d54361456181722b647688acd0b161fdc42a817f03122ec457187f50e660a3c60186a102b2250c5c581f52481102e0c4840b066113be19588990439014e3d78b8f117a014a275cddb09460222194c4b9065111e612a82530fb50bf602d88f4822b0bf408a4477894213ac277856108f211dc8d245dd81ee17222a9c20125e1152e1ce922c8a4302142e244d181de134476c80f689b7126c18144918f7a124226bc0ef073a083c1b344ad8d661ca2224c3850dbd1116224929887531ee481280f683af083c3808f60825b03b40c6400380060186354877719a2200c4d389a51b2e22d437985531651000e58d8d69136e04b403081a106562264178890b068e1ddc5948487000626646cb8c451a8a1f3419f81d70439000e3f587e902ee09fc29085f7048e000c27d412d8d521ddc1d489a91fb63fcc157812d18f10ea63bb8dcb16ba1e841548d4487431ddc4c489811b962f3c1b6cff30f410d764b18f6681c31ad435b80e086b7023c1c5887717c90d161008260864f05dc1dd429f95d62a141bc8a988537285c3f4429386de0db410a8808848b4d7c5fd41598136363a096cfb312d1031e215837280ff260445e898916ba014e85b85d8806f0dac195400d8cb234845f68efc80172e0c0058ccf13b63ba40ac800d09be00dc3e081d50f861edc029862717ea10143fa8733053e0a6c193864d05be218c42f8be710ca2d740a090c317123df45a080d70b69014e0058ccf13b63ba44b18159001a137c01b87c103aa1f0c3fb87f31c72320c1ed8733001e458c69f84150f6245d44a8883b0cbe22fc97484ad1c023df2005c12d02b2003401b87c103aa002c45f8acf14fe044c00780c726b1002e0968159001a137c01b87c103aa1f0c0058adb15020e945c18ab70972014c12286ff15fa01345358445105a07d44908c551be9014e5408ad31b8a0be2005cb83025a1f040ac800d09be00dc0ea800b151629f44e086630c563edc5d18292801700dc3e081d500162b043158d7714ce2bf437f8e5e80171f040ea8663006e0b7c0968159001a137c3e187b309723edc7f4878909ae248435486ad18aa002c5728aed00fe1bfc3728afd03ea0d72005cbdb183e23a4331862b023e4154509805301b2002c1d4890b110a194a149c92f1332269c30186011a32136a096c7b30f6e3c9414987c1001a2e0c1cd815909be00dc0ea8e5f025a12e47db89211746313c5ed89a706b6003c73083ed03ea0d1479c435b882a4d9c40586a102310d163d987b71e4a05644f38c7d0192415456942938f8200345c1815909be00dc0ea87b70f6622fc55a84b91e4a044c563800f0d424d9a120c363046905764ea854b15a5049e188823480eb1ed48d788bb00dd00361d285e10fc61f040ac85f903aa1bfc09687c103aa17845c085f90fc61bfc72f84b902b200dc006877702322b5c1ad86a10b22041c32489c3068a4242006c7c103aa17845c085f90fc61bfc72f84b902b201d401b87c30f6e200c4d389a5116e2e8c6cb81271812324c37c820b001a072c1d087ab13d609042ee8fc508ba04241a183db03fe26ba03ad03f03ca057201ac03500e901ce01a8072809f013c1494823809e2c4240fc04f13691f86027925681b700d402780da820b00d402781048faf013c3eb44d9806a013c26c47db809e00d47ad47c9806a013c64e45ab809e00d42d54555806a013c2aa44bf809e12fa3cec04f006a2dd221ec035009e10f2125c04f006a092a272c04f006a13923c3c035009e42d226dc04f09b509360278035049907ee02781fa8edb00d40278c168e9f00d40278d008e63013c467472d809e3d1238dc04f17d11c3601a88c28e1700d476746fd809e313236cc04f16b5152e027854a8d8f00d490e40b1809e00d405846c3809e00d45b541ab809e06aa33dc04f006a2d2a2bdc04f006a15ea1d6c04f006a0eb2337c04f006a4912330c035009e3b6a31bc035217d185e01a804f0f0d02060278035010117f602791c68bd3013c8e245c3806a013c7584597806a165a2dfc04f217515f601a8a1a8a5f013c83144cf809e41b225bc04f20cd113e01a8f06881300d47a343fd806a013c7c043bd809e00d477243bb809e24da005c03500150ea601a8828872b00d44114393806a013c77d436b806a209a1b1c03516550d1e01a804f161d0cae01a804f10ad0c4602780351c690bc601a804f10610b2e01a804f109901f601a804f00f90af6027882e853b013c739405b809e016a148c04f1095091e0278b30846b013c68941ff806a207a0f6c035009e39da0cdc035009e337a0c0c04f162505660328bdf0afa447c2f0815924723224339899482b3019488f8bdf0f6a1ecc0ac818106c62e0c7dd418182b22f7c3da926f00ca178488f86470f821edc2a1876d054206043cd871b0596) (ReplayFast.packedGroup 6 0x2a63508c69056a13ba00bc3f9153a260c25c898916ba3c4462a8c09188a298c05c8a95138a29e4453811f151e10ac40d8a9b0ede3f1464990050f5a07fc1b5836306423a2c4418235015218bc00b43f980160fe401980c50bc21f94221917c87f32a4c1e5c03b00650e9660488e9145d0e6e5f684050056141c8d440079fb22b32000c007000205aa00bc92f1332005a1c7c38f0c5e18ac4e88246871f27545628633048d0d8675d80c906c1098e64b879e83a72b1431a863318122754475881f0fd5073e1cf8ad9158a035c5ed85b306fa31542d886350c6622d44ea8cff13122d740e98d9f1bea0c940e787ad04c61f9c23084630de62ca43bb8b71067a2e920e9c39f15b22b1467f898916ba035c5ed85b113aa30242d981d308c21194233830f05be253c1318b71067a37ec56e41d381ae2f6c2d886350c6630241be8c551f8a0a4444a8235071e0c7c82d81d306c50e3e06b837d18aa2f6c2d885b3061e23ac2b69038839f0df406b8d9f04b60c94171836307ce08d20c8cad718aa2b1406b839f15b20df43d783210e8e0f9c745858f0b1a1eac6048bdb13aa1f2c21f898913160e3c123829116ba312c1b581cf0dee1bd4265819109b10e3e56280d706c3137c2d9432d930602d40408a8085fb29ac553837b206d034e1078893227a1b9c666849501a50386070923085f31edc11642d585be417a0f5c07d1159064e1d18984830708347b0416d856e1f2201dc1eb007603140ea85a500160e6c8a58065073e137c0b6899913262e8c5e7866313720c640ed80fd081e32ea0b6c5a500ca0e7c86783db0b4a07ac0c1806509be0e7c062803b0016452c0ea866302da387c5d190550abe076a0c1c5a503260194570803b157203140c181d4832707ac01d839b0b4a03140ea8193073e137c31582f91332387c16a42f9a19e306c1ed8745071e2af216ac7e51aea397a164c0a7069d07ae01d82d503d6158406281d50b4a1f94032839f219a45bc2c5862b01ae146470f89991bba433c00783db05910b5680381eb8ac200ec06281d50b4a1f940328e5f22de0e7c34d82f882db18ac2c580c503aa24bc4cc89a702da1fa201dc2d50bd616943f2806505fa39bc19681eb00750cb6062916e807703141cf862b0b4a075417c803b13321fa43a28a971aee29b201dc62b0b16387c5d181991712198c01d42fd801630fa0ccc029004a16d20b5c2fd091d048e3308122815302a40b5814c82db0a34301816d0e66180429184f1100e200c15b81990ede1c242ab84ad10710ca61ed805883071a6c1cf40d587ca0ef2041c5c101ee1fdc19681871c4100ce0418b8301aa00cc22583f3059100ce225839f1d221ccc01989330016060c1fc846f06c20ca43d782df0a9a29f45428a7f1212122471c894b0c4e36521b0ca9914f22a5c5318a9115261a8c1d243298896002c0c184df08960e7c74887330066002c0c1893307f20d841948a7d150a39ec54143299266002c0c1803306c203140ea844b073e3a44399846f0796191c1948a6687970314225839f126611bc1e581d48c8f3ba45a9436186c22b1a1e5ca6d065338e43138d7681ab020c323839f0b22020c5c180d5199e020c5c180c50c8e0e7c4ed81d515720ca456f40d581aa002c1e58c5681ab002c0c18647001e035453f82e109be0d864ed8ac90d4623ac4a8814081ab191c1cf89db08de162c06a8a6114de29c442482e1249903560628647073e1afc4ed896303aa035455e8a7d15760d8417086a3139a162c4ba885f134a256c3ed40d58c8e0e7c2c586bf13b6258c2448ee91e5e162c35f89c1150a3cd488489091cf6355c4a182ef01aa1f0a3edc7110e2613dc27c84f504aa095c12987db1b1e24543ee82470c5a203a3eec3fd068e19a48ba47db85de0ecc1ca880b0cd20d1a3e1cb731b1e1c4438982ed0f8313e427a825304811e261ca83fd10150e962c58a0a81072e0c2b08083159e2b940628afb00ca1a841cf858b0c2a40fc0f28df6819f15e402d89128107031404183a5019e002c2f28e668107031457d856101062e0c72f40838ac22b9406281e50f12131c88f861508fa222488f85e100161ccc931808317b2158a3dcd1af0b951e260058ed48ce7002c33981a489c32bdc5758af10d521dc427044718d6a11c437142f785ee273a39cc96b133231e439c8de9129e0a14193477589122f8c796471d96721fb2381c8a1068d147639b895d1332147237fc17d03591b7e1b188908cfb034406c8240868742444a8834318d119ee3c284ce8ca710d433e464d930626046ae8b1f0e5919262bb86fc84d303b413445518f721712134c3a30aa10446088826887230e444914609873e1f2c56c438f8d4235aa164c00b071e308c21282c910d50e7e3048ad70c922b141cf86270ac22b4c00583a50fba390c3818ad512c62adc39a916c8c1303140ea860915b5137602384dc8c9317842fcc00b186d0e7e005839f158a17de2f08c36873f0e7c2378a6a873f002c2fb8a81073e17e456d83cb0fbd17e62fb8a81073e17e455b87031d0a0754304c561044d17e656b85611b6a2b4a2fbc56115a6035c5c18ab71e52246c5a88ad70bee383456d45f78ac22b4c06b8b83156e3ca448d8b5115ae3fc44ed8ad48ac3002c608446f80163b22228c2f51a2906be3ba87da82ff1fdc3fa87330a8a05fc0d7842b0862)) (q (ReplayFast.packedGroup 6 0x429456a415d873e2b640de8a8102ba0dd4230837906fa2b6c54a8a6b085a21dc0e58ad707fe0f0c2b9857f17da486422e8733059e2f021ffc65717ea19542028c2487870e7c56c81cb0d322c6c2f54361881e0cba17ec39f15b201ac32a87fd0eb62b545f58fda82bb057417e43338caa14fc3fe432f873e2f5456c4165884e10a20aec42b086a10cc5538009065e1f9466789db15a62b5456b87350ee205942c0857f156e2fb40ae8fdf158905966678ad308622a5420781bd15020ccc3288bf50caa2b148b688c7080a2adc0b28a6a866710cc1e290a90d310cbe1cf8ad9037a2a0456d80f313061582186c2cf073e2b6456b87cd1312372c60240b5816a2fba17ec39f15b22b5c2078bd515b901fe03f87d0837b06f456b42279ca611ba0dec227037a2b741cf8ad9007a27543e68dc517aa1ddc4c18981188a2b4c6288c09179e068417e8a9505e6331c553866b0c6e2b1427984eb156e1ce456a42fd873e2b640de8add044e00f43e68981179e37145698f0b061906f611382fd15a60cbc56a8361152a0ccc26d8aa682a305440de433386660d86113832f15aa1cdc1cf8ad9007a0bcc1c184310576440c22a4333865e2b54113839f15b200f44ea8a950e6e1f341e18771130626246df8c091b962d7429387eb1f8e1e843c281770df90cbe17e833315a50c366638aa685fb0e7c56c8227007a0c1c3e68983189e0bf456a833d152a30c4350839f15b200f43e689831812313c3a289d5161a1fac62082890abe0c9a17ec39f15b200f43e689831812313c4c089d5129e43f4351830d19e605dc1448c41077608d42d881ab09060bb43634227873e2b6456d89db08062b546678ad3044e2b5c6418fdf172a38cc3138bf5158a0bf455b8ff10912252c5a88be7131216dc3e880c912610bf602183970fe1089e56d8ccf02ab276c8f28b94809f2ee458f839f05fa2b6201ec461009e2b141cf8ad9007a2a541bd8a6b01df03bc10587bd24060ffc2a5403d86c211840278ac506ea0bcc10580890c9e0c6c1a2855304020884197822709d616e401e815505b22c92113c46105e6013c562808906c2193c18d8221077e089c56e436188c2013c5628375073e2b644ea85e314d61f2c1bd8983152a302417980890a360d843f487eb07b60c9c144832f041e294c569436195ae11840278ac50e8a1cdc56984eb15a90c6e07b8c1508c9013e56b839f15b2013c54a837b14d611840218ab70f96260c627836115a612243a2831b0da10d862ed839f15b2013c54a84610f96260c604843f154e3f1c4c08bcf13122d746e589d51e162b741998ad50b6a1e1439b87710c6a1bf43d0404f8b4a11841ba839f15b20bcc0278ad3041e0cbc1ed8ad70f96260c5ed8c09129e0d8456a847d1bb518de7fa83110e61013e2ed8aa708c22b5c183839f15b227543a28dff0f9618cc4c18981189e302402745db88c2176c6638ad28bb711841d58307073e2b644ea8ad70d421f2c4c18c4f1c9630243a28dff18621fac31a82890355171635087270b5511862308a80822306fc0884461873e2b641bc8a9515ae118455b84b90f9642944c4898115aa2d745e7833d15ba065c3bb8db9100a324c37c866d0d5a0acc2774461873e2b641bc8a9506fa29ac2e285db15ae302462785e3028a118456987450c131b2c18a87ea8bd7197c1e28add1f12200a2edc9830c111716562839f15b232bc1ba839f15b20de454a837d14d62b5c4ea8bdb1812047c7298fc5087e2a9c12384250f9626244c08b5d179e17143f5894f0e861d1456e8ad31b721ddc15c8145239a454a2e2c1cb07b6115a2dacde915ad057e380820f01c2224c0af45b19812313c3a289d51bd21a8c62088eb0a820c9a2d6c39f15b21f344c18c0913aa1ddc3f4907f0a4e0c9a0b9c1730355097e38086b304bd118634f86a115a61c0412f438f8ede3f2a0e9c1d314d615844c181cf15ad074e1cf8ad9023a1f3c562839f15b227544c18bdb071e16cc18981d2871f18d43198981117a260c62a85a50b5a0c7c17182e5108e0a2c1c7823510e20d8c2308fa5222e067c086456d8d5a0daa2b0c39f0f9a2b622afc39f15b21f344c18745189e30242a0855f0c322a022afc289073e2b643e6898306362adc3a28c4f181215045ed89d5060e010c53585db00a208d40d582e716121b1431b80cd0b650c6e3a2839f15b2313c604854117b6275450987eb0912438c6818289260e0c6c35381fa8aaf260445e89891b962e7c2988e4720fd0cce4b087b701720e7c56c87ff072e376c10784eb066611f4562853726d1136e05c84db198e2a02291c0b9154e10ac4b090c1102e2b541e282c508a22a0426d8a950a430bec4bc44db81720e7c56c90a5156e1cdc35487ff05be0de461a8dbf208a2b1431385871d863d72256c4ad0172132e6678ada895b333c57d449d95a602e4573434f82160d3c0d08d7888df1f3c4c08b550622174c11a4301860248ca11bc457046e1162069c39701a506d635b891e834f06d40d3446781ee17042e2849d1c0601ba232c0f70a41005e2ef801688970abc243444391d60bbc3e14017802e0fe497240178bc6005a073cccd01cd005e2ef801683b7136c5ac401787f22a7458e83f9153a2a4405c8f3d14c62a540ed896f174234cc32f81010f963b4454f89610f6e12e44c1898916ba3c4400b84eb152e) (ReplayFast.packedGroup 6 0x2a9c09887910f2600240c789d50ede3adc54a898916ba39f416f9005130222f458f8dcb18aa30247e286e102ae2adc6498b3509721eac2ea84e50e9e1d2c2984157809e00f456e81bd1502333c56d811f154e2b5c09887910f2600240e1852318122f6c0ab8ec30bbe17b40e78a6a82af333c56d81bd15022b5c7e289d50d2e12d43138ac51ace10fc33e4131807a2b7475b8a95199e2b6c56b84db15a904be036806b0bc646bc34a85331a1a40d407b403d837a2a040278ad702ba2b6c0ab873715aa1d1456986b302f21d2c3a68131025e189c0dc803d235e4c442b48e251d5900f6535803d073e2b644ea8ac5135a33fc67689830b1a06445ed8c090b6e292c0b541b9825e189c1cf8ad915ae057456d803d06c2072c6e781d2825f2b5c0ae8adb007a055c1b08131025e0f3c0dc41d38746115a0dcc39f15b206f45408ad7007a1cdc56a874515a605e41b0874b0e9a275453581b9158a26b467f898317b6302462a81cf0486292c2c6874700b61f9c47a848f0b6d06e61cf8ad9037a2a045cd86b31ce203dc0dc81d30936145c18182650615074e37485c903ea03247c5832105ba0f4a0dcc0f700d6128c2e48a431f1602f41e9412f837a013c3b7815d15b62b5c0ab874515a61cdc56a86b302f204c454091d907e2074c4c189891302372c5e78805081e076c55b81f10ae61594299853b0f4e40d43979363059e0f2400481c30d2e116c0dc812f208229ac2ee824283e3057456d81bd15ae055c3a28ad30e6e2b54359817923b2074c4c181db156e2a041ed8c090fda1d2c3a6803d0262275434c81cb14d6090c2d284a307761ba40fa895483b72b5c0de8a810b061a4c78985df14d6137c0e741d382ba07c456d4179807a2b5c1cf8ad913aa2a9c19687cc82bb04c43f986cd02630e7c56c87cb0e66055c56d8ad7009e1dbc0de8a81130626244c08131189e372c5e781c90eb6304c56a8ad31ad23f6c39f87a10a62068415581eb053104c6399815715b62b5c027876f131226046e58bcf04c62b5c32b8bf50eb604c456a840f1fb5055e56b804f0ede06f4540803d073e2b646df87cd130626244c08c091b962f3c7e287eb07d208ca094c56f001104364c48b5d19e103ce16f90f0809f013c56b4083839629aa027c15d073e2b640de8a8101e62b6c0868ad501060eac1b98ccf045a2b4c56e86a30e6a280c0278d6121fa1f3462881f703f2260c45a832f20d22de415785548107020c027c0f315b6013c0de8a81073e2b641bc837d152a29ac0e583ff1e7e0f0a041c1bd15022a9c170810d15aa03cc56d815d073e2b64094838b07462a54535815715ba333c40d881715a6197c77487b521fa357c8528d8b08fa2b1455b8ec30ca2020c4d0415782520e2c54a810d02ad04a60de8a81154e0b840868ad501e62b6c0ae839f15b227540c5851b0caa05e450181db15a6074c0948c5107b60f741ef854f077a0bf20edc0f30995074e56a839f15b22b4c351873521fa1f347b78d6108fa26040588ba7158905e60798adb02ba062c32a81bd15020e7c56c8add10e6205c3f987f705b21ed42a183db1ede116c81e81cb1359055e5538ad5073e10a456c410d81e6276c56d40f382ba06f454089d502f203cc56e81f113060cb46048c55154e35c40ab8fc50219055e01e816907d21fb43f58a4b02ea1ccc3a28ac5064a2b4c07b81db03ea1acc64886e912e6332a079c17902ba0e7c56c81bd150221cc4b081f106be260c0798aa6821b05e4027815d037a2a044ea81f1130626244c0832d1812372c5e78b1f117a2a9c6b882f90e661d1456986b30e521cac1358333021a1fb41ed806707a60c0c2388511160e002437481c3047a08ec229406784d6099403380090a0e216c0ab410d93aa1d2c11a886f048e315401e81bd1502189c3f383bb0b4a0ae467482b70cbe16240e781d314d60c742d1861305c60d8c086905d156d0ae61a3877d05710cce1358265073e2b640c786ef00122a54283885b02ae0f3217ccc090fd61fa43bb8233873e2b6401e89d510062014119836d05f108ce01e86330b5905e6119817885f3091c2be907e82f32b5439b815d037a2b7417c81f11306302445a894f02f20f6c1e8824f0a4908ce56a8737073e000c56c404f809e2b6c11981f0861b14fc5d542438322073a119c23315ba013c56d81bd13aa0cb455389891b9615cc0ae8dc50eee2b4c3cf87a70e661cdc1678ad50d661ca4395853304ca4764732806e84670e7c56c804f15b600f42b9815d037a2a0443981f1130603cc5538d3906be4dec56a41f1807a1582027c15d009e333c40d89db0d061a1c34587f30fee08cc226404f837a2a041218a95073e2b641bc815d15ba07c4186833307e6013a199c39f15b215cc199845903921a4403787fd0eba1d8456a8a0302522b4a186c57304860e7c56c81bd15022a541bc830c83e3090c1cf8ad9037a2a0454a837902ba072c1d1845b0316115c16c82db0a7e14cc1f98aa703e22b54214c7cd17a23c3a121c42914d605740de838b0316160c026824310e610b456e42438716062c03682d90446333c4c3824283172fb45af84550392062a216c39f15b206f4540837d0ae60574036857f0a7e14cc199800907e6070c0f8845b0fa6280c1678bc6885305741cf8ad9071a072c378845716be0fcc20285830a7e14cc55b82d903e2))))) (q (q (q (ReplayFast.packedGroup 6 0x330421887c5102e15bc3b7865f06721ebc3d682dd1506260c45a88e9189e262c4c089c106661cd438990690d96093c0ee827d09ee13e403290dd0c0629ec1778443076609541b581710656068c0c780fd012100364c183330856461c8b18237001a29fc2c5844d085610d45d88f77073508de4c087ff150608dc76885371d9908de4c183331e6a3e7a0abc983046e16740ab42379516260445e898916ba372c4c18c0914f22704199859d0c16206c3b79005049629f42d18f77038608dc1ed87eb0fda433c39987450c4e29fc54184e318ed08de0e18a8b08ae208411b82cf047e1e8439987450dca2a0a2d1ca8b13122d746e58983116a30244e08a851f0a045c97f8785090e31e40bb827f0c5e1bf20abc3330b22206c40c81571eee0dcc9708a848b3b29e41e284330666164432f827105b215ac2d183a30b39168e1e284330666164432f845b039616765308d7b10ca262c2cdc7cf04e115ae1ba90e1114d15a6183837d08e6047c53a45638b1642bc867456185c2336a2afc7cb13062f6c59f45298f4214a43d3419f833e0b4e37b82b509de001438d429985320b4a15dc3830575014e3d680528a33162c28c44e180d21382001c73700050f1e03483c68aab17d433f45538bea19720b3c5f502cd00f6311803c8a9f187c01e416382c600f21a6c34d0079143e287803c8a97191401e415b82b600f20b0c16100791426284803c8a8b192c01e45438cea00f229dc671007914ce321803c8a4b190401e45238c7e00f228fc63d0079144e289803c8a2b145401e450d8a1a00f228bcbd7007914462cd803c8147028c1a942bb85e60aea283c7e519c503ce1bc80f289e7179c2b540d587c6035201cc2f3007113961c585fe83df01ac0f744e185421fc226fc9b306a5136e9558352840f177c1034105804a19f202ac055020913463bb8d2c899700a43c341fb804e07ea264c0290e15124e3e5835284d3179c1344385870a124a262c027103d10de17d8436843f022c10f4297870a0a5a1d3c403074d12d670c84c4873b1c047ab4365872e0d9216bc59d113509b621382d682bf0e740af406784da019a256cf6b073d11e61458bfe88e73db416444719d1a0d0a235d3130349119e74082fe88cb4bac15f44618c3a00f222cc621007911364ba8a848877189401e400b95e636e41a940078016001a14fc00b053d05fe005817e82b3002c0ac442d8016138204dc00b013510a600588228243002c09043ff80163e4a1fcc00b16790fde0058d2a821f002c08743df80160fda060c00b01810f76005872287b3002c44e43d1801649d21e5c00b24450f260058b468787002c770439f801627921c3c00b15d50db60058a9c86c3002c578435380162bda1a1c00b157d0cb600585f285ff002c566427180162a22133c00b14e5090600587c683ab002c38241a580162b8a091c2df1dd502e63508591164212e405c407f897201fa05cc8eb0685013e0058d97188a1f3408740198f8a323421d82fb0172006402783d08033006405c82fb087606941628122835b1ad423986e8834b2e4413880690359006621d82fb017200641338efe8033493c1e8801907b1048e3e2906e818b1e3c17889648167085417e4065816613e427a81228077002c4f28aaf15d6052c0a182408067179c23b400f87b607d47d8400b8016003c4f9803300761f9400580c518223622007c1a5001e01941a984c7001619cc76a85e10ac506960078065001619cc17f81a4801f0f2c0078a7f0bc2468a007c03d018a0754196800f0066047c490905306a70d4c5c183cb15690d4e196800f00160d4c062803320a23b544f985e103aa0fe43ef8a6722c629f420a8375023e413a1a9c5e50bf10cce05c803c865f1c4c23c8710865b002c019803b0bee044a0f1c1e3195509663818258864b11ac1b5431d8ade159434a430b8a8a22ea180c591211e175a17ec6bb06010be65bb90fe8593003c55742bf83aa2be2120c4f909ea090215cc6bb1aa105ae26782e502d502ae05582c8856f1eac3628cb485573bac131c3510bb1090e172836a830b0fcc768842b1c721fd469086590cb60a540c2400d801a489211ec2b30f9108ce20d89aa845b0fb417a8397066105f61368e94803305f400c41f18aea1de43cf41db85de0daa0e9c48b2219073e4c08bcf13122d743bb81970972324c0dec6f90d5a13ba0dcc4b903230c4488c857a8307178c1c384d082f303dc1a9846682bb1c040c1413181ee0d4c232408384d61acc3b2404f8dfe0f6201ec083009e00f42b786bd0f35020e01e865f15ae013c3b7839f15b206f454087ff10260f1440682a5057e1e4c56a86a901061f444c18989130230247e584bd0262116434287f715b6047c0ae852315a504c61ed894f095a05e45694083809e00f41e282bf102606f4540839f15b20dd41be808308b500f60de8a81073e2b6401e8add02620de46608a9482f31cd45a88dcb12b61d245998b291c92147c4858cdd115e243c16887a3099215e2098cad7073e2b6401e8add009e1dbc0de8a8113aa1f344c1898916ba04c456986a1248e31ac0ae8ad5067a3ddc54a818f200a12f416f818102d71654475415d8f9a260c627874913122d746e588b50e6a43f438887a10956030c4228e4882af276c91a4131809e00f456e81bd15020e7c56c8ad70f9a260c6678adb023e) (q (ReplayFast.packedGroup 6 0x35cc4e0873308ce02d414f8f1d02d23d2c0c9c7cb130626244c08c091b962f3c3f5843f03261e8205ac4670122023c1bc8ccf1516229c0e584651ae6270438387731fde02d4037851b0f9633944c18989130218d46048dcb179e253c63c819399d20a1437e40b588ca1dcc1ba82db0542254c229408f88ca02441ba836104e20b7c1bb82670396023c6098f1d06a60a7c1ae879503c2119c0c980b500de451c2bf85390d2a15c40908370816b1aa4399806d05b602d463d8bb7059a189c315858709c5078678e835d18260d4c0e583610e66178c2cd8d0d06160b6c0f086db016a17043138c7a83c3072c03682db103a02d411582150cbe36920c9c65f0a7618ac471408f812209c41bb826703960d84232808d0e660dd40358069011e333c3b48353032645542f185ed0242119c1a1813d873e1a6c36c85330a76144c09e4193859e08e411787771ff61e841f0896705922f3c17e85cf07ad025e33185910972025a047c09104e20ddc133808f080e064a047c375012201ac138837704ce072c23280b502d20d841cf873306a6023c3808420811f0dd4048806b04e20ddc13381cb08ca02d40b4839f011e0784210c3430eee12e440289a7134a26a46cb8c091b961be47e287a10f3e086c324422b83961ddc4028e1d18f504f622c815b059102d6207841508a64764164409195360db445381cb027a29e41ba80b5154202446678a9f0f960f144c189891812047c6e58a8f0856115c22d8873059e26c43b78850816b02d46218b1b06d902d609e8ccf06da2a7c2078a79114e0dd40e580b50f96260c4c08c09023e2f3c547822b08ad0f5e2ce851706df144c14ac53b08c108ae1b68a9f027a229c1ed91d90fd61ccc96a86b30446119c86783330a1a369c2324223a3b2178c0cf84a301ee080c37440b586da02d43e541d7a03a0c8a0cfc3ef07e2343205ac1a106da229c0e58a9f081e29e44e283751306302408f8fc5151e02d45508421066623844888457048e146c8ec40b5953e29e44c18c091f8a26045e7811f034202d47f98299083e237c45440b590022a7c53c8983023e26246e581a1016a11c43d385750f920acc4c48b5d016a4dc4238413d86da229c1ba813d0396067c2078456833f0db445381cb1ae6067c232813d03ae430c16782db17ea1ff43998bc10ae6245c34c41d7833e45f20dac1eb0531067e0da8a9f06da35cc09e846b114e0dd40e584570856067a0dac36d1ae604f423588a714f20dd43f281cb08ae10ac0da83e1151d04f61ed836d08d635cc09e83f3033f458c35080b508e20db453c837d0972075c4758c011c6242444a88779033d075e05a847106da478476890a5053d04ee09d8c5d0d2d06d61b6813d953e1d1488040b586da229c025836d06ea072c2f681b5027a02d42c1818b0ad6115c16d818723b210320dac8a706ea012c2f68cbf039631747ba415d97ea1a7205ac5ed06ea012c0e58cbf0366455204ac51f0a222cea00bcb0312ee2c0c59d87011606177c8d28095002e075c58185df1f4e03240da87bb0d6a02ec05a91af02ba0a54150873307ae0dbc111822b15f50dbe04a8b0315e62ba454385b71c0d08ae28f8095002e24d40eb4223812a005c0eb8627235e37540ae41d78c4e0e1c1b08353057e238c331851e816b0dd40da86b51606177c7d38d8d01761eec3d9870108ee189c04a8033114e0dbc111822b1ec21ccc70c894507ae32bc60485690fd22a2a04ac701160612840eb8aff0f7616e42e48b65228d005e199859108e6025400680330b6a2c0c28e8017003202d42db9044816b2ba405a8aaa8a3b0b7c8228a6f0f9a041c4c08b09222e2c7c1a84017802e4b543b58f5c88e7025400680330b6a0ccc1c3836104ce1aa42c8847300320db416f810712ea2184490851d1d5d11ce2c883870d522c0c2db90af0795025600680330b6a0ccc2c885d5070e099c3548377012a0064239868d07951756006837d26be29bc53880190d521cdc239868d1bc500ce380804b006502563808b0309420db400b809526bd16de17082c9155a1cdc6df8627167516d6199835315da29d42c8837d208a0b7c17085b1953e0064558459b9606166c28845ad82c6153a2d1cbad0d8d1676291853300dd166e35485910cc637e41a143d382c2150c1e987bd0a9d15be1bb82668753197c2a7423f8ade08fa04cc3a9013115be11b8ccf06a5151635484b9212114862c88bcc84b30abc12c444d81ea1132274c2df059200641b644e389e21182226ce990586078a221c7f50fe615145f643a5813645da1cdc461263e00f2162c597052108fe1c383610e6a069211bc3870e6e0d820eec62d099506c62c8807e83471aa43c18bc282af260c2218980826b1c0437540c78c56162c1d240658c721f2a006c0c702ae0f142908a7b0666164419e8a850d52424c543827113821f2c4c18981001a01945458135088618c428341579982031e54380c704e2055c3e540c786661644063827101220f144538a79138210ac8c39163025229f43e58eeb031f260435588bd171e092a094c5811ee9031e1998a7913822a1c2cd8157081e10ac8c391630a921932048c43305b215aa032c00d1516260c60483331bd2189c3158a7f09d226245ae92a4801b333c11b82dd00ca00348b180c721ae0fcc1e9881710320b140d8812880cb019419e8a8480cb) (ReplayFast.packedGroup 6 0x26244c08b5d179e02b4631409d81220de40068a8d1e9600b409480a500de0274134847117a61f2a04ec09106f2046c5458129014a01bc0b4800d151a35cc7a5809d1382119c3e58983131226046048dcb179e10fc78585fd185a06aa08dc11b1faa0a7a052c09106f200345468f4b014a045c14f40a58d6602441bc800d151a35cc7a5809d07b627043e5898913022d745e78e7d1e1608cc401880514f6103c19f841d1ce21bd437c813306561aac257836b014a1264285847b0cc6145a094c09106f200345468f4b013a0f6c01582db041a0a8c08d829f04ca361c53d411b81220de40068a8d1e96045e3e5898913022d745e7929d015b0cfc402409d813a02441bc80ac813b027401685e303961f2c4c08bcf1312372c4c18c0901220de40068a8d00560dd458a8a7b1d222a2c40188050236197c20786950ae635cc08b87a7205a0b3c2358453025e476208dc00d151a46bc16d8627235e335c51f8a7b081e0fbc229409d813a1f2a056c00d1f8102760488379013a2a2c0168375039602b420282db08b902b6233858913022f3c4c188d501220de404e8a8b001a2a346b9802b17ea48643fe806b07e6458c53d8eeb082a3c3c58a83b70d3e0a7c3b7824f236502760488379001a2a346b984671382342c31986350b121f2c4c1898116aa30245e787eb19d2393c3a68126810f2f3c30d8e4f068d00ae015802c80eb1b2436886a7051207ea016c091114e15bc138402b810e01d42328091005a11ac08d83d106860d84399802b015a027472789a71b2e1ddc016846b010e046c6788342815b15d43be8dc9032d00ae399877f19d226944d488b51b961e8416782a716f2430c0158386813b021c03a8465012200b4235827107a20b7c1b0839f023a1ccc188834710ce22a404e86a1025216242c98595072a07dc3658943129a313c5e7883b12d21ea414c828500ae02b4191412990be21845a88dcb134e1b2c3d481f905310276043802d02360d0c048827105be0d841cf846b0e6615dc0e5822b013a178c0908467018241cc1ff84090eb603440b4877503f2091a03ac08702360d0c1b0802d08d60ccc09483530ec645844b0822b00ea079c23340758bc601d2094c333010e1644016811b0686024413882df06c204a476883c307fe43ea094c333005a046c0438343012209c416f846b0e66119c73d8387005605fa08dc375005a012c0e585ed0456037c4ed85bb0275037e0e580df0ec503b66278c090c11021e016809106f200348b78087005a276c0e585ed01bf08ac3b3853f02b9023e0ad8dd9031a145c06f85150079021e043847101220de40068d73039608ac04e808f13b63d3204ecbf502ba07bc29f806e811f02441bc800d151a2704016846b0e66178c3e58467130626244c084890b12313c6e58bcf013a1b44983879f0f420a0c2938ff30df9021e0488379005a00348b7402d812200b41bc800d151a3d2c043846701da023c00b8470811f131c048802d06f203b414f808708ce229c0478d730396178c08d87610ebe16140ae411b801a2a340018a8a81db021c233802d114e023c1ba87571e3a1d640e2826901da16142f191af0236069c09b4087812200b41bc89c1001a2a3439980871e3a1d546b9816903262a2a05ac5170a9d021e043802d01220de40068a8d082a35cc20d83410e661f2c6d49115130626242978bdb1812372c66788db022e1e84507828507d5021e048802d06f2003414f8a8d13de35ca016c08706a602d41b08465012209c41bb8267011e1ccc1ba81cb005a002416c8129134a04b468f8452825b0dd43998271010e02d41a9809106ee099c0e5808f005a002416c8129134a0d84232812d016a021c232873306a60f6c3f5899d1326266470c837504e202441bb82670396023c016800905b204a44d282a506c20b7c1f891d91e3a14fc29c829f1fb635a41a0841d0cbe1a542f1812108ce2d544308f27099a1ac422c8429027e034442c41299812047c3f582c907b6109c229402d8122021c1a980b506c21194399802d07b61fac4c98bcf02521d5c8ec812d9e160b22094c0b5010e11943998353005a0f6c3f58993179e0a8470c809104e20ddc13381cb06c20b7c14f87691fb635a429f83410cbe184c34a834302421512016c091011e09c41bb8267016a11941b0808706a604a40e5873306ea4b340968f1d053e451c01689a518120f2c1e98c1b03c20bfa016cf0f059200b41e9412d812209c404780b508ca0d84043835302521ccc09689a50eee2c5483082c90a660f4a096c09104e20ddc13381cb1812047c3f482c90c4e054c1e9812d1836119a094c1650592047c4d28f0a810f0244138837704ce023c1ba8c130ebe101c094865721860b640048087036620442c241298ebe0dd40c540b5811e0f64048827106ee099c1ba81cb08b612d416c8009078a070434c853f0b09023e39980910a92023c199800d06f20b7c1bb8267016a0d4c33b81cb02520d0c115890d08ce162c315822f1036103c21582c907c21fbc4cc89931c3e234c1dc83b7029605246b385af1426218423f81df020a0944214422f8cee1e442b291470d3108ae16d82a1218502d6609840702fd023e232808d01220dd404788a706f235cc0e58ccf151602d408d8f1d00060a7a08dc5e300d203b49018137023603da05ac091011e0de46678a8b08ca))) (q (q (ReplayFast.packedGroup 6 0x17b4491813b22aa06242a986790b064622056c05709e600b2048c25f002d00ae04e80af0ffe0f4404e802b053e02bc1a98361005a015c0488375002e119c380839d009609c41cf84cd0b12072c2f68b690b3a248c8aa806f0352061c36c83d3059100ae0158121013a02bc3ff83d08057027405787ff07a202b40578057013a00ac01680910e021acc63b84670d7e0d4c1b084c704e20e7c1ba87770ff60b2409b813e8287143498d413f8b9e04b209bc2df134e26946cb8c091f8a292c21f87ed046a0a4418b88f1026e17343d5844f04321bea09bce1f1f5502b604e80af0ffe02b41e8812180ae00b42f6809d015e0d4c1b08271073e00ac048837504be119c2c4862b0db204b416440ad80ae00b42f6804b06ea072c8aa808d013a02bc1a9836104e200ac04881210e8a069438090870eee15cc0564121813a02bc1a98dbd06c102be016802b00ae02960528f411e26160c5f6405780ae00ac7a1802b0fea015a03bc9610f660ccc21580af0242115c22d83c50ede47644bd893f0d42069409b823b0dd1015e02b809d06a60d84015802d06ea01dc215813f08d61d140a181cb12c2116c22b87b3059e0f6c090876f1cb5050e04e835306c204fc2358745068609c414f83ff01da43d209fc05700ee0ccc04e834306c2024413882df005600b41ba813f053e1aa43b8897a827f10ac35980af027e072c1e2845b08ae08ec8ec893f0dd104fe35981211eee06fc09bc6b3015e10ac1e2845723b224fc3714121815e10ac43940af84d61e4c3954077813a01dc0d2835304e20b2408f895100ae0ccc1a1836101220b7c1cf802b005a02bc11f874b0e9a1cdc3598121026e1dbc395824f1ea6235c458813f133e24442629084826f0b2408f895107c20ccc16f839f1cfa04dc44a81fd027e3d4c9548725055e0cfc20988a11f520d1a09fc2c907c20ccc46b88b1116e267c1918ddd219e032431382ff12c2178c60c41339cfa04cc355836a826f0f8445182910e4a408448841339cfa1bd4379821b087904860a481430296091c14884d91cfa0dac35584b30de502be04e836106860d4c13882c9023e25a41f080570666024416f839f005a04746f181f1133202bc2cf844702420ac41538e5a8243052c0a488b707c20d1c195886902421ab40e8856303ad02be04e827105920d4c6f1899311a626641b0811f12d20d0c0f88077034a25441f080570666024416f839f00560cfc2088413021e0c4419586b3115202bc7a9814b02421ab42c881588243165c80f836a815f093c395876f1cb609ec1684077813a0d4c13882c9023e25a44a8805706660d0c1b0839f01221d146f189991326386c4df84ab0d422e2c886815903ee12042cc83930852104c2234057813a0d84232877700ae189c01681cb08ca02741a9834306c2024413882df073e00ac1ba813300ee0f9c7e2874d1cb626644c98b6f050622dc5d18bcf0ae603041918803100a2c5432f834105921a542f1812108ce218431580d120ba04b41ca86b1053d01de313802d0396119404e8353012209c416f839f00560dd409b89a7134a26a46cd811f1b960b2403b81530f3e1e9c11f874b059e1bf4359812d025e106c154862b06aa0bfc07e85e305ae088c25891fd08a62c2c071817d02c901de04e835304e2119409b89a5023e0b244d48dcb116a269c6cd8627005a072c015809106ea15cc2ba8577015e04fc31582ff0bc60b5c34a830300ee08fc359812f044612c43fc8b0b0aaa03dc18e82b880ef197c2f1839f057a2214148811f11d20b7c3d086fd00ee106c154835501fa1644084915b23fa05340718607039a0c9209fc09d073e016c4858353012209c416f802b005a0dd409683bb053e08fc7938c7909f61bf41538714815f0fa4318813f015d04de313802d039602741a98271073e00ac048837519d2200c4028b150cbe103c164815d026e15cc0608695048e178c31a8466826f197c207815d073e04740a9813682bb189c0e5851b0c6618bc8ec82ff259a12c416b85111ea216b20a9c3e90c622dbc09fc12d047d04de37e84b7048e1e9c42084dc826702741e840c199d2200c2be8804815f1fac72d8993179e33a44028299083a07aa02bc465013a0d4c1a18361012209c416f839f005a02bc2ba8577026611ac3a287e918f626644cd841b083a386c45b8dcb00fa0c443d088ad05a2015c13c83e705061f5c191847d018203242f187b8826702741b08465026615dc2ba8353012209c416f839f026e200c47183f9134e26941f383e91b2e23a4148805b1cfa357448585970be104de04e836108ca198c099c09d012209c41a987fb059200b40158375025a4c3414f40af813a0244138835308ca00b41b0802b06ea02b63fd82c903960e7c7fc823f0e8a069409680af015a26944d48c091b963f443f640ad99d2200c3348667015902be7fc87fb05921cdc3a6874b05be0e7c2078165100a28fc2a489a7134a26a41f48d9b1b2e23a46e5829100b61e9c48586fd05520d5410b8d5d0b2e0dac27e80af0c0904be16d83ef04ca24f2096c6b30396046c0b2812d07de4b32096c1cb0b3a04a428691d9011e01ba094d363206a002428b854308c1046e28983c7206a0f5a056cff90e9a1d2c03e8347115a091c16883e90e3a1e9a052d0c30ffa0b6c5fa409d81220de40068a8d1ae63d2c04e846b0f96) (ReplayFast.packedGroup 6 0x41a433788ef2015001e039836d014a09c416f802b066616441b087710d420bfc00390f710be1ec4839895109762d4441d848b1cfa1cfc082831f07b605fa052c073080605fa049c07313b60e1c0d2809300e60d843b886a1054219442c886631c7204fa049c07313b608fc0d28361070e1dc417f916d06861a840528387047e0db4133810701260e5c15880df0136070a049c36d04e200ac04940a58bda0292049c267020e0b7c17f80d70b1223ac3d890d304a2248441d8093082a272c09c831f04fe09620e1c663060106260e1842f08b501ce11d83a7172a0e5c154807300de08ac270407380e608ec6418b95072e12d42198435001210ac2018959081606243dd924325be39547518f77102908ee66780730476093e21887c51dfe3c544dd897920521bc45a2423b847601cc4ed8ee90056003419987ff0fa2260c6278bdb0a6e0a4c0899163052908ee0398ed1030a458c774802b16420cca0f9c49b06990776707843a83a32a447858aa2835329a41be8a7e831725bc3e441178276153c0b0800881bf100c17a885d089a32f2052c0a513b6037a07fc38b0b02160c43b818a80e7333c03940cd9ba22b2c5648e171526045c5ea40b785ce162c0a580ff019a02da0bec32b068e0dac12386291ea9048e54d8a8705be3aca039c9db02fa3ba40398ad115ea14dc573885315de1cd48b68ac303522a3409181d10fa20df411d8a7683a326048f78ab30716183a091ca8d02462a820d4c17d15a22bd439a916d1586100c15881a91de60fd41c180c903ea183c67e8b8b1566250c4a58bbf16e6363c5f38b7912da0bbc12981dc835327b4550804317fa0a12039c17d1ba201cc0d481f30f96260c4c48981116a372c5ae8bcf117a093c5418a852212435461490571fb62de425581d0849f26045e789831dd2093c563825f0b123b2c2928e391551093e4c08bcf130622d46e8824f0b0e41842928278849f26245ae89831d96064c5558c63084a263c17d860f042a0dcc1c68daa83e737447748ae125362a1c0f9837506fa169c5388c01157a08ee2f680df014906a66e882b7056101ce774817d059a00ac3e889830352093c168823b00e6149414f42d1958e30d454b429f80561f444c08bcf130622d411d829f05be1842127ca8321aa093a0d4c1a9150d0b366e88ee90562164415c87cb1dd626045e7892d0676201215ccdd111710ac62928c8283e707cc574429f8b0e09e674f8d690d02197c27141938e6a064a127c7cf130222f45e78983116a2a147a691091852415c7ed8b790aae074605081d1076609f412c41f3a2260e2c2d34073805601cc5708cd315bd01ce2c8802b03e609e403941f3950e0a7c57440738b2217bc3e78981179e33a43e78981117a2c7c5e7807305be1bbc775834703e61022039ca7f03c201ca11dc983153247848798a790d463b2c0c941f3821226e2039ca7f0cc601ca0d4cae115d22a6c94d823a82fb333c15882a11da2194471c82a91dd205f40d485df08720ae47698e2f15ce214c2c8873510be41cc1288b5116ba11f41278d55165a17040fa821503e50ae66e882b798761f2a0d4cee9035238bc429897b158506a677481a907ee0b84776417d9da23ba415882a10ca238e457a89e115c22ba455682b70b22177c21c817d04262fb47ef42b795ea2ba42538abc8563333c1508ed10ca238e477482a90056458c59042a98ca2320a150c6511c723b442888443199e3f7c1508d3117da0e6c5d94251a2421c4a0d7c713035e1c5a003c36d05be001a121cbdb04862e7412842a79aba15b447542a3820a0adc190429f8d460b7c5844295991623aa149c24311d6153416f82e521e61b0a142c7cf130222f407286a9050903162ae80c484a3313c128873f17b61a8c2d0844f11d60b9426585b3062649a2142c98311d626245ae898100a644441a4867a850717a449342518e7a094213dc029004a009c8a789c084f312b44e0417d8f02198c1e084bd097605f43e88375052603f44dc830117460bb417789a70f1105f64c18981116a23ac5e78bbf1016105c20c817c84bf331483042518e7e08d2121c58b0c5a432211dc6a31b9908e60b085430a9d033e59f80ce845f0ecc691421b8b06127c10d422385be30d46ae86ad06d60424131421d834208f20efc2ff0b12077a0f4c52903d1074e1a38311048e12fc0e9421b8a1a151a0ecc1d9043906ce2e681b2806f120c01b4193930626244c08c4f116a37f46e58bcf0e7e064a10bcc4f17b623ac8b48b8c841b1a841c441ef82b601ba0f5c543001107a606787a683c319b40858d7883bf31c413341939ad23f6c3b985310342064a0ebc5170b59032e06580ff02490716171824283830e7c11f83870ee20cba0dfc1f70e3d06ce6fe816a83532a142538a7c834f2f540b4419b9c762a320c9c25916f105f617783b316da13e427b803682d30c6457a415d9dce303a0a9c50f052904563da80f70922088408a40dd9c36311443081e90d95024e0d08092815702ac06e414d8e0e08fc1cf87110f821c4a0a4c2ff0b161c1c11f839f10be21848ba895b125e1064389832f0c5a066a09fc36d074a0b2209dc51308c104de666904d010902be3dd86bb0d722892056c7bd209a03da04ec20f0a0613aa02bc62b148d00b608f917e805702bc1ba802d00ae027401582bf015a0486199804b0396)) (q (ReplayFast.packedGroup 6 0xc060038c2a85fb001c28c42f1800e4be2168c00726c90b360038b60858b001c98442b7800e137a15ac00709b50ac6003917c83cb001c0f242a9800e3622151c0071f1d0a8600383d0853f001c9314293800e4772142c00713d109ee0038aec84f3001c54f4259800e0d4a127c007151508ee0038a74843f001c5674217800e2bca0fbc00715f5070e0038ac08367001c5724119800e2ac202dc0070232016c5728a830f9a260c08f8aa9027e001c08c833300b62b945418ae10f9a260c2c889d918123f1404389110522260445e8b1f13122d7401f8a970a9a2c246ae82a70496042455c835109e601c208cc05b1506046401f41a38d76087a08cc00715c22b9c08c8ae50f9a26045e788030cbe000c56f8bd5081e260c08f8aa90b9e14440bfc51f0316045c28a850d04d605fa0c5c5110a3e11820c3c0e30aa106162e085c70c4e032412741238ba2391202dcbef030a016c00683330b22048c19e8007189e1a8493186cb001a3024475830f2571048e09187450c31061602d800d02ee0ccc2c88eb482ef001c17082df15622a7c09fc33d0031016e003803f0b4a04fc8b787cd1306313c643817700b62bd20bbc6a10f9a260c604906b189e1d14586861918621fac62081f702ee0b14193405b8b4a016a0bfc30308e9016e3e68983189e321c350805b037e1ebc0e1405b9b8a1f344c18103181241ac02d41398d421c9c6278c87027105263a887eb05121b2a008c7cd13022f3c4c48b5d130600441f28bf08023302452d86a10e4e040c2d583bd002104fe0038a8b000e1a843e68981179e2bec4c48b5d14be260c4f48af303ca31b45ea8c51034206ca02dc6a10476016c0e141398d42164447582e5042d04ce0c5831881f31ebc17780a1099e0bc41a38e6b12160e5427f846c8163001c4c1898111d647bc16f85b0810f1d2c3178dbe809705dc3658c4105120eea01fc007007e06941e88361000e0d4c17f83330c561a843a2827119ce1fa44cc8e1b1c3e30c4058800706a60ccc82a82fe808f162c153403f800e00fc53f8259159d00fe00380470666003401f8ae515c2012c015833d03463ba493180568097001c57283330c5627642c58dbf181a1f3450b874b0e9a0fa44c18981067a0a4458f88bd04462a5a01fc007008e0ccc2c5800d010e0dd4015837d067a00642188ee924c600fc315813903961bc479f845705b60f14439840d0e821e6201fc007010e00ac023800d0f8a0dd42188d47067a0df453a818503962044025803f0bda115c823818701f1021e023800d010e0ccc3158b0d0d4200344f08148810f1a840038087067a30d454f4087800e05fc5764047800e097c043813f13b22b9455c8ae115ce1f2c08c8db90e32260c4c489811316302408f88fd16ba2f3c6258fc5087e2014148829d057a091c0d0884311ca22343908255083e14bc2be813309a6011c1bc80ca84ab20140e9c2b326e104fe043813f04bd021e003825f098e09543e681d3130626244c089d915ca2b845738c091b962f3c08f8a4b1f8a10fc08c8bd5048e200c0d088e100f6021c20f407b80f63fcc0f44255800e097c015837d07aa17b40e581111022012c1c880fd019216241ef8cb5095e11f427385810b060024272806f030e0d6a0e9c255000e1f344c18c4f190e26045e7898916ba31540f28af315f6491c4028b6110061a843a48a5f034215640e982831e3e1f2212fc00722dd09563e7898317b63154604906b04aa313c13d814884ab1eb412a4259822609d455242558f561a9c35280510545093e18f8c730fdd090e17084e881b30fa431a80d91f5908fe6a78d451e0a0acc267423b8f9626245ae8981179e297c3938983181241ac47e84b903861ebc11585ab062215ec0df883f06fa011a115c66d1275085e6fe8a5f181241ac081811f11d2198c4888319046a16ac2e1836308d245c202dc5930b2a016a0dfc3e91ee2303202dc05b046a23d41b1848d037d070e3e5898916ba26045e78a5f0e4e260c45e8eeb1bfa028416f82e5099e02a20d1c00d0a9a0b8400c8aa8830b001c77483330b162b042828aed07f64d5c10b892112a24c9c0d186150cca0b4c6994139827229920bfc3330f9a090c4c141558c66121464d41018f96260c5ed85891426260445e853d097226245ae8c5518121c641be9357020211fc1b18055046a156c15a413f82aa1a843e58983189e321c09f85891bf9055600392f91582141435082171306124a0a4c7d11306168409fc7cb130630248358c4f0e32392c11a844f1dd60b94265919b0e3d037e06f87ca82730f848f784c081ff1f3c4c088bd179e028423740df81b6260a052c4610a2a075a049c58b230901ce08389b8800f333c03980070126093c15f409380e6276c1c38093000e0e2c19c81a50d420a842c886630c1e0b2405282710806045417986d71d52129c1038342814b0e1c11f83610eee0b8476590f704a245d44a884bd04ae095420c80a4812701cc17f81a506c21ddc4ed823f22da0d0c1c38589000e0e2c19c86a101fe183c16480930a4a0ac4789827105c23b2c43c82511242254425e825704aa077c052c4ef021d024e331814905c209c40aa83f4800f01cc0d286a1073e0d841b689db047e0e1c3b88093057e0ccc2c880a504e200ac16f800721ee3004475885f20e616940c284bd097623044ad82c90e5a) (ReplayFast.packedGroup 6 0xa7444b824711c20eac35f81fd020a096c1908113014e34cc0138a910066298a013c0ab20be108a012c025004e32144e240c78106040402280c102561f344c18c091222021c7e28247008a13643328d430ee21dbc3e68981117a260c080805b018e10ac69c887306be2a644e380e5002e044a095c0c1025501e62c880790cca051c7c8412da35e177c0bc412b8f9a260c60489111f8a021c02d813f13da0a7444b8291048e16444c088bd13122d7462a86bf018e40140e282a7000a07f412d832114ee029c0a28d331585031e3b7916709b21acc3328d43018e2b0c04881128183241c3e6407b8eee200c0d088e1083e0acc9b8807a81070ccc02287cd130630247e28981117a2c7c4c48b5d18aa040402d86bf018227b4041824115421b840958ad1087e30d4355810482570ccc55083ab0a22147c7a88b3b038e2b0c5c28a77230212a40d081ec81070ccc022805b020203044f687cd130630247e2898916ba31545ed89810d7e0bec212812b15a210fc04190051ca6041614e8291112e07146af86ad020a07f4190408386661dbc8b38d710106023c28b80d70c4e27da095c4250666144428f8b3b07922b0c0bf82650972197c1c740c18f9a260c6048fc513022f3c4c48dcb18aa1ddc5ea812705be08cc3708bb501821d2c21f8dbf0fc21e7a093c981179e1ddc40181a10006260c6048fc513122d746e58bdb0756049c0898c1f022222ac4708299083e19ac12a8e5303d1049e4c08bcf0eee200c0d0865f081e26245ae85110a3e05fc59d8abb0c1a0acc0e741119f8a10fc52582468203016c022810113820034546830d14f61f347a58bd50102260c4c4898118a2103c20c841718122d745e788bd0cd6401431b8a7f0a22147c59d8a7d0972324c59a86f90d5a03f402a82151ab60da2080c05b008a04443e68101010e260c4c4898122c6302462a811f16ba2c7c45e8d5d037e3f145b18a8f04960a442c88aa30446024419741018672044402d80450f9a04044c1833d1812047c1fb9191002e18ac1974111808a04448b183330f9a04040df8983131226046048c55023e372c5e78b1f1f8a2d8c559904b09aa036c3bb8ce9036a14a2088c333067204063e68983131226046048c55023e372c5ae8bcf1f8a2d8c55981970eee2f54628866d0f923fcc15986f50df21eb425c81bf03d1036e3bb8ce90181035e11c836f001101261d582a501061f246f84045950e0124015837906fa29c40228145157a1f2c4c189891302047c5ae8bcf117a2ab409f8af52096414c10e808f15d10116543804906fa29c401589e1007e1f2c57085a50bc6260c4c48981049a047c5ae8bcf117a2ba4556833d05f6109457a8139008a1444088817f0cbe061a024c9e1150e016c3e786bf130626244c0898b17b6302408f8b5d179e22f46258aad01b629c4096811301ae0c94525833315ea049c94d8d052096174c68e86270266012425c81008093123c02488f50256223c390413388be12ec7d291170cbe03f40eb822106b1049e54389e10f9e260c192833315ea30245258a7113022c7c5e7898916ba315402d86bf15360b7c11986ef048a04cc0aa82cb024d04ce3e7898318aa37d44c08bcf163e1bbc11982df1812292c06b898b189626245ae813318fe1e2c2ac82d90f56163c2c686fb04321b7c0fe42d98f9e260c6048a4b01ae2f6c6c985b311d618cc00081fe85971e2c3938e7d0f561aac12d86331b2504ce165832b111a210c0a88832825b036c54387cf1306047c5568981117a016c0968af50666164409f8e690123177c048412d81b629c43e78981117a2f3c4c48b5d150e260c08f805b209604b403981330f1a22e2096caad0a22147c59d8239157a4a041158d4f15d20dbc0b2800902fe0a9432f91810f923cea06dca870f9e260c08f8aad13c204740e583a3025a2bd4199842b01b6115c22d8acb07de0b6413bc3c5121904b654387cf1306047c556805b13c209dc089832505f22a6c16f808f15d24a6c4ba408f8746072c09687591e3a16741f8808e85f309dc08e8a870f9e260c08f8aad13022f3c4c48b5d11fa016c0a2929b157a412c940822b222e064407e878d19320d6213bc11d150e1f3c4c1811f130222f458f8bcf13122d7447e805b0bc6024455e8045153608cc377904b25020642022cabd155a0ce421280450cbe19ac829821d0a2205fc57441878a3e144487f82f910060dbc0c3876f04ee0022145c66d0832201a12dc29d0522225c0fe825b06d509161f387eb051609121a6c7c5191a00bc63040c1848e1bf406087a6861b00ac53c8a871f7e29ea132c6b3084a0bec3b2826503de1d5c2a584a30a1a0c342a341ef83de0f321a4c95106123a0a1a0c6b50736153c6c6856710ee323a19fc275156500861f2802081630ccc13d85910d5202c2197c32f14fd0cee5bd880281ab162c31585d30f9e46dc5d7898301aa301a172c97d15450b8e2c486a917b622d44ba8d1d1a0a1c4417182e50a56118c26441019e220402151c1c30546325413d425da3b201bc12e8436865f087c08f8aa4864b2f6c3158d0501b508767828d59043a3512191c96f0621061e35c81868243185c6548310800f001c090431d800e15a2005c0070015065600381948633001c2164317800e1852189c00712bd0c3e00383d48147001c051430b800e0fe2181c0071cbd)))) (q (q (ReplayFast.packedGroup 6 0x41cc3d881f9133211f45f9883b0fde0c7c3138f870192091c2e585df0bc60d0c04f84d919e1027e4b782668107001415f836104e20e7c12c82a10eee00b417f858901060b2404f85cf099a198c31589a5070e0cec18588e90d661ccc3a5874d07d21804024823509e20db466e931b05be15246ae84fc813f00141388361057e00b417f8083059216243bb82a104b2027c1a184b9076a2e64336808f046e0e1c73a80b3190225443e488b50895023e1a1836105fe16245cc865f04b2023c03c832d0b3a02f40f7806f06da072409e9204817b1acc3ab850d023604a204fc00504e20d8415f802d05fe020c1508259013e08dc1c380b101671aa42c4839f04b20b7c06c89751e4245745d489a5133218cc336866b02423f1411a40b1800a0e1c12c8237098e0bfc2c483610eee1afc138839f06da051413382e3175e24844b489a503be20143e48ff3055e1e9418c848707d20f9c4ae8e1f019d027e002827106c20afc01682ff01060b2400d82a0812f148c04b401b811e01e42ce809723b201bc0e4815b031a376405f801b017a0b0c06b40978eae086a041c39f04b20b8408f83e1134a0a2c7fa81970c6e266445b8f21063e1aac35680d10851012612c862b057e200c18589a507b623a44a4886a805b001401682a1057e0d843bb827104b202441a180490d36144428f809f0cbe11842a784f102b63e2c4ef85c9070e128c03c806e80930afc3bb804906da090416f8083070e1aa42cd897b0a3e3d440e340838bc612e43bb808f00f2173c04b91af134e03f416b8d9723fa038c37c8203016501262f1877704b2109402483870b3639d40cf8d9713ae25ac29a4049884a0bec1d186b300f212c4024402d857e0d843bb82a104e209641648091023e00b41a18951134a12e4649828b1fea065c0de40798eb204ba02dc2e1160900ce45e8bcf14e205a42c8866312de01cc5aa816c804b2c840c787d0800b001410b824f006608ec1be87cd130222f458f898916ba01e41d58025066604fc2c8896f02ee09e41628d8f03da041c1a88e5c804b0014019823b00f2085c127837d0f9a260445e8b1f179e26245ae898300b60a140f281f7014631442e781970342009413c810701e639f472e835102d500960fb83ab13022f3c4c48b5d042e0ce4012821d04f501e6002824f006608ec1be87cd130222f458f811905c201e419980b10b220cf46c78279056e041c4664079800a093c019823b06fa085c3e6811913022f3c4c48dcb00b607940fb8c51100a2c546e181a1032e00d418881c31152243c0488083043e157c2bc4033800a085c1278285006601e40638333027e05dc07240c780f200cc0028217049e0a140f281f7018e00ac13c87cd17aa314416f89890342106c335866316ba0cac04790051cfa0dac13d85952089031e00281f700f200cc10b814503861f2c852822b13021a6c051902f004a09ea03cc033000a016c0d9802b027e079403c81c3021a1f2a03cc005042e00fc127805b006600ac09f81e503ee00340d983a304d21f2c09f81f7075626040c98bcf04f6173c03c4033800a085c127828502320b8401980c703ee0ccc06e80e5805609e400387cd0386260c4c489811aba2d7445e824a81bb0cf405887ca818f001408c8033042e029c015829317a9029e19c8145008b00d40e14033800a0e8c0e5803f00b600ac0198ceb1e7e0b6c13b403383661a8412782e103ca07dc775800d8f9626244c08b5d179e3e6c166400787460244003400580660014022800d04be2a340018a85014e3d2c01587cb1b7224d44c0866d0cd62f3c0128804814f00cc006825f008a2a3400280a714f502ae2df860302960d8a053c9c100560ce401a8a7d028a02440d490d50f962ebc6dc8983130219b46048bcf0c6d00d63e5898104562f3c6e181ce80670114002802b06720df401a8033014e04fc4f68a770b2202ac57387cb028a260c4c4898107922b0c5ed8c0916ba22f425c8d431a663f144888ba11e22199407e82d306b2323435582150df21dbc3bd897302fa12c408940ab8d421d1406e89990fd60c2418a8d52814f00d449a80448093351c2764033800a00cc0248caf0056047c18e8ab3028a0cf41fb4049800a32bc08f8aa9229a1a840764033806a00140158033009232ba041c28705321e9a024c11f063a051417240338ffe00ca01ac00506fa00ac1998035009229dc041808f028a0f22041c049000a011424e86a10e8a03b465740798a3e144406b836f21d2084c12e4049800a00ac01a837d008a0ce41ba80031b8a01243e587771302049c5fc4049884a00fc5368adf0a22147c0bf81cb01ae197c13690e909a207bc1098ab8806b0ccc19f8333000a01140158777006636e4336866b0f960ce44c189891302047c18e8b5d179e05144028aa303a61f22019c27525590016002800d0f9a26045e7819b000a01140068a8d17aa3d2c62881a10f9a260445e8b1f179e26245ae8003150a2704080805b0cd640140128a79046639f41a3832b072a00d42ca8109055500963598981179e103c1d5833905f601243e483a10e660092013c5151ddd009608d931b001214340b083cc800b040402d80450f9a260c4c48981181231544748b5d163e22f47e28083010e2444060812b004a08d414880c719ba164480281c5054e411403c8005004a0a440e282bd10da) (q (ReplayFast.packedGroup 6 0x1f3428d84a31306262c2e48c09189616e401180770e661fa43f583e3064d01de78b800480ab001428f851103921004078818d0b920bdc0f94027800a147c28886b314560dbc07384c3004d01264e28081153500fe002840111d900ee03686b31e3a14348d6401da5e600742524037800a0e5c107836701e23c7404e402d80061f344c08bcf005a4a5445e8aa50142260c6048bdb1ca6174c4c48b5d1b9627245568bd5003611bc1238ce900f500b64c08bcf209622f44c48b5d005a173c556402d812a2a8c25c822b155a1ddc5ea84a9047a1be200fc00506ae0a3a00dc777187900365df86a116ba405417780a10d82370c11f803701f1000e00181b30f9a26040fb8bcf0d4226245ae87270232370c145832b050a0794802800d1dd62efc0ed401185ce041c3e88983131226044758b5d163e22f42ca8593169e3f3482f84130432060426786f31d4e1e0c0624003800600445738aa9152e10545ea8ae08023001c001801113da2acc55086a105ce1f344c18981189e30244758b1f0292048c10c870d1122462c6188af48023004400186a10f9a260c4c48981189e2f6c60488d516ba2f3c643814914be1c9c00f828b0b560f947e487ed00362a4a00fca8f252a2a940f082268023007c3e68983189e321c0088194803f0014288851f0006090435087cd130626244c08c4f181223540818b5d179e321c0a48a5f0e4e06540168a171456003c14585ab06560f9444c87ed02de395c54884b90dee02a40ec8f62801f00142ef81308007003c5738aa913b2000c56387cf0b12260c4c08baf18122f3c145863715c1000e0078aa900062b9c4ec801f0f99000e0078ae715c2001428f8511000636e456f865f0316145428682052361003e002803b0f9a260c6278c0915ea1d14618800f0fd500ee3e68983189e1a846048149190e26045e7898916ba06546e28a5f00760aa494d8fc901fd00ee00287cd1306313c6438011020626045e786a1181205244c48b5d005a285c39987271316312c1c182f30a22147c112836f00760c3c14585ab07ca30340ba8171024a03f4412931b0a1a022201dc40f10ee201c32f813a8063001c867817320a900b63e68983189e1a846048149130236fc3f5910d07ca0c9c24182350a82168a015cb0d0e8a189c52b401f81020044570401b82de395a003c307000b001c015800506c209c412c801f00360ccc19e813f046e0e1c12182c90d521dc408f83e112a2164473a91ef0f62218443182510686264c458895d04a6095c3f78b290076189c315863125520bfc0e0814d0bbe12842e5819d0192216200dc01f000a001c1b0827104b20afc0188267005a0bfc2c4801b06861a6c25c803f0592023c11b83871cea0d2487b403f975e1ddc170811f180224844a889a50d561ab459a8ff500a9006e002803104ce09c4003802d05fe0d8415f8777003e1afc0158339098e00fc16480b10036198c024403f8b122ebc3bb839f04b20b8408f82c71242269431980a1100a18dc1fe899911de387c7908f091a3900c60028031068612e41b0811d057e1ddc003802b067209c41cf8259005a0e0417f88cb11a216240888baf173226644c9866d1b2e2f3c8a9807c8063007c00381450055007e002800700560d84138825905420cf409f83870592047c4a8801f1cea0d0a00fc03f000e00ac00282a108620dd43e2801f1a8e03dc12c8271027e0b2408f8951067a090c1c3833306c206943a286a10bbe2cb42c8821520e633ec23e85a901d1007e002825904e2001c01582a1027e0b241f08361067a0e1c3b88431034a1d1437882cf1cb5001e002808306660d841388259013e1644018813f06da0b7c00f838712ea254473a8343000e024403c862b05fd007e0028083006204fc1b68333013e16441388259003e0bfc315807700f30bfc16f82671a0a041c48a8b1f117a098c6c74077800a09c409f836d05be10ac0e583a3079e001c1f883431e3a01da00fc031003e027a02dc3ef109d007e041800504b22584138813f06da0b7c199859106c20e7c0488079068646bc258801f04ce2484494810718123574475887d1192345c7e289110d5a1bb402d862f166d016e16f82470522222c1b58151019500c60418333000a027c2c8836104e20964164811f07c225440188237070e1aa42b091ef1cea03244c988b306861fbc5c9862b03ea2fdc17f4031800a0b24041809f067a02f417f800504e20b8412c83e101060ccc315891d04ce158c867803100b6264c06888d30d5a00141cf86ab06c622441ca836d04b209c408f896906c2001c0ff8479068609f40f8866f1b8102f60028083067a0db412c8271023e248446083e105c20ccc04f8591073e007c8d780bd04ce041c3ec8b4f05aa345c2098219099e20b205ec7590d6602ce16d865321863ddc7ca401f92c21ed419e836d0666164459d8343097220b413381cb0bc612c4036801e813f0014041833306c209c412c803f034a16943508745013e0b2409f836d05be16444758d5310be41cc4a881f912b602cc1c3810f1cea1dc41288b29055a140480540b3800a0d840418271013e0b2409f836d0d420ccc2c882df04b21d14839847d085625843da87b7016621844cc915d0fd6189c1ed8e890b9102ce3da85e3079e0f6c0c2409f84b21d143508333073e0b8408f83e1124225442c88d5310c2) (ReplayFast.packedGroup 6 0x46002833315962af42c58e6913fa14f2000c0050072009c35f800f00060ccc3ff84c70132004404389610d6614dc3db87cf13062f6c60488e918ca01947e3806b0c5633b421f90cf1f921fa42d780c907b60a443998001066a1a3c278804707624222035c7cf13022c7c5498e8705ce445c1a88b0880cb2a94035874d00c9021e0088003001e009c01c80990666027c3e6808713062f6c6048fc7015218ac2c581991f9237a41488a6f15320b9c05b82a6815300145648329129d027e007800306662a94555862b1a0d0046001800f004e00e404c83330ffe2ab44f08acb14e2162c54d81070fa200444c0809d963e22f41314099800a0bcc1c1828118e900e60028003004e003c19987ff00d2011401c87cd13062f6c604803f18ca14dc020862b19da012686780c907b6490a020cab5004a2a4a01fc7cd130630245ed800f00060ccc552806b0c561d346df4039800a000c0228027001e0ccc5568acb1536162c3e782e7130601045ed896120aa1edc0648012804f003c00183330ffe00e401f800f00060ccc3ff80450092009c3e68983131226046278b5d117a321c29b80930c562c345ee8a97157211fc125409395260b9c14a404995c22ab45658a9b157a18ac2c588e6808b00140e5839908620aec675403f801e000c19987ff00d200e604f8039010e009c3e68983131226046278b1f117a321c29b8c091f8e00fc3158b0d14da2a5c0228071020e0d4201fcac7016a29a201cc00f00060ccc5708aad15962a6c3508092801f003c001803f01321f344c1809d009200e43e6803f0666013c17380370f9a260445e8591208a2772027c333006e013a024c0030f9a260458f88bd00720ccc5478a6500924bb43d5814e813b0ccc5568a9b05ce00dc2c8804081330244007404f930622d460489c515324b543b8894f1bd21aa459483e50bf6055a01fc005070610c41df803f067a0aec10a844508aa128c32783db009e26643f58733013201da007c003001e00e404f809d0f9a260c60480271f8e0ccc0438c4f190e260445e8989015202d454b8521157102d65ae8dcb0e8a2c3425580c30c6202c61918234815329b453186a105ce2c8201cc0050bc600e4105409d86662b845568a9b157a00ae17380b8801f0014001809f0f9a02a44c18c09004e3f1c19980870bbe010c6278c87130222f445a802b0156258414f8ee9013a0a6c1f286270522003c0e6859716120b9c1d78a9912de06ba055c0050f6e084c044402b94da298c350802b05ce161c584402780060ccc04387cd1306313c6438c09155245343508b0d0fd618c401340a9800a010c4c18c4f190e000c3ff8ae1155a2a6c53886a10021027e002838308620cf415d845507b602766f287cc8107085418982d0804b0b9c012406f93c2037c565406b93922ab4552843f006101a6021800480932a3c0d88aa2808b2aa454b8e41158d00b61f287ee804f001c55481490355000e01381f70006030410b4003804e07dc08c800303ca085c01687cd18a22f544c489810cbe0a4c20a841716ba2f3c1788b550f3a4014482806904f6012402240698f9a260c45a86a9045e4112024c005012e47c42229299051e14cc0bd8209016900b6013821703ee000c04a87d313122f545ae829300ba0a8a013c003005a27b4559802715ea1f344c1808717b630244748fc700921c1c0348ad10c56162c39890cf1f9233741ed8291003e2a841738d5d1612011c356814b01561b4c8444069806e012202ec00505e60e0c75480690889012657a87cd130622d4604900115de214c3f487eb090e2ca435483af0bf62c22013c02d156627b40018af50f9a260c4c4898118122d7458f88bd1f8e012455082e7004e2b447e4843f0e62091c1a7805589b21db2013c0950482009c1e44049800a00b40018049098e0f2401d8440809300b4001804915a22bd455987cd130630247e489ed1f8e10fc148853711e226246e58bdb00aa00ec80088530f3e155c0674055800a1afc8f8844525320a3c10480c91de209bc22f848e8093001404a8055079200ec222402d805a017403587cd130201245e78415034d01ae02e802d000601ac3e6898317b6319404080d5159501ae002838305e63aa422282b900d3128c359875700ed0176016800300ba01a401d8dd101060f6c3e688471302335496a403b8a4601ac01d4069800a00b402e8003048201a41cb820f23e2020c03785331bae4b6c6c88cb1013a3332041c003005a0174120806900f21f340668983131226045ed8c0916ba31942e9808e80f30164002406f800a000c037821123e200b402e824100d21acc78e8f190f9a26045e783050cbe01e497984a51bae4c6c0d6808d03b901e6002806f04223c643598043092a333497187bf23aa145a034c095004e37443e6898913022d745e79165162a074464a8a9880bb00140168003070601e402e806b00d2100429980eb051e3ed43cb8ef10f9a145c4c08bcf0106027628a839a81070ea487f405d800a000c0168079088a146c29180830f9a260c4c4898117b630245ae8c65011e00ee359803b0a1a017478e931a80bb023429d805d08b1023e5e78dd122ca050436e8fc71f92186c1de40838a4601e404b85831ba2020c399853918a6001422c861301ea440c1474083893e01ee002820f026901e600285a50306144428f8055088a))) (q (q (ReplayFast.packedGroup 6 0x2240024051a2720012003c00703f5013e75d8004809725b4002404787ba0012022c0070355010e94c8004808347c4002403f9f6a001201ecea9000900e66638004806b0e0c002403186620012015c2f50009009e1f680048043083c002401f8402001200ec39700090056002800105ea0fb461c800500020fb400e80150f9626245ae80050086021a00ac00500020fb400a801d88560f3a00dcbdb181200c200ac005008600042de8113023a0054037862b0b1600041d587cb1bfe2f744c189d9157212145ed8c0900621d3460d4015800a001c02180010b7a044c1d587cb130626246278bdb1812372c00a803f142e0a6c95c8ca30c6a18cc0d58027051230f43ea8ae0802b001402180010b7a1f2c4c088bd179e26245ae88fd1b96260c6048bdb189e072c089811d0096321c2c4808316aa394c0508a13097214f407e8015056208cc0c8801b01b500560028f830a4600141f6835b191a1ed406b4003800a354c6c781f5122a47ac19b4001800a000c199800106ea007c015801500d6011c2c5862b003a083c3e58bdd130611f4604897111ba1fa200ec0030666000400f801500d600ac023862b255e37fc5e54015800a00ac00f800300020dd4010820f01c200d408c821704f20b9c00281cb0666087c2c5820f00860c5c87b827b002a1ba405992f3003a4d8c1e2893e806b00140218003003e00ac010800106ea083c070811d066601bc3e5898313122f6c6048b5d00ca00d423e86e90e660c043f48f1d0c56050201ac7cb130222f44c48b5d1306164401a8a1f17b6319454982e71aba092a01acde1156900860028043003e000c1998021000a010c015801f00060ccc000837500721f2c2c8898317b6302404982fd219e18ac06483db0a0e268c4b0402b800a007c0018333000200ac26b803700d600d45e580170f96260c4c48981009e2d7445e837b05ce26f45338a6f0d5e092a015c01f000200340358bcb255e1a843a2800100d6000c19983750b22009416e8eea804b001488089ff1ac5008608c81b304f200ac0e1401f800a000c000837505e631d400f803d0502000c01087cb13122d74012403d800a000c00f87c500020dd42188d47077e31d401e8ebb089202141188189233100f600282f3011201b400083751d52045400183bf042a31d407e8333004206cc35085912136081c18b402180060014218833d05760a7c6a4863a803f0114001c00100060084028801f17fa011c3e58983131226046048dcb179e0c1401a8fc91b862f2c7858777003610fc4e28805048e1bf42be87a6806b0104000401f823a00040018021003e00f43e58983131226045ed8c0916ba2c7c45e8c65006a2acc550853715a22b0c57a8e530a7a284c3988fc7048e042c02a40358f9626245ae8981179e22f402c88fd1b8601740e88f0b0069017655e873b25361e2c05081b880b32ab45478aa30eee24aa01ec005041e0dd4021870100b201ac7da8cb1008e034c1ed91f10d6a48c424f80bb019201ec39985391c32328401e401f8042000c0ca82a9003e014603a81f680970c0c5614021800600040068bfd0102024401b8272801b03bc0024003800a00041ba833905e600341078021000604640fb8217014600d4053840f0386017c647838480070014010800d11da47c41ed8003093e1b5403d40038a361f2c4c189891302000c5ed8c0916ba00ec63283c9011e0fda010c005001a23b48f883db1d760ce4048805d0b72128c03b87330792440408c81c3006a085a006c19500420aa43e58983131226046278bcf117a321c2c4801f03ee06cc350800c803f001c2c487cb13122d744c18c0917b6313c4c08e53003e2b9c57a8c310d4201440a48bbf03f5007e6278c87179e302430d828b0c6e007c5704011800a0dbc28985330a46004421d4021800a00041798375022a3aa4044806d040e1f2c4c48b5d010e001417980890c9e00041ba8ea9022a01b410381d5032a01f4026829706361f2c4c18c4f190e260445e898916ba302428d830f00960f245738ac315ea02646788fc70ef61de401080b08097001417980890c9e00041ba8ea9022a01b410381d5032a01f4026829706361f2c4c18c4f190e26045e7898916ba30242d28303013a3744774829f2516141c95c9061009502764c088bd20a6026600282f3011214340c580490d123cfa03ec005000e0bcc19c811d0086082c1bf82a90f9623444c189891302313c47e8b5d00fa020a043c1e5062e0b32041cae71586083457a407d979e186c1458dc300f90206158837b061d01d614980a280d709e41bd823a801b003477540498a7607aa023ca9306f629a2020ca6506f62a3a00fca5b0b89000e4c18c0917b6000c86783db003d00b6318802c804f001c50b8ee703762cbc6a08026807f03ec74b400393a2000a01ccaa3154a23145544027891201d2008c0f506c9000e56880031549003e0028517040232c2001c08115950006000800f0006004408c4025800a0efc19e8082802308ec1998591002209e408382e700471f444c18981013a23aa008c005077e0cf410a831317760b42007c0030002046410b8285066601a402281c3004a09e2000c005004e003c0018333007200043e88983131226044c58bdb18122d7445e8c4b0046004401f80470082012482a4047800a0ccc1c18431067a0aec0a0875308a9) (ReplayFast.packedGroup 5 0x302473e843f0e623f247e3844f052223ac355836b02122cd200ac0010542008401c803b0085003e00082a1001e005400f83870d52002e0008005046e00e400b809b0015007e00082a10d66000400e8046802b00440028001001e0afc1508015070e024426682fe802b000415086b300d9003e00082bf0542025417f8589002a0e1c007836d003e00e4164401f800a0044354877711e63c2a007c001054200d404a8039004201ec027806d001e010c01f80f50a460d0200ac0010542025c0208078802300041b0400b80ae0bfa004c001073d001612c8001800a00e400040058012009400281b30d4207dc004821f050a00041d582170016079405187cb0e1e06844c18989130215645ae8bcf18c6297c14187c8801300240008027000a06cc00a802b0d420044215813f04f201ac2c8802300fe09ec0e1805b1ce204b2008c0050012020c0fb4009800a000401385110a3e004411c807500be058c0fa8153056a007c0044023800a005411d82850b22041c3e8802313122604174805305d62d7445e896f0cf5004601582c30092153a002c0050022009600080150056009c00e801b80ba03d40184011800a000408980111dd2285c00083ab0f9644044c18c4f181222d4643829b0c6a18cc01240118002007c00a800502260074015801b001e035c024859d0022059402d401b8f96260c604862b00361fa2012c045029209fc5738adf1dce121a00fc42704d601ba00dc58b0c5600041d587cb1a162f744c1828d005214b400d4005800200ac013801d00be00f403b807d00660014199805d0856059c037808b03c5001600a801d0002009c002802b003e015403b807d006601443e58981117a3ba4017802514da2b9c0398a9680a33ba4000802b0a961424230865f0f9600944c0815d15cd00ce000802b00aa009c00e807700fa125c002803d0d72288c285847b005e0904199805d02ce023410984c2805f000400e805f004e0054212886b005e018c1148454803f285c01987450f9626045e788bd003e0ccc2c88001002a00ac013801d00aa01742158077069a01bc002808100fa01c4033834a803f285c00091730b9e36e4288865f0a3e035c052801f034500ce01987cb130222f41998591002a00040158027003a014401e813f000a081c7344033802a00041d5808522e61f2c0198980810b285c39980010a2200ac013801d00aa01dc040854b00fa050c89a8117092e3a82041c6630015001605680048027004c0024081815e001203ec137000901ee0af800480ef08b40024075868a0012037c451000901b61c2800480cb0efc002405f84c2001202ecc030009016662c800480ab)) (q (ReplayFast.packedGroup 4 0x1aa43b88003001e001c1a1800b085639d403781b712a1002e000801106861dc43548333013625ea003c001070e1aa4005833280070034004800f000e0074001802b004e10ac0378d2703aa0f3c16081e31791000e0008009001e069400e8003000e00ac0138d271281001e00080050022003c00483330b22069400683870ee21aa411b82c90136056443082511aa6264c4ae825704a600b459484f5000d003e0088005000200241998591001a0e1c3b886a9046e006403282c9042a043c4a88c09116a25d401682ef05da0532006c009001a0004002803705fe0ccc3158021003a25843db805900260f6c06486cf0fd9000e000800500120ccc2c887b7003a01a405582ff0c56000c013801a8007004400080050d421d1404d81590006264c714400d8022001400081a50d421d1400e800f06da00241998591002a0d0c0ea81e709720bfc0068267009a041c416909b124208546278e2704910056008800500021d1400e833312c202ac17f862b00ae1fa404d8999004e387c025400f867a002600080110012003c1a1869b057d0026000800f0686005415f82a100720b2400080050022002411b838700c21aa425c8e7519020eb44a84015800a00440048001001e0d0c15f8777054200e401b82c905fe00541b6809b1e16269c4d28ba31b2e) (ReplayFast.packedGroup 0 0x28011000200240068237070e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462270 : (runProg 6 (evenMask 217) (s2462270,get4 s2462270 0) p2462270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h32 h43 h44 h51 h52 h58 h59 h61 h64 h84 h96 h107 h112 h115 h120 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462270 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3231,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z873 84),Z3949,(R u84 Z873 84),(R u84 Z873 84)⟩,(R u96 Z1519 96),(R Z2297 u61 61)⟩,⟨⟨(R u71 Z302 71),Z3443,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1067 6),Z4054,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1696,(R u112 Z2462 112)⟩,⟨⟨(R u43 Z478 43),Z3660,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u121 Z1260 121),(R Z1878 u5 5),(R u84 Z2689 84)⟩,⟨⟨(R u70 Z670 70),Z3858,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1400 u20 20) u32 32),(R u112 Z2042 112),(R u51 Z2817 51)⟩⟩,⟨⟨⟨Z35,Z3318,Z35,Z35⟩,⟨(R u84 Z926 84),Z3973,(R u84 Z926 84),(R u84 Z926 84)⟩,(R Z1557 u32 32),(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3519,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1103 70),Z4076,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1733,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z530,Z3718,Z530,Z530⟩,(R Z1293 u58 58),(R u6 Z1914 6),Z2736⟩,⟨⟨(R u7 Z706 7),Z3880,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1417,(R u121 Z2107 121),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3352,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z996 84),Z3993,(R u84 Z996 84),(R u84 Z996 84)⟩,Z1578,(R u112 Z2358 112)⟩,⟨⟨(R u65 Z405 65),Z3574,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1148 71),Z4111,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1796 u107 107) u115 115),Z2547⟩,⟨⟨Z586,Z3763,Z586,Z586⟩,Z1328,(R u70 Z1949 70),Z2761⟩,⟨⟨(R u112 Z772 112),Z3907,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1455,(R Z2164 u122 122),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3403,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1035,Z4016,Z1035,Z1035⟩,(R u1 Z1644 1),(R u43 Z2393 43)⟩,⟨⟨Z450,Z3608,Z450,Z450⟩,⟨(R u57 Z1223 57),(R Z4149 u120 120),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1841,Z2586⟩,⟨⟨Z622,Z3817,Z622,Z622⟩,Z1360,(R u71 Z1991 71),Z2797⟩,⟨⟨(R u65 Z821 65),(R Z3931 u120 120),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1488,(R u112 Z2261 112),(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3236 u59 59) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z880,Z3955,Z880,Z880⟩,Z1525,Z2303⟩,⟨⟨(R u71 Z310 71),Z3469,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1074 6),Z4060,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1707,(R u112 Z2468 112)⟩,⟨⟨(R u43 Z490 43),Z3668,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1270,Z1883,Z2703⟩,⟨⟨(R u70 Z677 70),Z3862,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1405,(R u57 (R u43 Z2067 43) 57),Z2821⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3323,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z978 84),Z3977,(R u84 Z978 84),(R u84 Z978 84)⟩,(R u96 Z1563 96),Z2334⟩,⟨⟨(R u1 Z373 1),Z3545,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1116 7),Z4083,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1743,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R Z552 u44 44),Z3724,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1300,(R u6 Z1921 6),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3884,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u84 Z1421 84),Z2124,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3373,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1001 84),Z4001,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u96 Z1616 96),Z2362⟩,⟨⟨Z421,Z3579,Z421,Z421⟩,⟨(R u71 Z1155 71),Z4118,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1800,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z596,Z3780,Z596,Z596⟩,Z1336,Z1958,Z2766⟩,⟨⟨(R u112 (R u96 Z781 96) 112),Z3911,(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,Z1462,(R Z2168 u122 122),Z3052⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3413,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1043,Z4021,Z1043,Z1043⟩,(R u1 Z1653 1),Z2398⟩,⟨⟨Z457,Z3620,Z457,Z457⟩,⟨(R u57 Z1231 57),(R Z4158 u120 120),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1848,(R Z2592 u122 122)⟩,⟨⟨Z633,Z3827,Z633,Z633⟩,Z1369,(R u71 Z2000 71),(R Z2803 u120 120)⟩,⟨⟨(R u65 Z830 65),Z3935,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,Z2265,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3256,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z889,Z3961,Z889,Z889⟩,Z1545,Z2309⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3488,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1089 70),Z4065,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1720,(R u112 Z2476 112)⟩,⟨⟨Z506,Z3690,Z506,Z506⟩,Z1275,Z1890,(R Z2721 u61 61)⟩,⟨⟨(R u7 Z691 7),Z3868,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u84 Z1409 84),(R u57 (R u43 Z2076 43) 57),Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3328,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z984 84),Z3983,(R u84 Z984 84),(R u84 Z984 84)⟩,(R u96 Z1567 96),Z2339⟩,⟨⟨(R u1 Z382 1),Z3559,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1126 7),Z4088,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u43 Z1748 43),(R u57 Z2506 57)⟩,⟨⟨Z568,Z3739,Z568,Z568⟩,(R Z1318 u122 122),Z1926,(R Z2752 u125 125)⟩,⟨⟨(R u71 Z727 71),Z3897,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1434,(R (R Z2140 u44 44) u58 58),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3380,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1006,(R Z4007 u120 120),Z1006,Z1006⟩,(R u96 Z1625 96),(R u112 Z2367 112)⟩,⟨⟨Z431,Z3586,Z431,Z431⟩,⟨(R (R Z1184 u20 20) u32 32),Z4122,(R (R Z1184 u20 20) u32 32),(R (R Z1184 u20 20) u32 32)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z604 u5 5),Z3786,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1346 u59 59),(R u7 Z1968 7),Z2771⟩,⟨⟨(R u1 Z798 1),Z3917,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1476 u125 125),(R u43 Z2185 43),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3424,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1053 u69 69),(R Z4028 u120 120),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1673 65),(R u112 Z2410 112)⟩,⟨⟨Z466,Z3635,Z466,Z466⟩,⟨Z1237,(R Z4162 u120 120),Z1237,Z1237⟩,Z1852,(R u51 Z2613 51)⟩,⟨⟨(R u6 Z648 6),Z3831,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1373,Z2005,(R u51 Z2807 51)⟩,⟨⟨(R u65 Z837 65),Z3939,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1510 96),Z2269,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3260 u125 125) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u51 Z913 51),Z3969,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1550,Z2317⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3501,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1097 70),Z4072,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1725,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R Z525 u107 107),Z3710,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1283,(R Z1901 u69 69),(R Z2726 u61 61)⟩,⟨⟨(R u7 Z700 7),Z3876,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1413 96),(R u57 Z2083 57),(R (R Z2855 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3337,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z989 84),Z3987,(R u84 Z989 84),(R u84 Z989 84)⟩,Z1572,(R Z2352 u48 48)⟩,⟨⟨(R u65 Z396 65),Z3568,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1139 71),Z4106,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u51 (R u43 Z1754 43) 51),(R u121 Z2531 121)⟩,⟨⟨Z577,Z3749,Z577,Z577⟩,Z1322,(R u70 Z1941 70),Z2756⟩,⟨⟨Z735,Z3901,Z735,Z735⟩,(R Z1451 u61 61),Z2154,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3386,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1025 u5 5),Z4011,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R u96 Z1637 96) u128 128),Z2372⟩,⟨⟨Z440,Z3596,Z440,Z440⟩,⟨(R u96 (R u84 Z1194 84) 96),Z4137,(R u96 (R u84 Z1194 84) 96),(R u96 (R u84 Z1194 84) 96)⟩,Z1831,Z2573⟩,⟨⟨Z613,Z3801,Z613,Z613⟩,Z1355,(R u7 Z1976 7),Z2786⟩,⟨⟨(R u1 Z806 1),Z3925,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1480 u125 125),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3098⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3434,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,Z4048,Z1057,Z1057⟩,(R u65 Z1682 65),(R u112 Z2418 112)⟩,⟨⟨Z472,Z3653,Z472,Z472⟩,⟨(R u121 Z1252 121),Z4166,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1869,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3839,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1379,(R Z2033 u48 48),(R u51 Z2812 51)⟩,⟨⟨Z863,Z3943,Z863,Z863⟩,Z1514,Z2280,(R (R Z3208 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z875 84),Z3950,(R u84 Z875 84),(R u84 Z875 84)⟩,(R u96 Z1520 96),(R Z2299 u61 61)⟩,⟨⟨(R u71 Z303 71),Z3445,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1069 6),Z4056,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1701,(R u112 Z2463 112)⟩,⟨⟨Z480,Z3661,Z480,Z480⟩,(R u121 Z1261 121),Z1879,(R u84 Z2693 84)⟩,⟨⟨(R u70 Z673 70),Z3859,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1402 96),(R u112 Z2048 112),(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3319,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z929 84),Z3974,(R u84 Z929 84),(R u84 Z929 84)⟩,(R Z1558 u32 32),(R Z2327 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3521,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1105,Z4078,Z1105,Z1105⟩,Z1736,(R u57 Z2493 57)⟩,⟨⟨(R Z549 u44 44),Z3719,(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1294 u58 58),(R u6 Z1915 6),Z2738⟩,⟨⟨Z709,Z3881,Z709,Z709⟩,(R u96 (R u84 Z1418 84) 96),(R u121 Z2109 121),(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3353,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z998 84),Z3994,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1579,(R u112 Z2359 112)⟩,⟨⟨(R u65 Z411 65),Z3575,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1150 71),Z4112,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1797 u107 107) u115 115),Z2548⟩,⟨⟨Z590,Z3775,Z590,Z590⟩,Z1330,(R u70 Z1950 70),Z2762⟩,⟨⟨(R u112 (R u96 Z775 96) 112),Z3908,(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,Z1457,Z2165,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3408,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1037,Z4017,Z1037,Z1037⟩,(R u1 Z1647 1),(R u43 Z2394 43)⟩,⟨⟨Z451,Z3610,Z451,Z451⟩,⟨(R u57 Z1225 57),Z4150,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1842,(R Z2588 u122 122)⟩,⟨⟨Z625,Z3823,Z625,Z625⟩,Z1365,(R u71 Z1993 71),(R Z2800 u120 120)⟩,⟨⟨(R u65 Z824 65),(R Z3932 u120 120),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1490,(R u112 Z2262 112),(R (R Z3104 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3237 u59 59) u61 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z882 84),Z3956,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1526,Z2304⟩,⟨⟨(R u71 Z311 71),Z3470,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1076 6),Z4061,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1710,(R u112 Z2470 112)⟩,⟨⟨(R u43 Z493 43),Z3670,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1271,Z1884,Z2706⟩,⟨⟨(R u70 Z679 70),Z3863,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 (R u84 Z1406 84) 96),(R u57 Z2070 57),(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3325,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z980 84),Z3978,(R u84 Z980 84),(R u84 Z980 84)⟩,(R u96 Z1564 96),Z2335⟩,⟨⟨(R u1 Z376 1),Z3546,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1118 7),Z4085,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1744,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R Z553 u44 44),Z3733,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1301,(R u6 Z1923 6),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z721 71),Z3885,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1428,Z2126,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3375,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1002 84),Z4002,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u96 Z1618 96),Z2363⟩,⟨⟨Z424,Z3582,Z424,Z424⟩,⟨(R u71 Z1156 71),(R Z4119 u120 120),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1803,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z599,Z3782,Z599,Z599⟩,Z1339,(R u7 Z1962 7),Z2767⟩,⟨⟨(R u112 (R u96 Z784 96) 112),Z3912,(R u112 (R u96 Z784 96) 112),(R u112 (R u96 Z784 96) 112)⟩,Z1465,(R Z2169 u122 122),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3415,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1045,Z4023,Z1045,Z1045⟩,(R u1 Z1659 1),(R u43 Z2399 43)⟩,⟨⟨Z459,Z3627,Z459,Z459⟩,⟨(R u57 Z1232 57),Z4159,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1849,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z638 6),Z3828,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1370,(R u71 Z2002 71),Z2804⟩,⟨⟨(R u65 Z832 65),Z3936,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1502 u32 32),(R u112 Z2266 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3257,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z896,Z3962,Z896,Z896⟩,Z1546,Z2311⟩,⟨⟨Z315,Z3489,Z315,Z315⟩,⟨(R u70 Z1091 70),Z4066,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1721,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z512,Z3696,Z512,Z512⟩,Z1277,Z1892,(R Z2722 u61 61)⟩,⟨⟨(R u7 Z694 7),Z3873,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u84 Z1410 84),(R u57 (R u43 Z2078 43) 57),Z2847⟩⟩,⟨⟨⟨Z88,Z3331,Z88,Z88⟩,⟨(R u84 Z986 84),Z3984,(R u84 Z986 84),(R u84 Z986 84)⟩,(R u96 Z1569 96),Z2346⟩,⟨⟨(R u1 Z385 1),Z3563,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1127 7),Z4089,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u51 Z1749 51),(R u121 Z2519 121)⟩,⟨⟨Z574,Z3743,Z574,Z574⟩,(R Z1319 u122 122),(R u70 Z1935 70),Z2753⟩,⟨⟨(R u71 Z729 71),Z3898,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1439,(R (R Z2141 u44 44) u58 58),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3382,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1013,(R Z4008 u120 120),Z1013,Z1013⟩,(R u96 Z1634 96),(R u112 Z2368 112)⟩,⟨⟨Z433,Z3589,Z433,Z433⟩,⟨(R (R Z1189 u20 20) u32 32),Z4133,(R (R Z1189 u20 20) u32 32),(R (R Z1189 u20 20) u32 32)⟩,(R (R Z1824 u44 44) u52 52),Z2568⟩,⟨⟨Z609,Z3787,Z609,Z609⟩,(R Z1347 u59 59),(R u7 Z1971 7),Z2776⟩,⟨⟨(R u1 Z800 1),Z3918,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1477 u125 125),(R u43 Z2188 43),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3427,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1054 u69 69),Z4029,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1675 65),(R u112 Z2411 112)⟩,⟨⟨Z468,Z3639,Z468,Z468⟩,⟨(R u121 Z1246 121),(R Z4163 u120 120),(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1854,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3833,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1374,Z2011,Z2808⟩,⟨⟨Z840,Z3940,Z840,Z840⟩,(R u96 Z1511 96),(R Z2273 u107 107),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3261 u125 125) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u51 Z916 51),Z3970,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1552,Z2320⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3505,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1099 70),(R Z4073 u120 120),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1727,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R Z526 u107 107),Z3712,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1286,Z1905,Z2729⟩,⟨⟨(R u7 Z701 7),Z3877,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1414 96),(R u121 Z2096 121),(R (R Z2857 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3339,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z990 84),Z3988,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1573,(R Z2353 u48 48)⟩,⟨⟨(R u65 Z399 65),Z3569,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1142 71),Z4108,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u51 (R u43 Z1760 43) 51),(R u121 Z2532 121)⟩,⟨⟨Z578,Z3750,Z578,Z578⟩,Z1323,(R u70 Z1944 70),Z2758⟩,⟨⟨Z739,Z3902,Z739,Z739⟩,(R Z1452 u61 61),Z2156,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3388,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1027 u5 5),Z4012,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R u96 Z1638 96) u128 128),Z2374⟩,⟨⟨Z442,Z3599,Z442,Z442⟩,⟨(R u96 (R u84 Z1200 84) 96),Z4138,(R u96 (R u84 Z1200 84) 96),(R u96 (R u84 Z1200 84) 96)⟩,Z1836,Z2579⟩,⟨⟨Z616,Z3803,Z616,Z616⟩,Z1357,(R u7 Z1977 7),Z2787⟩,⟨⟨(R u1 Z808 1),Z3926,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1481,(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3437,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1060 6),Z4049,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1687,Z2422⟩,⟨⟨Z473,Z3654,Z473,Z473⟩,⟨(R u121 Z1255 121),Z4167,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1874 u5 5),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3840,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1385,(R Z2035 u48 48),(R u51 Z2813 51)⟩,⟨⟨(R Z866 u20 20),Z3944,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1516,Z2281,(R (R Z3209 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z876,Z3951,Z876,Z876⟩,(R u96 Z1522 96),(R Z2301 u61 61)⟩,⟨⟨(R u71 Z308 71),Z3446,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1071 6),Z4058,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1704,(R u112 Z2465 112)⟩,⟨⟨(R u43 Z481 43),Z3663,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1263,Z1880,(R (R Z2694 u115 115) u120 120)⟩,⟨⟨(R u70 Z674 70),Z3860,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u84 Z1403 84),(R Z2060 u120 120),(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3320,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z935,Z3975,Z935,Z935⟩,(R u96 Z1561 96),(R Z2328 u125 125)⟩,⟨⟨Z368,Z3524,Z368,Z368⟩,⟨Z1110,Z4079,Z1110,Z1110⟩,Z1741,(R u57 Z2496 57)⟩,⟨⟨(R Z550 u44 44),Z3721,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1295 u58 58),(R u6 Z1918 6),Z2742⟩,⟨⟨(R u71 Z714 71),Z3882,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 (R u84 Z1419 84) 96),Z2117,(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z141,Z3359,Z141,Z141⟩,⟨(R u84 Z999 84),Z3997,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1586,Z2360⟩,⟨⟨(R u65 Z412 65),Z3577,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1152 71),Z4114,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1798 u107 107) u115 115),Z2551⟩,⟨⟨Z592,Z3776,Z592,Z592⟩,Z1333,(R u70 Z1951 70),Z2764⟩,⟨⟨(R u96 Z777 96),Z3909,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1459,(R Z2166 u122 122),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3410,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1039,Z4018,Z1039,Z1039⟩,(R u1 Z1649 1),(R u43 Z2395 43)⟩,⟨⟨Z453,Z3611,Z453,Z453⟩,⟨(R u57 Z1226 57),Z4151,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1843,(R Z2589 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3825,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1366,(R u71 Z1994 71),(R Z2801 u120 120)⟩,⟨⟨(R u65 Z826 65),Z3933,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1491,Z2263,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3254,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z884 84),Z3957,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1532,Z2306⟩,⟨⟨(R u71 Z312 71),Z3472,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1077 6),Z4062,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1715,(R u112 Z2472 112)⟩,⟨⟨Z495,Z3675,Z495,Z495⟩,Z1272,Z1886,Z2707⟩,⟨⟨Z682,Z3864,Z682,Z682⟩,(R u96 Z1407 96),(R u57 Z2072 57),(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3326,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z981 84),Z3979,(R u84 Z981 84),(R u84 Z981 84)⟩,(R u96 Z1565 96),Z2336⟩,⟨⟨(R u1 Z377 1),Z3550,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1122 7),(R Z4086 u120 120),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1745,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z554,Z3735,Z554,Z554⟩,Z1307,(R u6 Z1924 6),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z723 71),Z3895,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1430,Z2135,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z189,Z3376,Z189,Z189⟩,⟨(R u84 Z1003 84),Z4005,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u96 Z1619 96),Z2365⟩,⟨⟨Z425,Z3583,Z425,Z425⟩,⟨Z1158,Z4120,Z1158,Z1158⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z601 u5 5),Z3783,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1344 u59 59),(R u7 Z1965 7),Z2768⟩,⟨⟨Z792,Z3915,Z792,Z792⟩,Z1466,(R u43 Z2181 43),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3417,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1048,Z4025,Z1048,Z1048⟩,Z1661,(R u43 Z2401 43)⟩,⟨⟨Z460,Z3632,Z460,Z460⟩,⟨(R u57 Z1234 57),Z4160,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1850,(R u51 Z2607 51)⟩,⟨⟨(R u6 Z641 6),Z3829,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1371,(R u71 Z2003 71),(R Z2805 u120 120)⟩,⟨⟨(R u65 Z834 65),Z3937,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1508 96),(R u112 Z2267 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3258 u125 125) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z3965,Z898,Z898⟩,Z1547,Z2313⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3491,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1093 70),Z4068,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1722,(R u112 Z2483 112)⟩,⟨⟨(R Z522 u107 107),Z3707,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1280,Z1895,(R Z2724 u61 61)⟩,⟨⟨(R u7 Z695 7),Z3874,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1411,(R u57 (R u43 Z2080 43) 57),(R (R Z2853 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3333,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z987 84),Z3985,(R u84 Z987 84),(R u84 Z987 84)⟩,(R u96 Z1570 96),Z2348⟩,⟨⟨(R u1 Z386 1),Z3564,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1129 7),Z4102,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u43 Z1751 43),(R u121 Z2522 121)⟩,⟨⟨Z575,Z3745,Z575,Z575⟩,(R Z1320 u122 122),(R u70 Z1938 70),Z2754⟩,⟨⟨(R u71 Z730 71),Z3899,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1440,(R Z2142 u58 58),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3384,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1019,Z4009,Z1019,Z1019⟩,(R (R u96 Z1635 96) u128 128),(R u112 Z2369 112)⟩,⟨⟨Z434,Z3591,Z434,Z434⟩,⟨(R u84 Z1190 84),Z4135,(R u84 Z1190 84),(R u84 Z1190 84)⟩,(R (R Z1825 u44 44) u52 52),Z2570⟩,⟨⟨Z610,Z3789,Z610,Z610⟩,(R Z1348 u59 59),(R u7 Z1973 7),Z2784⟩,⟨⟨(R u1 Z802 1),Z3921,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1478 u125 125),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3086⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3432,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1055 u69 69),Z4030,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1676 65),(R u112 Z2412 112)⟩,⟨⟨Z469,Z3641,Z469,Z469⟩,⟨(R u121 Z1249 121),(R Z4164 u120 120),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1860,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z651 6),Z3835,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1375,Z2017,Z2810⟩,⟨⟨Z845,Z3941,Z845,Z845⟩,Z1512,Z2276,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3263 u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z919 u20 20),(R Z3971 u120 120),(R Z919 u20 20),(R Z919 u20 20)⟩,Z1553,(R Z2323 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3506,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1100 70),Z4074,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1730,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z527,Z3713,Z527,Z527⟩,(R Z1291 u58 58),(R u6 Z1909 6),Z2730⟩,⟨⟨(R u7 Z703 7),Z3878,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u84 Z1415 84),(R u121 Z2098 121),Z2862⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3341,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z992 84),Z3991,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1575,(R u112 Z2356 112)⟩,⟨⟨(R u65 Z402 65),Z3570,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1144 71),(R Z4109 u120 120),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u51 (R u43 Z1763 43) 51),(R Z2537 u115 115)⟩,⟨⟨Z579,Z3754,Z579,Z579⟩,Z1325,(R u70 Z1946 70),Z2759⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3903,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,(R Z1453 u61 61),Z2158,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3390,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1032,Z4013,Z1032,Z1032⟩,(R (R u96 Z1639 96) u128 128),Z2380⟩,⟨⟨Z443,Z3602,Z443,Z443⟩,⟨Z1216,Z4139,Z1216,Z1216⟩,Z1837,Z2580⟩,⟨⟨Z618,Z3805,Z618,Z618⟩,Z1358,(R u7 Z1978 7),Z2788⟩,⟨⟨(R u1 Z809 1),Z3929,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1486,(R (R u43 Z2196 43) u59 59),(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3439,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1063 6),Z4051,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1693,Z2424⟩,⟨⟨Z474,Z3656,Z474,Z474⟩,(R u121 Z1257 121),(R Z1875 u5 5),Z2687⟩,⟨⟨(R u70 Z667 70),Z3841,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1391,Z2038,Z2814⟩,⟨⟨(R Z868 u20 20),Z3947,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1517,Z2283,(R (R Z3210 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z878,Z3952,Z878,Z878⟩,(R u96 Z1523 96),(R Z2302 u61 61)⟩,⟨⟨(R u71 Z309 71),Z3465,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1073 6),(R Z4059 u120 120),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1705,(R u112 Z2466 112)⟩,⟨⟨(R u43 Z484 43),Z3665,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1269,Z1881,Z2700⟩,⟨⟨(R u70 Z676 70),Z3861,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1404,Z2064,Z2820⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3321,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z950 u115 115),Z3976,(R Z950 u115 115),(R Z950 u115 115)⟩,(R u96 Z1562 96),Z2329⟩,⟨⟨(R u1 Z370 1),Z3525,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1113 7),Z4081,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1742,(R u57 Z2497 57)⟩,⟨⟨(R Z551 u44 44),Z3722,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1297,(R u6 Z1920 6),Z2745⟩,⟨⟨(R u71 Z717 71),Z3883,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1420 96),Z2122,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3372,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1000 84),Z3998,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u96 Z1614 96),Z2361⟩,⟨⟨Z417,Z3578,Z417,Z417⟩,⟨(R u71 Z1153 71),Z4116,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1799,Z2560⟩,⟨⟨Z593,Z3778,Z593,Z593⟩,Z1334,Z1952,Z2765⟩,⟨⟨(R u112 Z778 112),Z3910,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1460,(R Z2167 u122 122),(R (R Z3050 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3412,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1041,Z4020,Z1041,Z1041⟩,(R u1 Z1650 1),Z2396⟩,⟨⟨Z454,Z3613,Z454,Z454⟩,⟨(R u57 Z1229 57),Z4152,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1847,(R Z2591 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3826,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1367,(R u71 Z1999 71),(R Z2802 u120 120)⟩,⟨⟨(R u65 Z828 65),Z3934,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1499,Z2264,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3255,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z886 84),Z3958,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1534,Z2307⟩,⟨⟨(R u71 Z313 71),Z3475,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1086 70),Z4063,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1716,(R u112 Z2474 112)⟩,⟨⟨Z503,Z3689,Z503,Z503⟩,Z1274,Z1889,Z2712⟩,⟨⟨Z686,Z3866,Z686,Z686⟩,(R u96 Z1408 96),(R u57 Z2074 57),Z2830⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3327,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z983 84),Z3980,(R u84 Z983 84),(R u84 Z983 84)⟩,(R u96 Z1566 96),Z2337⟩,⟨⟨(R u1 Z379 1),Z3551,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1124 7),Z4087,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1746,(R u57 Z2505 57)⟩,⟨⟨Z563,Z3737,Z563,Z563⟩,(R Z1317 u122 122),(R u6 Z1925 6),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z726 71),Z3896,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1433,(R (R Z2138 u44 44) u58 58),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3378,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1004,Z4006,Z1004,Z1004⟩,(R u96 Z1621 96),(R u112 Z2366 112)⟩,⟨⟨Z428,Z3585,Z428,Z428⟩,⟨Z1163,Z4121,Z1163,Z1163⟩,(R Z1821 u44 44),(R Z2566 u58 58)⟩,⟨⟨(R Z602 u5 5),Z3784,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1345 u59 59),(R u7 Z1967 7),Z2770⟩,⟨⟨(R u1 Z795 1),Z3916,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1468,(R u43 Z2183 43),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3422,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1051 u69 69),Z4027,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1670 65),(R Z2406 u48 48)⟩,⟨⟨Z463,Z3633,Z463,Z463⟩,⟨(R u57 Z1235 57),Z4161,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1851,(R u51 Z2610 51)⟩,⟨⟨(R u6 Z642 6),Z3830,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1372,(R u71 Z2004 71),Z2806⟩,⟨⟨(R u65 Z835 65),Z3938,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1509 96),(R u112 Z2268 112),(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3259 u125 125) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u51 Z911 51),Z3966,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1549,Z2315⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3495,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1095 70),Z4070,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1724,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R Z524 u107 107),Z3708,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1281,(R Z1900 u69 69),(R Z2725 u61 61)⟩,⟨⟨(R u7 Z697 7),Z3875,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 (R u84 Z1412 84) 96),(R u57 Z2081 57),(R (R Z2854 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3335,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z988 84),Z3986,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1571,(R Z2351 u48 48)⟩,⟨⟨Z391,Z3566,Z391,Z391⟩,⟨(R u7 Z1130 7),Z4104,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u51 Z1752 51),(R u121 Z2523 121)⟩,⟨⟨Z576,Z3746,Z576,Z576⟩,(R Z1321 u122 122),(R u70 Z1940 70),Z2755⟩,⟨⟨(R u71 Z732 71),Z3900,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1450 u61 61),(R (R Z2143 u44 44) u58 58),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3385,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1022,Z4010,Z1022,Z1022⟩,(R (R u96 Z1636 96) u128 128),(R u112 Z2371 112)⟩,⟨⟨Z437,Z3593,Z437,Z437⟩,⟨(R u96 Z1191 96),(R Z4136 u120 120),(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1828,Z2571⟩,⟨⟨Z612,Z3791,Z612,Z612⟩,Z1349,(R u7 Z1974 7),Z2785⟩,⟨⟨(R u1 Z804 1),Z3922,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1479 u125 125),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3087⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3433,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1056 u69 69),Z4031,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1681 65),(R u112 Z2416 112)⟩,⟨⟨Z471,Z3652,Z471,Z471⟩,⟨(R u121 Z1251 121),Z4165,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1866,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z653 6),Z3837,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1378,Z2023,(R u51 Z2811 51)⟩,⟨⟨Z854,Z3942,Z854,Z854⟩,Z1513,Z2278,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3317,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z925 84),(R Z3972 u120 120),(R u84 Z925 84),(R u84 Z925 84)⟩,(R Z1555 u32 32),(R Z2325 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3517,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1102 70),Z4075,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1731,Z2488⟩,⟨⟨Z529,Z3716,Z529,Z529⟩,(R Z1292 u58 58),(R u6 Z1912 6),Z2732⟩,⟨⟨(R u7 Z704 7),Z3879,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u84 Z1416 84),(R u121 Z2100 121),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3351,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z995 84),Z3992,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1576,(R u112 Z2357 112)⟩,⟨⟨(R u65 Z403 65),Z3572,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1146 71),Z4110,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1773,Z2541⟩,⟨⟨Z580,Z3756,Z580,Z580⟩,Z1327,(R u70 Z1947 70),Z2760⟩,⟨⟨(R u96 Z771 96),Z3904,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1454 u61 61),Z2161,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3401,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1034,Z4014,Z1034,Z1034⟩,Z1640,Z2382⟩,⟨⟨Z448,Z3606,Z448,Z448⟩,⟨(R u57 Z1220 57),Z4148,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1839,Z2583⟩,⟨⟨Z619,Z3806,Z619,Z619⟩,Z1359,(R u71 Z1988 71),Z2796⟩,⟨⟨(R u1 Z811 1),Z3930,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1487,(R u112 Z2260 112),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3441,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1065 6),Z4052,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1695,(R Z2434 u107 107)⟩,⟨⟨Z477,Z3658,Z477,Z477⟩,(R u121 Z1258 121),(R Z1876 u5 5),(R u84 Z2688 84)⟩,⟨⟨(R u70 Z668 70),Z3854,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1396 u20 20) u32 32),(R u112 Z2039 112),Z2815⟩,⟨⟨(R u84 Z872 84),Z3948,(R u84 Z872 84),(R u84 Z872 84)⟩,(R u96 Z1518 96),Z2287,Z3211⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462270 ok2462270)
