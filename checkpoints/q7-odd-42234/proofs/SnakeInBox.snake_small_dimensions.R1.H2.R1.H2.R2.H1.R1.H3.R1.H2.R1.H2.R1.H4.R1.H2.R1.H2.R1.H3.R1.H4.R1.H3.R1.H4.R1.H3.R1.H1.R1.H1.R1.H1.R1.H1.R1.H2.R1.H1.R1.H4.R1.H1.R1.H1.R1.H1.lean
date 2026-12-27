import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2462266 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 68727060930667) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 3227975) (lf 2886000675) (lf 2886000675)) (node (lf 136901614280873) (lf 119860189937736) (lf 136901614280873) (lf 136901614280873)) (lf 53331750395977)) (node (node (lf 647199) (lf 1144046262788374734) (lf 647199) (lf 647199)) (node (lf 31338833158153) (lf 3309933) (lf 31338833158153) (lf 31338833158153)) (lf 69823216705591) (lf 12765570287405265141786)) (node (node (lf 7822230220957683957892) (lf 17114710238) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8707709976289488486564) (lf 16912449541) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 46734412161093) (lf 15101321423)) (node (node (lf 2214830107) (lf 3391779) (lf 2214830107) (lf 2214830107)) (node (lf 31339638579221) (lf 16912621692) (lf 31339638579221) (lf 31339638579221)) (lf 12175328519692063703115) (lf 125909316706469))) (node (node (node (lf 873787397950718084) (lf 110016824881924623630434348) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528088969251) (lf 3457359) (lf 55528088969251) (lf 55528088969251)) (node (lf 11584834534455803985946) (lf 123159932829786) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132506252353737)) (node (node (lf 401425) (lf 132507192107241) (lf 401425) (lf 401425)) (node (lf 8560118005452542083208) (lf 3449251) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 105015911309487) (lf 51133398294605)) (node (node (lf 6715326495144419672198) (lf 3482023) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11745452199) (lf 12483354682) (lf 11745452199) (lf 11745452199)) (lf 125908377247941) (lf 53332689952801)) (node (node (lf 12684894365) (lf 3244331) (lf 12684894365) (lf 12684894365)) (node (lf 103916265447573) (lf 139648178307096) (lf 103916265447573) (lf 103916265447573)) (lf 5167996997) (lf 1612349146315407398))) (node (node (node (lf 1368199) (lf 139104127590605) (lf 1368199) (lf 1368199)) (node (lf 125906229469349) (lf 3359067) (lf 125906229469349) (lf 125906229469349)) (node (lf 846779546229620890) (lf 138553766936676) (lf 846779546229620890) (lf 846779546229620890)) (lf 1531274456545771588)) (node (node (lf 10134659219) (lf 811091) (lf 10134659219) (lf 10134659219)) (node (lf 129204227498147) (lf 3539327) (lf 129204227498147) (lf 129204227498147)) (lf 12685025441) (lf 123709890977949)) (node (node (lf 101715094462613) (lf 3244303) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030849709) (lf 2031751) (lf 132503030849709) (lf 132503030849709)) (lf 1646665) (lf 123709957996704)) (node (node (lf 6375858207) (lf 3359031) (lf 6375858207) (lf 6375858207)) (node (lf 11437260579116744491030) (lf 109963242962996) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15906513101) (lf 1080992018976014504))) (node (node (node (lf 9887797121271134814212) (lf 69826572574799) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 96218610196643) (lf 3457381) (lf 96218610196643) (lf 96218610196643)) (lf 103916399665325) (lf 1622166)) (node (node (lf 83417800140907063963435012) (lf 208915598639164) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094042157) (lf 13422362629) (lf 4094042157) (lf 4094042157)) (lf 6644392003) (lf 9298167940976811278492)) (node (node (lf 50031738707987) (lf 3473689) (lf 50031738707987) (lf 50031738707987)) (node (lf 3691405331) (lf 13422960712) (lf 3691405331) (lf 3691405331)) (lf 128106595131529) (lf 15772442787)) (node (node (lf 53328528777241) (lf 3277117) (lf 53328528777241) (lf 53328528777241)) (node (lf 1405154423445192728) (lf 128655075131446) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 100949364644900102929465414) (lf 131407546245347)))) (node (node (node (node (lf 548883) (lf 59930565189709) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 3424585) (lf 11208532131) (lf 11208532131)) (node (lf 16711622809) (lf 131954818023496) (lf 16711622809) (lf 16711622809)) (lf 101553310987325458780586000)) (node (node (lf 1433745) (lf 1144046262788145326) (lf 1433745) (lf 1433745)) (node (lf 10920724719606218145800) (lf 3408241) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 69823216672799) (lf 122610245001371)) (node (node (lf 30238650343447) (lf 140203706269886) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228259887) (lf 139271) (lf 4228259887) (lf 4228259887)) (lf 97926090784102505085681668) (lf 140202833862815)) (node (node (lf 2214830101) (lf 3178789) (lf 2214830101) (lf 2214830101)) (node (lf 33538930286629) (lf 98966247473176) (lf 33538930286629) (lf 33538930286629)) (lf 120410282221763) (lf 130307497435301))) (node (node (node (lf 303109) (lf 132507057873101) (lf 303109) (lf 303109)) (node (lf 55528894308389) (lf 3342673) (lf 55528894308389) (lf 55528894308389)) (node (lf 105016045559979) (lf 16644784218) (lf 105016045559979) (lf 105016045559979)) (lf 8855446076609906933904)) (node (node (lf 1450129) (lf 132507192074417) (lf 1450129) (lf 1450129)) (node (lf 32438613270563) (lf 3391869) (lf 32438613270563) (lf 32438613270563)) (lf 140200551866527) (lf 68725718605853)) (node (node (lf 31338296188951) (lf 3178761) (lf 31338296188951) (lf 31338296188951)) (node (lf 16040452263) (lf 14228185172) (lf 16040452263) (lf 16040452263)) (lf 8412670172895966150788) (lf 1585320401457348640)) (node (node (lf 14832607389) (lf 3457325) (lf 14832607389) (lf 14832607389)) (node (lf 828761849185206420) (lf 109962437656616) (lf 828761849185206420) (lf 828761849185206420)) (lf 6241787981) (lf 136905372803301))) (node (node (node (lf 79791760533807327459983364) (lf 8855504637150434525356) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526037914533249156) (lf 3277149) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 33539064504349) (lf 138554169589866) (lf 33539064504349) (lf 33539064504349)) (lf 1531274456545656852)) (node (node (lf 12013723795) (lf 1859763) (lf 12013723795) (lf 12013723795)) (node (lf 129205167055019) (lf 1089553) (lf 129205167055019) (lf 129205167055019)) (lf 104466222612640) (lf 139103053766861)) (node (node (lf 6789122479188201341064) (lf 3522835) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11879686313) (lf 17046757502) (lf 11879686313) (lf 11879686313)) (lf 44535120437257) (lf 7181475939)) (node (node (lf 12819112095) (lf 3522871) (lf 12819112095) (lf 12819112095)) (node (lf 100617327796375) (lf 125356405981236) (lf 100617327796375) (lf 100617327796375)) (lf 8707854109071898132676) (lf 61030211084363))) (node (node (node (lf 1417349) (lf 7449960495) (lf 1417349) (lf 1417349)) (node (lf 783718705347707014) (lf 3408231) (lf 783718705347707014) (lf 783718705347707014)) (lf 139100906021021) (lf 52233044189267)) (node (node (lf 99516071190675) (lf 16980476092) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315365933) (lf 14630469637) (lf 7315365933) (lf 7315365933)) (lf 15235326147) (lf 53332690034767)) (node (node (lf 120407194837147) (lf 3195163) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550840499) (lf 14630920282) (lf 12550840499) (lf 12550840499)) (lf 8560226109437932765320) (lf 59930162520101)) (node (node (lf 10805829785) (lf 3309887) (lf 10805829785) (lf 10805829785)) (node (lf 101717107974297) (lf 139650191573046) (lf 101717107974297) (lf 101717107974297)) (lf 16040730831) (lf 130307900137643)))) (node (node (node (node (lf 1335429) (lf 68727060930661) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 3162443) (lf 11476983971) (lf 11476983971)) (node (lf 34638710399019) (lf 119860995244116) (lf 34638710399019) (lf 34638710399019)) (lf 123709085573325)) (node (node (lf 1695879) (lf 62129856946225) (lf 1695879) (lf 1695879)) (node (lf 97318121808009) (lf 3506545) (lf 97318121808009) (lf 97318121808009)) (lf 12819325103) (lf 999920078253801626)) (node (node (lf 10268893331) (lf 3219847) (lf 10268893331) (lf 10268893331)) (node (lf 7449468971) (lf 10201653272) (lf 7449468971) (lf 7449468971)) (lf 117111478853827) (lf 140202699612367)) (node (node (lf 6241361941) (lf 3375401) (lf 6241361941) (lf 6241361941)) (node (lf 11363464596172608782356) (lf 116558433779736) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129206509461699) (lf 1062975421309026468))) (node (node (node (lf 1351813) (lf 130307900350637) (lf 1351813) (lf 1351813)) (node (lf 95119098552483) (lf 3277139) (lf 95119098552483) (lf 95119098552483)) (node (lf 103916399583387) (lf 128657893703776) (lf 103916399583387) (lf 103916399583387)) (lf 5704933395)) (node (node (lf 1812111379) (lf 132507057660081) (lf 1812111379) (lf 1812111379)) (node (lf 58827831861283) (lf 3506557) (lf 58827831861283) (lf 58827831861283)) (lf 12819341497) (lf 68725987057741)) (node (node (lf 84626873552489231146975240) (lf 3178765) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 26941189365801) (lf 15033491552) (lf 26941189365801) (lf 26941189365801)) (lf 5302198343) (lf 123710025212113)) (node (node (lf 2214846487) (lf 3244337) (lf 2214846487) (lf 2214846487)) (node (lf 34638441930791) (lf 125355600674856) (lf 34638441930791) (lf 34638441930791)) (lf 7315628109) (lf 136904835899561))) (node (node (node (lf 7379382255801213173892) (lf 1957999) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2751782947) (lf 3408225) (lf 2751782947) (lf 2751782947)) (node (lf 68723570810925) (lf 139654083887216) (lf 68723570810925) (lf 68723570810925)) (lf 14765695124)) (node (node (lf 29138736029715) (lf 2039992) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944579064430763) (lf 11274616837) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1597507) (lf 123709890928797)) (node (node (lf 828750302635278472) (lf 3277077) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8855234388183685070992) (lf 11275477032) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1477224663142154248) (lf 811075)) (node (node (lf 14966579355) (lf 3277113) (lf 14966579355) (lf 14966579355)) (node (lf 828762948696850582) (lf 138550545711156) (lf 828762948696850582) (lf 828762948696850582)) (lf 6376005711) (lf 59930564976683))) (node (node (node (lf 1679533) (lf 8523735087) (lf 1679533) (lf 1679533)) (node (lf 1384489) (lf 3539303) (lf 1384489) (lf 1384489)) (lf 16980091053) (lf 51133398278171)) (node (node (lf 117110136283283) (lf 2089087) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992683) (lf 15301640197) (lf 12684992683) (lf 12684992683)) (lf 1017924579749298371) (lf 69825498701855)) (node (node (lf 102815008776339) (lf 3522845) (lf 102815008776339) (lf 102815008776339)) (node (lf 12282388643) (lf 15302008932) (lf 12282388643) (lf 12282388643)) (lf 1663051) (lf 1603340847750594596)) (node (node (lf 15100813469) (lf 3391811) (lf 15100813469) (lf 15100813469)) (node (lf 16711622839) (lf 123157785346106) (lf 16711622839) (lf 16711622839)) (lf 14966972615) (lf 129207851638955)))) (node (node (node (node (lf 1597575) (lf 68727060930605) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 3293515) (lf 15235113123) (lf 15235113123)) (node (lf 34638576115739) (lf 131955623329876) (lf 34638576115739) (lf 34638576115739)) (lf 132506252353743)) (node (node (lf 927837191354318982) (lf 13577312605488510795824) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521225897) (lf 3473779) (lf 128105521225897) (lf 128105521225897)) (lf 12819292319) (lf 53332555817045)) (node (node (lf 100615985488019) (lf 3326211) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702699) (lf 12080701492) (lf 11879702699) (lf 11879702699)) (lf 125908377182403) (lf 9371954918371161129118)) (node (node (lf 10537361557) (lf 3506473) (lf 10537361557) (lf 10537361557)) (node (lf 101716973740197) (lf 128653061865496) (lf 101716973740197) (lf 101716973740197)) (lf 1053955576194228418) (lf 6644359207))) (node (node (node (lf 319495) (lf 132507057823949) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 3424597) (lf 125905692565667) (lf 125905692565667)) (node (lf 102816351084699) (lf 139653010145376) (lf 102816351084699) (lf 102816351084699)) (lf 1744981)) (node (node (lf 5570224147) (lf 8892402629997261095088) (lf 5570224147) (lf 5570224147)) (node (lf 96218878664867) (lf 3408255) (lf 96218878664867) (lf 96218878664867)) (lf 12819308705) (lf 105180088500219139439820828)) (node (node (lf 10330428900450345598984) (lf 3293453) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11216124826914795126800) (lf 15704580202) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 13490512067) (lf 123709958095056)) (node (node (lf 4228112411) (lf 3424565) (lf 4228112411) (lf 4228112411)) (node (lf 11437260579666835947558) (lf 138549740404776) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14832738507) (lf 132506789159081))) (node (node (node (lf 630801) (lf 62129856929839) (lf 630801) (lf 630801)) (node (lf 3154436131) (lf 3514795) (lf 3154436131) (lf 3154436131)) (lf 12685107381) (lf 14966907031)) (node (node (lf 29139004497941) (lf 2072701) (lf 29139004497941) (lf 29139004497941)) (node (lf 3020251173) (lf 12214255621) (lf 3020251173) (lf 3020251173)) (lf 6644342851) (lf 139103053717661)) (node (node (lf 50029859676187) (lf 3277079) (lf 50029859676187) (lf 50029859676187)) (node (lf 3557187619) (lf 12215001142) (lf 3557187619) (lf 3557187619)) (lf 128107132035271) (lf 15772459235)) (node (node (lf 8191210140627843104918) (lf 3440955) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 31339772813353) (lf 116560447045686) (lf 31339772813353) (lf 31339772813353)) (lf 7449731147) (lf 13355938164705535475786))) (node (node (node (lf 647185) (lf 140203907735759) (lf 647185) (lf 647185)) (node (lf 26940786663433) (lf 3457387) (lf 26940786663433) (lf 26940786663433)) (lf 9298010295745849426076) (lf 12765570287955625001034)) (node (node (lf 117110136348821) (lf 210015244501054) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906250925) (lf 16107044869) (lf 15906250925) (lf 15906250925)) (lf 55530236715075) (lf 15101321435)) (node (node (lf 837756402579759250) (lf 3211553) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 6863008549520194945170) (lf 16107315312) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 58829979639883) (lf 130307766132963)) (node (node (lf 2617548835) (lf 3227973) (lf 2617548835) (lf 2617548835)) (node (lf 12416622761) (lf 16644522042) (lf 12416622761) (lf 12416622761)) (lf 1712209) (lf 1062978719843958954))))) (node (node (node (node (node (lf 155655) (lf 62129722712141) (lf 155655) (lf 155655)) (node (lf 3422871587) (lf 3342663) (lf 3422871587) (lf 3422871587)) (node (lf 136901614280857) (lf 123158724870216) (lf 136901614280857) (lf 136901614280857)) (lf 62127843418185)) (node (node (lf 647215) (lf 1144046262788374702) (lf 647215) (lf 647215)) (node (lf 10920724719606218145828) (lf 3342701) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 69823216705583) (lf 122610379350219)) (node (node (lf 7822230220957885309060) (lf 17114710206) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1433647) (lf 16912523388) (lf 1433647) (lf 1433647)) (lf 55530505183301) (lf 17114603743)) (node (node (lf 1946378261) (lf 3424547) (lf 1946378261) (lf 1946378261)) (node (lf 33538661834789) (lf 17046683665) (lf 33538661834789) (lf 33538661834789)) (lf 113813212455107) (lf 130307766132933))) (node (node (node (lf 1089541) (lf 110016824868412175078228012) (lf 1089541) (lf 1089541)) (node (lf 55528894275619) (lf 3178833) (lf 55528894275619) (lf 55528894275619)) (node (lf 11584825526706189451290) (lf 125358956118106) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 8265082710607389065360)) (node (node (lf 663569) (lf 132507192107217) (lf 663569) (lf 663569)) (node (lf 8560118009301034123400) (lf 3187075) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 105015911309471) (lf 68725718605909)) (node (node (lf 1253401) (lf 3514795) (lf 1253401) (lf 1253401)) (node (lf 12819226795) (lf 13422362631) (lf 12819226795) (lf 12819226795)) (lf 7822338331541218279556) (lf 53332555735073)) (node (node (lf 14832378013) (lf 3260715) (lf 14832378013) (lf 14832378013)) (node (lf 103915996881045) (lf 98967321215016) (lf 103915996881045) (lf 103915996881045)) (lf 6241755211) (lf 196819158614054))) (node (node (node (lf 1630343) (lf 139104127590573) (lf 1630343) (lf 1630343)) (node (lf 125906229502117) (lf 3391835) (lf 125906229502117) (lf 125906229502117)) (node (lf 855786745484361882) (lf 139653278580836) (lf 855786745484361882) (lf 855786745484361882)) (lf 1531274456545771540)) (node (node (lf 10403094675) (lf 811059) (lf 10403094675) (lf 10403094675)) (node (lf 129205167038635) (lf 1089543) (lf 129205167038635) (lf 129205167038635)) (lf 12416589985) (lf 121510733455565)) (node (node (lf 88520954929289) (lf 3260687) (lf 88520954929289) (lf 88520954929289)) (node (lf 11879702697) (lf 16912449543) (lf 11879702697) (lf 11879702697)) (lf 44535120453701) (lf 123709823778976)) (node (node (lf 86441664369572614550798358) (lf 3408183) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 101717107957911) (lf 116560312827956) (lf 101717107957911) (lf 101717107957911)) (lf 14832738501) (lf 1117020815994978472))) (node (node (node (lf 1286289) (lf 69826572574767) (lf 1286289) (lf 1286289)) (node (lf 100616656707747) (lf 3506533) (lf 100616656707747) (lf 100616656707747)) (lf 103916399665309) (lf 14899789974)) (node (node (lf 83418980732527781374738436) (lf 1711436585126035516) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315267629) (lf 13422862408) (lf 7315267629) (lf 7315267629)) (lf 97322144410151951708749891) (lf 9298154428528259072156)) (node (node (lf 10404224882845128286226) (lf 3490073) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840803) (lf 14227767313) (lf 3959840803) (lf 3959840803)) (lf 128107132035209) (lf 1053967672365564066)) (node (node (lf 10625473221738958618640) (lf 3309885) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1405154423310975000) (lf 131953610063926) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 14027448523) (lf 131407546245323)))) (node (node (node (node (lf 548899) (lf 59930565189677) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 3457353) (lf 11476967587) (lf 11476967587)) (node (lf 136901614182553) (lf 16644636744) (lf 136901614182553) (lf 136901614182553)) (lf 101553901283135817486237712)) (node (node (lf 1695889) (lf 1144045712696787118) (lf 1695889) (lf 1695889)) (node (lf 10920724719606218129416) (lf 3441009) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 11732412989545260630046) (lf 122060556427466)) (node (node (lf 10256524826167014998022) (lf 3162371) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7449485359) (lf 1187847) (lf 7449485359) (lf 7449485359)) (lf 97926681079912863791333380) (lf 14967070927)) (node (node (lf 4093911069) (lf 3227941) (lf 4093911069) (lf 4093911069)) (node (lf 33538930286613) (lf 100065759117336) (lf 33538930286613) (lf 33538930286613)) (lf 129206375243971) (lf 1062977070778040516))) (node (node (node (lf 565253) (lf 132507057873069) (lf 565253) (lf 565253)) (node (lf 55528894341157) (lf 3162451) (lf 55528894341157) (lf 55528894341157)) (node (lf 105016045559963) (lf 138553095848026) (lf 105016045559963) (lf 105016045559963)) (lf 8855446076609772716176)) (node (node (lf 1712273) (lf 132507191877809) (lf 1712273) (lf 1712273)) (node (lf 58827831877675) (lf 3416479) (lf 58827831877675) (lf 58827831877675)) (lf 140200551833775) (lf 53332555767885)) (node (node (lf 18143619751945) (lf 3211529) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040583343) (lf 14630469639) (lf 16040583343) (lf 16040583343)) (lf 8412670172896167501956) (lf 12986944728738600452128)) (node (node (lf 8117414157133615939732) (lf 3522861) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 846776247694688404) (lf 116559507521576) (lf 846776247694688404) (lf 846776247694688404)) (lf 7315529805) (lf 132506789388489))) (node (node (node (lf 79791760605864921497911300) (lf 9298240007368015970476) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526040113556504708) (lf 3277151) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 68723570860085) (lf 139653681234026) (lf 68723570860085) (lf 68723570860085)) (lf 121510330671253)) (node (node (lf 12013756563) (lf 1851570) (lf 12013756563) (lf 12013756563)) (node (lf 129205167022243) (lf 1187973) (lf 129205167022243) (lf 129205167022243)) (lf 104466222547104) (lf 139103053766813)) (node (node (lf 720660063086346376) (lf 3178773) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 132503030833321) (lf 10200743953) (lf 132503030833321) (lf 132503030833321)) (lf 1477224663142154308) (lf 6778806339)) (node (node (lf 14966595743) (lf 3178809) (lf 14966595743) (lf 14966595743)) (node (lf 105015642742935) (lf 128654940913716) (lf 105015642742935) (lf 105015642742935)) (lf 1695823) (lf 61030211084331))) (node (node (node (lf 1679493) (lf 69826438324303) (lf 1679493) (lf 1679493)) (node (lf 819747502366670982) (lf 3424615) (lf 819747502366670982) (lf 819747502366670982)) (lf 12685058221) (lf 52233044189259)) (node (node (lf 117108257235091) (lf 16980345020) (lf 117108257235091) (lf 117108257235091)) (node (lf 90673421238059478307651620) (lf 14630821978) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13624729795) (lf 69825498701915)) (node (node (lf 102814874558611) (lf 3244315) (lf 102814874558611) (lf 102814874558611)) (node (lf 12148170915) (lf 15033171985) (lf 12148170915) (lf 12148170915)) (lf 1044945627757707400) (lf 55531981545509)) (node (node (lf 123705863954585) (lf 3350935) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614297269) (lf 109963645616186) (lf 136901614297269) (lf 136901614297269)) (lf 13893198023) (lf 131407411962059)))) (node (node (node (node (lf 1597573) (lf 62129722662989) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 3195211) (lf 12013854883) (lf 12013854883)) (node (lf 34638710399003) (lf 123159530176596) (lf 34638710399003) (lf 34638710399003)) (lf 132505178595533)) (node (node (lf 1433759) (lf 62129856716849) (lf 1433759) (lf 1433759)) (node (lf 128104984289445) (lf 3359091) (lf 128104984289445) (lf 128104984289445)) (lf 12819325087) (lf 120960977551514)) (node (node (lf 100615985504407) (lf 3227907) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243495) (lf 11274616839) (lf 4228243495) (lf 4228243495)) (lf 125907571876035) (lf 140202699612319)) (node (node (lf 6241624093) (lf 3408169) (lf 6241624093) (lf 6241624093)) (node (lf 11363446580124630417428) (lf 119856968712216) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129207314800843) (lf 1062977070777794724))) (node (node (node (lf 1613957) (lf 139104127639757) (lf 1613957) (lf 1613957)) (node (lf 99517145063587) (lf 3342675) (lf 99517145063587) (lf 99517145063587)) (node (lf 105015911276715) (lf 131956428636256) (lf 105015911276715) (lf 105015911276715)) (lf 6107586627)) (node (node (lf 3422724115) (lf 132506789224625) (lf 3422724115) (lf 3422724115)) (node (lf 10994520702001000833058) (lf 3539325) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12819341489) (lf 68725987057693)) (node (node (lf 10330320810210796666888) (lf 3195149) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 62125695688745) (lf 15301640199) (lf 62125695688745) (lf 62125695688745)) (lf 5302181955) (lf 123710025212065)) (node (node (lf 4228128799) (lf 3309873) (lf 4228128799) (lf 4228128799)) (node (lf 31339772698647) (lf 128654135607336) (lf 31339772698647) (lf 31339772698647)) (lf 100344827939109294114947140) (lf 128108474212521))) (node (node (node (lf 7379454313395251101828) (lf 7584211051) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 30239724216359) (lf 3440993) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723570810909) (lf 16913465468) (lf 68723570810909) (lf 68723570810909)) (lf 14295793812)) (node (node (lf 46730922074131) (lf 16712007864) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053944578930204834) (lf 11275378728) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 4765294659) (lf 139103322218701)) (node (node (lf 828750302635262088) (lf 3162391) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1466419) (lf 12080021521) (lf 1466419) (lf 1466419)) (lf 1477224663142137864) (lf 811043)) (node (node (lf 12819095703) (lf 3309881) (lf 12819095703) (lf 12819095703)) (node (lf 855785096552431766) (lf 139650057355316) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449747535) (lf 61030076801099))) (node (node (node (lf 918828892453732484) (lf 140203907735787) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786663461) (lf 3359083) (lf 26940786663461) (lf 26940786663461)) (lf 16980091037) (lf 52232909905995)) (node (node (lf 99516339658901) (lf 69826438225983) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218155) (lf 15301910628) (lf 15906218155) (lf 15906218155)) (lf 1613893) (lf 69825364451407)) (node (node (lf 120407194820755) (lf 3440927) (lf 120407194820755) (lf 120407194820755)) (node (lf 12282388627) (lf 15704342545) (lf 12282388627) (lf 12282388627)) (lf 50032947060803) (lf 1603336999258325028)) (node (node (lf 15100813465) (lf 3490115) (lf 15100813465) (lf 15100813465)) (node (lf 101717107875993) (lf 125356808634426) (lf 101717107875993) (lf 101717107875993)) (lf 16040714439) (lf 1071986469458690250)))) (node (node (node (node (lf 1335443) (lf 68726792429645) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 3342667) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 34638576050203) (lf 16644735060) (lf 34638576050203) (lf 34638576050203)) (lf 123709085556937)) (node (node (lf 1187857) (lf 13577312605488510795824) (lf 1187857) (lf 1187857)) (node (lf 6789194545579406164104) (lf 3506547) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 17114325175) (lf 53332555817037)) (node (node (lf 10671546515) (lf 3350935) (lf 10671546515) (lf 10671546515)) (node (lf 11879702695) (lf 12214255623) (lf 11879702695) (lf 11879702695)) (lf 117111747322053) (lf 1843297)) (node (node (lf 12684861595) (lf 3522857) (lf 12684861595) (lf 12684861595)) (node (lf 103915996995749) (lf 131951596797976) (lf 103915996995749) (lf 103915996995749)) (lf 1053962173398221003) (lf 7449665575))) (node (node (node (lf 581639) (lf 132507057823917) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 3473749) (lf 125906229436579) (lf 125906229436579)) (node (lf 855787295844221098) (lf 128658162139236) (lf 855787295844221098) (lf 855787295844221098)) (lf 51132995625029)) (node (node (lf 3422773267) (lf 1085498367919390896) (lf 3422773267) (lf 3422773267)) (node (lf 102816082665643) (lf 3441023) (lf 102816082665643) (lf 102816082665643)) (lf 12819243169) (lf 123709890978005)) (node (node (lf 10330428900450345582600) (lf 3326221) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11216124826914660876304) (lf 16107044871) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 13893181639) (lf 1013431976714698912)) (node (node (lf 6375596059) (lf 3473717) (lf 6375596059) (lf 6375596059)) (node (lf 11437260579666835947542) (lf 139649252048936) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 15906480331) (lf 136904835670185))) (node (node (node (lf 368669) (lf 8523751535) (lf 368669) (lf 368669)) (node (lf 3691307043) (lf 3375461) (lf 3691307043) (lf 3691307043)) (lf 12685107373) (lf 1818822)) (node (node (lf 46731190542357) (lf 68726792364093) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009387) (lf 12214902838) (lf 4094009387) (lf 4094009387)) (lf 5033746499) (lf 9298167940976811344076)) (node (node (lf 50029725442067) (lf 3375385) (lf 50029725442067) (lf 50029725442067)) (node (lf 3557187603) (lf 12482723857) (lf 3557187603) (lf 3557187603)) (lf 114912455614601) (lf 15369789635)) (node (node (lf 1318945) (lf 3506491) (lf 1318945) (lf 1318945)) (node (lf 31339772813337) (lf 119858981978166) (lf 31339772813337) (lf 31339772813337)) (lf 6375989319) (lf 13355938164705535475754))) (node (node (node (lf 253959) (lf 140203907735727) (lf 253959) (lf 253959)) (node (lf 31338833174537) (lf 3506539) (lf 31338833174537) (lf 31338833174537)) (lf 1564735) (lf 12765570287955625000986)) (node (node (lf 6641530511650192507012) (lf 1720444884026638398) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12684992677) (lf 16107217008) (lf 12684992677) (lf 12684992677)) (lf 46734412128323) (lf 123710025195727)) (node (node (lf 981871590655615122) (lf 3244321) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1482805) (lf 2031633) (lf 1482805) (lf 1482805)) (lf 58829979607107) (lf 128108474425541)) (node (node (lf 2885984291) (lf 3342661) (lf 2885984291) (lf 2885984291)) (node (lf 12416622745) (lf 138550948364346) (lf 12416622745) (lf 12416622745)) (lf 53331750412361) (lf 1071985919098699946))))) (node (node (node (node (node (lf 286727) (lf 62129722712109) (lf 286727) (lf 286727)) (node (lf 6644129827) (lf 3375433) (lf 6644129827) (lf 6644129827)) (node (lf 12416524441) (lf 125357748158536) (lf 12416524441) (lf 12416524441)) (lf 62128917192781)) (node (node (lf 9961593105864873607174) (lf 1080995317913600174) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10920688686960707141640) (lf 3285391) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 69823216705567) (lf 122610379350171)) (node (node (lf 1237015) (lf 17114579134) (lf 1237015) (lf 1237015)) (node (lf 3288719403) (lf 17046683653) (lf 3288719403) (lf 3288719403)) (lf 55531042054213) (lf 15101321375)) (node (node (lf 4093878299) (lf 3457315) (lf 4093878299) (lf 4093878299)) (node (lf 33538661834773) (lf 17046839422) (lf 33538661834773) (lf 33538661834773)) (lf 120410416455883) (lf 130307766132901))) (node (node (node (lf 73733) (lf 132507057873125) (lf 73733) (lf 73733)) (node (lf 29140078370853) (lf 3211601) (lf 29140078370853) (lf 29140078370853)) (node (lf 11584834533905444192282) (lf 128657491050586) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 8855378520966094717072)) (node (node (lf 1187977) (lf 132507192107185) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034107016) (lf 3219847) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866551) (lf 51133398294557)) (node (node (lf 18143619768341) (lf 3547567) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452267) (lf 13422878792) (lf 16040452267) (lf 16040452267)) (lf 8412634141899923931268) (lf 1585320401457348688)) (node (node (lf 12684861589) (lf 3309867) (lf 12684861589) (lf 12684861589)) (node (lf 846777897163571364) (lf 100066832859176) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315497035) (lf 196819963920422))) (node (node (node (lf 40134926082057) (lf 9298240007368016167116) (lf 40134926082057) (lf 40134926082057)) (node (lf 6641602578041397330052) (lf 3440987) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548349) (lf 131957099724906) (lf 1548349) (lf 1548349)) (lf 1531270608053633044)) (node (node (lf 12013707411) (lf 679987) (lf 12013707411) (lf 12013707411)) (node (lf 102816082649251) (lf 1106053) (lf 102816082649251) (lf 102816082649251)) (lf 855787295642878112) (lf 139103053766869)) (node (node (lf 88520954912905) (lf 3293455) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030849705) (lf 16912539772) (lf 132503030849705) (lf 132503030849705)) (lf 40136939708425) (lf 1859683)) (node (node (lf 10805829787) (lf 3424567) (lf 10805829787) (lf 10805829787)) (node (lf 101717107859607) (lf 119858847760436) (lf 101717107859607) (lf 101717107859607)) (lf 15906480325) (lf 1117024664621220008))) (node (node (node (lf 1417361) (lf 8523735147) (lf 1417361) (lf 1417361)) (node (lf 100617059377319) (lf 3539301) (lf 100617059377319) (lf 100617059377319)) (lf 139100906021045) (lf 14899789974)) (node (node (lf 83418980840616371454885892) (lf 139104127525053) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4094009381) (lf 14227767301) (lf 4094009381) (lf 4094009381)) (lf 13356277955) (lf 9298167940976408625308)) (node (node (lf 10404368998033204142098) (lf 3522841) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840787) (lf 14228267092) (lf 3959840787) (lf 3959840787)) (lf 1044949476249747652) (lf 1876069)) (node (node (lf 10625756950164884652048) (lf 3162431) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12416639157) (lf 16644489270) (lf 12416639157) (lf 12416639157)) (lf 14027448519) (lf 131407546245291)))) (node (node (node (node (lf 9518817198302440767492) (lf 68726792478797) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013838499) (lf 3490121) (lf 12013838499) (lf 12013838499)) (node (lf 9150418326558640242840) (lf 138551887888456) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 101553901350691461298487312)) (node (node (lf 1302663) (lf 1974385) (lf 1302663) (lf 1302663)) (node (lf 128104447402149) (lf 3457393) (lf 128104447402149) (lf 128104447402149)) (lf 11732696719070832476190) (lf 999920078253801626)) (node (node (lf 10256632915856606773254) (lf 3187075) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3154468903) (lf 1187975) (lf 3154468903) (lf 3154468903)) (lf 97926681115943859833552900) (lf 17114587355)) (node (node (lf 6241394717) (lf 3309861) (lf 6241394717) (lf 6241394717)) (node (lf 31339638464533) (lf 102264782405656) (lf 31339638464533) (lf 31339638464533)) (lf 129207314784459) (lf 1062977070778040484))) (node (node (node (lf 1122437) (lf 139104127639781) (lf 1122437) (lf 1122437)) (node (lf 88253503491431971867082756) (lf 3195219) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103916399648939) (lf 139652607492186) (lf 103916399648939) (lf 103916399648939)) (lf 6107603027)) (node (node (lf 1204243) (lf 132507057856721) (lf 1204243) (lf 1204243)) (node (lf 58827026554915) (lf 3441021) (lf 58827026554915) (lf 58827026554915)) (lf 140200551833759) (lf 68725987057749)) (node (node (lf 31338296188949) (lf 3227913) (lf 31338296188949) (lf 31338296188949)) (node (lf 8781505959783715651750) (lf 14630838362) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1630279) (lf 1585320401457250336)) (node (node (lf 1302559) (lf 3178801) (lf 1302559) (lf 1302559)) (node (lf 846777897163456660) (lf 119858042454056) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241755205) (lf 132506789388457))) (node (node (node (lf 110512261243017) (lf 9298226494919463764140) (lf 110512261243017) (lf 110512261243017)) (node (lf 1368103) (lf 3318163) (lf 1368103) (lf 1368103)) (node (lf 68723570860077) (lf 16644964464) (lf 68723570860077) (lf 68723570860077)) (lf 14765695172)) (node (node (lf 801725406134829203) (lf 2040040) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 837765199746654370) (lf 10200743941) (lf 837765199746654370) (lf 837765199746654370)) (lf 104465954111648) (lf 123709890928845)) (node (node (lf 828750302635278484) (lf 3195157) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16174686381) (lf 10201735192) (lf 16174686381) (lf 16174686381)) (lf 12101424440460528091144) (lf 6778806307)) (node (node (lf 10671579287) (lf 3211577) (lf 10671579287) (lf 10671579287)) (node (lf 855785096552530086) (lf 131953475846196) (lf 855785096552530086) (lf 855785096552530086)) (lf 5436465227) (lf 59930565173323))) (node (node (node (lf 1417373) (lf 69826438324271) (lf 1417373) (lf 1417373)) (node (lf 819750800968704134) (lf 3457383) (lf 819750800968704134) (lf 819750800968704134)) (lf 12685058205) (lf 52233044189211)) (node (node (lf 99516339626131) (lf 139104060407996) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686315) (lf 15033171973) (lf 11879686315) (lf 11879686315)) (lf 15235342531) (lf 53332690034719)) (node (node (lf 120407060603027) (lf 3277083) (lf 120407060603027) (lf 120407060603027)) (node (lf 12148170899) (lf 15033573472) (lf 12148170899) (lf 12148170899)) (lf 1044949476249747592) (lf 59930162274341)) (node (node (lf 15100813471) (lf 3547567) (lf 15100813471) (lf 15100813471)) (node (lf 12416639145) (lf 116560715481146) (lf 12416639145) (lf 12416639145)) (lf 14966972619) (lf 131407411962027)))) (node (node (node (node (lf 1204359) (lf 62129722662957) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 3244363) (lf 15235080355) (lf 15235080355)) (node (lf 33539064487963) (lf 125358553464916) (lf 33539064487963) (lf 33539064487963)) (lf 123709085573321)) (node (node (lf 1695903) (lf 1657386792662171728) (lf 1695903) (lf 1695903)) (node (lf 101716168319113) (lf 3391859) (lf 101716168319113) (lf 101716168319113)) (lf 17114325179) (lf 122060489179290)) (node (node (lf 10671562903) (lf 3260675) (lf 10671562903) (lf 10671562903)) (node (lf 7449468967) (lf 11275395112) (lf 7449468967) (lf 7449468967)) (lf 117111747289283) (lf 17114587343)) (node (node (lf 85837127663781805736280084) (lf 3424553) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11363464594523139899412) (lf 123155503644696) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314768067) (lf 7449894983))) (node (node (node (lf 73735) (lf 139104127639725) (lf 73735) (lf 73735)) (node (lf 125905424130211) (lf 3375445) (lf 125905424130211) (lf 125905424130211)) (node (lf 105015911276699) (lf 16644833376) (lf 105015911276699) (lf 105015911276699)) (lf 6107586579)) (node (node (lf 5570207763) (lf 1085498367919587536) (lf 5570207763) (lf 5570207763)) (node (lf 10994736874783114616866) (lf 3359103) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12819341473) (lf 68725718556749)) (node (node (lf 10330428900450345598996) (lf 3244301) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 62125695672361) (lf 15301927012) (lf 62125695672361) (lf 62125695672361)) (lf 12027628456416746422278) (lf 123710025113761)) (node (node (lf 6375612447) (lf 3375413) (lf 6375612447) (lf 6375612447)) (node (lf 34638307680295) (lf 131952670539816) (lf 34638307680295) (lf 34638307680295)) (lf 14027432139) (lf 136905372803273))) (node (node (node (lf 237585) (lf 69826572574827) (lf 237585) (lf 237585)) (node (lf 3154452519) (lf 3473761) (lf 3154452519) (lf 3154452519)) (node (lf 11658617006051033448476) (lf 17047683198) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 120960574849172)) (node (node (lf 29139004465171) (lf 16712007864) (lf 29139004465171) (lf 29139004465171)) (node (lf 1417261) (lf 12080021509) (lf 1417261) (lf 1417261)) (lf 5033730115) (lf 139103322218653)) (node (node (lf 1269787) (lf 3211543) (lf 1269787) (lf 1269787)) (node (lf 3691421747) (lf 12080783412) (lf 3691421747) (lf 3691421747)) (lf 114912455614661) (lf 7181459523)) (node (node (lf 14966579351) (lf 3359035) (lf 14966579351) (lf 14966579351)) (node (lf 855784546461073558) (lf 102266795671606) (lf 855784546461073558) (lf 855784546461073558)) (lf 5302214727) (lf 61030076801067))) (node (node (node (lf 253969) (lf 132507192090831) (lf 253969) (lf 253969)) (node (lf 31338833174565) (lf 3391851) (lf 31338833174565) (lf 31338833174565)) (lf 139100905971885) (lf 52232909905947)) (node (node (lf 117108525703317) (lf 210015244632158) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686309) (lf 15704342533) (lf 11879686309) (lf 11879686309)) (lf 42336097181763) (lf 69825364451359)) (node (node (lf 120409073901723) (lf 3473695) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550824099) (lf 15704662122) (lf 12550824099) (lf 12550824099)) (lf 58829040083011) (lf 13134568224772871192612)) (node (node (lf 8264866511433774596240) (lf 3178821) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 136901614297257) (lf 128655343566906) (lf 136901614297257) (lf 136901614297257)) (lf 16040845519) (lf 1071986469458690218)))) (node (node (node (node (lf 1597587) (lf 68726792429613) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 3457357) (lf 1351717) (lf 1351717)) (node (lf 11584834534455804051498) (lf 138552693194836) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 132505178579145)) (node (node (lf 139273) (lf 1657386792661942320) (lf 139273) (lf 139273)) (node (lf 8560118009301034123428) (lf 3539315) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 17114325167) (lf 68725987057755)) (node (node (lf 12282159251) (lf 3416479) (lf 12282159251) (lf 12282159251)) (node (lf 12819243183) (lf 12214919222) (lf 12819243183) (lf 12819243183)) (lf 125907840344261) (lf 53332690051153)) (node (node (lf 14832345243) (lf 3162411) (lf 14832345243) (lf 14832345243)) (node (lf 99517816152213) (lf 16644243480) (lf 99517816152213) (lf 99517816152213)) (lf 1679437) (lf 196819964149830))) (node (node (node (lf 1122439) (lf 139104396091597) (lf 1122439) (lf 1122439)) (node (lf 99517413531813) (lf 3490133) (lf 99517413531813) (lf 99517413531813)) (node (lf 855787295844221082) (lf 131956697071716) (lf 855787295844221082) (lf 855787295844221082)) (lf 51132995624981)) (node (node (lf 5570256915) (lf 1085498367650955440) (lf 5570256915) (lf 5570256915)) (node (lf 129204361732267) (lf 3473791) (lf 129204361732267) (lf 129204361732267)) (lf 12685090993) (lf 123709890977997)) (node (node (lf 88520954929301) (lf 3162383) (lf 88520954929301) (lf 88520954929301)) (node (lf 97318524526761) (lf 16107233392) (lf 97318524526761) (lf 97318524526761)) (lf 13893165251) (lf 123709958095008)) (node (node (lf 4228112407) (lf 3506485) (lf 4228112407) (lf 4228112407)) (node (lf 11437233557518980268054) (lf 100067638165556) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027432133) (lf 1117024664621449416))) (node (node (node (lf 630813) (lf 7584211023) (lf 630813) (lf 630813)) (node (lf 3691372583) (lf 3391845) (lf 3691372583) (lf 3691372583)) (lf 12685107357) (lf 14899789974)) (node (node (lf 46732801155093) (lf 208915598770268) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315234859) (lf 12482723845) (lf 7315234859) (lf 7315234859)) (lf 5570617411) (lf 8265136760400524181660)) (node (node (lf 50031738724379) (lf 3408153) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959873587) (lf 12483436602) (lf 3959873587) (lf 3959873587)) (lf 128106595147913) (lf 15369789603)) (node (node (lf 53328528793629) (lf 3522875) (lf 53328528793629) (lf 53328528793629)) (node (lf 31339772715033) (lf 123157516910646) (lf 31339772715033) (lf 31339772715033)) (lf 7449731143) (lf 13355938164705535279146))) (node (node (node (lf 647175) (lf 140203773485263) (lf 647175) (lf 647175)) (node (lf 31339370061861) (lf 3178861) (lf 31339370061861) (lf 31339370061861)) (lf 34638576148527) (lf 12765570287955624935450)) (node (node (lf 7822122132367603810436) (lf 1720444884026638398) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906218149) (lf 2031621) (lf 15906218149) (lf 15906218149)) (lf 55530505150531) (lf 140202833862875)) (node (node (lf 981886983952621714) (lf 3277089) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33538930286643) (lf 2031761) (lf 33538930286643) (lf 33538930286643)) (lf 12175256455500821782594) (lf 128108474425509)) (node (node (lf 3422855203) (lf 3162439) (lf 3422855203) (lf 3422855203)) (node (lf 16711622837) (lf 139650460008506) (lf 16711622837) (lf 16711622837)) (lf 62127843434569) (lf 1941613))))) (node (node (node (node (node (lf 286739) (lf 68726792478821) (lf 286739) (lf 286739)) (node (lf 87650737709102135901454371) (lf 3408201) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 16711622825) (lf 128656283091016) (lf 16711622825) (lf 16711622825)) (lf 62128917192777)) (node (node (lf 1302673) (lf 9372026984762365821102) (lf 1302673) (lf 1302673)) (node (lf 10920724715757726105608) (lf 3375473) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 69823216672815) (lf 121510733373595)) (node (node (lf 30238247673875) (lf 140203706269886) (lf 30238247673875) (lf 30238247673875)) (node (lf 3288719399) (lf 17046741118) (lf 3288719399) (lf 3288719399)) (lf 55531042086981) (lf 140202833862863)) (node (node (lf 6241361947) (lf 3522851) (lf 6241361947) (lf 6241361947)) (node (lf 29140480991253) (lf 92369177608216) (lf 29140480991253) (lf 29140480991253)) (lf 129206509478091) (lf 128108474179749))) (node (node (node (lf 172037) (lf 139104396091627) (lf 172037) (lf 172037)) (node (lf 55528357437477) (lf 3244369) (lf 55528357437477) (lf 55528357437477)) (node (lf 105016045559987) (lf 131956025983066) (lf 105016045559987) (lf 105016045559987)) (lf 8855446076609906966672)) (node (node (lf 1319057) (lf 132507192074449) (lf 1319057) (lf 1319057)) (node (lf 1400875) (lf 3375485) (lf 1400875) (lf 1400875)) (lf 140200551866543) (lf 68725718605901)) (node (node (lf 13745439023113) (lf 3383707) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226791) (lf 14227767303) (lf 12819226791) (lf 12819226791)) (lf 8412670170696942895236) (lf 12986944728738600452128)) (node (node (lf 14832345237) (lf 3326251) (lf 14832345237) (lf 14832345237)) (node (lf 846777897163571348) (lf 102265856147496) (lf 846777897163571348) (lf 846777897163571348)) (lf 5436448837) (lf 1612349146315407398))) (node (node (node (lf 79790579942186610048679940) (lf 9298240007368016167084) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412490009117514285188) (lf 3490139) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 33539064504365) (lf 16644915306) (lf 33539064504365) (lf 33539064504365)) (lf 12544200348022960848916)) (node (node (lf 10403111059) (lf 203416228479026) (lf 10403111059) (lf 10403111059)) (node (lf 129204361715875) (lf 1187845) (lf 129204361715875) (lf 129204361715875)) (lf 104466222612656) (lf 121510733455517)) (node (node (lf 101715631349909) (lf 3326223) (lf 101715631349909) (lf 101715631349909)) (node (lf 16174686383) (lf 17046683655) (lf 16174686383) (lf 16174686383)) (lf 44535120453641) (lf 827491)) (node (node (lf 10805829783) (lf 3473719) (lf 10805829783) (lf 10805829783)) (node (lf 105015642841239) (lf 123157382692916) (lf 105015642841239) (lf 105015642841239)) (lf 15906611405) (lf 1925227))) (node (node (node (lf 1679505) (lf 7449960527) (lf 1679505) (lf 1679505)) (node (lf 100617059360931) (lf 3359079) (lf 100617059360931) (lf 100617059360931)) (lf 139100906021037) (lf 1794139)) (node (node (lf 86321931657363) (lf 16980476124) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234853) (lf 14228168788) (lf 7315234853) (lf 7315234853)) (lf 13624713411) (lf 1826911)) (node (node (lf 102815008792731) (lf 3162395) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282405043) (lf 14630469649) (lf 12282405043) (lf 12282405043)) (lf 936859236700815496) (lf 59930162520133)) (node (node (lf 10805829789) (lf 3277119) (lf 10805829789) (lf 10805829789)) (node (lf 101717107974313) (lf 138550679928886) (lf 101717107974313) (lf 101717107974313)) (lf 14966989007) (lf 130307900334251)))) (node (node (node (node (lf 1204357) (lf 68726792478765) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 3539273) (lf 15235063971) (lf 15235063971)) (node (lf 1531963) (lf 139651399532616) (lf 1531963) (lf 1531963)) (lf 114912858317001)) (node (node (lf 1433735) (lf 62129856946257) (lf 1433735) (lf 1433735)) (node (lf 128105521160359) (lf 3482023) (lf 128105521160359) (lf 128105521160359)) (lf 12819325111) (lf 122060556427418)) (node (node (lf 100615582834835) (lf 3195139) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243499) (lf 10200743943) (lf 4228243499) (lf 4228243499)) (lf 112713432342723) (lf 14967070879)) (node (node (lf 4093878293) (lf 3227943) (lf 4093878293) (lf 4093878293)) (node (lf 11363464596172608782372) (lf 109961363914776) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410416439491) (lf 1044961022799544484))) (node (node (node (lf 1220741) (lf 130307900350669) (lf 1220741) (lf 1220741)) (node (lf 88255274378863047984037892) (lf 3227987) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103916399648923) (lf 125359358771296) (lf 103916399648923) (lf 103916399648923)) (lf 5704933443)) (node (node (lf 1543675923) (lf 132507057856689) (lf 1543675923) (lf 1543675923)) (node (lf 58827831894059) (lf 3473789) (lf 58827831894059) (lf 58827831894059)) (lf 9371806279240076607646) (lf 53332555767837)) (node (node (lf 31338296188937) (lf 3293449) (lf 31338296188937) (lf 31338296188937)) (node (lf 1450033) (lf 15033171975) (lf 1450033) (lf 1450033)) (lf 4899528771) (lf 1585320401323032608)) (node (node (lf 2214846491) (lf 3211569) (lf 2214846491) (lf 2214846491)) (node (lf 1499191) (lf 123156577386536) (lf 1499191) (lf 1499191)) (lf 7315497029) (lf 136904835899593))) (node (node (node (lf 6198790635083801870468) (lf 9298240007367613317292) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 30239321546787) (lf 3375457) (lf 30239321546787) (lf 30239321546787)) (node (lf 68723570860061) (lf 138554572243056) (lf 68723570860061) (lf 68723570860061)) (lf 120960574849172)) (node (node (lf 1220629) (lf 16712007864) (lf 1220629) (lf 1220629)) (node (lf 1053937981860438178) (lf 10201636888) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 103366442483872) (lf 139103322218709)) (node (node (lf 828746454143238280) (lf 3227925) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16174686377) (lf 11274616849) (lf 16174686377) (lf 16174686377)) (lf 1477220814650114056) (lf 876643)) (node (node (lf 12819095707) (lf 3227961) (lf 12819095707) (lf 12819095707)) (node (lf 855785096552530070) (lf 16644472884) (lf 855785096552530070) (lf 855785096552530070)) (lf 5436465223) (lf 59930565173291))) (node (node (node (lf 1679517) (lf 8523735119) (lf 1679517) (lf 1679517)) (node (lf 819750800901554310) (lf 3506535) (lf 819750800901554310) (lf 819750800901554310)) (lf 16980091061) (lf 51133398278219)) (node (node (lf 117108525670547) (lf 139104060407996) (lf 117108525670547) (lf 117108525670547)) (node (lf 11611234469) (lf 15033475168) (lf 11611234469) (lf 11611234469)) (lf 15235375299) (lf 69825498701903)) (node (node (lf 120409073885339) (lf 3490077) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550856883) (lf 15301640209) (lf 12550856883) (lf 12550856883)) (lf 1044949476249731208) (lf 1603340847750594628)) (node (node (lf 10805813401) (lf 3359043) (lf 10805813401) (lf 10805813401)) (node (lf 12416639129) (lf 119859250413626) (lf 12416639129) (lf 12416639129)) (lf 16040714443) (lf 131407411765419)))) (node (node (node (node (lf 1335431) (lf 68727060930637) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 3260747) (lf 12013887651) (lf 12013887651)) (node (lf 34638576115755) (lf 128657088397396) (lf 34638576115755) (lf 34638576115755)) (lf 132505178595529)) (node (node (lf 1695919) (lf 1657386792662171696) (lf 1695919) (lf 1695919)) (node (lf 128105521160357) (lf 3424627) (lf 128105521160357) (lf 128105521160357)) (lf 12819292335) (lf 1810525)) (node (node (lf 12282175639) (lf 3293443) (lf 12282175639) (lf 12282175639)) (node (lf 7449600047) (lf 12080021511) (lf 7449600047) (lf 7449600047)) (lf 125907840311491) (lf 17114587295)) (node (node (lf 10805813403) (lf 3457321) (lf 10805813403) (lf 10805813403)) (node (lf 11363464596172608667668) (lf 125354526933016) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 981897982156300482) (lf 7449894951))) (node (node (node (lf 188423) (lf 139104396091621) (lf 188423) (lf 188423)) (node (lf 99517413499043) (lf 3391829) (lf 99517413499043) (lf 99517413499043)) (node (lf 105015911211163) (lf 138553498501216) (lf 105015911211163) (lf 105015911211163)) (lf 12470404363979179180050)) (node (node (lf 1812127763) (lf 1085498367919587504) (lf 1812127763) (lf 1812127763)) (node (lf 10994736881380318609451) (lf 3383707) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 12819308721) (lf 68725718556701)) (node (node (lf 10330428896601853558792) (lf 3260685) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11215841098488869093392) (lf 15704342535) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 113812943986883) (lf 123709890896033)) (node (node (lf 2080595991) (lf 3391797) (lf 2080595991) (lf 2080595991)) (node (lf 34638307581975) (lf 16644374568) (lf 34638307581975) (lf 34638307581975)) (lf 13758980293) (lf 136905372803241))) (node (node (node (lf 368657) (lf 62129856929871) (lf 368657) (lf 368657)) (node (lf 3691323431) (lf 3490145) (lf 3691323431) (lf 3691323431)) (node (lf 11658900734477227884572) (lf 139654889193596) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 120960574849172)) (node (node (lf 46732801122323) (lf 16712007864) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288703019) (lf 12080685108) (lf 3288703019) (lf 3288703019)) (lf 5570601027) (lf 139103053717709)) (node (node (lf 32437673631771) (lf 3227927) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959857203) (lf 12214255633) (lf 3959857203) (lf 3959857203)) (lf 128106595147973) (lf 7181459491)) (node (node (lf 14966841503) (lf 3391803) (lf 14966841503) (lf 14966841503)) (node (lf 1515577) (lf 109963377180726) (lf 1515577) (lf 1515577)) (lf 6375989323) (lf 58830516477995))) (node (node (node (lf 385041) (lf 132507192090799) (lf 385041) (lf 385041)) (node (lf 22542605918217) (lf 3441003) (lf 22542605918217) (lf 22542605918217)) (lf 139100905971869) (lf 50033349713947)) (node (node (lf 117110136316053) (lf 210015244632126) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685025453) (lf 15704563818) (lf 12685025453) (lf 12685025453)) (lf 46734143692867) (lf 12913153249393756454942)) (node (node (lf 120409073868947) (lf 3178785) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550824083) (lf 16107044881) (lf 12550824083) (lf 12550824083)) (lf 58829979623499) (lf 1603340847750348836)) (node (node (lf 1335331) (lf 3195205) (lf 1335331) (lf 1335331)) (node (lf 136901614297241) (lf 131953878499386) (lf 136901614297241) (lf 136901614297241)) (lf 8781650092566125297862) (lf 1071986469458493610)))) (node (node (node (node (lf 1597603) (lf 110016382146554406048989228) (lf 1597603) (lf 1597603)) (node (lf 29139809902627) (lf 3359055) (lf 29139809902627) (lf 29139809902627)) (node (lf 11584834534455804051482) (lf 139652204838996) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 132506252353741)) (node (node (lf 270353) (lf 1657386792527724592) (lf 270353) (lf 270353)) (node (lf 8560081976655523119240) (lf 3252619) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 17114325151) (lf 53332555816989)) (node (node (lf 12282224791) (lf 3449251) (lf 12282224791) (lf 12282224791)) (node (lf 16040468655) (lf 12482723847) (lf 16040468655) (lf 16040468655)) (lf 125908377215173) (lf 53332690051105)) (node (node (lf 10805813397) (lf 3195179) (lf 10805813397) (lf 10805813397)) (node (lf 103916265447589) (lf 138548666662936) (lf 103916265447589) (lf 103916265447589)) (lf 5436448843) (lf 196819964149798))) (node (node (node (lf 1237127) (lf 139104396091565) (lf 1237127) (lf 1237127)) (node (lf 125905692598437) (lf 3539285) (lf 125905692598437) (lf 125905692598437)) (node (lf 855787295844155546) (lf 16644866148) (lf 855787295844155546) (lf 855787295844155546)) (lf 46734814781461)) (node (node (lf 82814444134824463330082835) (lf 1085497268139327664) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102815948431523) (lf 3506559) (lf 102815948431523) (lf 102815948431523)) (lf 12685090977) (lf 139103322218715)) (node (node (lf 84122774184073) (lf 3211535) (lf 84122774184073) (lf 84122774184073)) (node (lf 11879702701) (lf 2031623) (lf 11879702701) (lf 11879702701)) (lf 927851487757353094) (lf 1013431976714698912)) (node (node (lf 6375596055) (lf 3522869) (lf 6375596055) (lf 6375596055)) (node (lf 11437260579666835849238) (lf 102266661453876) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14832771277) (lf 1117024664621449384))) (node (node (node (lf 630829) (lf 7584210991) (lf 630829) (lf 630829)) (node (lf 88858040197222780681601030) (lf 3424613) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 16980091067) (lf 1818774)) (node (node (lf 46732801187861) (lf 208915598770236) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703013) (lf 12483338298) (lf 3288703013) (lf 3288703013)) (lf 5570650179) (lf 9298167940976811344028)) (node (node (lf 50031738740763) (lf 3424537) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691405347) (lf 13422362641) (lf 3691405347) (lf 3691405347)) (lf 128107132035269) (lf 15772442819)) (node (node (lf 53328528793625) (lf 3178813) (lf 53328528793625) (lf 53328528793625)) (node (lf 31339638497305) (lf 125356540198966) (lf 31339638497305) (lf 31339638497305)) (lf 7449862223) (lf 13355938164155175485482))) (node (node (node (lf 385055) (lf 140203773485231) (lf 385055) (lf 385055)) (node (lf 26940786647049) (lf 3195245) (lf 26940786647049) (lf 26940786647049)) (lf 34638576148511) (lf 12765561280206010400794)) (node (node (lf 7822230218758660702340) (lf 140203773386943) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 15906349229) (lf 2031749) (lf 15906349229) (lf 15906349229)) (lf 55531042021443) (lf 123710025195679)) (node (node (lf 1286173) (lf 3359011) (lf 1286173) (lf 1286173)) (node (lf 31339638579237) (lf 16912449553) (lf 31339638579237) (lf 31339638579237)) (lf 12175328513094859710530) (lf 130307497681093)) (node (node (lf 6644080675) (lf 3211591) (lf 6644080675) (lf 6644080675)) (node (lf 101716973658265) (lf 116561655005256) (lf 101716973658265) (lf 101716973658265)) (lf 62128917192783) (lf 62129722712165))))))
set_option maxRecDepth 524288 in
private def p2462266 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x39364808905093e32f2725c5c700e61b544264e498b86148a723c5c30a51391601f80430cc9390e03280670156213445f4e3f9c7621044218e3e9c8338ec41f883d1c7f324c0398e3d88e623aa71dc8e711d211c46494e3987be011409d4e378dd630a271ac1c703a6132a649c6cb192538ce2f785e3117938c64718aa714e7249c5398a930fb219cc4634e2f90f2185c45e4e2d89362412715c40503e60542714c46f074d380e70189b69c4f1c0439c4d9d8346171c6ce4e25869e131a711c5130f1d388645f831f1169387e13082a09c3b098c1e84a0b951e282a70dc7011c3314ec3314e178ffa1e2a70ac51f0cad384e57a880715e1384617d80729c1f28dc3244e0d94b6216c4938ab511f9382e12683d09c132374703cd15154d381643989009c072aac4c94e01956e296a6ffcc9711e937f620188d09bf7336c52d4df9810a122c4f3c943150a279a6fbc2410f5a1e326fac75911950ede1db8afc9be71d64412878c9b4b17446d24df187f235ea6a2c3f91a8937be1a184c49bc300ac0128de09bdb00ac0138d629bd70da422c83a49bd30fe41a784c4928f021448d89469bcf112c20f4de594ce2adc5024de3947e26fc1cb4da791921fd26d1c1770d290ede6d583b69a4300ac0128d209b1f369c5044cfb8a5a19921dbc1051a062b646c783b719f5366e391855299f7340c56c802b005200946d1866111a22b84296840715a233ec1434d8f9a062b646c78d9a9bc3181c2a94ddf87d6234a6eec4e50a7d376e41c80729bb311bc475499b850e2496492899a932b2a844ca4dd79a2a296a6eac86f11e9374e6e088e09ba334bc66b4dcf9382249c4c882869b9b00ac0148d0c9b97147c3c54dc9907a22fa6e3c839117d371641e8d9c9b87126c6a44dc198c226e26dfcc61147136f642d8dbb8e8e1e726dcc7470f4536de3a3885b0f3d35e62478d789b6b29744c94db391ea36c668a8a4e9b5f00a4013802502760e5c6d6cda112b934ee4818d3b120936ae1eb88d09b530c9c04c4da7923e294a64bcc97156936962e988f493bf101c468445793be115a6d1c029004e198446688d10a5a1eec3d783fd15a22bc456a874719bd368655589b69b3f1be432f4d8f91a2101c6c74a5d955629726cec83f00e5366e014802511a20ff42038ad515a20d5414383b918ee26424b1ca5912c5366667a88f69b2f1ed44664d9590ca1e9a6c9c51b0c99259e55189669b23216c47b4d8f84ae2b426c6c7bb1a3d362e34b844511d536261b4843c9b0f02140b2893f12d32a944b44d8386de360a6c2c81119a935f66be89b49b07117c21e4d81924e2ad46bfc85b11e935f64938ab511f135ee1a784cc9af30dbc1e74d7787461e426bacab5124e2a1c44b4d7384821ecc3c64d718a4201ca6b7c36707d60f3a4cbc921132d35b646389b5156e2a4a6b5c70b1ad3164c34a4d678a2a19326b2c84300e5358e35686489ac326d46afc927156a23d26aec3fd11a1356e36b88e69ab32aac5544d579a062b626aac9b7123a264c1434d5387d623426a8cc771369353e24a8c6e9a9b29743cf8d4b923a29a26a4c36707ca0f3a6a3c7030cbd35161a784ce9a87165434a4d418d761a3a4dfc925137d34fe203834f054534f638689049a771c5c43d80989a7320dc45f4d3788e201ca69ac6451a67248c51e4d318ee634be3228d2d94c22a3c51d4d2b872634a651e8d2794b226f2692c407119d348e5038a37955628da690c60710b6154c47b8d151409347e20088d29a3b0e4c3b98d1b993a26ea68cc86f11ed345e41b88e89a2b2adc55a4d138e1a1992688c69d11c1343e298879c9a1b1d1c3b94d0b8c321cfa4c7ca9f131d34261f888ce9a0f10744eac92713a9341601480270725340e1f888d09a0314b43304cff8f5633f628f856e99f7153c4cc8cf99246283267bc82d11d133d65508aba99e70ff44674a01953e2802678c74f118d33be28f879099db1984675c52d0f3933a63168ae499cf11bc2674ce586ce0fac1e84ce388de23a24d1ca85134533861ab844b071d337e1aa83d904ae0e4c3d18cdd936a336e55b8a6699b3170c0394cd78a0a1dca66ac7470ee1334e235807299a318b44634cb98b7232e2667c305056533365088aa313e9332e3c7878d0b8a20ec0394cc98f1e1e342e28522997b17cc65e4cc785961fea662c7490ffe1f6a661c749100e1f62660caa7197f2adc5394cbd8656026265ac75b196932ee55b8990997316ec4734cb7885e1a3a65ac75d004132ce15d843e99631d744654caf90f22402656cb9501ba2f1a655c3b90f3e32a64e38ca7951e29b2652c0cf0c85328e2548717121132860bb868e993f1dbc64ec92114c1326e12b83b8993324744db8390992f249c51a4c958f221e2c3d8824498f300341158c7899271b240394c9188d231d2647c37506ee0082646c7f50ff60bfc2dd8072991724fc644c061122324444994c8790a61e7a642c90d01ae320e485800c99031d7c2ca87f898ff1d7c3b0802098fb037c63dc00d18f301844858aa3126131de55b89c098eb20d4419807298e7164c638c7110d1531be1b48459087931b624088f698d7141460145378a6e163c2784c6984b60974633c00d010a243c552893e98cb24fc0424c6391ba318648f8aac98bf13a427387f298bb045c3304c5b81ee194a62cc02f018606640bc808700e5) (ReplayFast.packedGroup 6 0x2c340338acb0242007406085250ca513be46688d107ae2de43818b6d00c62b2c2778b710f5e35745b08b550c0e0fc42048b59169a095c1aa804512460a1c10e89c1124e281479c49c181162c344e08f35077a1d143a7810516ea19844168ddd0f21248e4c88999124e248c4e08a0d077a1544680c1051a0113be13888cd11a22de43b287c109de35745aa82291e7a240c700c74707ae0fc42588b5911d2095c1aa87fd1e6a38047784f3d96aa0f5c05480a711fe0fc42658b59088a0d541c74f3b82aa19ea530c36f087524863fe88e889df13bc6ae8b5489df26ec4908a61136a249c5338747015602941148ef10ee61ff43ff84f316ea159c2778ee58a5a3b9279cc5530aa213cc29686530cc2030407d49b794a2294c48e891f136e28241c985531e57033c7954f378a5a04dc08286609e6b270453383b90f3e11ec42889029e6303c41d54f2b89e6194a792cefb11953bc61148cd49dd7019c38680630e061b847758b75015602a40538ef11e4a22ec48187fd11ca20dc23d849b092a133c5ac8b5d06ba2dc43a483d716fa1edc1fe8b5116aa095c11483b90ee23c0670089c09de31c3403180670e061b847758b75015602a4053885111fe1334265844511ca117c237874f117e2d745aa835716fa0f5c3db87a907e22d445b88b590452095c1c78cdd0f3d34e603380631a721c0c38686dc9a733c045b286e7170a3bc45bc8d391e56209c05580a91176214447a8ab5124e296c5be87b50f6e1ea44748b6116a22dc423785050e8e2d5411487728fdb1fb42214f2b904e02ac05488be9a732dd45c28d391da93c9605580a9117934e605580a9156a249c52d8b7d1e4a2dc43d48d389e4b1f1c05580a9011602243a488cd0f6a2d8444585051e4e22ea778cb851e023bc45b6806700c61b7434186971e4a2d643738f2d16c23cac5be4f2f90a223d2795cb85111a1b9c05580a5011602240338acb1112216c7978b751e562dc43a38f310a52159c296879d1e6729ac48f8abb11e93cc60448065003e1d7c3fd88cb06de0b32797c85b0e9e23d455a8abb124e247c5438a6b1e5e1ebc3dd879f16e22d443ff8ebb1dad3cbe05580a519d615b2796cf071b02293a795c08900ca20b43ac87f911960dbc1b882cc9e4b2e143738f249e5322243f94f278ffa1dba792c85b11ea2ad44938a4f1e0e2d8442d88f51576247c5358b7d1e3e2332791c21d1e4303741c94f1f8f5e1eec5b88b510e8e3c7612b879e9e0f181c3924ef1970a3c045b286e70d2e1be45b4862d16fa23444668d5d16aa3c1c7788f1b880e2d42778cb710e8e08a47788b790f6a2d842828cd714b629844938921152628ec463864706aa03745ac83f716993bc61388b710e8e223442d87c11de22d6478cc3551a97095c463879f1a962a52778c85b015602941fb8b4d01ba23d455a8abb124e247c51a8a6b0c8e3bc43ce4f078c5a1ec43d48b5116f2216c7838b5907ee2d3478bc0dd1bfe190a783c85b0c5a095c2048b4d01ba190c51a89271482299c55a86791e0e1e7a78ac3b91e272aec788caa113893c3e55d8f0d954229aa785c229071e346c66b4f078ae23c1a784c82d0fe53c1e3a287470e9e2dc45ba882d11d21fcc22f885116ba120447e4f05822e0fbc0a84f0390b62de2780c06700c61b9437c86e2841b0194565820d04893a5e74b83b9152a2aac4e14eff86aa3bf64938a93118d3bee00d801d0ec53be612b8b509def11144704ef584520e5a779c2291a193bc6279852d0acd3bbe1fe8b5489df02240328903120223a447384ef08520b3410b8219119513be04580670fee1fd434184ef0b2d3bb625888d09dd702ac0548873104e22ea774c5050c813b9e42888b89dcb21443ce4d519aa20eea771c85511e93b86362868a9daf1d243ff8ed69dbf0fc45ac4edd8c0e3b6e42988949db31afc4754ed790aa3b2c47a4ed590ca23d2769c7490ee13b462cc86949d9f39f42828d2e9d9b1d8c4654ecb956a249c764ca5b0ee13b1e432879c9d8b2ab4761c91f14be1dc2760cdbf11c53afe1ae8c9a9d7b318474e4ebb84e6225a630cc6114bd3ae630388949d6f181c44f4eb588f61204265845f16b93ace432879e9d630f942674eaf8a061dba756c80711c53aae35688dc9d5311bc1d54ea784ae1e8a752c6af1d4718bc3188c7a9d431d2440485070edd3a7e4e08ab712b53a7640388de9d372c2c563809b01a6036c63d4e9984ae0ef274bc35d118d3a563a48c8b8ffe1dba487caa5121d269e64580849237269c2be891b14353a4e3ef87db0b4a15f2748c40105493a3e06c83909d1b126c4814e8b8ffa3352744c6e70d1d24c649880609d0f1b9c47e4e8591722de2741c49509953a0673e8b609cff03743214e7d8a0a1dba641cd2f0edd24364868c829cf711ec22284ca9cf3201c46e4e77956234cc3214e7589361332739c0dd072139c63a488071cdf1414736c76f18c7318c52f4e6b8a0a1dbc734cd2d0c81399e05e81649ccb0aac158867b0cf205740b0857b0aee31ea731cd1b0ee128465518a109cc3139c2db85289ab7397c69b883d1ab5397e47588e90db2371272ec8e1154e249c55a8c6c9b8f187c6e34e5b8192048269bc4731a6d39662e085bd0f15395e1f683cc9ca3394472ac6d31082239a728cd651ca1394e0f886d50e79394647388e90daa34da727ccb90b2d)) (q (ReplayFast.packedGroup 6 0x37ec3b74f95805e06946e24f67805e00cc32a4f5b86ae0e3a7a3c6411a5a1dca78fcca907713c0e10e8cd49d0b331c3ce4c7f841a232a55ac8110a0a23746df864094732a8451c4a5f9d8a23724e2caa114bd24765be8d031239257e550895e923b13bc55a8b7d123a196c296865f0d8a27145b24a6d94da2af24e4cfb51e0527165ac8087161a022c0338ce711a22d542048407169a048472d8b5101ba3f2c46587450eb22dc41148cde923b3d1c5ac8b8116fa13bc03280630d2e197c0828fd71fba2d5448e89c916ba11e47a98aad1542271463f8b851d0a11ec4824e8586aa323e6d583ba98ff2d747a98aad154227145ac83550152029c044808711e212042578f670775272655a84ef0cbe196c05480a715962c3464784eb09ca1a54329842f086a3d54262491d8d2e2ad45be8b811e8e2d64277865f1fae3f7435d8b6d0cb602ac0548089010e01940318acb161a022c03389c90222232c7ca8c7f09da05e429f8b7519fa2dc4426880711ba2ab45508f1f170a222c7ad891d1d093c7e5be84ef119a24044288f1e9f2b3f5446549c996b22d541aa865f020a0224043806515962c340458067169a04841ed80c71fb62e147ec83bb1386272455589ed15522b047a988dd11c223dc5ae87fd088a214448f8fc91f293f6604580671fb13f6e32f80c71fb53f766ae8b7c9fb7232c7e586950fd624027ecc47b09022d7448f844311961fc434a4fd789de02ac053806300ce1d043724fd598fe13b47684fa990223ea27e9caa114113f460c587289f9f1d3c4328f1c9f9b27b44e44f9591961fcc3fa8595042e3e527e5c01d018e3b427e4c6950fe211027e3c7f108853f16120829a9f87032c0bc4fc18e8e204473e4fbf86de232a7dec8510fe93eee0228b509f7310142624fb794d220445494fa588f623da55ac4ef0156029c0318067156a1d0436e4ab5956a2df276fc37911953806296865a956b3e9455a84ef1dbe2e1448288d1119a240470088a11f6d380670089049f6f12c44744e01919a23445b88fb30f762d441fe8e0116a93c7e3dd8b5114be29ac7788b551aa63c7c5ac4fb3880e1f0277cc7b71df13b7e7d284ef0d9e3ecc5b64eb58152029c23d8eb51dbe13327dac0ab0152214445d882710ca2dd27d9cb690dd6339c5aa88d107ae0fc45ac83551d6a23e455d8aa1138a0eec7d8c1050cbd3ad605480a71d693ebe3a3885b19eb231c47a8cf5152d3eb63758d7e9f4f3e9c55d4fab8a5a36f27d4c8dd155a3e9e5508a6b1b792ad655a8fa580c6019c37084ef1f413e8e12b8045050d3e8605580a70e813e7e23d83cc9f2f0da46fa4cfd8f5e33f27bec77d11952ad67be8b6909de02ac053806300ce1a5c3a086dd1e122ad45bc4f6f90aa3d3c7714cfd8156029467e4f09815602a47b74ab58156029c3a08b6d12022e1442d80ab014a1bac47a8abb15722ad45508aab156e29ac5218a4f1e0e2d8428f85670a5a1e743a288c10e9e19e45ba85711e113e4e7be8b6909de02ac0538f8916f23e4c5ba88cd0e9e214c3a08b6d11a224045c286eb11ea2aec5508a6b1f2e3b7a7cecabd1f3722747ccca8f15193e5e3d88ef99df21e7a7c9c08900ca2b2c0458067105a1d643fa87f30b2e007c27382cd192a3e361b488ca9efb13bc044808b1f1a2df47be8f9311113e5664782cc9f2723a47c8c8d1096224127bec08901163df27c0c08901163e027c7c36d11953e367c48b7c9f171eac6e54f89906e3e1e05580a91f0b1ea445f4f838f522df2693ca3d1a4e0e427c0c75911093dfe3ff8ed299cf02a405383fd19cd3df641688849ef71eac45f4f79888a23a24a0c941010929b65478a6d0f393dde0428943150a25f40f14f7590a222ea7b9c36711953dc66d887289edf20dc45d4f6d89020d747b5c8f9196b3c4c1dd4a5794b2295a493c80111b9247627786970116019c48e891f803a05dc768491d8e8a2c34565891d196a2dc248ecb7510a6200405580a511ba2a9c5548aad124e247448f8a671512297c3ce88950ede14b430384f30ace2d827b4ccc10fb53d9e1eb84c49ecb14443de4f5d87fa3d727b1c69711c13d8605480a709363d7e1f884cc9ebb02a405384ce9ea7112c4704d398fe6232421e4cc794ce249c55388dc99772dd443988ba9527247455488dc9247231c1438cbb152513be27788d116f913be7a384ef198e2e045c28d390dce1a5c5be8b59119a248c330852d1ea62dc43d487b116f22d4442d825711ea3c3c3d24f539eba3d4c7774f5d956a2aec493891f154e29ac46e881116f21edc5a88f578e8e3a9a491c8cd07ae2d640828f5716e23d6c20489229eb71ed45bc881110b6237478f8f5999b62a9a7abc7a90f622de45a8885b04ae23d455d891f138a29ac1de88c30f3d3d560438b0d028203040904f5386aa0f5c05480a711f211ec2658407088a2d444708229156626fc1c74f518c0e216c47a8f4f912a3d3655a8f4b956e2a1a7a4c0f702a53d1e6818b7c9e8b381c4704f4391ba3d0670388f49e7f36045534f3d891e2d7279cc72911c23cd66ac8a509dd7029c052811707ee0542663cd390116021c36286cf0e3113be775806300ce1c0c38686e11a7213bc5be4a0d90a61d3c3ce49c18ec2331a277c08b161a018c56588d1119a13bc5a8840b0f761ec420083f5124619846ee853f0ca6007407d4923810e) (ReplayFast.packedGroup 6 0x246649b8060801b24640064917922e003248ac9150019244e489800ca18b1d2464f448d90b6123252fc81114bd3f263a38fc898d300e46344d9d814e3672792c0cb1e4939360218e4c921700a44854e438152390a6cac74f1b29430e2059024a1831ec4692411387de044a085c03702150ce605083388677028419d41e3813e078a0f2c09f03c9038e01380e281cb009c072433781420cda116c029045908be014822e821b00dc086425f8072097a29ac03b0a69142e015850a8a1300ac284450d80561432304c0a30c1101260128048808f0094023460d81461832305c0a30c15012e012804a81c3009c07050bf8f5e234a825c2ef209542f61fe8deaa0630fe48184ddd80863772724c0331c91391e0198e469cb700fc72d4629815618a229fc0430a7d149e019852680a700f4029462b815618aa311c0ab0c45189e05586268c4b02ac31240fb805e03ea07fc02f01fd03f601780fc820300bc080435181520d42027c03d009d014601e8050999f0b5c66741f5814e07d265ec0431979048601f812084db010413645238066148a081c02f020509ae020826a84df01041374269808209a2294c0330a51149601985248a5700cc295424b8062092a123c031048d09260188248848b00c41225029814e40a2826c02f20993f2e2db8fca9cc300cc73050bb846608f4167490b8e8e1d443a9800d045e242c5518988a17301340a850b78b261a2a85ac5930ff142ce30785669db3117c76c4cf19e9a23da54acaab152a33c2858c7010e8142be41388e8a15b117c6ce84cea15707bc26750a98bea179c45e50a7916e17a445f50a58a862252851c5930bed42866d8872c94f32a3c53c509f809a054a84ec23f054941f63f4869293732a844dc4a75955629d249fc197099124ce840886b010a24fc552893320fa203c4068060a137144c278509983a210f284bc61f0e7d425606881349b3b23a46ce88eaa12720a44158072a12331d4474508f858610ea49ec93d010942362c387f2a1170bcc16750898b861e42843c703120942164ef8c1aa10715442a984d30a194206359907f88a6238283ec8df11ba114c22886b100c141ee18b8315077141e624490778de223e283ac0d908a60e42839c487134d41c60c88390927301845268938a0df23043b7506d834e1cea835c80111bd41a634e8c10951b2a345478a5494132a845048550a033406444a50679dc641967038926a0c704141de506190b6306282fc1f1099541763a38c14a05f40bc47a490f921e003282dc10519f5416634e8926a0af0cdc488c061122226ba6d3cda7087527e654f89f8a0ab0c2418383b8a0a7214444b49f7954a27da828c45f11d1413e3ff8c16a09b030c0cc8100a097082c12550498426084421d504791921d643ae82cf0875411634e88dca0870874126829ca083381c46f4aa9888a2aac55488dea07f0bbc21d503d8642110a4f3c25b0ea61e7a246c85d10be02144f3848ca0771bac76a5039859610ea81bc5390cc140d637388f4a0670da421d5031848237aa817c6e70cb540b629c865aa0571c344845029838a065c0fa50278d2e249a7a5c7b1119d299e7a58a66a04b1eec46950238b2213c2810c7b30f15407e3a78c16a03b188445e501b912e406646f90179ab22a2280ac51d0f15404e126810507a54046221843b033632326edc4590989211e41d8dda908b2114038884693fb2a8c4fe4a6b954229ac3cf500f86ba120420f500d80de01b4424500b8d8a23ac804c68f0d160bfc0cd8cb900e5401e0e981d70cbd3f465568a530d663f444704f4f9e9e31b26cccd9914d53fde36c86d700e53f8636986d500e50a5614b82950add3e46303885310022252735c3a9074a069407e41138932044c1e74cc99992397e019878e9c8b1d1c7354d3b9fc2365c7c88e451a762b1458c900108de23ac4748e5f0ffa20fc6e281a7106e2b1400b8b35048e0eac1a98ff6a0031edc68f4d3b9ff63f8469d849d2001401654a88c6a007150c39250019fc23fec24f80989fff095c655c74f19553fce11a878c9c8b3fec7f0870d120a24047028e4510f602640e781d30d1e1a5433286c91fe536a63d488cc99a301046d44a3d947a334452c8a9a9ffb21ec25389029ff71c546574ff78e8e3fda7fcc87b093a240a7fbcb25165a327c5944f919b2e3e444748837104e23ac34b8fe1119a1edc450890112061c3438a87171fea127404c8b25165a2c5459c8b35165208a43a7862d1fdd3fd672f8fe7805e00cc3294fe38c5a3ba27c8cfe710f621e44398fe11fc63e4438686c9120a391404c81cf03a61a543328ff389d616627c8c4711fc6239434b8feb1fce21ec43c887306f63f847c887170132005c5628b25165a2c5459c82451a6e356c3a785c3165218b47f68b351fe308a47f7c5051e8d3fb63d487929fc73f9c7f188e69fd71edc6924fe79fc2240448187150e2e3f9a6d6cdad07213fa61ab835517a9327e2828c9f19a13f9e24e847108e612cc04c8ac51b8a01cc4738fe58b7e22ea7f0c0a9015624747c488e711d62dc43fe84451fc22d747f188bd0f6e2d446738b5506ae3d847ea83d916b13f8e45088cc9fc324747efc45f11d53f762568fdb8e2e24127eac2291faa3bc27eccb4101313f5e0e986649b6b36d4143493d954624f264fcc9f15313f5668d838e9f97139c2cc4fc98f3a))) (q (q (ReplayFast.packedGroup 6 0x46ae5088930a35323441eb88cd234f194432680cf0f060e4422288eea30723d44329182a34b437c6848be6a3472f2c42891a18eb220b43f988e711d232e48cc519fa1be34245de519da1be34245ee519b8eb220b447388e90f16170c8ccc1a90db9465e06e86990c85465686f848107b2464e12b91919e26446a8c7c7a90f19463667a8c30a317120464d51898812235a8c3c481077533d63a7886519e9461655c88f4a307216c6228b7915f6454a8c0c99d121a1d5415a517f8a3213c28b8d17111e945f63a78c3aa2f7181c8bcc333113945de4328c3aa2eb121424189a6a2e723241e7517190ca45be57f8b7d22a6311a8b6c1250e5124464888338a2d745244da51698ffa3bc28b3c3f711a145968a98bcaa2c7058463d5161929e24d28afc32f22bb076c266515b960e2e148a98c4aa2b3181c2a8515789022f8456d8b5922a54556051809f0e59454e89f86d90dae454663a914f9a6e23a28a6cb690032005400b8a2aa2970f6464d51498e8e3bf28a3cfcd077145161ab8a1ea2871024468514190b6182a89fc8e711d611cc63a513d92ae250289dc37104d144e686f9137943e2ae289accb909e217142e188e6a2671ff4473513183c644be48c897ca25b0034501512186ae4482895c357146e368450f83931eb61d2c3a680df01ae111c48689310d5644a62838640a24f1d1c6a551258afe448e4898a14a2431d1c50f511f92ee078a88eca130afd446e1ae83b8a2330af43fb51178ca644562728660a22730d434e8c28a2231c5438b8018a21f179c2f8856ca21b43d42768660a0230b2c808510b8c0a17fc4d3510981f211b41d3510797c2201c5ef510598721a746165103839607d2880c84700e614843c850ff97ca2fe486f8c54a1fb0b2c84987f4a1f7424c3f950f9812e17b487bc7fb154a0b3287ac043007e1982879cb9b1f222e3a759c74f1d6543c604a85f102421982873d0e721df312c4038c42a1db437c5f18ee317c143ae42987d8a1d307440bc50e79896438462150e58e8e201c3b750e3948e28c4870c7490edd432e8658c45100e30f272fc0311cbd2c360098759161a412a86fc48111f143765d08c391776303c30380450aa13d5e6218bbb1eae2fa286dc5f50e3243660498888a1af1d8486ac36b1195434e3af88caa1a30dac465820f0749433e1d383ad06d6091a866c0a500a5432e4008811187543260bc8692a18f2bfc5be8072a0971d6428c85950caa1fcc5528693105e3162802cbb717f22f3c5968c3e9b072f7c5888bbc967b007c10b85970ff52a865508b3d11b92d265a286e10c992d1632981a70c992c3627786c316192d0608e83ce967b237c2258bc70d3a2f1259cc35105f20bb43fa4b3589ce145458e4b0380360db45814b319ea623744088bc8965b112c4088b111653370446f4b2586f200fc02083d2964301bc0bc4b1d8fe62a944274b1997ca296410883cc9547082c5514b158eb21fd43c6821715452c461148ce0961b1a0c3638aa500e52c0e0788ac587520e9c17d8246956f14943264aa195422372555c59509e12a963f982f30ff52a8e177824495432fc434e8bee953f089c66a4a8d8e562a3444f4a9d923a239a010cafb00412a5e5738a96951f2b6c5474a8596062a1253fcaef14fd296657f8a58949b2c1c5264a4795ee291a521cae31485290656b8a4094672b3c5194a3195e628c2517cad3145d28b656f8a2c94572bac5154a9b891e360a04ccacb013127ae56589ea807b00b401e4a998062412a029c02d00a5013e016804e80a300b40284049813a0122023c09d008d012e04e804a809300d40244047806a011a025c0350095026656280988033006404c4017802e026200ac0150131008659e8020952f2ca40104a8f963a0082542cb45004129fe598802094b32d040104a4d96920082523cb390041290e592802094832c640104a3396220082518cb35004128be58a8020945b2c840104a2b965a00824f5cb0d0041023e0478020811b0234010404380860082020c041004100f601e802081230244010403f807e0082030c9eb00c100364f5800c810b29340424917949a245a50cca4d143124be526892e926f2a1449b4919950a246248aca851229285e5428a1693072a7c4c14913953e244a4e7ca9f139d262e54f898a92af2a7c4ab494f953e253a496ca9f125926a655289a894432a9453f4a13954a284a4cfcaa5133d2536552894c930f2a8c4c349e5954627924cecaa31339254e551895293df2a844f7496f954225ba50fcaab2009138e55584e292e32aac4b84a1d9556290a4ebcaab13ad260655b898092eb2adc4ba4945956e25124f6cab714810bae4f682ea929327b44a4419593da065205fc9ed017d27764f689dc92cb27b44b2497f94b225fa49dca59127527ce52c8a468bc32a3c2f045b3951e16ca4b9ca8f12e5081e5478206918f2a7446349f19536231a4f7ca97118d26ae54c88c68c6f28c431b49a9945a18da4c3ca2b0c6d26165198636930728bc31b45e1944217824c0ca1f0bc116ce50e85b289c727c4271497f93e6138a4bac9ef09c50bae4d582ea92e726a41754207930a081a4b8c981040d25be4c182069293261c103494592fe081a0e1c9750385250e4b981c2832b25c40ca493b92de065205fc949017d02164a28084926f250c04240619276018249ac93500c1) (ReplayFast.packedGroup 6 0x3746958e7e9243437c411cd0317b10cc655f8a571572287455d8a3906ae103c4118c1b15fa2cfc5bd8c290c5a1a6437589ef1cfe19ec33c874502ba05840af8571124230fc1988c47234220b447488e70ff206a417883250dba0b342e1820b0f210cc62708ab9143a2b0473287570aee15e43e6890f121a24c46328447044a0cc4175492189c21d243a6890f001a25e450d81e30e56167c2e6857e90472af47cc835712421bac37886ef18222cac5b38aeb16d2476461188cd0f521ebc8f28c271802309442d8607112a227441682e3066623a449e8d3714fa167441151e596ce2cac5748abb1e1a2ae43d78c010e9e3b1c7598a1f0a5e18c48b84921957e295c4908c1123b2308c8f28c25233620b43d487af11ce309c60086971e0d47a631786311219479e35591baa3cb2afc52b8abb1fa60d5c46688d10f521ebc2048c2718022e4c67a86071e0e011431d8552a3b32da45758abb14720d5c8ec88c10e92309489f86971cfe477e8a18b92a3b308a455d8ab9143e26e44e288d107ae1dcc31f839292432afc52b8abb147224848ec91df0c5a1a648f1ce7f23c323446818409232a2e2a8efcb6515ce305460b919b227e1ea43d7869718323c1c5ff51dd9e0e2e6a8ecc35711a247648edc62d19e924866d589209dd318b434c8ee8924308a455d89b91eb611143a38abb138a24843b851d987e246545ec4fa397723e8c5db51d7822e05327d1cbad0dd62eac34c862d16262b445a783571f462ecc8eb8a3513da345477e867b0cf223e447a816102be138424188510bb246844a08bb10e9a244a8ebc8d10812190c8e8c0dd170d3e8e1ab8cf484f309e47d18c37185e2f1c61a8b6d15de23448e89153186147461eb8357175e08a461c87491e56270c55c83f117ba437c24083bb22cb1b9c7d8515790ca23da7d1cfa322ae2b5c5aa8bd1178a45945d191d1179d47568e18a1f23a718d448951d18dd6234476a83d715763c448e5c3f1177a460e2408ebea2af3e8c13c918322ae472a8e7c77318ca16bc6444821904201845415157a2ae31045b88af322a630ea8abd1570dd62bac5b48c2b22a630928abd19522ae314c8e6cd0317cd455e8b7874704520d5c46883d71e562ae447c83f122ad472e8c18bb916a22b4c8a98bb2a3073e8c13c918317622eb43758bb7239623427b7c7ff0c0e3dba8e5c3d70e920d5c43288f515763c44786879d0a5a1984082918707e22e928e2c2b112e1460e7d18279230546a68d488d0a3070d5c8c186e70dd6308c61487490452196c468852d07ae3cac5348ec6a307460c55c8ed4a3074714114874914ba1dc4404877306ae287c4eb8639232a219447a8abb1e1a3acc01c82512306472661491c79a062f6a8c1c86511ea2afc52b8abb1e1a135c0158635121a27d428491552305471661f88d1232a0fc45ef515b84523caa7d1c27917a6315c5dd8c4318aa456c46883d7119a0d5c11487491e5629a47d18c0f0f6a3144429879f04ae0fc45f44fa384520d5c46883d70e923cac4c983f122862fa47d18ba09e5729746d087731e560e4a71bc0cf0ca509e613c8e371869397e08b865e9c6f397c13c8e3704f231528e1c755238318cc50f51bf83c61cba8dccca706ae1d3c50f86350c6645c43cf88691282244c158821f040d45c612a825118cd397e13c8c5504f230d413c8c53179e45c472f8abb15722afc78689d714ae2edc6148b7b167e2df457f8afd06ae45bc67a91b92306302a8dcc51f0c9a1b5c7fb8d37236b210c47451838c6618d43a7886506ae3acc3ce825504a214c448989b7121a2504242841f0892111c4988f098d3646ea72fc8f52306214443288371e1222d445b834d2372397c8da51bd84e63aca8b8d171157e295c55c89d715763c341ab8bb7185246548b78be510ca1d3c67a8eb30f3a0954128852d237a147c3308b450ca6047408b80faa37b18cc57e8b3f0c6a244c486915506ae1f1460588370a6225044db8485083e1114224844711de24c434b91bb8c021c928dcc75915ee356a8dbc78f0f160bf412251b59fee396469b88eea367193447785211a6d46c608b83cea35b111c112838e84f3234413c8c2b186e2f445dc8c570dd646a68ca8f9387e22f9a13cc8cd0f5e1ea44688fe704f21b9c32d852d1f262e146288e4f18961d3c429879d14de33e420490dc9f273e4c3758b6d1866393c42d8c310e9e1e746538abd18da46c27c9cb69184e216c7278c250e9e1e746538abd18da0fc45ed4e4f905a393c7fb88e684f323343d488d11fce09e45e98ba316aa460c55d8f0d22a60fc45e58fcf177926de31a863302be319a13cc35711a20f5c46687af0f523f9c7c98c39170a2eec6288c0f0c0e46a434b8ff70e4a393c5298a5518963c347cc874f10a61e7c44e827304f226da8d4c8cd0c9a1e0c4734f9386ae23343d787a911a23f9c8c18abb15722afc4dc8a1d14ae46a434b8f931fee0b5472791b30e4a46b46138607180146ce5d7919523630fc45ee51ad87ae0d5c4dc8d051e1a3c443d787a922aa1c948d688c10c6a18cc8d788651d661e742968661020a46c41dd91b30c0e0fc45f151b387e22f5a8d8c5cf00721214241894718ca280c487853504a2181c5da51af988a181c6034e4f90861d6447482fb05e21e443fa87f90a3217bc72751ad93de19e433d8cf50ea2167c2e6815d0afe)) (q (ReplayFast.packedGroup 6 0x3e64917821f0452087455d89b91e560d5c682803315862b245798913123218bc35589ef244e1d143c8522fa43e324c473522d8ed623d455d89b91e560d5c68288eb11d21a5c48e86cb244e48a41c9522ba32a2b6a914c0dd0ffa2afc52b8abb138a488c3bb850722aa44c43945227957626e479583571a0a08a4911522597be2b6c71f52238ffa2afc52b8abd1f32487c016803315e620dc910cafb1e0e225457185f90f5e15ba90fc7fd1b8a38fc5998b6f187a487644b88950666442a90dc7a9119d486631792178eaa27ba3b5cdab0ed548567cc8a3a8ed748543b552138cbe196c08a811102f21a542f584eb0b3243d463a92038ec20b043fa476b96a22b4c90986e72012324c3648d3711d20be43b588f718da11ec9018ba48ed72b4c5a892130dce402464982d51c7e2ec43648d3711d220d45d987490ffa2aec4e289b90ee23cac3b55213a42648565698b511c822ed442a9214a4272b4c5a8835711ea2ae44eb9217090a484c16a844719261074155913f1765485e47a8abd1f322ae44eb8abb13722b4c5a883570cce484c02d82d5088e324c47392171eb60e5406b80dd2432108c20e8165090225ac4e783e0a4331ff416b82ab112e2ecc4138bb4a42f2b4c5a8822b1c7e2ec2909cdab2425485662c8bb2a42723d455d89b915a62d44795876b1eb6111447588e90d9631d46e28e3f17662ed476b8bb09e570d5c22480df07211dae55e8f9915760d5c51c8b1315a62b445a88b4f1c7e39045d88bb504464694498893523d227bc3a587490ed6244c5d980d7227e1a5c323433184f20cc47958c52a423072c265520f80320054020520d8722060c20f520b8fb616943ef52099baa3192903c969133e0ad4211920581620592900c75910621e42300c601239f01142a94f2b98aa3cac60d51a59026181444a505b84521d1c7788871239d3cae3628f671e562df48b790091c7e39043738c3f189a08a476b4f9384521dda795c6c511d6239c7b3840f16a23a2680484731a6e32e42e2869320b61952198c279066230745dc8c571d12469437388cd0cbe234408292011e5631043d48c4f10b631b47c94f2b91a23a241ab822907e22f9c24083bb13861d1c795520186ae2aec78883f1230e2f9a8d2d1a91771454647a91a50f52216c6274e8987b20f7c5f39167173d0cc62078331170a35f460f433186622d945738bab1b563a248a8514f8622361a744cb6515ce3a24373900919261b2c36492011576453c17f8c751b8a0be460b8c1910aa23dc636847b17b2480e1f884c6a29f2b9c5b2914ea01323ac80488e6a40308a45738b65138a26e47ad844511d223ac3fe86cb18ea47fe7698c169d132b9c5b28e8922a338fc60a4e8995ce2d941148e4118323b5c60b8c59a27e1b24365915086630d5c20786c511d6239c17f8d7d00ce19441988c591d11468e2f68fcaa01747cc20f4d7d8d8a23ac47382ff1ece402c6be81a500e632e4349905b818643a26bec6c50ca10cc617f84451ece194432688d1019e06942e283d700e60e4475a8d7c84f309e41988bd317a22f3c5e18bc7178a1a64375905b179247fc5e38bc50dd63b548d188f4a3ff2afc52b88cd23fb1ebc3d48bc11e0e2f3282dd05b06ba449282dc6eb162e2b5482d91f7a1be44966818bbca0b71a643168abb15722afc51c89ef143a295c320874b0e9a1d2433d86790e4a141c0b085cd22490cc6198905b186947c63a8875318cd45ae3ab890f18ca120c43688f6a0b709e41988c13184218b45d78c3718720d5c6d5905b22d630bc8a18b9501ba47dc4da89bd1dfa34cc321869723e21d3c61851f78c5a0d5c1c8844519ee30c48fb8643146a47ee3a78efca3f3215463651f786ae0e4422486f50de61a843368b6b15da2cbc1ab8393072208942228c8919ee31946188483055e21b421291f591ee47ce4ee8ac0a2d72ebc1ab916b233947c65b68aef227d46761148dab06ae0e4c8c6c0dd2243450c5ca505b986e2ebc1ab905b185e46345ca80dd233a2aec4dc9120a33b467447a91ef8f5247ae42d8c32a31b23441fb919517b944861c8844519ee463282dd1211572437c6818bdc866309e41988c2d20b631528f1c2292255416e60f86990c5a2eec5c18b47160a478c621914317420f7c06e8e7f23d628ec51f86e7141625945d08bbb119a1ebc3d48c0f18a2011486e905b026d47ae34c862d06ae29f473f821f044a28d451b89ed1dfa294433d86790e4a05740b084e10b3e31ea8f1c35704522da47d1d14317410cc613c83311f4546b635786ab191134761ab91ac92430e4c31fc8c10c7e1dca198c331183a30ac62986eb1242437c8e649218dd61a643168abb1472478a198c33112421bac6088c291a3a47ac61151ed808a14043008552a3d7233446887a907e2309c5ed91e590b631b28efc4d90a15476610f82251d45468650589609a3b347437591df04520d5c1ef80dd22d60e4a68ec6eb0dce0d5c68e91df04520f7c06e8393137626f46538d330c9214146008d970cb63eac6134d1d918208a431e863b11a20f5c68e50ff9a360e4a490d0df12424722695cd290c91248647c847b081e248460d8aff21fe34ac5ce811707de0f3c1e9837106e60104330865f0a7a1c640498268924323e449091e11a571a64316835707be037473f8a35147e27b44df867b08260e425b4c3df14fb) (q (ReplayFast.packedGroup 6 0x1a6198806904f14526024828680d301a45dd8c552292490e1ef8fa2a48326d463b8c9aa45f0e4c3a48d6ca2932eec8a48c549d933bf4764514986ae2e145838e3f2466450c71d8c4317421ff463a822901ba312c1c987491cc5224e1b88373149901a60348bb711260f5c03483d907be45245f28b9d247e23e455d922f1e1a460408b86610a5a36ea91fc6e71cbd484e3a38cd6a29311ec8a4921311ea48be5be8aff2466390471d8c4d18ea2154623521395762f949098b9ca447141432252139e1a46045be8aff022e0f4c1268e411b6e31328a4cb7d15fe1b9c804922f1c75224e0348893176d44ae04e80a10515224e895847b090a120424192132446490c6ea92132446490c47a918116f62cfc333893d247e26ec4da89bd193a265c699896314ae27545bd8b3f18ca25a449e897712822bf41ab92451126016c22391490c5e18c40b289130552108a449c93d144624a463291ad227a49048f1872500ba01243058893051549165be8aff01be03740f187290d2e18f477e913f0e92311a91fd23f17c9490e5f2918116f62cfc5be8aff15fa0d5c37386ef127a48fc4dd89b5137a32744ea8d3312c6397c5ce924105aa111c649868f02aa108c16e8ef0a48303744a0895718ca46b489e8b6903c218c40868134a47f2dec5be8aff15fa0d5c7958d1d1eb60e4c498844501ba16745ce83ef0992131c0f790c705f238ea8b4c3bb17c944ae909922311f223dc37386ef0de2460489589bb193a45a45be8aff1c75478e28286411182335a895cb7b167e0d5c1c980d701ba2e748f189c3225648f672f8be4a4770c2c18a8282a3c746045bd8b3f15fa297431f91e2a44746045bd8b3f15fa0d5c55d8ab9138a26e449091e2a42708a48c044d989b2287a8c0caff16fa38fc61f513d927a319449891ad0a0e192227dc62f09f61902895c3bb20f644f40854f8992da268c43282b49d1719043a284f30f211dae6d2872480f7486415a4069881e1dac03d83d907be48cc7c48e8b0dce48c48f08e411c7601a48044e8b8ed60f647458d0316b13a2e3b58f8907be484c89591811d16296c68a9222a46f035c3225223a466478463a8ed5244544ae47488e708e244aa909c3d9045248da7c4c3df07b20f5c9098f890dce48c491b82291d16296c68a88f708f64784804922f91ca324c17c84c69f130f641ef92130ffa23d455d8abd138a3e647c4922f24632d647758b4c9f130f64114827d112e48dc5b88f8916f148be7459236a447450c5cc521391d2239c238891d22574784649407b8ed601ec917912b0dce1bc437788f3244627241ab840f242623ac2228f5b136a275420f922782aa1a3a909d1810ffa1a5c913914324262b3a913c69723021ff49198e4100d2484e06e8b6907262304731406999261b24428806910aa1b246498c7524262e62911c35711d2239c911844508e21a5c48e89b5192631dc4ea802315862b2420f841d062224dc4a0895924620eec1dc80b70216093c489862f16d144ae91d91812256247475a88eb11f2111455d89b91eb544ae3b5923b225623e423d90df244d44ae3fe923306ae2aec55c8abf138a26e452b8d050ee223043a4915522562b0c63a8b36a47723a44738445123a3d6c4da8d1521be48c291cc3571fa948d62828776a45f0874114918111d2239c238891d192600cc5798fed10b62bea034c06924262e6a8c0d22f23022dc47da882d16f221545ba522f95e620b441b8af710aa2bea8c0d2331c7e390463a8c3d10aa30ea03dc76b00f61bc491a918111ee31b423d8eb5246e48c4913c7fd244e26ec64e8ef0a44f0d5c7ad8393088a03744759227098e0be4917522788120fc45c5521f8a0a19228c0c35715762af44dc8f991a0a3cac68e8f5b088a23ac474891d0d964604913921ea3032aec4dc8f5b088a23a43fe88eb123a271436583571a3a3cac6828abd1f322ae43b8874924722b0c5649180a4731ff47208c75188a2cdc5b9921ca46b1dac114923511ee31b475a92379a06489291ac76b044a08a4014807b0de21b9c1ab8abb15722af44dc89d71f323cac91192272466487c48e88eb088a1a3c0aa8eb5083d48ce3658e3ca44f1ff45618ac915e620dc90e8afaa44723a4473844508e224741c88c93244303748f0d143159d01ee3b5835711ea2aec4dc8d1d244601ec1c980dd23c146f68a18b96a3031dc4460912a80f7121447a807f00f601d455d89b91a3a3cac1ab8d05157e295c55c89d7043e489c8de88eb088a0e4420f841d01ae06bc39486ab0c7a24c48c089eea37b08a447a8abb157e295c55e8f991e1a1a5c48e86cb0ffa46f471f8837005a00cc91051bd8ffa2bcc7208c75187a30ec8de8896a44f121455c89d715763c441ab88e911ce111448e841f244e48c2914c6050e55489e0db83baa4471dac47a8abb13723cac1ab8d05244e120475a92231eb60e4c22288eb11d21a5c3659228a44723d455d89b91a0a2afc52b8abd1f3208a410f923122aa48cc475844508e60e44911921f01ae1aac31e8ac315e624c44f7882d121a1d5457b52338d2e1b2c911523191d2239c238922f992648b66818adaa44f199c3b588f515762ae44eb89b91e560d5c682922d088a3d6c1c8841f0452087c06b816512d625b42388473244e2c2c48e8b711226239c90c882d16e9489e1148abb13723cac1ab8d05157a) (ReplayFast.packedGroup 6 0x399c58652698f2e0a0a933c3571a3a0e4448c80b124cb25b40b24b0d89022f9424284832102498455d89d90896237c3fe8f530d6211ec3338357081e045c91f88f5134621444998c891a3a0b7440e89b508463bf40b28745015a306c57f8c47187e397c1f787f5161a43d410883d29ccf3d4c358844b11be42042408e6717c9498e003800b0c6d399e4ec8483090a0d5c930923f1346322416e8e670845268e55d8a5312f2268c63252619576294c4b68967126e25dc37789a39b4a078c396454980d2152461c8bbb134649761ef8fa318a9268e3568f53155a26e41ab844b0722315406e8fa28a9301a42a489a3186a49746d583570896498447c918d157549861ab844b0376107c4ec918d937246341c8525d986a2ebc33392611b562dac5768357089621c492e88f6a4c330d45d78b6b15da2cbc3338dab24bf0d5c225912f1a32497655d8ab9137235644eb8f2b1a3a3d4c20f86b524be259c498512f86ae112c49b893d12da44bc7a988df0d6a1adc4988d079a3a0b7468389b4a25f0d5c5568aa71372275492f841e93470d5c22586ad1ea62a9c4ea8d15083e107447b88f9062249743568f53154e345447c86ef0de223dc225835713aa1074188841f1562295c55689b9147235643338ded1d12268c5a78b13126e31944b6816501be0e5432181fb24a1268e51c8e8911f21bbc37888f7062226e4333835713460f7c8a18b4b161e44ba8a8c0df072944be49b8c6512da44ba4d1ca391d1223e437886e711ee0c444dc866706ae3d6c7958d1d0722497c10f80dd12d625b48a889a3056a491432f9219022e2c6c489525d8dde1bc45db866724b9497e1ab8f2b0722035c0b2525d8d5a3d4c55689b914720d5c2258ded167e2dec63289691d1244be0b280df072a190c10f92509d1318c406b86428a9301a424284811d1215245ee8dab225d496e65389aaa4b31d1c785512f975e0d5c2259143172a03741c889bf15663d4c46f86b50d6e112c1ab8391137a258c1f88b6b15da44bc6178b2d103a30cc644897903ca38e4601915f8f6a2352897c3f116d62bb485f8d0918061ea471c8c3303ca2064897454989061204242866708961ab47a98aad154e2ac451c895f1372275468a8a5722be49645d283f116262b445a78357066224f46328941139625a44ab83e101ba39fc1ca86490c62494408681fb0446108c5d88165217e07845d4872f0a9204ca92cc357072203748a18b86a4ab207440d8c7aa2bf49541ef83d70d5a3d4c5588a57154e34545578f99155a26e451c89c509061204242847b06ae112c6f6833122862d2c5878b8b18ca457c5cb8229072a035c92c515f9a121ebc3d48b8f1736181c42d915ea4b32da431f89eea2bf22748af872ea4ab1ab47a98ab114ae2a9c68a8aad137228e4241848506ae112c6828f5b1e5634741c8821f01ae037492a5257a286340c5c55255a28645465a58b0f09f53a265db8c3509061204242847b11b2103c3568f53155a2a9c5588f0d1a2a295c39083d707be2cfc5bd8be5173a1dac2e9c72911ea1c940ed85d30992133449e82f712ee11e40bf81e28ed711ec37388f3022e0f4c332824d0a5a1e92390c6ad1ea62ac452b8aa71a2a2ab44dc8a39090612141ab844b1eb63cac68e8d050722087c06b8b3f16f613ee13c83318dde1daa13cc93d09f63192034c40f04f201a45e98ad716aa2f441988bc30d8a239c74488ea86632f445e38ba3179e454492a8bc90e422d5456b8e3b1c8231643fe8bcd1796215447b8abb157a27147cc833104fa225a390c72111f22aec55e89c51e1a3e645aa8ad71c76390462c83310ffa2f345e58855112e09cc6db472196aa2b5c373900919260b543788b53162e2b5471d8e4118b2450c3fe8bcd17962e2442a88f715762af44e2895f1f320cc444a921d112e09fc39080db027549565aa8ad71c7d491e42d8bcca33b23ac47488431925454624091249f37036c06984fb926213ec4874b698e9a1d2c487433196aa2b5c71f8bc91c7631643fe8ed3179501a613c840f00d230dc5b683311afa304a198cbaf16da2bbc71f8c2f045230d471d8c590ffa30c43a4877114ca26fc8ce406984f20cc40348bb918ae491c5cf8c5301ba0f7c5808b7f16860d5c7cd8391136a26f44ea8d151a662da4114821f044a31048a886f10dde494c6328483083a0c4447b5253a35a39fc928c62f0c62243a5b4c0dd06ae0f7c3338c531f360e444de8963136a34544ea8b7f1686492c20f841d11f223dc0dd83110dce1bbc632896916d23ec409a4b698376078438f81650c622da2926c0b70219492e24091cca02726f44b18d331376282c64e80dd008a14148f18d9b9b3638e27cdc0dd07be1114809822918823e6c9258be70452310492688cca49f1d643c6524d8f52313c8c8c85b04ae464447b524b87e234243d787a9181a313c303885b11ee2aec55e895f1f3238e4925889c9f3711ec2408be707e2342426384c90f5e1ea419781db181a313c71c860710b63e6c4b0501387be03741ab8393137a258c69989b51a2a31dc4dd8997088e11242228b0116fe2d0c80988f911ee1bc43778d0317ce0eec1dc907b020e093c49e8c651282244c49891ad09f5492e0ed832f099d404e23d848117ce0fc426384c9065e076c14190130269492610882cca48f450c629524593862ae41dd916511f1))))) (q (q (q (ReplayFast.packedGroup 6 0x459c5ca528f8902453e5ee8d031869380e35c8919149136b61128d1d05c6380c14545758a92199c03485751b5a2eac8a783d7250f23445db5271802e28ba8a7cad1169e0d5c225920d229e23e455d8ab9137235644eb8f5b07223d4c20f841d05b207ec05886b1126a24e448c898b134a25b411781651d3a01fc15a514fa41a2c4c5a7835708961bc43779271155a2a9c4dc89d51a2a0e4420f841d11ee02c48a752718dce0d5c2258f530d2e1c745db8651119a193432d80cf09e614b42ab8391175226ec505854a9b5b49c46d683d707b20f7c7c488f9157235647a9869711a22f945ce8b7d15fe397c391870f0e16125c7ec523f802e29627c4c8d11b5f2f9491f8b9c9b5b49c433383570896483464c8aad154e26e44ea8d151eb634741c8841f083a23dc47c821f01620c443788f8902c93266906835708963d4c46f86b11a0e326447c8abb15722afc4af89b913ae295c6828f5b0722107c20e821f01624554644893512724a3a64ccf530d2e0d5c2258dad1aa236bc5ab8651248a033c64c4d51876e34146a88ad89b5f1bc422588df1a0e3d4c358920d06ae4a1c48c8003006e2c6c4b683bb02ca270c4eb841e9b5b3d4c38f86e70d2e0d5c2258daf2522027472f86510cbe2d2c06781051b5a04e2948cf530e3e1bc4373844b11be341c358920d06ae4a1c48c8003006e00d44b68e5f02ca2c3c20f813912be2762906c35708964832947d267144a253c4d2807f010206dc0d780e3056a20043968139008a182a6d7cdaf1cbe2b32938cc1b1b560d5c225927117b24a3c906d081155a2a9c4dc89d524194a3e5b18ae50cce0d5c225928f11f22aec55c89b91e2235644eb83bb1ea6107c0db86b124cd4a3e5938b6315ca199c1ab9287251b35649225271964e2d8c572866706ae112c938928b251223e455d8ab912be26e46ac89d716223d4c20f83f1182a1ac493388cf036e06bc09c87af008a2ffa945d0811b8241d2944c6ef0de20d5c2259287155a2a9c4dc89d51a2a0e4420f841d11ee03448a752878dde1bc41ab844b1ea6237c3588d07191224e46328a81250e23dc55d8ab91372275c933841ea50f0d5c225886d0622218c20e881f13b226e45884d0786ae341a8b0d16101c515d62408575250b2e946818bb6a3772ac452b87288ed71ac48dd45758a9201a42ba876aa5071204940c3df24ad15d66d58574a4ff318446f527b991249ec632527d903a206460a8c1924ef1ea468449a390ca311a3b5c069081e15242ba848117ca0f7c5ce923f16f62cfc1eb8483090a11ec46c89a3154e2ac468a8a570ed6174a4d1c48117ca11ec7a9876b8d2e1daa3d0c22507291dae60d83df173a2bfc1eb8723822e0f3c33083d306e20dcc32684e5008115d63b584810aea17866818b568aeb120423d86671346257c4ca927d04ee00dc01a8039163604e41f881db099a0cbc144427788960d5c4dc839101a241d47ad821f1a3a3414241848504ee2abc5538ab114f2275468a8a570aea23d42f092671262108c4ce92771279178647a8483090a0d5c22586b10662319443292068aeb120c242835708961bbc479894118ca244c64492070aea20343aa87d884ef112c1ab89b90722034483a8b111a3a3d6c6828483090212147a988df0d62499c498893924da24f454086ef04ee108c4ee8ac111ea24cc430881e84ef26e468290750d6224c449e86ef133a24644ac821f1e1a257c84a82b513de24cc3e884dd11ea043455e85e10e4604e413b87a0a4fb120492b527b8dde0cc46d286b122621cb284ac7cf0569268e33389d9155a2aec7a98697161a26ec4da89bd132e258c4d19095006e00d4593813724c3033c3285095a4d23d4c358844b11be4204333909524c149a60138025076e04da930c8f50cce37542418485126e31944b69268a12b120c240848506ae1bbc38f893718ca36bc4b6895919120b742118165249a42524d1c4811346489e58d9167161d268e3338b0d1376265c4da8aad1ea61ac434b844b11be420455d89d9090612042429261244e268c47a9269159a459c56c52699ea61ac422588df210212141ab8c89044a0b74171842302ca02f49348efca4e3450c5c85227890612141ab844b0dce1bbc632922722862b32586caad1ea61a5c22583571a0a0e4493880cf0ca22c9a3b5cb7b161a2ab44dc8ab114ae2a9c68a89d5155e29e4786876aa4f3147c3c9527790d60ad23b5c44b06ae0e442408be524ee1acc83a8189173a1ca41f7876aa4ef112c7ad821f06ae0e4468e8d050cce49e434b9276a4f312045f28b3f090612141ab844b066225046328c89240e203476a8b3f0dce23cc72f8b9d01a2244c3aa85750fb12c367a9869716f62c344dc927786ae112c1c880cf24eb194460d504b8aa62d7a586c357161a412c0138025076e3414939c9bd12c604da825cb3f1576276422588df0ffa3d4c35886972102120c2408485081e306c57f8be524e623d44288933188e49d416a881d187e1d6482588cb0fea0dc41b9808f059949d655d8483090a48266449208a4e7120c242835708961b9c3778c65244f322416e9227084549c655d89d91ea61ac48408483090a0d5c2258f5b1a3a499c10f8c891272108c63289a50dde0ad449988f4961b2c345ce526f8a3e1932936cf5b1a3a49ae10f8c7a961b2bf459f8b0c9ccf14643264b0d8cce) (ReplayFast.packedGroup 6 0x1114226844f1f12453c47c8abb157e271451c8f1114ae1ca439285ab126215245de835d0776446c092824f23d2190a2a4cad516a61ab439285ab1912289439481db162e0fc42648497093245b42e5914117922cc42a4860aa2db2d5400a8019002e29028a7cbc717462f3c7c486ad11c2113c22688dd00be2d4c58b8ad50de21bbc88f8bbd06ba2c5447b8abb14723c441dd911b020e093c1298278962b2f1c37786f10ffa2d4c58b8ad510a221c46328c891036205c4068bc9179a2f2c3d48759162a232a88fcbc70dde1bc435688dd11c2113c2268b53162e2b541f88b2b1912319443888f715762af44e28a391f32447c85f8d0917821ea48bd8bcca23f2d4c58b8ad517922cc42a48bcd22be2f0202fc6ad16a62c5c5d184850902120c5de8c99155a2abc5538ab11566271451c895f1f32345452b8f89066224f4511911f11ea1c9489e805f179245068fe8d0880bf017c11391e3228144f6356872903c21c9458b8b530662319456a910b19122f343b58bc10f6a467a88fcb17090612145a9894112ae12045de86ad11e641a47d190dd889e036c0f08195249a04d2834c3f120c22f2485f8d0917821ea45e68607066a2272830c227103a33527d1cb1716a631943568ad519122cac7cd8bc91a121ea490e8bcc9f373194644893d227a141c0698f9b16d208843ba4f89a2862e2264cc481177a0fc4241848508f61ab45a98b1715aa238446e8445089a113c26481db1656322463286ef0e52293c68a8dd49657206c40b8bc924ee2f322e9c331127a49ec4bb85ab237d15268f1850510360884751864084ef01a42a48277177649745dd844b220a3d4c1ab8c991562295c5568fd31e2226e461c83911622310c62a85d31f462cac5f4916d077515ce2b986789b0f17cc4444c99977649745dd91051ea62ac452b8aad1fa626e461c83571a3a2c446218c550ba6450c5d0928b16562fa423e847f17062d1c5828725221636a46284b2b9a121ebc3d48b0d981e3c1c62845d38dce450c466865b0f5e1ea429690dc84ef09dc1eb928704ee152403483d90ba6453c2ba91c88ba709dc1ec914f04ee0f7c1ec83d70a9201a47c48b0d244e2cac34e8f531562295c5538d150906121423d88d9081e45542e94b2b97b6459c5c94b0d84ee0f5c1ec83df00d215247c48483090a11ec20788d922262cfc5bd8f53154e2ac468a8a570ba52c26356906884ef15240348277175e2eb42ba87d389024a1213bc54906ae01a4225827718424a3c3e989b5137e275468a8ab3083e23e43368f528fa74a3c61a87d318260d5c22583911622033c617929f154e345447b91ef11991f4e610835708961a8c7a9918d155913ee4eb8d8684ef152403482770aea30a42ba8b6716562ba490684fb0c72450c5c9928911f22ae46ac8c9884ef12043e98277137e2acc7a9869d238d09de27d87d3090612042428357089634147ad8d1d0722087c13b869d0dd63d4c5538ab113da345452b8b0d2516034437591551612366e6818b1a961b3d4c5588a57154e3454913915506621ca449e8189223d09de240863916562d9c5ed8b0d22ce09dc5c947d389061204242847b06ae112c46c840f18521a747a98aad154e2ac44dc89ed1a2a295c6828f5b1a3a0e4410f8b3f16f61f4c94580d116131bac198872518ca3224487859f0c6619e23e9cbe516f62cfc3758b9d07de174a390c3ef236113ee1ab844b09f615d45748b2b16ce30443568f53154e275468a841d11ee23e468c83110de244ba2bac69d0dd63d4c70388f889f712042ba84fb18222f6434e86eb1ea62ab455389b91a2a2c4447a8c151a121ea483044fb86ae112c3568f53155a2a9c55889b913da345452b8d051eb63cac68e8391043e035c27d86eb0c5a23d433c89ef0bb21f4c27086010afe286c0308b09001918062cf872489f7035c3568f531562295c5538d15155a28e4241848516562d9c27d45758e42306a2a4c575177649742a48575183e2eec5c18b051872199c1ab806908964a649068c550c0226ec4da89bd137e32745058c7713aa258c559841f083a3d4c46f82dd0d6224644b692a107762fa48b38d9aa54306dc05b81648c03307c62a920d17062c141ab844b07222c4462192a1155a2a9c7888fd313aa107c951860124ce06dc1dd92a59a062fa2951c0b11742038c8b3894b17d2259c1dd81b702c94a8622583570722033c94fcf53253b1a5c32852998a9215d460f8bbb1872199c1ab80690896315494c8aad154e26e47888fd313aa0e4458880cf18864a745d0860125160d5c4dc8391174203445dd8f5b043e34747e98b83168e2c14948893924da108c4d2830f056a1d544f784dd119a1ebc3d490dda1ba3142300c0cf183e194c279851f0c02303a94ecbbb0ca6459c28f8be9219a10240a781051d314a6660f8bbb18aa112c7a99299137626f464e8a0b12c6307c8a18d9b9b362e8294dc31306120a226cdc6970ca2193494d80cf09e6303c0228d9aa5371934279926f1de6310a94cc69706ae4a5e9308390a52306e49334d87816202d42118a1f061e42522bac5490cce01a42ba8baf251e361c1ec83df25222f726c3cb6b15da2cbc1ab844b252a2ab455389b913aa34541c8841f11ee23e468c8183016221c40dd8d86a52b0d5c2258f5311be16c46838e03030e064420f9293872226e44ec5291986a)) (q (ReplayFast.packedGroup 6 0x46ce36791b2a6430d5c224815d08461f5c3404fa1a59e1d64416803100661e42277c4ef1f414c76017803315ce1b3c32b44ef814e02ac2778742990b1d2c3a68c84a5ff1b3c328518183e63c12764c35700be46043738c4d15fe2df46298e53263a30fc114931918524bfc60d862d2636311c3a487ff1d914bfe367916f25fe1ce442a87ff14ba17e498fca8911294c767298b7d15fe394298dd13f212211c47f053198d7e4022575ce53001e2bac35f930d0d1e07b40bc53178d9e23aa98ac6f30dea46e2989c85511ed4c461458287060e0ce2987ce5315f62de472853098c5a2a528c0cc4d18a60d5c02f918115fe2df45ce81f31afe2aec4e292ff18364c34614862d261227ba986c6bf26171be439e5309a6124b3c67a8c46888f1a0433c816102ba1a8463d42eb888e089419a82ab100a0baa984c747187d45461ab844922a132161ab8d1d1e560e4c6428930a60f141c4098f92a59f33dc2398e50a3030d5c02f83df259e23e455d89c513724bfc60d80dd1ce60e4c2228229187e460467b8c2923b6311a967cb7b167e2bf41ef835710b623d455d8ab9138a26e450e8d1d05024bfc60d80dd1ce60e4c2228413082208a461f918119ee30a4623862d259e19ec2d1857922e94bfe36792ff0c9a45bc61f930589e63a52981c93718ca292c37b862d191214043508640a6031aec345873b0b26163431252ff8d9e49ba97ec20105694bee44e844525f30cbc26252f78d7649ba7cec86306663e7297ad2ed25e624c4358881711b94bce359928f889e23828a0c37122811cb63038f070ed61cb4359928ea5e314344fc8934a5df294c7e8876b12614bb622692eb9032237a75dcdb710223aec66a52e986160c5414452e786720b8c22688dea5cb0a2414382df06714b8e40788de9f3b3e7447b52e18ea609443cf52df8c9a4b7627392db8b6e149279acf350e5546ee8dd8f52a5b3295c39552d7925a24d296ac725036a1cba969c6050b5e2252968c62d0c814b3e53a8a1d0d0223043ef52cd92da26943ac8c810ff21634961821d072a035c31e816513de01fc965c20521294a4e1ab86970cda194420f80cf25254a4649c89a508960d5c94852c9889626d44df8d15156623d47a988df10c21ad435b881922e93266632885519314b1e2db8692a58b35644e152c38f1a1e443d78522a58337047a94e7387be39ca95fcdc10721477e4f791df0c8d4aae29887a4a523338494892aa94db21bc2988a6d1ba94af628f8652a577368492247a1800e02c43d082b4a573377432952b7866a206444b52b5804e00a41ca52b3902e2252958c0a111394abe7a98f350e494ab634e8f52a217028c88552ab8846087c15a50dd8c0e4372954c9ff0a694a9e303889ca54727b4527529f87be0a0468e8c88a5331d14675528f83be269a945c9fd0a694a263738e00a50f43a434947a186ae111c3d052858ca244f4347525d8bd616628bdd17b0d154936412878aa41b243c09a52098f2247f655187f8a3ef0dcc46551ef8c0e473a8c6c69f231947b6326926f09e63bcc61f51cb8c06200c44a51c986e246fe3b088caa34304e4068810ca33f0dc4658518d82ba19ea8c3c865189145ee0e88692a2b313cc8e7514f820a04da8a0c267079944f60cc80c301f5449644a889d05c60cda88fc25705112c8e01d803522b22c8a7c4c3571f11437642d8894a0e31214834c93714961bda7d1c69918513e6e41688ec9f1311248384e8f98ca32664cf82b4965713ac2f5853e962b20b43c8428186ae1124747427788460a9c3fa40699cbe2e7202fc27717a62e8c140805f15763c440344973889a237c16e841c855321bc4f34135890a120c632406991a20f5c8e5405f84ee01a45e9805f17860a045e382a923ee1a5c373871f0e3a197c46686510cb623443268105019e14b41eb814109e6155c5c48bc1026a46842a542a985522ab478891f70dce197c468810507ae0fc45de854986ba461a154cb53162e2b5447088dd089a113c15490df11f22ef4242848316564822154cb1518da4492140c277179d09ee47c8483090a238446e8725066211342d589a680bf2f1c3568ba300be2f3c7c483dd177a09ec55d8ab9157e271451c8d5914ae238446e8c99223e1114226844f0a9109ee5e78ba300be3e241ee8bbd178e1ab45a98b1715aa43745568aaf15622acc4e28a391fa6295c198827b11ee23e48c686f110e22f248308c65127a3e6c511805d01b6078432186490e5e230492885050442182c408877084f71ab41988f9914720f745de83d716a62c5c56a847b090a120c632827b227a4504394844d1792076c0968227103a1334321832f24a20aa44b9427b962e12145a984831282255c632895f147227141ee8bbd0d5a2b5447990691f46113c06d81e10c86065446088c524a2106c9268133050209ec4b750dd9746017c7c483dd177a2f1c5e78c99223e23e258ac8e111ba11342278b149f133e245e74b318b6a188a02fcbc7179e017c5988aad154e2acc6ac89c51472257c7e98d1511ee23e468c86e722f62e248a78bc70de21ab45a98b1717460ebc438894112ae46345e4906121ba3e6a8c6cd090f52491a7cdcbc70de21ab45d18b1516a62c5c56a83f110e231947cd8c89179242fc8f68bc0a2f7397c8a7cbbd06ba4912598cbc717462f3c02f86ad16a62c5c56a88e111ba) (q (ReplayFast.packedGroup 6 0x26d44df89d515663d4c46f92ed102e20045248c290de64aea524cc470d2e12045f2848316f62bfc57e86e714921adc498899d1b3e196c345868f023a13ac0aa803f084607dc15a4a49983649d434792f7227a07cc98046b989022f944798b7b167e1b9c22583570e360e4406786b9155e3e6467786f3026a29245bd8afd1cbe2e74329929f0a3e205c6058603112933be1ab8391019e12045f28c292326292660d8e7319dd1ae668e848117ca2dec59f8afd0dce112c1ab8f5311be3e2440b891922ea292437986b91ce601a27cec41d0f9623da677cb9d0faf07cc223427785d6112c1ab805f0e36313413b88f915762ae44ca89b91ab2275c7a988df25da107420f87fd102e20444008f9d07be0f645be8c3f188e2e745f287d70eb207cc08b8053088e367c0678c29072a1a8c10e8cef18353e760c3835708964ad46708391043e2dec6448931123228944ce8951056a01fc04183331f3a0c34933860905121a8c0228a7284ef11ec240827707ae0f7c57f8b7d17ca2e743eb811700a60f3c1e9837106e6198429c804084ef120c225835704ee34141c88d1d019e35fc55c8d5913ae3d4c46f8b7b0d2e3e2440b880125221a8c93a5305856a0c0c44453038d6e1ad48ba52bb8d4e1aa48ba522d8d46306a915caa713da19e28ebc9dd156509de2258357081e26d44df89d51a2a2acc47c88f51dc63d4c46f92ed10a2218462387fd102e2bf459f8b7b200a1d648ba818704ed323e3a889ee94e705840ae80e2888f0fbc8eb42eb80be111c1758bb9176a323c53951db8c8a459669989f0991f2b4c5a883572366340c5d98ba510aa120447b8abb1e224594647519183e61cf2539ca731769321636786570e861cf42f385bd119a157c3124a7395a62d448d98bb31dc62aec78889b9138a0d5c6818ba5090223441eb83bb020a367c5d68a7323b62eaa539c8d107ae1b3c642864d260a2ec2175c44700be29cc1754c85990a2332539ca732322313a46ac1f308121cf43a088d50b7e15642f28624a44b194432986cd2447155c2728524a42b319409a8f9ca3271aec32851919a062f9c24083d9232129ce5399214a307296c2088cbf1989394e06e922294e70d5c6818e5314e60f641ab8d031ca629cc240919306ae340c72991e514e713bc3738adb17be460c8d98be110aa1d243ff8f7f14e6296a8c1c4ef15b64c645ed4e539b560d5c7298abb15722af44dc8f111a0a460c7d087651a0613bc5f08b1b16ae4c549124e539f421b9c7298d0309de48ac42a8c6d15b63942915d1e517c148969128bdaa42b340c5f183d9242a30f41148d0317c612041ab88d108122e6c95d835707263d6c06e8445262e306290ac6e7261d46a636a88eaa34f1cf43a185e70c49321636791a685d7111c02f921523520bac642922b157627146428d03245a4c0c7bfc2291efd48b6681931aa457340c8764c85a45648b455d8c8509de46ca642cae315e608a45648ac3004626e44e28d03263a2b6c9838cd707b23212916c8f921be3ad491691b29daf34a432242eb9afe13bc55e8f99157626e41ab840f05d6199c35f8e3f1afa3b5c47588e715ce215422287fd1ce6225456785f9237307cc3a142eb95763c345608abd15723e849158f9913ae0d5c681931b10aa0bac8ca8cf50e9e3acc9708b1b17ae2b645ab8bdb14da475412a91cb237224d44db84850892107a7d0cfa1105a2a72915c4ef259e340c9818229245646cc6bf8747157627143b887ff263746545f05303a32a2f7a967c7af1199485646883f1232a2f8a223c447176d46ce89f86d5263542563828701241d3a5674a8ec99bae3b8a223cec9189a314c866835700be111c3738aff16fa302c3eb91b31836485461f8229212a311c42a874919ae3c2c52d8cbf1a2a331420888f6a12b302c282835716f62cfc5be8aff15fa1b9c9678c290dea18b442d86f3260626ec4da8c9d13aa345477e93071f264c9447b874d102a31948ba899f0892057484a8422a60708a45bd8b3f15fa0d5c1c9930301ba319409a8b9d1f3a07cc2fc8740a60708a41ab8d1d1e560e4c64480d7260e2da497fcc9d13554b3e35f913ea42b1f5c5bd8b3f16fa2bfc57e8357259e38fc6238c2910aa1bcc37a862d242a2aec55c8abd158226e490c89ef13ae3e641758f2b0eae472c8ba8c89126a244c6328161055e109290ac62d0dea1bcc42a87d716f62cfc57e871b264a31b449e8be512ee46045ce80dd242a26f469989630c8638e435281e4a42b319468e8f2b253e4c0c90a91caa3671b3c8d98e530e7a1ce497f864d03e603ec2de801d0a494cae7cc8894a65300d401c8b33264f08a414352b181464ac2992c4832647218c47b51b3a366394c6b2c8411ac94c862828e94a18f07cc1f784c89daf3e846128af71c7d111e02f8c0b088e30fc1148ed700be43343eb8c0b088e30fc1148b7b167e2bf48b78c1b1afe2aec4e289b9260e321466b47d787be0f645ce918117c9111e5be8aff259e311c7718ac105d62df457f92cf188e21547718abd1f32472c71f8c2906ae2ae48e18a1d13ae2aec5bd8b3f15fa4c8c8638c1b0c5a27bc3ab9321088e24c48ba87d7121a058421250c796fa2bfc36792ff23661ff44208843112a431c2fc819f0e854c8e5be8aff1c7e30a49678c4716f62cfc57e85fd0af222543fe91b3183618b4223875713dd) (ReplayFast.packedGroup 6 0x22ec5ce88511ac239ca4accbe5218e2e7406e83df16fa2bfc72091b31852311c3168d17187e08a4917405383e60fbc26682f708f206a40d2874302a6188402948d58c3e1d0a13ac84703e209d23e9c34d09951e86316867a8def01f457f8b7d18a6356c60d46b9818203ea2b9c4ef1ab513ee1a688ba85d7188467f4275899622c43a1407d80be0bac0028bb50fa601f45db8d910c722b445a7844b06ae2aec55c89b91ab2275c7a988df25da107420f86a30d6a1adc3fe881110020a9c5d6891912722ec49668bb280fb2c4c5688b4f0e3601f413a427783f60b6415a427597562b445a7844b06ae23e455d8ab9137235644eb8f5311be4bb420e841f0d2e061c40b88111c0624e4338898d13de08141179261072907fe16c822e80f74cac557406983fe08ba002c2eb00be01a413a807b04ee00141ec928080fb01f455c8d9080fb112c1ab8d5913ae3d4c46f92ed200a107c40b81871c0500162b984fb11aa112c1ab807d0f4213ec46a8005136a1bda002cf530d6e4bb435a8939134a112c46f88010d460d5c4ea8d150d721074992800505691bde27d8f530d6e4bb446a86b51232292c22586a300fa0d5c38d8e730dee06ec0df841f13b23c441dd925680fb020403e80830de6497a27dc8d50ae613ea46ac3571a0635422b9c85b19e24ac227dc44b06ae1c6c27d85730f432ab455389b91e22275468a8ce11a3a107420f932511ee087c0dd8855056a269404280370776366a2b9c44b1ea64a548029293164d13ee3798d191c0e4a5213bc27500f609dc94188f3090612042258357165a355c6cd85e109f62ab45578aa713723e644ea8d151e5633841c88d1d043e035c2b987a1112a205c40091750de64a423d0ca39090612146d282788ae70d5c22589b90722035c68e8f2b0d461ad4948921924d913ee24086e708963d4c46f86970d4620048c8873d03da471c6818bdf17c2367c3ac827f9cb6232a13bd28304ea23cc2418481090a01ec22583570e36355c6cd85e1104609dc55689b919c20e440679193238e1bcc09a893d126e25dc4ac9257253e41d440b81e504fe257c8d0427f84fe406a13bc481104617846cd8d570dce112c38d8f5311be4bb434b881704ee05fc328865f0cb6030446a80fa84ef380c379917480f709d464c8b7715f22cec27d827708960d5c2b98aad154e26e44ea8d1519c20e4468e841d083e23dc68c821f01ae06ec1888941010a244c4d2807a8ae7112c1ab8f5311be1ad435b8d07127232245408573103e2c444da89d51a2a107420f88f71a3206ec1888c648ae70d5c2b989b924320e4406b926c8ae7276455d8f9c89f709dc60c8b7715f22cec22583570e3613ec5568aa71372275468a8ce10722347420e841f11ee346410f80cf016206ec1888941010a244c8c989a5184e0ad433a921689f730645bb8af908963d4c9499294876f009c01283b71a0a49cc566427588960d5c38d8cef04ea23e455d8ab9157a28e44dc8f0d1ab2275c7cc92b51ea6237c976841d083e205c40081871b02246449c8c89126215cc4b689a5144a0f646cd84fb0d461e8474782b523d201fc431830d02ca035c3d292150c12150c3224e8f9372087c10283950c7a27ba3d0c08101061e840b244fb87b2366c0c38d8112623c341ab871b1c06216c97084fa9b0346542f0457393720d5c225839119c2087c0c392b5132a1c6c48c8939191225444d28a25056a01fc041886306660c3493386a314e6227414480450c1109d66778f3f0906120422583571ea6237c97688171002366c6ab85e104ea1aa495d8939126221844d288f515762ae478689d725c20ad421184fb82c219c4647890c84eb120422588df0bc2355c6cd8801102e4bb47a984fb090612146c086b726064b2448c893912da269443088f5157a3e6455c89d715763c341ab92e1056a108c0b280d7072a09d413e85729b0317846ab8d9b06ae1c6c7018191030e216c47a8abb157226e478689d7072a4b842118e8f04fa09d443088f515762af47868f990ae722742e787a489f7120c240848508960d5c6cd8d570bc213ec5568aa7137227544f68d1519c20e4468e88f51dc6087c4308c65133e0ad4211818301623224903890f0d4e26dc2b944fb8896237c40088171ea64bb42408d571b36120c1ab8d8122ea24d449c8861134a23d455d8ab91372275c67083912522087c27d89130c66323a6c0cf891b0226d2677c44b06ae1c6c59d8af916ee326447c8abb157235644eb8f5311be25cc20e841f19de09de1ec827699df061c2d88939150224d44dc844b06ae2c446708391103e087c05887cf1226475490c8e029933120413bcd0317c501a6175805f04ee1b9c03483df07b248f45ce406980d231345bd8b3f15fa112c1ab8cef0de61bd48028aad154e26e44ea8d1519c2347420e932511ee087c64c50058dea1bcc22583571ea64bb433686a70d52107c64489dd18ca2b049924cef989a2dec59f8afd08960d5c6148cef155a2a9c4dc86b90722306c067919299df31345bd8b3f15fa112c1ab871b1ea6237c94a88170d6e1ae44da83911ce6033c5ce81f319de06ec0df841f13b2111c788916899df112c1ab925f24ce402c99246b988960d5c4ea8d15083e4c9468c81bb225d01a6373848117ca1ae41ef80689493204444a46b9989a2dec59f8afd08960d5c20790050d72)))) (q (q (ReplayFast.packedGroup 6 0x4b0c3fe889510a2216c583890112064ad638b8715093a026294fc0130022003c2828649147628fc64e89bf072608a456987b71f82008294acfe715ce004c008800f08160fd432486970d461ab45158aef0df21a3c6ab865e96532ca41c852938f524964579529187e2495a941c257145d4a0624a8904a4e7000c01052598026004400787b70f6a28bc92c8ae2a4d3141c27f8c7aa4cf3bf4553525f8bda1a4a92bc011001e11bc22f8378a49714fc3324ed384563b4a91ec831105e01ca917c0f7074d489e6f28550a42f1ed42b7521588ea11dc0394cd991d2239c23a847719b1384647488e70f1a06a4708520d94d21e8a6becd7d0d8a23ac473846708d2171403951978c5a465a905c16f0d25481e55688dea3ff2ab44e2876ea3db4bfc77851d5833a11028d0c2f30881465621e82f1088545ae1aa87471de2095c52d8cdb18ee1e7c1de848d877206f42464d4d84ae35328b4c30d04020aca897cd8908820c8c84550f784821e32863c745214b2a043b7504b94ba2a22805c74925fe3dfa802c9c513723ea63b88f9f91860e3a642c6cf11ce23ac17f8c8500e6170425f8742990b06840d28c849d77129421d4e4d8b421422713d2ff0edd31e61208831105e0e941d481a500e5299e5b68017002a29fa4fbc22318f118261268f9e876b114413ec81d11bd03963a68359143d000e408874710b6393447b88f50382299c1da879d1f923ea45348a6f1e1a00ac2d68a5d1ab2258c5458cd511be4ac444a889703260b9449c893500c224c46d2871d1366278c4a78a29127a0cdc3048003006e00d4778827d0a0a039422a8137167e120491343b590b6393447b8a6711ea1d1c408803b1c4e176c75d8a8b151227147868d5919aa1dbc6e68db711ba237c26985ad03260b946d692a90b5a09340fc847b13ee243c284863113de2dec1a983b507062d5c5a98f9d87d60f326d6c03b1b593aee42d8e4d11ea176c713803b11ee299c0e0874710224ac444a893d128e288c5018ebb0ede327455788dd0b521c743044ebb8bb63a3e26985349c9b216c3a3881115762ae455e89c51e1a35647cc8cd50ede37346db8ebb11ba237c958889705ca16b4183819320ad389e42d874710224a2447a8abb157a27147cc90a50edd36b66448d5094cf216c4088313061236dc53388969b37393432d4d8198ee3bf41dd83b90ea2041c0848c689ae3112c3518d29872234a43214d6187f637aa6abc1cd024135462ed8d078382319267fc3bb06260ef2678c0d106b60e42677c6510ca606a46b84cd3a212334a643c74f190d106e3c287870b910bae46490f684eb005c00c803e80a701f402f840f0836236413a848108f613bc5f2805305d6106c03e805f1a0e33c2175c07d00be103c20d88d904ea13bc240847b05d62f94029c053173915ce0f9815285d7017c20d84ef08960d5c091804f05d6037473989bd137e258c5598f530ae61a5c3518c0b185238e40ed930a85d701f402f841b04ea13bc091804f07be112c1ab8c1b05d6302c0228cef155a26e47e98ce10722087c06780d119fd34763798dd499ff2dec59f8afd0ca613cc2a785310a5e4832677c4ef0246013c60d82eb1ea61a5c328864d034a03ec060865f0cc21c046ee4573889601f402f8f5311be1a5c3fe857284eb09d420d848108f601f402f8cef19fe341e2258483111a0d5c7398afd167e2dec61f89b5137e347468a8ab30c423d4c46f86970d6a1adc40e873922ea1b9c6ea4cef890211ec02f8cff04ea106c225848500fa0d5c02f871b024603747398b7d137e013c5598f5311be1a5c3fe857319de302a13ac05f090211ec13a8cff19e301f420d8483111a0f7c60d8cf11a0e34761ef844b06ae26ec4da89bf132e27545598f5311be16c457e8b7b181630fc02282291d3a2074143828b25ce26b44d7899d1912061c97e842299e333c468e8697155a3d4a68ec3df1372341e5888c3e99e333c44dd8c9d23d933c61ef8cf084eb017c240847b04ea33fe5f290c7173933c61ab844b252d09d657f8c1b00be01f42778123009e106c13a89bf15663d4c34b844b11be1ff42b9871b18161944067844b137e2acc46f8f53090a33be5bd83df137a258c93480450b6238e40c681e512f236b46444c998c32389a566c6610def17c46ee457389de18843d5856d0e8622fc45a86f70be607b41a3834d002e091213ac05f00fa13bc091804f07be106c225847b06ae338495a8391043a087c06780d10ae6306c13a86510ca61b443668073069a132c39987371176196c2f98ddc84eb13bc42386d104e915ce277848508f618843d582eb0ada2d8c59386f70ffa209442382750ae6237c60b86c103e21a5c5568aa718221d044f789ed1a2a1b9c3aa867911ea17648b546f7917e22d43c683470be61d644454573964e2d8c277847b0ffa2094423827511be305c36081f1154e30443a08d150c661b9c48788f510d604d220dc07d00be1bdc925841b0ae5208e3a38af28ae7120498e857310452a06279864c883713bc24083571a062b6c58d8ad916ae39048d991c717c218b43a7886519ea3bf44f786f3136a291453b81351b5634747958c890d4215dc905841b0cfd292e051809d209525de41b88e692b31ff441391fe8def120423d807d06ae017c37b8aff16fa314c4ac84451a6e1b4c30f883d0e721d0c37384c103e6) (ReplayFast.packedGroup 6 0x182a57bc4f718f52bce35188e095df18b43518642817f035c05f4ae786aa3a62571c6ad1ea52b6e164844295af19642b34ad38bb61e72567c3210fe92b0e16487fa90470b24253844280d7089493540338dce2402018c4ff122500be47c8d1920d1008e4878d5080271aec32a40118e9e27c2007c823001e00440098023150a2bfc8288031217a290456d8033005e450c519865307b61ff41aa806b002600440078ae701ba234446688cb080e1de43a28a2f15e608a473183928133037470740238022003c009802315ed00b63da92728047004400780130062208c57f90bd148202645838adb06aa008c579802d14660f6c06e92cf15c62b0c37388cd0f6228bc02282571f622b2609b8e9f07792b0e9678ae3119a004c008800f218228bc02283db06aa1ea4010885b04ae23d455d895f132a26e47888e3905120e441dc81db065e39ea2e9c5eb0cc900b68a18afe8047004400780130062208c57f90bd148202645838adb06aa2b245618023005a296c5318a65193a297468a8a57137e2abc5698a2f07b208a41c9838f01be03742288acf15ae2bbc356907911ba174c243924495a7004c008800f080e337c939402d8022003c009803110462bfc85e8a4101322c1c56d802d159e102457d8ae30a0a3f9c5698cdf004220443b788c1156a1ab456b8aee9fcf14141aa8ac91586008c1ec822919ae362c7c9874d0e96037c06b925495f710240098011001e457c939402d95b6004400780130062208c57f90bd14820264583800315f600b4569840719bf1edc809402d80062bec3a380dd006600b40098011001e08a466f8cd70a5a290c3da856a9f4321ac49e4f6789120eec0df88f89d53206c7c985ad11b92bae22892ea95bf122408483ba92d31bac47c867b08f6055421e48239046004c008800f14b1208e008800f002625a45428ea915b60264583882315be28ae468840700bd208e56f848106ba28ac008800f00263aa45208f671046287c4e183b911a2101c94148238022003c009874f148e3e844114ad788124782515d31d00260044007862d14561be4575496995be026456d896925263f9c56b52b58d6a2372949c0130022003c52c837b160e004c008800f11a2101c51780051ece0d74466844b006600bc0098011001e4a4c3298a96a3c300bc01685729ecf00bc01683d707b615cc567496981322c1c56f8adb09020d745648ac3002600440078aef1fce29042ba844b1ece3d4c72e8aad154e26e47888d1513aa41e468c841f083a0c44632896915fe4ad41ed91e0a56b0e441dd818325413f9e0098011001e3f9c52c4099a6064ad404c5319875212c41d5531589aa15f204cc09912054c1e7e683bca607026448052e78c5a4b9a4f0c91913c21152973c0dd1ae13f9e035802f00624c1a04ccfdb01312b2e24f890481332b6c04c887b064a127443f93151596004c008800f120a4b9c57bcfe7152d2b2e009800f00222bdc565802100260044007930315fd4c5604c801310fe00443b1806b11954b9e0098011001e18b4973530f892a4c2e22f843a9d5301ac01780311d514c0e8609302a60f0ff41d44acb80260044007835d260e12545164099813217d4565530780d6004c008800f06ba0d545168ad71b37116421d4acb9596366a981ca2f2603214c3a78d4aa5ff0c7c1a85077890a41da82ad05511394bf621682cca5cf1c3451552cd84ca125c1e9529f85921fd27b3c0130022003c34b86ad1ece2a5a7edc49f1fb54a566ac88dd146e287c3b38640a5230e4c92cc76d0c91495e0f0872ea02700b4018901280d7004c008800f00d62962910c1d703a210fa809c34f054901ae0358d5d15ad3f068f4898904593dd63a382572236270c4e38a5d132e282c653876f0512154c3cf87fd065e17e47ba4ed78e961d344864e0f8452404c1c9406b80d623326c5c2291dad2a4e7cc889680d7004c008800f1b162bcc3d88a2f24421ea40108a93150a2324018806b1fce4b0c4168af710a61d3c7e08ae315ce478470785011a0603741a98ac91586008c56d925704ae23ac3cf869714d229bc51b8da112c6190c1c883931c72062c8ec4e0f9fce2b9c8f080dd002600440078d8b15e61ea40108a93150a2324018806b258620b457b88530e9e1ec45178d0315b6495c12b88eb0f3e1a5c7078a68a4430f7c8f04d8b9b563f045718fe715ce478406e8505001e00440098a93150a0d4c6c58ed70452277c5694ed78a0a335c1c988c11dad349e69386489b170d4c5318a651a6626fc1c88d8b0c9143c620588d09f83003c008801315262a143d787bb11a22bcc51782291f82299477887fd252223a27e0c3d71fce2b9c1a98fc095273f9c57383530026004400788cd1b562a4c52187af0f761ed45798a2f004208a44088cd514ca3f064df922107252a4e7f38ae715262bcc2828dab119a0d4c0098011001e23447e091e1080e0374517929f0452236c87f87769f833f9c5738a9315e636ac466835324b2004c008800f00423f9c5738a9315e614142a088cd0f823f042058a63146634cc06e9294952715045498aef0026340c8a190f10cbe196c72d80950a7d43c6009800f21e21c1429f8e5b0cc14b263818d9aa577216c80d4a938026004400788cd0f52008430392bb00263f9c57386ad119200c403592c30ffa2a4c54452bb9192004c018806b1fce)) (q (ReplayFast.packedGroup 6 0x44ec1e953e98cf223742b887fd0fe54f9e94a850aa7cb1ebc5b053e390c64f8624388f6a7bf08ec1d553dd90e223da9edc4f30f15385e55d8ab91472356432088dd09e6385a9eccdbf15dd4f5e10e82868ba317442ef8894a7ab165434553d391121fd29e8c2a7279f1d3c3ed53cd8752030473553cb83be1ca29e4c4ed0a7d4f1e1fc829aa78b0f5414783cea78705dc22053c1900e1dc29dfc81b11b94ef646483ed079d4eee512860a896312c45be4e6d902239b29dbc6a311b9431e4738b80a05f03043304fb58d5a249a77cc4e90a513bd60bb86928963247446684ef16da12c43ac87a90ef21ebc3bd8b7516f2239c5b0864d17022d94777cf910d5a2a246fdcd59124d12c646883d7119a2474044808700ca022c0338b711dde3be45c088eb11ce11143fe88490ebe0ff48b684b116ca193432890c70a4a033c53287bb137e3bd45a844b196e2022c0448087119a23447778b79123a3be45c088e70ffa12c45c2885b00ca019c42483fd22da1d7c2778b6d0e8a02ac05286390a523e045b087bb0ace2d442968ef11bf636f27c0c6070a0a2254825876e9df312c45c28eef16f2000c5b84eef96e213bc5b688cd11a224743a280ab0152019c3db87b516a22d849dc864d16ca14147c08b811e361ff440e881b1176214477c877304523bba77cc6ad0f6a2d843db8b5114b6298c66d8d331df24b843ce8649246214bc74d4f8189622e1448e874511ce3ed43fe8fc90ede14b452d8d15205d12c62778b6d119a247403384b116f21ea43da8b7116c24ee43268b651f0234ec5c04f818e8a32ec78dc6ad1cdd32ee05580a90ffa201c65d44b189de2db4466891d111a12c45c08f1b1f021d643d7877b12022dd45b0864d0dce3e445b28a910d5a4ece52b8f069e3723447778b71276612c45c088d107ae4edc78d53b989d214929dbcb2d276b2d74741c0a9014e3a0a9d9c4b1170222344688b0b01360224043806500c6022c77689031f022dc440883fd22da11e47b08407081e2d648b58b508963247447588d111ce01944468067119a1de442487e10962240a9d8c3d91fa94d76274935ca75f02a4052824d04ae2d4420387b705453cf61aa83571e7a2d628a6c68b22994eb607b8650a7571dcc46183929bb702a40538ddaa75320bc28b87f30be613c29d3c48f274a066463753a587ca0e9a9d1c34f116d4e862398c74a73f1edc9cec3f5119d4e6e3ff87d8a5b7317c96d539997aa2ff47e78bf4a67b4cf41e85397834e39249cac01d01f94e4e16587f8a7170ea41d281a527154e461b483a5271f11842318072a71b0dac3ae83a9074a1e343c781a50b8a4e2e17f8072a7130dd41bb8a8ea70f0b2421d832b0fe94c8e1849322a70b23744708817089e24c29c1c9f3157d4e063ae8790a6ff171c0d48072a3a718cc8e9537d832e05e29bdd3770daa3f846e2937988ce23a29bbc8eb11ce11a46e2537598ea11dc4754f9f938a26e47cf8772a6e7188439c537190363aba4f2c44b08a2122c4f28930a6df1dac39287290bf6062c4d3536d96b2005c00a8019151d4dae1a788bea6d30dac1b690f4a6cf18843a15365805600a43bb536380c22a0c40f525fa4be1a3a9b0cb4d002e006400a8a3299b3069407d400f801e33626bec00f1af9334e0078cd2a42b003c90a5095801e425213ac00f04e935960078d64a47b003c91e5091801e42428a9c00f22a531e60078c789c23003c7084cef801e33ba642c00f190940260079008a33b003c8ce4723801e1c8a62cc00f18b138ee0078e3aa41f003c9075101801e440289fc00f227d393e0078e4ea1fb003c87e5011801e4042047c00f011d43ee00790fa811b003c046403f801e00fa592c00f1649024600780908083003c0204043801e010a886c00f221936760078d9ca15b003c8564ff7801e3fda423c00f108d3f860078fe0a127003c8494e6b801e39aa725c00f1c9537160078dc49ab7003c6ad4e3f801e38fa728c00f1ca134de0078d369c83003c7204c93801e324a665c00f199532560078c9480e7003c0394c8d801e323263ac00f18e932460078c90a6bf06a40ce843ea2d70f648b5535d8b8a14929adc5bb0b314d662db8596a5fb0bc497e5357833605e29aac6cf11cd4d4e17782cc9b2311ec6c850f5801e43d29a8c46f034623aa9a7c83f11d14d360cf84caa697068c0fa5349833a05ea7e2c3f91f89341e2e88d06a68f18b43758cf4a6870e9c1d58401048d46ce00791b293ef141c27f89f680470c4c0114a9f99aa2a7c9a1523b84aa48ec3cf5345844e4d0e1108c7aa683088c1ac8392a67f0fb41e9533d95fe0f3a99dc0dd1a5d4b069608ce0a67301148e78b070a9d4cde451873e9a5f14146978d8aa637011498d53358dea23e2999c87312054cc622980d9072d2b3e5678268a65f047c1e7532d8936421a567c329159d362e1148d8b1186335a3a5c4f90e961dca98ec53b0ad1382e0828e0aa63714bc2a753038ffa1a5c72252eb957a23d2949c4a512054a0e3a3879ea4d71a2c92ac5f50fe5491643e8711121147860d981b511f1404e06e8aee9fcf0fbc08b8d789f63045c6cf4aff864e09a2007c00f1a062bfa554c7450f3e10ec5548a689d3f0ca41344e9987ea3d2a73dc3ef03e61312731c1c11bf12c563ac8b149c1f0d843188a1e99bf1d1c3b74b078b9e183257dc72f0ba2) (q (ReplayFast.packedGroup 6 0x3a6c09b40a786ce39ac9e6801b267902964e48b710f622d442588257014a2d340228287043a339c3c88b810ffa00ca052c9c916e21ec45a88257014e02942018151020a0ef41df835d08f6376c5ae54119e22257c5b28b510a82029c0528089010e018c045916d281650841aa825728220ef45a6810502960404330801d0a7d50865a8808b0112021c8b6940b09de2d6491880dd008a04dc0828f6107e235e402f8b5ca8170f64a0553eb80662e029f2c01d02f13a4622f8e829a571ea46794033806633f625888ca806700cc5be420d88962ca2019c35319fa2d942778b6d0d5a0224043808b006603141bb80c906da0dcc5ae916d16b2112c4718aad137208345a6840b81ba0f6c1c8420d814e02940a5403399fa2d942778b6d0d5a27245b888dd155e2ac47cc8a5700661ea43d78b7916c23c1c30386e7112a214442d8901170900ce679840b16a213bc5b68cfd16ca1ab44e48b7109620224043808b22da08347488b4d01ba5084a19878f09e634ac258840b041a27245b88b511d222d3467e8b6501160224043916d284250cc3c784ef16da0d4c1ef80dd0d5a2c2c5638e7327d641d42258451043e2d741ba836f13d62d6426893e5146a28ec51f8c77132e25942898b61008a04dc12b810700660ee41448917061226cc19c543393922dc43d487af16f200cc5b053e581ba27245b884b11616026c5638e7f27ca1922a10c3df01ba13bc5b683530d5a27245b884b11616026c5638a39137239fc32493eb20ea4f968ec84f30a024f943c74e9199fa5082205ccfd16ca13bc5b686ad13922dc405480a50112021c04587b11d2245b420382a5043a237455689b927d6102c5a653eb86a60374790839507b6112c5ac836f16b9102e748840b27d550c628c865499fb24743288b7d19fa50c474884b100c603ec06288caa86327245b8942f8f62509a748c9c916e21ec405480a504823a42a16c44b11bd50ae120942987f20e92a13c40b11a533f667e8b7ca60f0dbc6fa5159a60e29c267ec9c916e22d44a138cfd24362de267ec4ef16da27245b88cfd16c2450c5a6891d0c0e4564019c4ef16da181c5298a8b1d6e2254199833510a213bc5b68b0b01362b1c019542796a2450c5a689c916e233f45b084ef16da2c2c04d8089010e2b1c04583d7119a1ea45bc860707fa0fc48b68b592822294c5458eb7112a0ccc19a88510067216c42e872d00662e12a08c25706aa13bc5b68607008a26547888fd305120a1c1de91cf0aa20ccc10f84d30a6250428accfd322b2193278dc7471e3527265be89c9284b450c5a65423969a508620493eaa83f126c1e6541d87b208a47c993b59a363d6a8b5c20b048d44ce23288ec99d733ac2b34533922614cc3ce506f819e0eb27d4c2cb0fe93d7651b8a5d20dd32ee13183cc96ab006c0804ab794ba36847d449c996aa2e045be89c9170a0224043808b156e11147ae916d08964ed255bcb55170232ec93f8ab6997727245c2881119762de2740c81122d52d565be89c9170a247447388eb283a11143fe8089010e022c237845f1ec245b47f48fd513be2d4255bc747283e2e0455b8b7913922e1465d876f09e62d5448e864c9cfb21cc721c49512052d5648e8ab716f2390c3a380ab014a39f45b091330ede13cc2b787b916a23bc45aa4e7d96ca390c3a391331cf9390e5b28ab716f21d1c4e48b8517022df465d8e430f6a3a02721c9c9170a1d9405580a9117a21cc7214ab796fa1d1ca0f8b8110221dbc6c2821d02460224043808b123a35748b68ef1156e2d42a0fc91d16fa239c6ec87fd0e8e048c0448087011645b47788cd50ede2d4410e8ab791a2507c3b280a9014a018c033829f0f762d842828b650ca22adc07d541f851e2332a0dc01b28355076044808701163d842378b5907b645b25aacdd916a9506e1048e6aa0df41bc3205419803e14a2a0bc3550779505628294138d5a39b2a08cb0b01362b1c084810718cd503e3a681f90ee1503624d8e56a813117c47654078dde37527aac8711d6b23dc189928284fb113413e49c993922df26e7cdcf0779272675a89c916ca1d947aa53afa286357407d4ab7803a2ada7aac91d00c6019c328864d228635742928f3d803a03ea785cd032286048275ac9c916ca247468188cd0ca219344688f550aae19824e4c089010e022c4e494091702339c8b68eb507ae0fc4203840916b22d445a6825706aa08a4a034eb59d6a2de447884ef16da022c044808728122e04673916d13921d1c48e80a9014e133c22f8b5d119e01f43dd8b6122663e0275ac08b0112021ca048b8119ce45b475a89c90e8e23c405480a7275e13342678f3d088a117c25788cf075e4e7c3da8b5116c23c2ca05c3df24614ebe1eb83f116b24ebc1aa8f1f250550264e484ef16da0224043808b00061ab45bc940507ae0ff41f88407081245b45ac8b51169a0d5411493af280f3c8466e9282a80b02a405384cd099e11ec22294039e8a23da4e4c74709de2db405580a910a2216c4e48b79170222ec45e87fd0f6a3c6c5b0540186ce3e729ffc8070e923a743b88445043a0e929fec815126129ae12b8a6aa7f70a94151820904954fe641388e6a7ef09bc14d4b358a322cd29facb0b013637e29f9c2cd27a54fc600d8178a7df1adc47053ed8d6a140432053eb814e0294031815302a20304080513b879e) (ReplayFast.packedGroup 6 0x3f62a38c03328e21c5c38a8014a8e71b9c482547180661c5c38a801722222962a37c9031c9a0f52a36c0331fee212a87bc033048243dc3c785c5271551ae12b8bdca8d31cf43a085bf0c49519e5068ca907754e3e019938ea8cb0bfc17e83aca8c703cc1fd90cea8c31ab473c527180660064938545f8dce3c1aa2ec5ef28b71a54689868b28b306748bf5099818204826dac1d7213117ee6da8d0c88af14c42fd855085c30f6412b874704521dcc52d8a6519b631dc49289bf25061e8c1dc83bd24760a0c1c783930bba06f4170818f127a115aa2bc0330d9a1b4403948fb91f651567879282a8a71b0c34954518ff21fcc19282cca89f00cc00b8015003228b2a26c7f30fee1d84a25c3230599512601986c90d964854848537580664dd44734c598066316280ac033106e405470854478066147c937878b0f1e2d142e382fd00e551162f584eb0b2d510e00f8591059d51060b4868ea87f04741ea517f839a45faa1ec801179550ee0b78440a87314ec32d5437a86e2f32737c7b91cdd50de5e4800317a150d60f98740a8671ee445f5425849a4a0aa11c34d099d50860eb873ea83f074c0664b318bc62cc2a08cab918d9502e240835d07814df60e680c726f950163128738a7eb017c5df53eb80661cd40f8909311754ebe1328e56a75302ec0b1539b854e1f6a9c9c52d16f94d762828fc8a6a712049a2ca1f157223f297ecf411cf14b9e17d843aa42f00cc3da862122be1ce42048407009e485c2b684e51c8d4b365df835d17794b2e2dc8598a4b7499c46e524997ee2fcc5d38b5b17aa2c7c740523197e608a45d34d839b062e92907c6950d1606740bc51d980da1b928bfc0c702f13a6e01989051d3624028bccbed01ba2e3213ac033002a09d2584cb0918261a8c6105171822204040a9514d9fa6152a63ec62f044631f287cc5e30b6a189a863ce610d2a1a2c0ce8fbb8b861b927c3d25b14193e1613283cc9f0707547264f7789563b6a7b0c7151dd721f44804edb90fe240a769c32b11093b1e0198017003200545424ebb8ad615b42de85289d37074c65e4e91845229f2741c04d054939be02682a29c9b0ca40554ddb823e197a055c033015535c658488dc80a70dec029400584e2001204cc3df013135463168d5080fb23c403e4cfd86f633f22c1c75f0b052d064058ed291070dcc5a048818066066403946df9102025c44146db8db601bc36f49e588a62792029c27100a5355e3a38e6e800b23c40024d5580524d124fbc02913ed35461ab8d7080fb0dec03e4d078052476267ec8f100bd339e01c91708b07160c9d44cd186ae4b9a63fc09f1eed2cd62748b34967b232459e4b858e924e6a5c0c5f521f12df63a78ec696f3028c6834b75807635425b8c76127252db61f692cc96cb13547264b6186de3aea5acc2dd25952d363ad917e953b0c8492449eb8efe4d724e4c20b26a524760638d5689df15ac2f2856e896300cc66840ab802e483a054c965147d00ce5be89c916e200cc9678b60814b0d741de409b87ca507a045c4812235022608e933c80cf006c11d8e6a80cb4ecc55f406386ea232a019c09b13922dc45be80330f062332019cb7d13922dc405580a91f0a24745bc806316ea431c400803280c7019c03184b101120194045888919fa1fd410b89eb06ee0b32043c6eb11ea2afc52b839e80cf019c031891d09de2db43fe80a516b22de45ba8607010d019e0318b7d013602240458067153a222462f4a9d89de2db45be806716f2181c4e48b71013613cc54e8553228643047dd8b4c953b2dd42778b6d16f23f4c5458a9d1f222e02033c9c91f0e2dc2031cb7d013612c4031801d003e139c4658f61123a01940338b65170a02945ac884b1bb23a441bc4b8593922dc448e84b1015602a447387f917022dd401988011f0a2de25b2c08900ca0b3497e8e8280c72df448e809b0a82018c033852319fa194406293ae96bb4bcc8ba439f8dd61a74392409b96fa12c44e48b7101361e2c052806500ce2d64425878f123a2d7425888eb119e0e7c63f4b5d939243045b840878e9e2de442984ef16da0224043808b170a22545448a8714ea34543ec8ee30ae21b9c375914c96b327245b887fd105a4faa04dc9c916e2026c7c18b7896a30d9c08b83e907a12c2e08b83ef22750efe00d80fa814b27245b887fd106e4faa04dc91d13922dc4044808701162df43d8864d16a22d940528a5315162aec04d916d28160efc12b808b0112021c8b6835509de2db430389c916e22c2c3fe8033170220b476d8b749617022c044808722da2d944e48b7109621e4410e9423158f01146aa8f20877f2d442778b6d0c0e2d649189421008a258450585510a623d845c2885b00be23d447b889d03820c249fa409b923a19345b28b5101362d641f584ef077e2db204dc4ef16da24743268b6513922dc430384b11616026c563825722862d341ee804519ce2e04019881710321ab43fe8f070e5e1e440da81e1043a3224143899919f215442988c6510be45e2052c91d16fa19344e48b710f622d44a0880a516ba0f74a124b5d87ae2d942778b6d16b20efe6738f6117022e14356885b280902965be89c916e21ec448e864d28223f4c788899512be13bc5b68b6516a2181c0528b5924620d9c1f58eeb008a473c28084f7014e087411d828b050e4cf419a8251020a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x525aad5cbb118762f7cad2d1572b3f3c3c7e7559b9776315c6258c5117d2439c12b8a5b19b6321a943c01f0036566c3bd85291cc201bc943868aab375584acf85572b361e1c3d987af0f5656947e595a7002e075cad38fd7002d56a602f8bf8ab4f0cac19187f4ab4b1a2c0eb801709620c8c10d836b093a568e62a8bb717f200145e755a193ae379aacdc01f0a523984ace806f2b35567e00f852300de16dcacd959d83ae073c348559b80364322accd59300be565e5fe8bf300062fdaacac3712b0203e411b8072a9c306640bc549986e21f14a4c94e107da0f44028813f0ca1564e02f8bfaa9c30dc43e2949907da086ca70829aab2334548ab558f82f20664328558d86ae379aa0ec44b2839562e0a78151033e0402ac4c74f0f3d561ea358baeab0b3ccc60b55839a6e23b2ac0d4b32aff0f941d242d186e2007c291949905a11a3600f801b0d1a05e403785232afb155c32d42d1843601c4168557b8ede2374aa6d54d182955e68be877321ca2f2c1148bb2aaef55c462a5575896e22ea917c3fb245d55ce8ab8c48aae3311c61f8c5322ae375c872556fa2ee23daab5d17d134655aaab6c6ad0c8155ae47b9569957627143b98c3eaacf0eac6b080fcaac31c2cab0556584ae3ccaa51c4012945558e61c8c0f1896439c8258f90aac31a2c2f5865a85c331045a18b7f17722f9c5e8835505c1557e12b88faaabb2e0c5a38bbb18862f4c7408be8aab731447998c44a1e743cc5cc555984da086a8bec74722f9555e62b8f331891555618083490f89554e1a48300aaa323e46eb876eaa9f1c2c345554d8d5a30baaa5c3a507560ffc07e554997ae2f8c5f08f9117b9551e1aa9300aa8b0da489e51f18d764dca6c0cd811dfa121c8f85543802a48fa939d27314615506039858d21f550ee9c7943aaa7f074c0e68442aa7b1b1c328553b80de01c423c553988fa11fc6325537848246a61fc83ac9ca346a472855358cc2197c2f893c8aa670954434879ea9cb005ca724f878e9e3e1aa98c3432a5f125c2664c7d99ae3a243248c7d0c8154b626384cb07de07d29a7c475269d54ae92f8fcb0d2554a6362919d11ce20b46b2819b034a549e92f86931f961952a5bc073296652daa92c5bd0c49548e0ba868eaa43024c04a8884aa3f170ca59551d8c421d02a8dcddd0cb554661b28efcaa2f232c1b5836d0085545646483a8aa27046c3325511847a0eb28b1c15d22c5543e38b871501555436225942d23ae107aa85c3710119542647388eb08e63592a83c11707de0f4aa82c87b1205540e225906aaa03014414d54ff84ca0f52a7ec4ab095a0062a7dc653168a03eaa7cc1171cbe0fcc88894f784ca0f4aa7ac3430535531600c853d298953ce256811907a953c62ca87f2a9df047c24c83d4a9db123c21e54eb8c4a1d0aa74c965229e0f52a73c31d1175539600a80191499538e08e8664a9c30d2416854df893212c41b383e5092e09d41e854dd931624d2a6dc59528a153669cd843aa9af069c07e4b078a9e2c1c2a954d590fa2422a69c36707ce3e12a68c0730a421932a67c06f033e189439d4e6b9cd603f40368246a99b356482254cb85ea0d42a64d4570ca1531e11d83a8a98b444433254c3894a2422a60c40503e605326d9cdb30e5552fe18d8350a97b171ca5e84cb098e068c204807305e610fc21d9029038a0ddc35f817aa97b171c17c8073033a4d7c21e831906ea0d4441382cea977101c26384c90692068c03954b98fee1fcc10c82cc9f4321b47d054b781e60e9a089c36716a2045c8d881131c3612c2a5ac6a30cfd52ce236846b00e552c6328864d034a171403954af8d1e1a2c0b7858d00e552b6233908ea73b1eec9ce549f9fea527c47488e70dae4852a55cf7f1a362c42a54c42508420d8c1b2844f089a31eaa53c2350f1d3cce4328f331d6552963689092a94708cc1d254a191d6239ca4fc83d242952760278566a9370b1c00b549984c61f12a4bc491002d52563738ed4a927117422d8072a92311a42338072a91f23ac47384691ac952362bb89a6a1b3025486c548b8e923a744038f68a9132ae44eb900ea90f0afc21d5485886e512a9d0c87510ee00527d1cfa3186900ce01993a0a6ff00cc9bf538b80664e2a9c8c03327214dee019937aa6ef00cc9bb538d80664e328d9c0332365003e019800e9afb00cc6be4cd38066334a90ac0332429425601990949acb00cc6b2523d806648f2848c0332121454e0199152a59300cc9644c79806631e2708c0331c2133be0198cee990b00cc6425009806640228cec033233938ee0198e3aa20300cc880513f806644fa727c0331c9d43f601990fca02300cc80850fb806643ea00bc033002d00560198014803300cc00c511180664442856c03321593fde0198ff6908f00cc4234fe180663f82849c03321253e560198f949feb00cc7fa4e4b8066392a6e2c0331b89356e0198d5a9c7f00cc71f4e518066394269bc0331a6d39060198e40992700cc6494ccb8066332a027c033009d01460198050997b00cc65e4073806601ca646c033191931d60198c74992300cc648548385d227829a4c4410876073c9a454818c5e18c4634547f80661b1c3618072a8fb0ea4119803ea7831d249e0547b85f6092aa3cc75b0eba2962a3bc033242a23a4a3ac2fd075548fe0198019247d3f6601987110e26) (ReplayFast.packedGroup 6 0x10ac3fa830111522222963d2c711fe1fd421988caa58f1a3c21a8df4a3eb31c4016877b2b4e2c8494391f503ae57dc96387af0a262962963d1f503ae2c84638802d0ef6569cace92872c16512c2fa80192c3e58328facc71005a1decad3878716424a1c9ea8ca10d1656bc048858d258648fa542d38f075500b6590802d11da119c234842b258e01ca016d59d23ea56dc590961d2c4657dc63892872c4e14445188a4d150a00b4048923eac4f56dcafb92dd289617d4b12c01921e9588e2488b20ac435574628561dab6e2c84638928727aa3284347868b011e28c4048842b25ba23b4763959d149a000c01087b5247d567624a8b20a3eb2c8463892871cc2567477a868b23ea512c47f85f50032149c0488a592c271ed4444544b8fee10dc34951f58656317c0474b219642584c28c92872b6e31c43bd95a70f0e14848fa8b81289612bc681960ca897584cadb8c7116421dec94387870a32148438691f5ab4e11ec347868b216e05540bc8593145a01b40cd944b11da1fd454288512c3a12bc5268cd322da47d4ac6561f8f522222b0ed0b7007e010c689561398e22c843bd95a7250e58740eb8b81003240bc3d781d72c2558766388b210ef6569c94393d5205e155cad790b7223300fc33150b7a16e0052817d60b2232148a590d28718e22c84adb92db205e4a1cadb95e0a5b7553c347502fa50e31c4590832b1f8a317c96d808f0aae40baae2cc3f18aa57146294b219cc256747e28b210d162e042fa8ef900e25132590ce6116421a4a88cc07128a13f161959119289931c66388fc50ef654ac21a88caac372a3c5268a47004228bcb0cd5dd2c2f3c3c8ab56138032583600a8a58ac0b3284af4868aabef00542f68ef49f8b239cafb8c71250e58147e285190a3e58342578097011e14fc817d02f0ca1583624b95e12bb1540e5fc8c4718a63134a818bceabe752cc798c36d1e61334e1b383e519a60e92af6c4fb00e53f16b028c710f0e1dec94395f31f8a1ea43d887af2bda583437c9592ac1b1b9cafb84af012e3f2c23d83fd2c1a111437c961111f22aec55c8f0d1ab25824b09961598922f9c7e78bb8ac2723843568c1720d63062b08cc4b18ae307c6078c511dde30e2adfc3572a193f16b028c71250e58447e295bf0df256a43d995ff9836311caff8c52ab7f1eb437c95a89f8b4a1c63896052be65844afb84af012e3f2cadf9613063a0c9c3c387c507f23f14b0680512966145c047836d01d24c62b09c7870aae144c87a866106da030498c55bfac0a57dcaf984af012e3f2c1958c710f0e56fcb0695750df255eab06c3ad29c21a4a9ccd399174d57ceb0295f718e24a1cb0687a90f621ebcb0884970df21c2c76394df2be558463bd95ecac1b57dcb06960f892e1c2caa1560d98e21dec94395ecac1716dc2738522ac0b31c4943877b2c0958266198c3117ba57745d75607a9660eaab02c70d2bd9580e5fc8bcf06ae107ab00cbfb18ae01f45e855ff981630d47778c4cabfb0d9c9e683d0abf73c3c5be55f997ea20045fb55f7812a3f2cace55f58e9e44dc8ab5593ab2657ceaf795f100fa2fb45fa8beb17ee3bbc5f855f1979a2f045e38bcb1dde2f0aaf7c05f17f957b6465868f0d16032caf44c71a50e11ec27995b718e254ac0bb842b11da57a43458491092a5546373870b2aa157ae43288fcaaa3539400c9550abd33f2c2738090aac7315cab18c50abcf0d9c1d45231a4622efaaa8cec71462291c3a488072aa1578e1f28ac4abc31c2c00c801521e9576632f95d58cb609d408e853d0085574632895c3a9c254aaabdc55f0b7a188a638cc712a56073caa7d4e10ca131c6ae1940918e1438e124830098e35764ae18e612b3a4a1c23d84f318e2438caa795e10dce5744af180190df65754abd55e38dce13ccaea8526aba30dbcae895e2abcb2ae447c55e38ec63efaaf0ce610d15577e54292731499553e94395c32bb2438c730959d0f6a149caa78018a1c7574c638ce612b3a13cc2528c7126da006400a8ec70a4e291c518880721c6296c66d923f0f6a1eec01092712bbb095c64355d98922570eae195d8991711ec64555db86ce38a2aecce612b3a5764aa78b20abb339843494b21803200545908528ab8738ecae155d7a6ae23b2645d17d18aa23e455d89c5187e311c6458c4cab9f066c8bf55c38126398434995c30d161b9c23d84f32b9e127424b95d32bab1eecad855d388f613ccabb54e181865382ae8c4e91195379e6f389dd118d573e18e832b2b8222eaae6c0c7123a53840a9557ba2fa571c47c8abb157227146ac95cb219655eaae5cc411892322c62755c9a196237aae3cc43183e303c62b90ef1e3630e2ae2c0031899439e8738c56ab87149c295801d164157062af85bd0a5556fe18e832b296655862de88baa92f155c2728526a50f4a1cab095b7292d56f611b8300ab771ed445d85bd0a494a1eab095b7250e005aadcc8651e9d56de0eb95af839e1a3aacdc4972b3556b60f88072aad70874ab58c54ab1f432cad78c40a50f4a1c3b095a6a50f024c943801b2b1e54aa943d561003e4a1cad6875d0f0e56ccadb801702ea075c3488fcb0b1a0b2c29187f50f562222adbc375064e56d6162821aab67129c2548016ab5b4a1cab08e612b5a1a2aad8d17d2b3656ac47c8abb138a1dbc86595af98921ffc62755ad83ae)) (q (ReplayFast.packedGroup 6 0x58cc34a843708560c04459960ca16b3d9401685c3078e2c8427395e31c1a1464372816f0d2a1244ab74f65878e2c84af190b51eca55aaaf1c4e909ce1fe4ad38c5f086e1a540eb95e2aad7570485a8b2109ca139c1e38e0d2c9a1b7c24880190e1617daaa8c4a70e22006285acb2109d2139c1e3802d216a51fcab98b21216a1444016947f09ce007c00e83c709e6383424a87c3069651fc22d849108f61b14aa88695086e55ac180557385861fe285ace41078e2c8427384e52b8242d486395730d29583618094e7115217dc00c5573891e50d4b2a50b5878e2c8427384e52b8242d427484f303ae5834ad38c5f10ea006285ac4a70952006438888790bed2c861e3802d0b861a5c23d96190d8a51fc59090b52cae55cc3bd963118aa314c6238c4d10ca58fc4935573805a586459085c3216a595c1e384f328fe116c362869708f655cc16196310ec223249e190f4aae7563c8be8c5518e24a1c55c9572acaf1eb43dc8524a16b42d4b0c96572cb138360eb8e0cacb342d43df56578a3e1f1285ac02d2c322c84a3f83c708f642d43c3848f08b60d3418082c318aa311c5db95a517c942d601696190d8a2c84a3f864b078e170c23d84f324461244249848f08b60d34b2b9577058642d48715657a8fe116c1b48a85245e0bbc22086852cab2474331565386ea0922b28c4a32c9f196c38595e1802e5782b26c70d0cb52a161b48a84ac3300b41e38e471c921dec2ab87b30f562c84b0c5631ab4e0b0c3fa87f90b262222b0cd5692b4e592cb0c85930ff210dc34a5619ab4e198cabdc1d304e955a623d848f29fb31546238bb7189a58645f2519d97c220045f14ebf99262e06233919c964312541e344278866109c18048ff8e1a58c21e3c02d0b862c843bd8787078e569c47f8b812af64b0c325947f1d7e401c2574ebf8f621ea4ad38ebf1ee6232c85a889329fa0dcc516807d22d92e0600f95691702075c00c557b805a0f1c590877b2b4e593435d947f2af6075c85a95e0ac9b00b447f83c716421decad38e490aae1eac32d964b8d061fcc2fa8888aaf723fc1e38b210ef6569c01696310a3e192ca3f957b2b3612bc0e9924aaaf7569c7b995a90f5a3afc85a95d891ff0f1c590877b005a55ec34188ff0fe559165fc8f53179d56761d283ad06da03f2abdc3c716421decad3802d119655a4b18947f0cbe074c06490b5007d55a600e85952b390f1e5908787005a170cab483c70a261464b22957b0df238fc3d887a90dca069c0d495932c930ff41d656338df61cc4a738018aaf7591459083c70a2655a40eb802d0dce1a5c23d870b0df20064abd94e72c1f31546058c4d186a019447c53198d8201ca1e3d56916421decb19851f2632075c38588cb0a7e0f1c3305319ac8a00b4b1986bb0d8a192c590851f2ad21e1c2e193190f8a58d4b1c531983ae1eb4ad4960f2be64c641b5808f095d59163869568abf35914afc88dcac6755a40168b210f0e1dec2e18e4925861ecc3d5870d1c7e58ccad156478e16005ab19c6f90dca4da4b1e5569805a55a4b1956459ea6590e5e68927179559061d583a507d203f2b1fcaa71a2a23dc62a563d834e06a41d5559b812a566ab1dc3e72bcd58e66238c53186a302c62695032c6f405c7c85635a96654dab19c02d16421decb198e0d0d8e147c32d8b2b11963f0c34a5633805a58c6abe8e48ac5f12e43a0558186ce5602b16c21b011d58a65f68c1f00fa2f0ab0fc35d260158761f495e6abc717d400c4ebf812a024c75f8889240542d616080170ec242d2ae9c3672bc53afe0e981cf011a0dcc0664c8b9e222fe45db8ebf17c92c86590802d0b86488cb0e81d70d061c2c7e282750cc12c86ae9961d03ae00b46458b2128fe1b1432586bb0b86488c34b847b09e61c2c33082752c52125cb1685110f76587c9b483fd29660e9ab16d3b90a4a232c00e801f0f820de4203823d2c5752cc1d65629ac3a1c2c0eb802d0b86488c590866104ea0cac35d957b09f651faae9cc8b005a2c8436295d2a9cf0caca73562791a2588e1fa87c0ac3f017c5fa8bf317f6201c943561d805a170cad7d2230cb5566e04b84ae9dbf198c8bf8694991700b459086c50d76170c34b84f31dbe075c388957b22fa322c24e8019002a3b1c00b852514621ed47368020991723fc7ec831d1176322aab4c01d09ce567276fcb211c1a00b4363849d1dbe24042f786951e4a05e2a7ec37106e602428fad17d191531c6ac78c709dbf38347e580152b39383604a81cf1f961a52645cc3f18a639b46264b21805a170c2798e61292e57047238ef9003a2c84706869503ae322c33088cb078f0f1c8a18e5a99173b7c0eb86e7192647d400c85f509f6322a8facc930dce45f418e832308f634dc180821d18aa55a447c4edf803e007438894fd11d2485476f4e0d805a170c2958e471cc213cc8fa95af03ae3834ab7c70b00313836373869708f658343da87bb2b3645f4ab78c4f1c1a572ab06c47b2aed56be0168e611c8e0074acecb210d2955beac7847b250d4b1e3a084b911a14a1e8be88dd155a2a9c4e28d1521ce1dbcab751f5803a2c8434a81d70e22127400c4c7194ba356446e95ca964306740e78178805b4a1c6388b21005a1dec3c395a723ea1464adb92c72b3a57dc048960d0f5222243fa84331be9567696395a7194252bc34780910586) (ReplayFast.packedGroup 6 0x4fceb348650859b21dc9d09676857b0b3488082bd2add47ce37f868f2cd60714453873ea05f1fbc85087ab0ef6582c81787f30ff221d48bd949aa14359849f991f30fde1dec01696910f8a5a8c29096b92d820a640ed88cb2d8a1a3c3738bf9181630d462a8c4d17ca181c42d90a118d95b160cb8fc28533132414c84caad835ae4b6086f90d1d5b0e86b8a58ad8353848c9526b8b2649aab48c02d0fde1decb3091f327e61ecc28e96910aae232c3308e5b022200fc1b595a2ad7f0af4b59c33f06015a4604a80932d22222459c84cb03961a3ab16d49b2c594fce8f996610fde1dec01696b30f8a5a8c1f685210992131c1a1834900e624fc0f3925f27e54cfe01f8041267d49562c99254ad7b5a44a7056b586ce0f9c1d256b3acc21fbc3c385570f661474ac088932ccd573e17b8478a3e75ad4b3087ef0ef65accb5185212b9e47cc37394b3259a11143e38afd16f62fe46058c53186a31546268be50c0e216c24090df1e9e58fc55d8ab9157a206497a8f0d13ae3e644ce89e7083a227418282b4a3e752cc222868f02aa066c23c82f10fea21445fc8c5517ca403c8f98c6cab9f5ac429f86f92b9d5a8eb058523205e1fcc3fc969f00de006cb51809511115aceb3096b30fdd5aee0cd8fc2ab9f1a3cae78662ad730254b4896b78e1e1a3ab5ad6610fde1dec01696b30f8a5abc46556b38f661474a5995a2ad5f0dc4b57489391260dc41b98a2d00fa2902b58c5930df61a2ab16c7f51c9a58b444456ad883a06e40b256a5a6022e1a171c89d05c62252b3ec423083e0c3c15a5661acc21c4c34787ef039a0254b52851f0a7e344ab30d6612d4a59f43f7851f0a421dec01688cb0e1a5ab2b57cf7306e60fb459256ad98e61a3c48494e10196393443f87c5002e09d4b1a933f06f15986b30967d805a59f249fc19b127d59f6386967cad57321c618534d834a4d32166c06d02da023c166414b83de052ab54d15516d55a9e26384cb080a40a2b52c70d0d1655f4b05422da9ba08b2b47c35d17c91fbeb47960f0fde1ef42ab966d0a36560ab51c179293617d434856a1982a5a06b408c1cad3f1fcc19287f8ad3b2fcc6368bdead37216c5f190df17ed49ce00a8ec7002e49cca7253f3802e4fcab36ce472cd95a668bf8660ad2f098410d5695acde023ab47c7ef2d1e5712b49c23104355a4604988892cd55a3e3f795e30f795a3615e87f4aa170dcca85568b902250b2b44cc61285959f6484967d0d155a1e11e83a4ad0b1be432d50e797be000c5f14dd79bae439ab41d42d178d5a060018c18acff000c619567d8bde3f2ab31c2f10755597e6458aba8fdf00b4b3187ef0b86391ca3f92db2446595c1a695a92966597c2658e350396198ab3ac11b0199597e2e194b31c8e51fc1a692db005a383626584c707f64d2a3f7d6631c1a59d48bd858d1cc24b74b2b965f11521fbcb3f95a92cfa1942b3fc1ed26cd59f607c80f1296601ccade808cacbf3834b3a917b0b1a595c73096632cd61a3c32886ff2b5203e4078965eaceb59d4b2b87b90b6e149cb3dd6650ca159e62258422aceb3834b3a8877274221d4b3bc01714b159d670687c30aae59b432896650b2659bcb39c6612ce3030487a566f8ec2526c3fa566d8a523984037868b0d2643a40638660acd705a40b9965facbe01cab34c073059a03bc04756678cc2232c08e8761007d599634595770d25598e706966190e600b4481565fa4060232b2ed4e107554b367f492cc84cf0f3c1e6803f04ce09d2b2dc48117b159661148ba49c1b3904706557783a25382706ce0d0df255dab09cbf9187e311c6298be5100e437c6eb90e0aaef3834b09802d09e655dc2ab87b92ca659645fc83e500bd5966385870f0cc2220c13a914121e955de27992dd0a4a149c62a806f28a643a48bf81d101961f0c385956f29fe55dab29d57718a958ce2408be4a50f2fec2408be6a1cf586c24096329c1b584cb0c87b91c1a4b6cb294e0d89e6431c70692870d2e55dc6218c4b18ae439c6308e789c1b5864863851b1c1a56a4a5983e5250e192c1d356538abe1ce2b28cbfb18922f9c4328c6cac6758cc5f9561bac362f7ab19d0e517e9586e5f0910721c1586696e85250b861a2aabbcbf917ca1204abb5613805a2414a828fd8ac1f1b14723560d868e22eaaf1c5572c9955be00a8178aad740a426552db8d76391a943c68b25b642d604a8fca9c1b0dc41b98a58878f216c4328c44805b0f1c01695e31c1a1394248964e88570ff41d344279eca109a016c42b078e00b42e18b21216a4a1c3bd8787258651fc24a9630a50f42d401685c308562c841e392230a521494a3f82c3092a58c43b092870d06196a943c7f70656584c2fa8da3012142d601685c308562c841e3847b216a1dec3d884951f7e232c1bb83752c3542d601685c308562c841e3869709e6488c29485250c961b14a3f87bb250e125485a5551a2fa2ab455789c514f21dbc61d90eb18794a1e1b48a85046e3b3285ad58f081e11ec85a84a12ca142d694382e09ecb0da4b294b218f521ed4292442b878e00b47b28ebf16423d9428c85130f0e0f1caf18e0d09ce00b42e190b52aa21b042158072aaab0c8c18e830088571be434a843708565552aa8c69708f61b940b786950dce5544b0750b59eca1e1c1e38b212bc6383427284e7005a170c85a86c100e6))) (q (q (ReplayFast.packedGroup 6 0x170c325947f271e40fc54253f39606194407893ad057a5074b738369005a5ba496e85252c32514c385853f27e6247433056e981f25b9c1b4851b271e01cc21d88cb057e0b0c3b156e786d25b8e3bd88caada70da422c922ea9131484542541d857a2c0c01693ad0ca203e407896e3283a52242db94532052146c3e196d308b237a2a44c36929115076b6983690ef61e1c2909101271e5072b69c3692da65b9c3de56e396060af401686512dc65ba496e96b6add70da41198017058a09841a2843b07420a6ab74c65101e203e41b496e78a365222b71c0f101f25b4e1b4852129134e3c039941da83a10ea581c2bd005a2c0c2e18e471c924e3c3d78d8902ee5222581c2bd005a2c0c77a91332da614a4293949700de5b8c3da96e72c9a577ab73c45906d210ec10588feadcb1ab460b56e3ada60af4293802d16065b943dc96e29d7b3af487256e39dea14a4038806f2dc6559ab72d6d30a5201bc15e802d16063bd43df8a5904663bd4ab356e386d2091c1058d9aada70af43c390bd2da54fce6b783eb27e6099ab70cf0d1d655b7e7ac906aab6b56d400b56d38f0e0af40168b031dea5b4c3d5852300de559e1b484592acd5b6e4399540ada70af40168b031dea522481887c4ad9f2dc4048960f8fe65a7c44454898f0e0da428e938f150a10ec6c48881283b0afc52c4b0386d216dc730938f0f0e10ec6c48a8502ee220416182bf2bd10af644982bd2c1e239a15ec2bd2912224c58187b516424b74a0e4b03a912224c58192dd0a4a50762e1967aa5b704f42624b03a5b6224cb6782bd0f765664a44851b057a1eec44996cf07fa52cc581941d0c9651fc1d682372bbd5076a4486512daa5224328855721ae59ca96dc2bd2912464c44992db283a1ed4b15541da912464c44992db283a58ae96e9664a83b0af444992db2d9e13cc2af87bb2c56340c3a181f32b56310c5fe8c5718a22eec5e9941d17d159b6b38933cac57357415e55aba59a5b74b6c9248a913224ca4b966ca8272f7c24095aa9baf310c62b8c51183e30e43a39412859b375c166489391265b4c36288e691270af43d787b10f521e1c3bd96cf09e65b4c29094890d2e192ca3f86bb05aa58ac44995ef2dba450cb6d56dda59a2fec6278bb917a22f9c943825710b631b41ec8f14adb74b34b6c8add16b62fac5d38bf117ee2efc5ea8b8d0c0e095c42d91cf140e28146ac8d1519b6420446e88f511ee1e9440b84871b595b6603e8bcd17462e245de825710b60f74b5ec4811e2a31b2449c7a90f62224ab15c3fd2c555226b698521057a1ebc3d887a90ef65b3c01694892d7a5b5432856bd9126194493596bd0d1e1b9c067853f2d725a1433096732c9e426409e966f063e102442884c5088a4b34af788f5157626e402f8ba7177e2f541ec8390adaf10240a856d5acca54ac7e5809529c1224e44988caa9135b4c29082bd0f0e0ff4a5994889e535a7c9358f28ada70af43c3877b258601bc3d7960b1c921dec3f788caa49349245df541d90225072b68c2292581579e1b383eb2bce232c1078ac4ad9f00b469e56cdaa9252667838c072bba2ea271acc4f0d5a30ca47fc3ab074a100c07e47ef8d2645ec7e142bd8fde1dec3c382bd1c6a1b1472485570f661eac47f95a3189a315442d8bb717f2324c2e184752b022f94a4c825709020d7463696bf1576592c78883c12d7704143314e3591fe0af42e187ef0f0e38d43d587ad1c92192c35d8bf900be5986af9960706d629629c9d3930cb538d647f82bd0b861fbc3bd802d2cc23924363864b28fe1aec3e283492c6a38d4b1c82f10ff21a0cb51cb2b0cb5598662a8c4d10b62fe43c387b32b4652ccac08be5090231b455d8c8b07ae52269b483a49c6b0a64263840503ea440c04a8e35249523fe01682bd0fde23fc28f9488aca30fbc8818e2ca913593481585f30a7d1a361b68a58857b5984b2887ef057a23b4346802d2d9a3154623960b0a4601bc7208bf9088a1f1462686930d1645ec0aa917f0dce1c2cb5d956f29fe3b8ca448be4aca31fbcb3082bd11da1a343bd96510f5a5a8cb66c5211a6d5946476868d1c821f12346c51d1a6d0b46b0a8f0f2ca10af634687ef05a21eb415e966118aa5b2e5fc8c47176e2f9443295c39f9e42867878c6c8d1b59843f782d10f5a1eac85082bd0f0e00b434695c32b521fbc3bd8f728d1b1a3437c95a907ca5b261b391b1014d1a36291806f2c161a34348917f1f8619941ea853f2d8f025c13455d190ca2df475988f500760c4c2ed81c120d153f61e6814107a90b4685082bd2cc21fbc16895d129f95b0e32f96c18be214faae1d5c3232553f6a7e960b2bfe5ade37c868aa853200444b50eda96650a2166d0ed059a2fd2b19c445019e0eaaa7ec7b318aa52665fc963329f90b4615e96610fde1e1c3bd802d2d6e1f1416883ed11064cfc8a0949885a31f141f68883267e450416856b78f0e1ecc28e95812b455a6e5fb807d17995a465fa807d1795031e063803ea87b50f45e6566b99f22a42b34c05f17e1526e5fd8bf10d5a2fb2850c2bd21414fce0ea81cd0d21428604a8fcb22f540beb4d88f4859b3b8c5fb42bdacc21fbc3c3877b005a42843d6902f0a4249aca4d82cd0fea59bc15e868f27e656a4af996c2a9371fbc3bd90a10f5649ac29f96b7039a19829f9d3f309f60bc41a687350995) (ReplayFast.packedGroup 6 0x4bfc48142cdab620b3416851a3ab1e468c62755598f62564aaa8c70b0e1e0062aa0c70f2c9d221e2fa8886aa031bec37f8018a34731246068c1d1882468c61b54fdadca30c2a43c36908b20ff49f94f939f2643845e54f93a1c23e4c5d953f388760c642634f0b8f0e145c293d4930a4e01ca147c2bb00e503ee14780fb09ce45ec272801d1e161982147c0fb09ce0a3c34550e9869e0fb4262433da6ae5972147c0fb09ce007419e828f0d2645ecaeb4299819e581a147c70d01f6139c349833d09d210bc8bd802d051e4fcc00e90e9032e4d5c14c87bea7e713cc01680fb067a139c8bd84e9085e1a4c00e935721d2065c14786e727e61324a4387b92b520f94b2953f38df64fcaa43c7c3069e13141f6961318a90a3e00f801d09ce1a4c874806d05a6065c8bd93570a26521c36f87c50e1600641a184c5051e0cb2a43c01d09ce1a4c874819722f64d5c38593f380324cce1a384caa3471d2442a8f809deb2f0c1148baa9d7b311c61f8c4d0ffe3af219ec33d08be23b419ec70d06793b269c7843a9d7b311c61f8c4d1d9243822afc45b0a4f0aecb59433d8a4e571407d84e709d210bc29386df0d2605bc8bd802d0a26145c3e2870b00e6006419e94930abd3366132832c8fd71ab47a1455f85765bb4180452781f6139c349917b09d210bc293816f005a157c1b487eb0a1e01cc9c7843b05760bb465b80188fd70da401684f30f861c2c00c83450fd65c4c21d455f81f6139c349917b0a4e05bc66c855f0a1e1ee40399493003e092475e801905760d041804ebd8bea13ea66cc6f901f6139c349917b09d210bc29384f32e26149c3e1802d0e1600641a296a6996f179c2fa88ba9607524c18047eb85760c94ab080728a4f05bc3c3851700e61c2c00c82bb0682116c180442fa2f649acb4f801881f74fcc15e840f160600b427987eb290e111407d8ca10d161a3cb029703196e15c42db8fcb0862119c17d8b21012e10bcb0c8e612b1e1eec328954119b20854a7e955105c110be3bd87b12a8103ee15e9051057a521c3f591a30d2610c4217816f22f63bd49f98b03005a4ccc07d8711002e5b8c465820f042a45f47fe958f088a103c2798ebd0a4e1eec681950112053af68be958f088a13cc75e87bb0a3619440398cd905ee53f4196950185c22144ae48aad138a3c343b7961b1e3a2ec275ec7c122860d0c203950081f70af4a4387eb23461a4c21784450dce13cc07d96e322fa3af41e388f515762ae44e28d592b92572a07dc7eb057a2c0c9f991a30d2605bc77a87a90f6a03ec29355419f7e556207dd14301f61942999c70d23461b9caa09332a90f1fac9f982bd005a23b4ac396052e060dd4a4355878e1a468c8bd962d2b0e4cce8d18ef50dce291caef8ef5149a1dec3d89332ac5b468c8bd86e72a82561e1ba970eaacb561c79955418f6e1ea477a8763148e2934999ca2f1f7e3cbeab28a8e8fd74fcc15e802d26663cbc650868b0d1e52bcb7b8cb702ea10c417d954112121fac46555418b6e2c842c995410ec258b2aa0c5b71642164c04788890fea1decaef4f2f91ce00b415e96db1e5e4ccc386802d057a5b6cb7e96fb2a820af2b7ec2bd0ef65c5caa0c5b729253cbe99993f3057a1ea43da92dd0d2610c43fb88731e5d4cce15e802d20724ccc4769541194252bc04780910586369c9408888aa831c34aa055bb88721fe2aa0d333005a0af481c95412b765bee77a95deacaf1fe421c88caab771a2421e83772bbd5506999802d057a40e43bd8f290d1210f4a0ec37721e94cce01682bd20724ccc797d3f30f520af43da92dd1dea28c43db8a2f09e62c0c52082291a1a29944928a5b1a2a0244047803f00825864373917b164201c4037802d149a3cbc47a88c910a20f54547825707b20a0c19795baa7e74fcc15e802d2dfe5b6ca0e96572df55076aa0802d057a4fccb7f941d2db72dc4344903ea83b5074b2bd6fd1f8f23243448fc6a83b5c5c2db941caa834fcc15e802d20725c54b2b85b72df93cbeb6d95411e5e539281cc37520715c660bb8a58ae2b5c643e18557057a5bf473096730ca157deb8b8689207e49ac9e9844305860b2403981a514b25c54afb53d386ee10b404793d2ae375c6cb0757198f0e1decb7f93f3057a00b4b8c971d06ea0b2c824821aae3b5bf4b8dc6892df210f2b8cc77b2dfe4fcc15e802d2e2e16dc344903f283b5be4b8b868928395c5e34984310ff15bee935870d2c1e1a24b7d903f86ea40faa0ec44305865072b8ac1d501995bfe15e93f3295e0b0c650802d2dfe10ecb82c37514b15bfe9f982bd08b652bab73c26106594fceb7382bd27e6468c8bd96ff06ea00b4b87970509e65c4e22297069d7b310c6258ebd18ad4fce15e96ff06ea00b49f9571184c60f3414b821aae1f10ec1629646ae1b0f1c47a570b98ee505ab84c87b2c195c1e6238c531d7a30faaa8d5512b915c163bd97052dfd4fce9f99702ae0b018c15e57038d161a3c2db816f00e55c061ba93f2adff0af4b0291a32dfb3bd452c56fb91965be61bb8a58adef0af4a5796f588ce23b26bacee310aa35d2b79c2bf04355bc61aa8be31efe2e927a0c3c71e815bbe6288bbb2a8e2fa27b4c8011ed241aab76c28d065938d671a8c18add329d43ed56e7a8120af2a0ec45d00e54fce22d9486a07f0b2c2214b03857a00b41b48b0327e6)) (q (ReplayFast.packedGroup 6 0x114497145d38f5a174c373870b0e1e2edc6238f33049a095c5f2836f1f7e51e4a1f84a10029479e22888e09b472bf459f8b7b18362edc6058c53188e2f3c61a86ad10ca3ccc47a825115762ae455f8a391e1a356452b8e89059a3aac84091e70a5e203c63d45d38ba631524f2c8711279174e2e9802d1b4656bcac2868f0d16279432a55af86d2006c0bb8ca101e25504361824315095616a3f82432b5e1e426d1c7ab0ba6368cac286390f5a199c59f8b7b176e302c6238bcf186a2f943a783d906aa095c7e78f3314d229bc53886ef0de2287c67c8fcd282e0ee405c84871282255c4c1810b09ae4c6aad7cb810cbd368e7df875b0eba368caacd4e32ab156a68ca947eab0f24f44d68338ab0b174cab3c02d1ecb1aec32649e5a8f21e44121823b1eca22022e9c5d30f5a2794ab38c5508b20da41bd840f0cce2bf459f8b7b18362edc6298c47186a2f94356874f10ca095c7e78f3314d2329c37786f1146e356453a8abd1d5623848ab880d08f6121ca41843b18ca063c1538a130c924c543ef556787ca3dcc3be8dea93cb279462a5563843e0d64128894493cb174c3d587ad0cce2bf459f8b7b18362edc6058c53188e2f3c61a874f10ca1ab48398be5091e558c5348a6f194e356453a8cf914ae2af48408eab11c2455c47a8331101a203c0e089e500c20c0c1878a1b16161f7c98a8b9d263615f2ab1ce01059941ce1ec835504ae3f3c7998a6914e21bbc3788d591f9a420475583b9101a203c83951d980e24762aadcbaf18623f3c5ee555997021992aa0c6950b724e3c7becd8908820c8c16745d38ba632843d587ad0d1e05bc8c8954106d23df4ab35541ad6e2cac38d86670cca041462a8b7b18362edc6058c47179e2e741ef804501ba04dc4b0895b194e3454ae89156a7a70f641aa8257158d44665c088ca9ecb162452c4c7182ee31ba48fc6192c5d174e35e86c100e631c41b482432c0e559c0bb891f0182174c34a4c718d7a1b0403987ab0f5a196c6cf8b2b0d2a05dc5c08fbf119610d46384da39656368c0214edf85f610fa5c0c75b0eba00fa166cb7d188d0af61fe8ac481f700640ba8694805b0af40168e6101f6170c1668b810d96488c76f80fb17024de46494ef9976e30fc7798bce970303ec2e182bd005a0b3486386c11cc2488c76f80fb0b860af40168ef91cc20b3486395c124463efc3318695286a2472449cf592b1118ae90a9640805b00b444984e7059a1a5407d84e5033a45fc332402d9c7e00b21e1cc130c0e2ffa016c3c32bc60f0c15e82cd01f6170c016960b0d2a067484386e487871e1c3bd82bd059a03ec2e183c32586139432d43c397021e1c3bd82bd059a03ec2e183c319261b2c35f85272afa582c291862b2ae6139436f86950bee05d400c43c3859a03ec2e1802d078601cc0b781a9087a0dd41bb86952bd23c2e2ca90f487870f0c166957c87870af407d85c300da1b945c0877b059a00b4b0585230f8a55cc36f83c302ea139403685c329263c2c1a480190bee3b2639b84ca97031ea415e82cd01f6170c3d5960b0a4600742728695033a01cc7b28b811d913d963c38a85272203f40a086629d930af407d85c30f56582c1668695033a1b943bd80730f5a00b47df8c709baf2eac12b8bd898e30d34a4984cb098e07cc20642bd859a00b448282cd01f6170c15e95ae96072a141b482ef1d9114ae3a787a2857b14ac07d947f059a00b43bd8519057a2c0cb8083c302ee14a2581d57305861a1c2c99587232a4f4c21f452b81f60b342e195af01f651fc16685c30f0e147c28c82bd2d461a540bb8529057e0d02294c04322310f0e34a9587232a0ddcaf44249a9260b0c81c824906830d3458142f185e21fe2166c34101f61a1434186e70b8600b427983c30df21c34385870f0a5214ac2ab87af0f76198477c82752c1e31c471d86e51bae01b40d381a9059a56641f590ce98e331c4ad48c9298e331c4372452b8a521c3c385870d0df20d041e180fb0d06170c016852b0a461dec3c380192c1e38ec7b251f597562f6412b9584a22f2ed45f182572ab53d9637281a7035231c4b24955898e306a40d1935f0632132a294c0fb0d0a00b4a3f85290a2256c415e452981f61b1438686f907861a0c2e1869709e631c491193b92a825a7c2944db1976a313c61e8bf7179a2e6c11483df258114a6ab1917d0dce14a2638c0fb28fe1c2c342802d2dc614646ee82bd2a82561c1bb808e8a535c346388ab887870d0407d85c30f521ed43db8b2124464ee4295801d003e1b1c325870f2c9e445c46585291aba0de41e188d08a533d942934341ab961c3407d83410a5247d435f86e70d2e13cc6d886e71d7a31526d8c513186a31346058c551e0e36c4b8655a988ce32ca8face4106830d04ae5852901f61a5c27986f92b5247d428995feab531be4294955101f6170c1a086e50352068c0169332868314a428c85110f7a581407d86bb0d8a51fc36385290a221464ae584e909ca00b4279964d2aa20d04ad48f732ca556a627996530cc2045c46583c30792014488195a905360bec874561b98c24f02b09cbcf18a62fe42259706ac0b00b407d868528fe170c29495510576575ea49843eab9714a427480fb0d065a7caa8452981f600b415e85c32b9614a4b7183772e09572e342947f2b63561ca0e9194ab0f0dd415f8442aac3) (q (ReplayFast.packedGroup 6 0x216c5fc8b7b167e540cb1c8aad154e1c6c7868d15059a5c3447b93250a6241c2982c013204e14dc5fc807d2c922f3a813c013189a216c29b8bf918a62dec57e959117ca12046368abb15722af47868d5913ae3e644f3938b04e21ecc60593050482409c3ac87910ffa48f47a7889702fe180c19792ed11be24e422289b307f254dc19b8c7901e60c0c1b5805127ed409e6058bf910b62f946368abd1f322ae453a8d5918a6311c7c8874f100230d43ec8571204e5ada982cbf918a631345bd8afd2a062f3cb2292ed0f8e1d64a16958d2cba16c43fe8187054e1fd43fc89390b262694982538b97ca004c626885b0a6e2fe46368abb1e1a3c445db8257281634043d24c7984821d6463c8790821f043c01f52999ee64a64aac4fbd8f0a20bc9c54fb181e60eb26d1c5d10bb62a2c7868b7c802731546d188250eb214dcac880130f22090c11d94510b2a3e3c52c4c8b81f259322d3c16d0d1d004e29b8da3104a1eb4ac88c5317f2004c02f41bf928e28a42d34013979e2fe41ab844b176e1d6402981bf1372322c7d88b9d07be39cc1c88c1b019e004a645cbb717ca0f6464541bf93b22aec20e88f7054e3ef20dac1bf036959b65f39287193559762258357083906d60da81388b4f153c2a885a70c19368e62a8da30a6e1eb4b65964987ca58c2b1bc59d00e558c61b38f730eb61d743be966d2a2958b65098134ab231e0c0164da38a6e1eb462a8c531b46311c5db8bcf17f2014c02f844b22ae1be455c868f13ae0554b014da398aa314c34b8c472c8a2edc5e78bf9154e014cac84779889639722cfd49324a914de2cf8537247a05bc0bf8831105e368c3fe87790f662bf459f8b7b189a31546298bb710b64cac34b931911ba3d0c61a8aaf0de23e6495b921ca657524c910c6930fd2165422085d32e091de60b787fd189a31546298c0b10b61de4a4994af0d261fa42c995d724421244aa147798d2e4c6446e8c35155e181c99545378a6e167c3bc8f8c9b6b0f1c47b45379b46167c3c187791b6a1ecc7df8536aad3116c179843a8a6f1b7c62a95690a6e212c2dd85c70d161b9c88b970d15763c346238bb72bba2f9229bc07108b60be417985d30876575c1ba81750a6d36d62cf87791f7e368c6da95af8dce313462a8c472c5a3b8aa76c5c70d1536d66d187c50b3e1e0c3fe8c4d18a6311c6058bcf17ca0d546da864d0d2e1aec493963718694f0e7cc8f909b6b311c6268be518a631545bd8afd210a36d434b9073ad461a2a6dac74f10a6249c7a1925b155a2abc553862f0c623c347cc8d151d66174447b848918d1368e2cf87850ef220943d687ab107620e442388af02de524c83992551b460da46378f7d1b6a1244b23525586de53b26d1d49302de49540eb84911b4651fc349925f003216626d1c6f91b4541ce0b7907306d258f4347507382de3afc3478fbf2632315457e8b3f16f6314c6238bb7179e2f9460d90731869495626384cb03de10326d1c6e71b46315275fd47f0d1d32be3888cae9237006421a858f0d291a2643c88ba8b3f167c75f88e68ba70ddc9e1459f805a174c2cf8759123656bc92a86892bef569c0eb954292371d641ba8b710596246c2c685930fea08e4039888902de569c81f55afa24656bc52c4689a4aa583c2ca86890d06163481f95f72e3556be1bb81772b96328434a96312b4e16342c980732b5e0052891c59520cb13c43f98edf8be6583a48dcb710596086c2c987f5065222222cfcc550ba6199c1e38edf12361d1483286e72e1a2aec55c8abd1e1a29d47cc8afd167e31346298c4728f20b347998801015a1f643ed88950b9a167c26d857d0402448a832c36920c9550670488f692373b7c2e983c7081e00b4333879104825504373970d15762ae455e8f0d14ea3e645db8c4d18a6311c16692e110021d3c6ba87d90fb6225466785cd0b3e136c48d55419dbe00b43c8823b0486174c6268c53188e2004629964914b25904b248a5906d21a5caa0868711ba13c4556852d2ca73c34166564da8fe1952b24c36902ee550465055e38a7213c276fc5d31dbe1eccaf19649119241961e38c4d18a6311ca3c95cb194211ec34b906511ed578e76f87b30ba6578cb24c6e72e1a58b655e8f99181631346298c471f221be461a55e39dbe1ecc2e9802d2bc61e4411a962d19422964b20c68f0d1605bc2c48072ac5b51fc98c95feac0b14b450655e99892283462755e39dbe00b411f87909ed31a5c2b8868a9dbf174c1e395691dbe1d14464947902ee110c21e82a7088a31346298f69188d572e0bb8ca1232a10f434a947f263206a42dc86e49dbf174cab4802d2b9605d43c88aa31dbe0dd422155cbab6200b42e987c52b9609141ba81f715460f1c207843b088a2dec5db8c4d18a6311c83588010e9e2ab4553901b1ed23c3468a833506660acc166970d11ee267c5ba55d1a6321cf2ae5caa30dbe01c417a82fb047255a4aeb843b02ee0dbc29bca590a6e09ac19680188a6f14dc04855b1805a1e4276fcaa31dbe0912a5bc3fb296d174e2e987ad005a3e5cad855af83a656baad8c759287e4a7caa1879102ea2a8c64095b1048a124c81f55b185f608e4b7c8440ab5f069c066538986de4e2294fc877253d4c6635e9318a5cf4b9c122558596561992925c01904ea492aa1fc59310ea1fca2e9c5d318a94cce2489332a5c7) (ReplayFast.packedGroup 6 0x1bbc3788eab2e6a57445568c891e1a5c546324e63a63252ba124ce41005a004c61f866718a60924304864f084d2a7e8f8805e8c9f311c32686971cf23564b6f45338cce18243738c4710ca1d1c2078f6914d23f3c2994609988e21945bd8afd13d223d478782cc884f306c0098c3f18a6311c4038bb70c9e2fe42138bcf2d123bc2213c6e715fa2cfc5bd8c47084e2f9443283e506ce3da45348ab91d6618248ab464f8dce2bf459f8b7b176e311c60d842710ca1d1c2078f690a67311c5bd8b3f14d22ae4166953322ae176c7314427900e1d1c7e78a6914ba356470790e52dee39e427f86b7153d09266298013005a2edc61f87c30a662f3c114944b214609245fc805f08960d5c35d95010c9e2aec06789b90729092600987c30a662edc61f8bcf2896428c213863918a600b43a38b7b15fa1504ab39493186a092455d8ab9138a356477c906121023aa403089fb0a12135c4f7835306aa5c742478be4a90b404452c875f29e1428e213802d0dce47c402f8bf92146524c91f90392df1512e2998013005a1f0cade805f17f2512ca4296f9abc62964b6dc17706ee572c6b584430e1e0b2400a50118ec20dd480856b998ca182c8f0872aab7b004cade87c2aa0323e4a80805317f15406310971b292623d447c885108f622ecb8796db2e3a0d1ca8096f8ab7b188437c96b921461d0443b81ed2a8552165b890390b1a524a850c3772b9514ce009802d0f8614cc21394b32bc61934329947f01e20d34ade8a588a67314c009802d187e1d1c5db87c31836428461a948517f25becb9495d10e8e5cd43568b7b167e2bf42a0888d2bc61c3c385954310ee59bc52c80ad2e762aec55c8abf1e1a356452b92f300c224d4514973310de4b84299573b91f2437c23d8be507ca220ab94cc352ba21d1cb9a8541111a428cb9d972910de375455d8f0d1e3a4a0c5f2824d2e730d9c1f283ccae5330d4ae887472e6a1ab45bd8afd2e522ae455f8d5914ae4bcc0308a292e715ca63a38c352e6a1ab45bd8b3f15fa23d447c887116ba2ab455889c514ae5ca2b9dcc350d5a2dec57e847b11f22aec55c8abf1e1a356452b92f300c228a4b9c886f1e3a537c5f25739986a5cce3058724adf7004c61f8bb718a6306c3e18747214230d4ae8948517f25cd45bd8b3f15fa150437386ef0de257dc210806f0b1a1a54b06d17f0cbd57de3778b7b167e2bf423d88f316ba12045568be51e1a0d9c1f29283049a0f32210c747084221c46cc9714884331944a08a0108415746830881d2e6510864cf87c7191205fc979844f0dca2ab4553868f1e1a27540aa96fb056a1082a42c36908b2512cb8f8c6f08761634b8c817505921d7ca1f8018a89748fc2c9887516e2512c3fb91d9290a35aa91fc4910926550a851c8750c2e14ec85150a18c4248fc5fc90a10dfe1becaa188772c194286310971b29665744b87834d10a221d443b954303da3ac45f290a11e3948fe310971b271e5c7c91f86ff0df6550cafb82c90ec21d7c2e98a58ae332dc4b8c5737ae3e3e945bd8b3f15fa21444388c65191205fc03986e52406328452c573590365bdcb99cc611d5548fe9c783692e6632849ea868b14b2164c3b082cb253e11040ba923eae674c641618c810ba6110452c868716e15cc6a3f94aeab7b0b04ade55e38ebe1654af1532b82de4caab97d47f01f21942124c8f510a20922b95cc8b00e5092621382490c99109e414858d0c3a146c36185c88493524ca3f972b04920d34213572ba8fe0b0cb9587f6a4e30054938572d8b9e1e72b95c68708815ca6394872523c224f4511860b0a0e16ac3b75727a42a23b2b92ca230c154a3e35b928eae4752cc26455eda12657b2b90c877068e12449f584caae3f4e3c1b4971d887a10ec0b79704ae3720a40169700ae2f0f941b3853b0a72537c441826695571d7c555571584aa21c494157118b621dbab87c6212ba25c1e41584faaba301cc0f895d0ae0b0b0c03957019052163435e85c8adff00ec01c87a2adfb16342e453ef88a64fba9dfc6b1277d3c9e2798f27005945ae177916aadf7002c12885350f455bde283881b0edd46ae2eb931493d323d455c8a751ab22aec4e292fd2782439474e8cc30b5a0b940c985d523564c52245c5db00760704042894113d2280424596ed0a6a26ac26d84170fbd4ffe52e8d5927fd5bb62ed84dd0a6954760f9951cadcb45a43ef56df90ca29a455c8b7d2d974a2447a56b98c421be427d93190e71416e437905aad6708a49e056af97623c745ef4f6994ea356473c8f6919855a8e0828138ac9b14e40215649a9be0f3ab1cc86517e956be0788654a7ef11bc1218c931f354e2e0379582a35f311461891af11294c161b888ca802738fc009526b878e41c66368be4a04f2fdc6368be2964b15c43ec4b1994f22af2009c01318a9197635b86b5126114de37c865c802756448139071260a004c1b383e718f1004e982902707da409c5e790710eb214dc5fc8c530026564458c8ab91ab250b4b2287fd0d2e448c794926b0b1a5ae4aa195a72282220c59282669633409c98290710eb20ebc0098c4d10b614dcac888f711ea11ec373888327165abc58c9711267d4e2e3ac859522464f5494cc695033a48f2838d0270026313442d8c530a6e199c62393050f6656bc838824106ce0f9c1d284452dbe4a62838cc0b189a))))) (q (q (q (ReplayFast.packedGroup 6 0x2794432874718162dec59f8afd081e572c5348ab9059a3acc47b85db06260704042893d134a25d24f2cb4118c20ed24bac80722d2522c3ed845314ee24c44e293709277219462986e712762fe41fc8f6914d22ae475988f718da093423d8be506ce0f3249dc86518a61b9cae58ab911ee11ec85090ed28fe3afcb2097030d1619540ba8a5918b6220402885852dd5177e6238865187e314c4038b7b167e141478d935d2ae243942ed81c114b641a466d83131d6514ce62986e7049214cc2ef8bcf12ea2fe41ab893b28fe3afc9ea868b02aa16342c9807302d205b4aa18a5910ee0d1416396e72a9e11ec3fe950c92772fe45e78013187e1d1c12487b918162dec59f8afd0dce0b54036882b069647cc0168c350dde1bc44f28aad138a3c349b8950112761acc75a493b954e275455689b9156230d437886ef05aa0d5c22587c716f62cfc57e86e71d6a48dc5f28daf1cbe41d406c81e100a20f5c1ca893b043a055414d86951ad6099413180ab1656544c52c523786ae112c2408e5d201e59744388183010a0e544d2827693cb1bbc5e78bf906ae2dec59f8afd0dce591434b86b10d1e2d744f281552b422ae24bac6e72e6220ac1a590a32881177e29986e704921ee400985df28fe4f5434596190b1a5caa2efc2490dce14cc2ef8bf918a6004c61f87470f72302c16a806d10560d2c8f9823d005a30d462d805112ea2ab44e28f0d26e254049328851246d4996afb963ea46f01c490195f314b13ad64989175127a21c4b1f4975a77e4bcc37886ef16f62cfc57e89e512622aec49e8f0d10e24a0c126825d05360f9c5f245df88425cc2299cc53002630fc3a382490f72302c60d85050a66177c5e78975076a20748ff497595fa2cfc5bd8bf906ae1d1c4ba8aad138a28e44f7937119ae18c43178223122624d435b80df243d25d65fc8357089614143a388e10d6a25d43b98a5b14ca3bf44df863d072925d65bd93ef15fa24c44ce896706ae112c28287c70e8e2cfc3338975044628d48f489ef13b259f40dd923702c9177e2998bf91836314c12487b91816004c61f8b7b167e2bf437382710cce0dec2ef8c35115a199c124827100262bf459f8b7b187e1ee46058c53183614cc5fc837b0bbe30d43738eb5084f536c21345df8a0a1d1cb9a86ad1e36207493289e5155a2a9c4e28a391e1a27542ef52658a0a1d1c55d8ab9138a28e478689d70bbf335c2ef8640884f00b498c84269d6b14cc62986e704921ee40368eb523b21a3c345917f2b093ad616a837b17f209243dc8c0b002630fc60d85050e8e2dec59f8afd0dce09c433393a1155a2a9c4e28a391e1a27549b88cd70bbe19044f786b706c608b22efcfc10c5e07e40fd928311e6177ca5481bb24c914ce60d8c5304921ee46058013187e2dec59f8afd0dce14cc5e78c7d186a3ad4456c8ad105656f48494eb5ac66398a63ec5050e8e1bbc37897350d5a3c6c75a881d155a271451c8c7c9d6b1d1c1da93ef126224f4438965f14d22ae475a565f8a0a297451b8c7cac67428c124834b2883116c2d34ea38c92190406f8ea28a67306c62982490f72302c0098c3f0dce108429987fd1e36398c61a453386d209243dc8c0b002630fc60d850518a61d1c2998c352e6a1ab478d881d2cbe2aec55c89c51472356466b864911c20874b194421905610824f2c6ef0de24bcc5ae893113ca23da2d3c2c30ba60b0452c4427884e01cca2085a714b125d6282874727de088c49891e914223bf41ad890d0a5e25d42eb8580acbf1b9c8518533186a1bbc37897370b1a5c6434a55cb8dce21947b450ed80e208f41b490ecab7b4c6439f81970d1d499646286311f8207e40fd928311e621c4212841d126e0614932557d876a24c2a20d4412a9f1d84a1f9425a84a005a837c21d20dd536e00f875f29b5509643b966ea7430d2c036823d284a1a5c77b83f91a8a52bc1d693a101f954063af859509e23b9487d51f380e21aec6a093d523e6553a9e3c23d1dee4f1c160c23105820c02a12c23d069601b403883f929665094a5796bf075a42dc07e460b8ec20b041b5860aa9e3011c2a953a183da1cdc9d088baa95f1014a25c1f3099d50ee3af8595154950960f68d44a78f00f402093c6a83f2a5c3568a7ea6570ddcae5941f0029428e3af8595287e4a7c07d4ef9834e0eb254fc16f0d29193e1b4943b00e5182e901969310a25092299c02d084e10849c7807303e23512213c61f2e011086230834b058608f418042499c82004c61f87c30cce314c12486090dce109cabe864e849314cc5fc8c530026092445088af0ffa2edc61f8b7b15fa1f0c2a0888d1056424c414817f08423be461a805f153e076c305972f1835182e3a38eab0d5a5cd4ae88aa71562322468a8a57144a1cac6ea860a9df34c640f89366953f2fe42368eb1099e132c5f283d708f6597c86f442182fe2fe45db86e708425cbc54f44218dce2fe4629874716f62cfc57e854118363be461a86ef0de25cd4ae8917508413be6373970e8a67314c0098bb7187e14cc124888d1056424c4148ef928fe4caa77cc0130f8630fc5db8c531df205fc3fe874716f62cfc57e85411836428c61a8eab0d5a5cd4ae88aad154e2ac46448f0d1a2a295c51297151baa5ae28f8c1b30e55428e98c932a9df305bc0bf87fd0e8e2dec59f8afd0dce3afc60d8e63186a) (ReplayFast.packedGroup 6 0x544a781d13d0ca133ae8c98f65227a54aa56bd513002601043de87bf009a10149358c4d10b62b5c62387ff1e061b9c72f8f2717ca455c636847b17f2117ca91868b0ae243e45c28a77138a3c34675552399260d242634f038ffe5c347998d751576093419789c51e060a6a8c2c321042209ba2d3c45f19260d242d3875f22453e9e8a2918495af004c02087bf0f7a544c9358405009a2b5c00980410f7a1efca89926b080a0134327802d2a46578c626885b080a013436286c9192634dc1a482c10b4e29645fc8111029e054482681e91ad600543138b6d0ace2f942968fa718d92b5e4198c750d9607bc0a9815101ea06646b58ad6aa4723b422f8d3708e61634349966522fe053a56bc6270d261a3c7308ad6a89323b4a89530d82ee0242935c1f326193c9e55d8abd138a3c347cc8f26a0fb03d48c94f27912a17e4675c74710b63c9c6754f0b98ea23b2327d513002601043df8c4d0e8e216c935846f07f2548c476864f188e4034ab88deb2d6a0e945fc8be50fde5614636464f87f241f423788ed0ffa0fe410e82330ee2296c68a846f11da20d463a88331e16193caed9071a0e22fe2935c041189a216ca8980130f7a1efc1ff804d08de5124a9388ed188e4034ab88d612d6a0e945fc87ef24d656162b88ab914ea2e12ab8c7fd0e8e087411e877100e6296c2dd8d152e1a1b9c345552787f211bc3648c93047a0d245ae9581074a0dac1378327098d41f623783a5075a0dac785c46f11da20cc63a88350c9e03b478596648c9f05bc83e864eaa470fe423786c519261b2c11e959caa3f189c2b3551986ce397c5a891b10e161c3c2585449a8924dd2a89c01300825712a86caa52e615406a32947ea9eb316ca7a851126d153d662d93ad2a3e48baa54c697157a1cec7cc85f91129527613094f4a9172a6414d54858596086a9bec19f03420e9a29bc73d0e72156429b937d0d1d51068169368a87f02d40714041808231529f5c0f10ca54f1e9e289308bbb09449708db90bba14d29e2d1e92a3224329d0c3752de549961ba8440a47f121447e521183ae484291bc3550e8e08a41ec8fcf2417248453451a9864610f27cac3571df93bee1a3887727d53ad63628ff527f2239c6e28f950336549a752c1f32939398e65f8a5a9c4b32fc5924a678032299a65dd4930922132a490ca5d1b42248450f4c71803603f25aec3f9047a0a6a4f4cefb115b0ddc465460b933a45a2304c3570446597c7528a1e884f11ec240842717c9010672080408bbf0fb42c0c8a111064cfa299cbf106ae2f1a271ca032dd9109e69b83ed1c49010600986670a66010461f860918a509265708b5f180e219447a89e92bf501062138bf90bbe30d412487b9181614cc6298013187e1d1c5368b7b167e2bf402086390f8e199c27188ad15762ae44e28f0d1ab2275c2c08f2726e209f49798939123226945ae8bcf0caa56bc07c96652a02163403990930c1629625aec96d06ae5634b2e89ef017a059431b807f00160ad2456cc350f72302c3a38a6d16f62cfc57e88f921be11ec5f283ed110616045288a690ed625d455689c5114229642ca8693127e3c9ca8048a186e232ea2c0ca5d1ab24dc44ba44e397f21a5ca3f86c30d8e20ac1a5802d09c62aec55c8f0d1ab25404b22823d2be64f1a271c82b11ea23e486f885108f62f9490183ed110629643af859521f5109e0208013187e1d1c4568abb1e1a2714793842709c65b6c52c85811141138e12480130082314c4568ab91ab230fc3a38abb1e1a2714793842716ba138c43a88772a86075ca9144e3802601044568c3f0e8e2aec78689c51e4e109c2718a5902ee35ac91f4b5d8d2e51fc470882b069611142d348ad808214cc47a88f910a211ecb6d88a1a022521452c882b21261654a3f920a8bbf010400982490f721aecb5b92dd1ec9160681f88a102ea553a271c761059627041ba90fd0fea164c03687fd2e623354387821d096256d2213c5952a0205bc363869288430dbc24794932e3901063e38533002609243dc866715fa2cfc5bd8c3f1816314c60d87470a0a29b40208bcf08422ae447a88f910a211ec2138bf921be12145f284e3186a5cd43568f1b1ea620745568eb51472037c32444e387da0d3c3dc85df099a131c0f881ed03e601ccaf6805105f6186414d82650155109e23d8c1b18a6302c2138c351e361ff4638442788f65b6c37c88ad29091086282874714ba356466b96f7076a4fbc1118931126a28448f48581143e0d6c489852f09c501066298c1b0f72302c2108bf9084e2ae447c90df08f62f945ae973b06ce4f1472b8c3529a6047c13180411e3602ac3af87fd287d109e60d87470f72302c2828a5d146e356466b876f043a1ff42138c350d5a23843248445019e46a2213c6f92742109a210cc5308422ae447a88f910a211ecb8f882918e35b6ca4244218842103c1bd87b918161d1c2828b7b15fa29746ac96f70ede1ff46388abf14ae398c61a86ad11c21ca40c594829cc71be47314c7191ea23e4428847b18e252128f9c2232cf943b61c3864496bb177c49d497584fa2d7249dc34f07f252cc26345df8c3e5c6a299c01304921ee43338b3f16f630fc6058c530e8e14cc623880710ca177c60d893b179e25d45fc9613285a140c27c8aad155e2a9c7868a791a2a0b343ec88f70bb658b42be4975988e)) (q (ReplayFast.packedGroup 6 0x5ae4b4987c10a6e5662b40d69b18a14f0eac7961123462374b408aaf187a301461793c3187556aeb7595aaae1f0c9c1375703989e216c62b5701987a216c62156ebadd6193ab68c5c7109d56ae327970107ae5c0c20495aaa4d7204493555abad265ae434b95ab17a656ac62b8bfd18865b445dd57038c9e0fc4b80c8d10c9d43563ae90d49da30234048808f1da1547e02180912a3d5bf61e3885318953e761b38093093209a47ce4cd38d8651fc11e8cd2ac630facb185227a44e1e72b7dcce51ade093423d9617190d5be63d7963e80cf0dac03352d58eb21e448918243047651442c992d51f1e023a96ac88925a95bce3ac8f729d37197c74d865aad035844001968118123c6c61956eb8f7658fab73c505181d5ae66ae864ead4f163435e868a80f701ec46e5221802a4882b4cc17f00e5597e2828f74a0df14146e883531dfa296c51a8cd720de19126e8c505074e0e94067821d1ba1099e1b394df04cd579e1f595e698fb57443a397350a0a31f4b2f8cd71e8e29b45288a691572271446287292e2a23e47e88099036631faaf3d0d706ce579c465933d0ebe59c2b49c64f0f6a58feb1f865e9eeb011424083dd1ee9596e700935caca700740905641acb62fb2b1fc65b16565162b1dcc0710ca303ab19d177188558b660b8865183d586617a82fb099540263629008ac270f645e754598d16516434a55fb86ba4562afbc23f060157ce65495dc997b3c343d2464f8c9e32f4245464f8c9e122a020c0df008157b624e849f2a85572e42182390f2156f612187908b3317bc2cc4d779aee23b2adac2412c7556be2558908ab53025400e858f02f21a52ad0c19b00e5567608d8274ab0b2f645de8e7f171555c62d69710aadf1d1c5e45527847a5ad2a89c5f30bde13c4048545d8be65172a86c2ef19014a662ca93d52532536aa7ec23f240153862b890eaa5ab1d6496a4c7987f231e2875c74f21d551262c98aa49ebb126c4844cbd920a0cac7ae865f197a517413a540f8392074c0a853c786921312906c2570e9e2a5490653b189524284046538b8d1e1cfc0e281972add4b563fa89c90f214a462c9950ca4d70d7422593b0a4a71d1c35688e1155a2714b7b8aa713aa28e42828cd71e361904324881d118a18bc20f841d030607ec9e35221802e006451850358e1a40d2896c6852b5141c6a7e8c48a06b193c32f8caf120a21ecabd4ed1aade00647684f5d8e1a074c32f4f2783e21cfa75ec405099933ae2539011011d322e34794e10ca910be3af8595085d2b5e10b88ca911f01b4645464f8e1a24022b0c111007d122e0098c54859b329c7cc885f25060c1c44b410390be223c96a8c648083035c4fb4023acca1952009c013187e544c00980410f7a15043df82710c9e2b5c6268bcf173a040c62387ff091633ac2b08c35188e1ffc42d8b3f15fa09c434b86c51926306c16a80dd1eba1bbc011862f0c623af455d89c51e1a33541668223225a14d275ecc9305e60be447288f708f6548cb5383ed087e41c2675c10315ae193ca8986bf19d601046268103188e1ffc42d864f179e004c3df82710cce306c7938ebd1e663b546ba850715762ae455e8307138a29d47cc8b41170a225419b85cd262a28644d94f27aa261b9c35f9008891701046268103188e1ffc56b8b9d0c9e2f3ca8980130f7a15043df8271005a3c9c61a848b0ac3158461a87ff16f62cfc57e90351e663b546ba8abb060e271451c8b41281e0cdc92989aea06b30d43ff885b16f62cfc57e86e70d1615c45c28a7714f229d44e28a391e1a2af45448cd5168236dc47b889504460c4c9298b788917311c59f8afd04e21a5c36286c91926306c69b82d5069203742458f5d8ffe3ccc76a8d7515760c1c19b89c5147226b4a0791e91cfd122e62387ff10b61d1c5bd8afd0dde1bc40118f5d0ee2296c64e8d1519b632fc47b82cd1b6e5204189848a9ebb18bc623885b167e2bf410e82230602494415389ff198a14d4b298a768047311c3ff885b0e8e2dec59f8afd1906190c27f8a351a2a336c77e88f7059a36dc1ac835b00453c9e62387ff10b61d1c59f8afd0d7e3d9460d88ef1a6e117c30d85c917f215c41ab8b8514ee29e453a89c513de486455e8a8919aa18c499288f511ee2254111890f16f1040e0208c4d15ae2e743278bcf2a26004c3de926b186a040c3fe8c750d9600cc7ae85619836216c32686510ac244f479390350d1d3d760bf87fd10b61d1c5bd8b3f1eba2fe4910862f0c62156452d8d1511ea1b9c9ea92908ab31d1c2ac529196f62cfc57e86e70dde1bc4345868f0b2605a40b6954314b20c0c0fb8c66a4430d5c7d391451dfa2a2451a88950e3a39fa7aec16f2441169e64888ea8207544c01681030d8a1954a0495830b1a59922acccd513ee1dba081c1032a2650249c5802d2a26004c02087bd289234dc2c696fd0d261564b4c410395ae2e7460d802d0082313442d87470c9e2f3ca8980130f7a1efc3648c930d964a442d38d370692040c5fc82c106ae1a5c5bd8b3f2bc6549c52c8be5015a0f6c6368abb157226e44908f5d050227da948cad7173a306c0168041189a216c3278bcf2a26004c3de87bf0d2e1b2464986cb020634dc1a485a705822fe49488be52a4f578ca938a58a5230d5c06e83db18da2aec51c89b92521549e1b9811d0cbe1a14066526ba366) (q (ReplayFast.packedGroup 6 0x39c45cb57a58cb6197cbd2853b2f655e5e32d865f16565e5ab2bc7592f162094b05929f2cae1a5434995511c915ede423878aaf6b4ac46e691a50e8e181c9538f0719ae0b8c18386af04e6415aa8cc56d0ad616f43134d6f985e30cc60193211861157608b83f711a654642ae866099cb35bc6725519aa32045c1fb80892b1535be2588d6ea933445cb0a86ad29315ece48e92cb8d2a4b2c34757b1aaa21d8abd7c47b22ad5a8eb518664aeeb5dd460f57ad8cbe5e9448e81210d2a1a3c04a92caaf57307cbd48c16abc31c2c38795e09f0b0dbc2508f84af53585c5be4d99987636645be57a797be2f843ff8be2aeeb45f46218c3918a2303cbba8c4aaf4b196c32f84eb2f2f247434a4e1d822e3872794c7591e525e5c34957a3899a131cbd0c1a103e95e7e267849326953c5678a88f6a57f4afc4705165a2ca39fa85dd0bb22d55e76a5d88e49d232eec7488ba0af37164c3495799aa8e2f9abcbc16f24795e5620490be806328e44f7864106c20d7c01855b386c2244a9d8c823002e56cc9d8564b8b2a3ca4891969f2c96431ab67c759105e1634b4f960f1e52592c2c1869502ee5b3a9c8c369271e4e441d3824301e601cabc9c791005a1e32bc8d195059d5e3e1b783ccaf1b1e2c3fe807aaf171ea4926578989522412bc3c6af2f0b07843944ceb89524ec2411cceb06ee05dc41153b182ea40fc049871327625b462ca80fa99d721fc1648ceb0ebe16543fd55eda3b25b42a82c8f911ea11ec4289010a1cf439c5f35139ad42307a7ecc35d22711a3612087b30f1e4e3487b85130d1932bebc28caf1fb257b4a825785920a32bcaf6524d8eb24932bc1d6f32bcd3bde51b8d591dee287abc0c4ab2a095dfe134824127995df61a3882510ee22daa7bc3f329ed5dee03e9779880e40929abcc43105a312a710c7b50c42388276dc49d1db53c963498f2526ad5dde204915eaee3005400c9770aeeb214cba95773802a006400b8a42aee3005c54b576f803a007c1bc576d8b82189abb5c5e912015da61a4823f1d055c6653c89aa83d707ac39e56fd8a3a01ca6e4c61d1b91573606f86af0c8554a640a822b19a924ce4368932aa3f23c4acc5385a5da4e12a79c6bf2e3118ae1b3862a8113006c04448e591ca414280ac7ab2029518e2369462a96b18b4a5a40bf86b602faa58c88d2df94e9e1b994f2a2ab4dfca58446388c64e9a727d5291c9d39569a78fe1294139467288e551a6d09ee8aa827aa6df45549b74aa991922aa290ed2b124394cae0bb932a807b00f4a8f55798eca55e2563c3df158d014e478805281130dcc0444ea58e6a3a92133c3e504cd548e9bf9522ab0f0284ac34fc180523f029f9c49127e53df61b48f7ca99f0734ae65273803249caa5ec1a7299d239647294bca8ef01c4a3b546380da518a897c369225d00161bd800484b31d4c12c54878922521a1a0c07106812c0e0388b02adab192cb6a55338e9e54ca089c3e90225516e386945a841b0d5c10640bf8c6202fa8cdce4f233554661f4951899d721fc67557678e122b2a5aec34916b95cbe036972eaac71d4cab15765907e13eab3cc3572cf1528e1b594a2a9630bfca58553187da54c2a36c5c728d94e9e1b393a6a1fb1d8487e55cb8eba572abb1c6c50c9946ae2d091aaabb70f94aed54c786d6531aa21c09728854c562d09314a72f192c9cb56c5838a5b129acc4e726b14dfe17f937eaec30d5c35692671ea53a0e2028e82aebf4b4c285575d905a493a12cc85f04b21e7abadc85d18c93486434825d2b112c8e058967c8c13216c3a38f811026205428288f71a422aec55c89c51fa6335c5258b230c115d668be8a1eaeaf16ec4245755957628e4b9b5711ac525d54b759710aeab30f45e68b9b181202645da571bae36310aba9c7ff1f015d0645f90a70c4559b61c88f951369446608e9118ac7332a43d24d07a59a5d046838c5717ce2ee4624966d19523f3a683d2cd27ea57bc02f8b5b17da2c7c5f8949b171a2fd45f5963917aa2e9c06e874f04ae2b1c78e8a69146e356454a86492102140468357518a6e2332789cf130a915d3e9c682412e9b0a94150834304dd5d2e1588e929def3bdcb9b574984825ad29c6c23b27195d1e2e1878aae835d048fec759104a1e2c3c6960b23f95d163fe8894ae871d64412878b0f1a582c121823b28a15d063ac88250f161e34b05823f046a5142664c23b19915cfeb4f89c90ff14cee1ef933aae7b26d47904b2d982a2f0c60c8b2d175559fe61b8c2f2cfe30e2b9dc3fd080e5662a0ad41511822ad207ec0c3033203f2b9bc353118a32941d3573398822f9c5dc8c0d2cbe2e7ab8ec7472e395cae6178c1318722f1c5d78c31246e2f72b94d71f2e521b92b8fc5c72e3d5ca60d481a3099d5c7e2df88beae3b1414b7c535b803a166434a45378a6e197ca2c865b09d617ac71d8c5926b55c6e5e98c0f177602645d0571999261b2c36483f51a6e0d24a9184cf093207d2b88c88d17e62f2403e8c42adf3459432056eb8e8e017c9fa8bed174e2fac9188bf1171a141404c88c51e8d5ae66078c1f1f0230e2b49ce3b07fa48cc2378dd9192637f4a32c2fd28ca0e9406280fc8c9f0f641ef8b8a8a6f193cb7c8536ab5759ac2a853c39952326a29bce9b2dd614da8d1d3c32c2238d48d180032a9914dead58536a9c71994a71803e8a6f) (ReplayFast.packedGroup 6 0x295c8178b0c8c13315c5fd8c41189e30349438608949b434c465853f0ec25f12032c0ab00ca3facba187a923f901963ac88cb01f6316405597510e1e1c2c37390c100ca0ff486b836d149a564496a923d0f0a11b41d681a72cca165404784af1671293605597510dce316407d90c119e60196af796292c025a0402f9669205e1ab40328bea948703741ca40fb98b202acba8870f0e160fc407d8a411fd6450caf38a4d289e45b41ab8a42949b0d1c24b97a294875dcc533977124e24d848b6809924412906939849711064504aef90d30ebe246e2ca964b2bda1fbc3f5c06f00da213a07dc3f101565d44387870b2de61d6446591f706e23a6468495912fa2023c24b8595155619641e9832106521fea055c91b0dce03ec3f58d99267e02ac6cb92cf227259fc8be958f145f445c4f486ad145e23745dd8be9155a52c45354a2f9e8223724f4cbb917ce095caab491b81f61fac05591432f4903ee3f580fb145e246c1b4845907fa521c46590d12f61246e055933f1b321fac07d86e709da450c3878a2f13d20484385840f2f86290c135891b2aa212441a38a41065a29349a58cbb0b8e3f92526ca4d08721a4c5958660949b27a488688ca94831244428832514821114ab5843e94870dd400b88cb09220d1c1628215065a10ec42884451483571cbe788f4945f02ac99f8d990fd603ec3738da909d9246e5268a2f1e5e291a276d6112e1a2aec55e8abf1e1a3e6452b96092c2a5524a4c91f4896f2bd459b8b73134d08665788b3316de269a07dca411b3202ac83991d90d2e1fac99f840f228612dc4f480fb06ea232c1078219217a5f0c276847b09260484332852d2f565cacae397a915ea2cdc5b98c3b17962ecc63e8c0689db103cbe1843b088a196c29684ed182e58b46eb8c15100e2aa2276d17d2b8e5534bdd8aad1e1a1e8c5be8257176503ee8a1852909da232c07d84930922246a25bd14320e61ea4467974d096e124c248971f24961b947198a9e9483366483991d90fd64cfc8d18063146229043ad852902ee428434a84910b720b3ca4985d29483018c4658369048a1e34ac88c949463171c42547eb9462365c6cc933f146228cc53f870f0dce02ac20791bf21ea5ef4aa890d30ebe1654af1979505925a7c1b487fb09e644e4b3f87fd10a20b843f596209467196c32f853b0a7246fc29496712db612449954a319b324cfc0558ec71e52428c5618a7f237e450c54b8a2f148628c45478a331482095c1ee8505008a42f410e85fa94ff1c3c38596db09220052520ca97145e290c5188a8f14fe28ccbe48a40a1475ee48df94a31052196c85180429e53366476391391e521b9c385870f237e507a794cec71b3246fc8634ec79b3237d403196572d9e0ddca51870b0e1e3b1c24896249d8f02ac6cc80632cae5b3c6fa837729461c3ca7284091cb61d6499f8ec72b22198487a8b2b2aa2448c79482c92a4553960558d9900c6595cb678df506ee528c387870b06d20d4c99f90cd29e6562c23d849126da5394938801922da193c12b80212c8f216c78a558b9b32018cb2b96cf1bea0ddca51870b29261d6499f8b390592023c21f85950d0a3ca259cc8891672131a763c70b1bea0da41bb96cf0eb2018c8db8ec72c160b24b078f292a474d7c91e54f391a6562c87a95910cb22aaaa51d52320e5366699f80ab18b238fc472914313d2124c2488d992f7a591cbd64d998156450c99f88e5092638fc62c89e902421244b498d990a5a19943859551002e5dc49b694e524e248848b69237148d366699f88e508f63164bd58e41267e239423d8e3b0ffa38fc62c9775078e36649ae97a9180d4cfe203933f29e6116481894a3204a3fac8d196b9218d53ce99f8407204a53cc7f596b91e96468ab94c3db1e415ae67f5870f0e161b9c2039025267e42148df90c1283f59fc939849105925b6caef875f0b2a32043fd87fd10a2507c3568f4318a2310c3a396b8a83f31046278c0d0e8e3e02763c70f0e165544a728ec72ee6299c010941f0a46181c42d978ca9e7101c812933f20e653cc86091a3069e1edcb94574d80c6476485080fb81f6048432f40fb812a024c0ba808d01f60b3c2dc95d6a9e74cfc0558407204a41cc8ec91bf29e6430402890c70f6e5d32863d0c720e657b4bcf95df2f735b6c0bb8493092235ac925579f89da448aa91c6e502de1a5432f8595007d53ce8df933f080e509c7a5865f2f96431c088803f20e613b4af69122a67f101c71d845f1fbe450c649952306925e7a055c48f01560dbc1f891b12f1e3efc10a826906360c842219029099923964728fde81570fc46bc811f091e220cbc7836f23625ee47c288a101564cfc2c7853d0d2a1a2c0b794f30dca16fc2e185c70bee2aac36f834f0f6e22fabe9c34504ca0a8aba1c7a90eb22094ba188cb0f1a0e6485f5213a4263102a13c7b7284d5f4602f944eaf9f381caa640638eba018a8d4d1a908815f3632f865b022214e45c0806321e92b0e3af85952aa221dc56157cba18e197caf1856089db13b432d5461a8c2318487257c986aa0262be3c8c526755f1687a81110cc131f61148c7caf8730746208c0d0a0a0b82be0c80717955efe08f8274af7b43d40909036aa9b238446f9071100e5532bddcbdf17ba2f5c8838f1aa37f0dd48df574d84965d32bdcc3f51f0a5782bd9cb8f1732)))) (q (q (ReplayFast.packedGroup 6 0x40344248fc31c7d41c60ef910a9f6f29d49e74ec796ca333498a4e3fae4e4854a3a42498f7e013c2b44181804232bc0c04239893a21fc48341818e1a06047db82492d4e1aec63986251c7e024c9c54181804209245fc870d0a6e3edc71f809303021d6476386970d8e51fc362923d047213b4629878d0a320874121823f14b22f3c5db8269274e4b04820c3d917c93b1e9ea868b0d1e16340b4817300e648f411c8a58830338fc0d680211816313461a860704922fe45bd8b3f15fa1c347db87c7187e1d1c820869728fe1b1416a8c53102239b476388dd00f6140c5538ab110a2217442f89d514ae3d746328be5133e3224397835d04ee113c0c08422a08338fc04a870d20e23eda71fce3f012e427271fc0212082550a048d203012e164c71f80910fee0bac07889c92cc5428e1219200a057127c815509d9f6e1c347b0924a8e2321f42c989c10e2141c69ea868f0a7e0734689504ba79237743c54249a0821c347db97312096125422d824920721c44925504b8d8a20d4b7a50419f6e40d643f849d20553f9649e92f49f831ff43fb4fb9918a107a7dbc70d1f6e1aec3458b2b2d093ede38680211816311c61a8f4118a632bc626860710a620047c88a8914ea43ac2b8868b0d2e01ea7a2c021195d3d0638690088a8f14b42a396a29e5f0d2484e4f299e623b42773c5f91dcd08e63ae82390f193c9607b83ac9db31324ae784cc9d8f313461f8a5f18a535f6b418bf0867f116c19f84c49ad307a47dc4d3d988e30fc4038c52945b27146c247118e2221f42c992910d2a1d7c98649eb90a640623b1c759288d0de600e801f06f2434a389d3ad01ee100ca80840318b600b446940cb90223ada044d2dd0fee4b744f587fa808735f4bb1402180421c44044402180421c4c565801480431c4c0108711250234f2010c043019640d438991431d8e2b2c00b8019110a4db43b1890321821254010835d1459010e06587130ec21d7c76d804281971c4c46580cb00360dd456580170e2234f648085ef241d032e46587131a7a032c6b48ed90e22497c48086c326b53b663898d3d1196032c6b4801d0e1a4b2a6b4cedb002a1c446b44d3d8e2634f438880910b1e4a049074d3d8e263b1c69e8edb2c493b1e3868e2c9a7b277c4658353206a1c4c8a180211597127469e4a478c0e3dfc8258894804349c400c9361110a4db40108a472bba240c12b83dd14e211ec8a340438086593a389c713159539ae7358ac49c7f1a54345819d2b5138ee3a497529bdb2c643ef4d999e8a23d2683c2ed059d32f6bc88442992b0b0c41587f499270afc2204c7da3524caa5a1c8550ffe1d2459cc7d9163223da586c019002e14a257acbc906aa2f7a547cc1f181e2f4c5dd8ba12676310a519c5ef00c61a540bb8a8f2a2502ae05586f92ea23b648a18d032f2e28ccbd2455d8aba2e7a561cf0f2bb92aa61aa8a9f84ae3c522e9d1a90ba60dd40474a978eb61d740474a8f8eb61d740484a7f84ae591a533d04111f1293617e824a9483067c2674a2f8eb20b0c91e87f89237205c301807a919f312cb778bd288170d54205455d9736000c5cb44ed8f1e0bf43c54267a1ce2fa2124c24902ea428481f808c8493024c04a96d081f7090c1d540ab80ca1c34044d2812ea1019605597510e1e1c2c37380650492365c07d917d04ce44e4939967f2b1e2114b9d902511a600b4517855d0112125c02791412bbe14e42b390f90c4e16fc03790c884cf03ec1248d9701560194b498d032ef258a4af7805f2d22233c5df8ba7246e2f5207dc2491b2e02acba8870b0dce03ea124c06501565d44373866704ce39047f5914309da340c52695c723ea092483886ad2ac9092646797bb2f660924738850517ea3dd45d948cfa8262fca276c26722863fac72080ab24ee1ea469588cf07ae341a133c06501565d443878267234638ecb4992332286440c68192cd09da1a5c649937f05f2133c20397112e5513b647584712eae3c92133c0ab00ca5d443738e3f04ce430427642679c7e019405597510e1e1c2c1f890c10112564c13386098eb63dca032c0ab2ea21c3c38586e718b201946cb80fb227259fcb9d90251482566454790d70d5a246c86988cb158a1d1406796730a5a18246288c431f6e3d5a304d1392cfe1ab48178ab91ab2238446e9597089e113454b40fba17e5e543d783f107fa101cb4095ef00be013c42d902f174e2f54a8c8abb04ae14b465e406598b202ac03280fb1fd6450c6ae8608949b307462b973317f5182602f949b2dd62fca07dcc5900ca03ec05597510e1e1c2c373913924e659fcb9d860921ae293448d88cb14fe1d1456280cf151e1ab453388e111ba565c227844d152e31444088c42952f1ab481790e71fb22aec55f862f14723c3452b8ded0c925bfcb5485af191224c44ff91e904b6279c3d1886f200614d2547cc5717722f9c6209703250e557a48dc8c906da246caef4a7f868609c486b837b2cfe1b9c86988cb2bbe1d1453f86ad14ce238446e84450ffa0e9c1d280ed047a440c03984c50b1a0caca264a7f98ae2fec5a18be71882313c6069703250e40bc7ec8f8111f62aec40a825b138a3f049094a4d8c12019462c80ab2ea21c2c52688c912364da2304c06518b203ec05597510dce1824535d43717a51826b3f91390c121ab45338f532b2d299e5538ab11a2a) (ReplayFast.packedGroup 6 0x48069b4947ca3fb387c3d984f30f7604543dc8405009a427c079920f0a1e4da4b388233293a09d4ae2871529aa5c4c1d2448b8042122a75dc23306d611bcaa54e1f822a387c8fe8ebb0a7609d275dd1fd06863a0c11981110a7219642944e1f880a013407b80f3027a387cb3892010a7215aa70fc01f04664e3470f80170a763aea900d6710a1e52cc03983492401483ea5993c700e5480e58488e0a40347fc15184c5079609ba8ffc09701260d0c15184b1098947f6202804d213e15b42b581ef0b7a47dea59951100e5468e52e93c104462d046ac87491cf23a74ab8838308a6287c49a91d31c0545b610e973f0e8a1dca886c5e90bea1d02863c0b3031e31ea85bc62d185942963699214a06b27dc322502b8c7202aa804cbef285a2f127e5cbf9041a2f3a59ec65b0cc21c5438b80c9007e09d443f8b3c9e8b1d6491e8791048608eca2885b900e53af65f786eb17e13506a8694da8027008400995910c9a02aa586c04d0f665d3a0d9c1b303620eea388cc1f2dce310a37ec711183500866a080210dfa3bac5864d9f85f20bfc2654b2d84861e32586c0210dfa421c5968b0d03a6367a6b7c87f2b5d330666093ce9a83008437e8d411e8a35ba6b5c23f1995344e406880f126931ce21d8a7927a1316640b92b4965b421c19589008e1b07a475e4021804202ac3864acb965a2fb247fd63d11fd1c363868c591a2635046398acb0cb532be1ed92be98e70084922887d0b2635ac6398fcb02da476437294ed28992b2e61a80211836316462986ad1a822fe4565870d2a8632bc08f84ad1b862f3c22583571c4a2e74b1f80dd0a724afca8583d7079d32be565954317ca40d4657852d186a008460d8c5918a61ab48158851201140d66a08bf906ba2b2caa18d13186a008460d8c5918a61ab43868e250eb22e74b1f85392a2e2f3c22583db01ba4afa804cc4d1d0a30fa689cc350042306c62c8c531a82311c689945b0ae240246578c4ca013431c7da4d139ade008462c853b195e57fa62ccc591a821c346898f45a8ba2402689cacb0e1a344caa14f41894a2412798c17525953ca641d88b89da30da41d34e25822a197a6b7c70d15962c34689c90503a6073c0488d12961b0054586465da5da19749c2482390be208a6a0c70d250133ae741820904dd33660b2842298d703a4ada4a5985de0b3a519c24107fe0e92411c25d25051c466058505187d0f0e6098c6b185d0d16665833d847e01ca107c20f049508e641695b12eb9060626384cd292652cc17f81a108f105e61e18c1882e735bc60941478996051c263411ba696132a010cf45004102468528694811f0c8421d408d87e60134be9403d868a3362010c03d0dfa350401080c323250086519803d0dfa35040c092f720121aec63993d5011a0084b3b803d0dfa1aec6a081c50e790236049887f02f2023c3b08e24807b28cc0c0803d0a3e146c08d870d011a0db4078915319d608e419e809102e659d2048c015216e21f4048947e867b40d451942398472213a046c181007a046c2888a33011a00f408d870d067a008451987112a850cf651981810a22146c80487110a3e024c411887f011e59bc1b5884f05fe0bf419e83ab0c961a3a11cc2ff05fa3cc208dc70d14b228cc0c094390cbe046c11c801499d7208c7684a5994661c3452c87118e223f2a52cc021030200f428f84f314663d0452c8ceb189a30fc62988111e5129660108181007a1c342888a3314b208e400b4f29979e2fe461f8c532d12337a01ec03d27d63ca285ad37f28e93ca601e870d14660604af190d70a513a1640887471d0900f63868f29030200f4a1c959d0cbd3b463888ceb002900f6a7d870d0c9a3ca451986c50d8600f47e586271da13f2e04a8593241d00f651981810e224ec4675803c9e5308e45194ed18a6e0604329856f027e197a046d0d7011905e6049882302f138fe132940c9c4b01bc0368b1d109e1654b4a4c8b8f66529a519c18114661aec37e868b19163f2c30a873899173d94519c18100421c345198ed1188e313464584f30a3e146c61f917d1c7e1ffc62988531cda439434b8a5b1c4a1a2a645c0211466311c61a8c4d1da21c340c085410c72199c4298f29191630fc34b86c50ffe314c88685ff00f538feb6a86c50d1e1a2c85a8e3e9e5314dc44790d5191651fc361824309da1e4c3ad937f1e51322e34790a1191542e662490eb189d3b46519818100423b44279851f188e313461f87490ffe3d048ff95029da31c340c090b90c9a1b0ca3f8a330a6e13b43ae86c70eb63b448b69439259545b60618652a28f09bc14e5123847e0a7285cca330302150401086390cce193434b86c52b1e311c6268c3f179e314c5fc950308962abc53c885321d627ac2e6910ca14b17ac27592caa14354840e789089ed3101485c4a9784764e02519c70d030200847b4851f0c9a1a5ca3f86c51466311c6268c5317ca2004493874f10a62ab45578f0d14f257743ec8bb70ae21ecc34a84ed02ee51e2519c1810a3e3d741b784a5119628cc44290a1152d00f600c803c9ed31c340c08541004218e43338c47189a30d461f87490ffe402462988531ed22a2444a85ff221a1a5c3458571198629dc4e290a4a21b1d244938e6d155e29e47638cc2a193134c284928b13e9431e4008aaf14f243aa84ecc4f179a112c5fb4e3fae4e)) (q (ReplayFast.packedGroup 6 0x35f2270cd37099108164ec8a45155a107c20e867911c6081427085a505ba458aab5cc531b323152ab2c2ed06a15516b3295450d25557e1f491b0aaaf0c5c9b755558e06241aaa8c62d24b54586111800726820e3c0c79160961b0ffc586554d8e2e1c5400a4023a8fe008aaa5c0370072505c58d431791ea0c5c47c4d7b880a35eaaa4c99f121e0584b3e4eeb8c0e1a7403d4edbaece3b6c00a87071dd5550e24a88e488d338d46b286d508d223aa708c759105a239c3c585c31c21548e2568014aa3323ac36a9090aa2f171432654778a0a2e3a9a4c3eb074d4d0e32686510b8a220247fc46511d64d0c47f86c501554d0e23288e911d6171ca88836900364d0c8488073225e030ca3b534380da069c9a148ff88ca23a447585c72a220da49a482f31fee01cc47f81a704164d0aa89d10f2a3125a668a89ed12d154461b4846511d223ac67b8d6510860674b1e823b1ef9543676d8f611fb73f6c00a550b90224112a80c47511d1413e8278c14a9e7203446e41bf808a06faa76cdd510de176c3d25389891e4e241ea54e59a92017a904c82d0eb24822745ca371d16287a043c0871c6949c634c862d14f940761a787b92039021e64892708033216c04340179472465a00ac019002a005c87a4d3f8f6e34faa6dc6210acd529e2f8853b2f2d528e32985c30ca152760d486e2a93716f42e1873ea933307c3568c56a1ef0d9c87b54979bb2338c80684e8a90f036c321547d888a2bca9c9cca7272551e62e183ab2c7a192c36e53e78be615b2715c57910ce1f62178d37f03521d7c3c885c309ce0bc40394a838a3219549bf87908eab2d9c0108b828167356451b862d15e6237432082e9031e16bc498891900c225444fd8a8328f202cc07083851c561d5450f40b3801202cc9f35479946e18b432085af143a141427b881f1c56038405980b1143e1f34a5a4e2b946e19042d78e891c562432a3ac009016252d43d085d70afd51767c790d51f1a43d428c8f451ccd516e3268651159a4d8484c870f0cb550de7d68be8a83f56447b25413a33a01ea903d005240d503603686e0a7fb0abc20e510598ae1bac6154e6ba20a315a562cac5018239aa9f5c96502714f267e991cea763304c1e18640a20f441c5f350efa1de315a9d3cc231856201c612538b981a141462053858d4655029c0c0a902754db63818738a6c32b346ee809521314d6e62b970311e94d5e12b853110ba1e9299fcbdd0dd62f6a995d2d521314c3634b864c99270dd464952f7ad0e01ca878d779119a234487887b108020fd4965d2b525962b36566865ea5974b2c96ac09503aa546a965d0990242194400e86d70a494ad632994fb01820074772c65f2d821982555caab1dca50ea948c81327f949ce0558c2ca4e323ac41a8fe0891b2fa412b83d906aa2e0c5a388dd00f62ab4788848d15cf2b9c5f4524b848601ca922c7af188608a46c250899886312c3ac8cf726ae44fc8448d36a46714bc2988c66a44315ac2b785e50c4e16fc937520386aa296c5328c77124a26fca0b8287024e0e4a900c69f2f0942ce6198d7f18713aee5848c2b186e1a6460e4e3591d2239c2338fe08eab3b5c3aa881e9c5703941ac881f1c3f1d5c50f4cebaed25bf22cdc2a305420d241254529919213c213acdbf208904f6202804d19d60a8a088c111080a01340a78f6901d207a409e859b04ea198c29c85288b3704f40888e18827b04f4026859b221e1ecc3dc87bb0e2a5712315cc230c1f000c613459b82223da40f4804d080a053c07482752c9a044433042758466527400b413d82223da40f4804d080a053c07480f71c6a38ac2378ebb21ea09d429c813d00e608f41a48e830c561eec859848b0b361c6213ac27502220134202814f01d203dc71a8ebb2c9909d60888662827b143c2b585670f72183cbb685bf11d90446a7a81111c6a04f475d803f0a72196c70f87bb091653d471a813d02223aec01f85390b3611bc08a8117009a42cc13a8719068652ba859c0970bce09bc2b38b5d0a1e01ca2cdc46f1bb2196c474870309d3171c36e413d827a166c08a81111c3e1eec2458e3502f6045c202804d240242cc1a1832705362d741198073007e143c2c5853909d213c2859c275095e14ec22c836908820b0c1658073007e143c8595201893a09d48fec53b23ed166e09e8e1f0f761ecca7a811502221ee4202804d108a166c01f92010466525ca4e82752b8a47de38a865a8b3738d408b94f51c3e1eec24587b3009a007c29c84e90b36159c28794b300e608f45ae955504dd38d620280f30b6b07bc84f459bab8213c42da85e30b3513a629c81151c3e1eec245804d119213a481685670bce09d4258849d16ba1c6430d94b6827b387c3dd87b329ea0454088848b0f72101402691fd2402007c29c85670bf247dc03780710c36183c2da817b04ea13c41a1875f205a31bcac782d30dce04f484f84c5088a0e8c14d824d18a6480c5568c879e1a0a366268c87188d04f6464874503b604f4a8a83a7043a0a34222832d10a238d452e8d590ee2480c6204e3594a22a2444a8e350e5630ca8fbc4052442427c0f791f6a4431014079813d241d48069b4803f0466527413a853b0ace183ca5983a4a3fb045408b8111080a01348fe813d03de480413a91f70a1e00fc119949ca403025c900801f0a1e09bc909cb5d00e5) (q (ReplayFast.packedGroup 6 0x248a75ad2cd1482256441088cd0f6a1edc3a38d5b17fe2eac5c88bc31dea375c1ef8045124529064ac88cd0f6a36a49658c1492b3208446687b50f6e36a431c8d3b1a062564520937b23664b348be975913e2270c5348d332732450c54788d107ae3ad4b1996ae9d6b18e4ba7848119362ea45d18e539ca62e1a520d143148132a6b8e8bc0948332a44ac8d030c72208446687b50f6e5d3c52092cd06aa3f7c8289303178129066d488cd0f6e1ed4410895919521d1c69d8639151e340c75a9377143e290453486970d3244fcaad4ca992b2340c6544a419b5223343da882112b218e46818eb513e25be469983c3148232a24acc8cd0f6e36a44ac4b278da634da520c6390a0a51dc6009197178120868a188210c5a340c46687b51d6a356c69d87b71b524ddc47f965e9043233475a8d5b1b525dc43db88211dea25661fe846f148223a2410cd5b119a1edc75a8d031bae2f6457287b52ee636a4bb8976722865d8c1ee8045050e264c52e882112b2338cba148219d6a356c6088b2716c623343db97671b525dc411483df0f6a5dcc46288c1111a236452e8da11de21dcc1c783930a06256417480d920a22fb446288c1104224d48e982512389571eae38c10aee730043168bfeaee3308c3168c14aecf2eb43168baaaec72e443168b92aea7590460f5751898207a48ded695117532a66d48bc915ea2f7c6548d3b188532a66d488cd0f6e2ec41ec825719520ee423d848111ca2fca654cda9119a1edc5d8825707b232a46178eb51846270c4e38a37194e3f3c61d91bd22a6465c60a4ca9a6f646cc5f98c3b0902446c6548eb29d6b3ad4055574f977a2e945ec8b8b26762f5a9bbd74d17b53fd69bb8ff4acbf30b46118c01175a2e4c5f78c112cbe2f6aba6cc2318022eb45e28b931a363042ba1cbc50c5a2f0ab9dc0950126222a066c0cd21e95cce3848904ae5b127c265572b9e022eb208ccbfd06ae2f4a01fc119007d3a467488bd2ae3730e4b8d8c1ea16f42dc60f5729887a46a4ad455eb890257aa50cc4bd2e3d175e2eb82b3134a286404286f523553b0e7618a8aa80b51a403781a328095c4e2e382fd2126211c4265711af025b9ab7ec3472deb127426656f39766201c5d854239fc211c4a11552f868e54bab77cefd14b628d466b96eb871a1912b73c7091c595b6e0f983fb08de35142679463069a37147f09668a8ef51dc5c84f458d9e23ba11cc82d0eb22c5411c8f44adab11dc036882d1f362c54b1e836d86d60db27d8c3ff1f6139ae2128e6b0cfd5b461ee8a9ea0e31ca48388724acd311bc47744e991d613a44744fdd88ee59a26c6c46f227e338c84888351b1920ce7b08f771fba0052178c83305e15b3e7878f1cad87544c32d5383a70619ea664c01f0eba3322b60c6eb1e59433e3c5851700e5347e3d88d1e948311bc6e2883f115e2904867519991ce466447454d78eba0912060d4d7003a0304b619672a8f33f844734f45a8f223b2007d511105a4dd467b800f03523d12076c0ed21e95ae64218b2c8e131c1c384436d86d20db4a2884e721e95aa63ac8825231d4b0e0cf831d8992133c18e83509b1b069c1fe8d8d219d0bc63ac882d19ee239c0d4807305f60bc496148339066239cb53ccb90b864822b51cf4d11e91c2638480148c531b6c2e48629012e17a44e487f6a7934f245294e6b93e6276a2e9c5d32352085ca0e448d987239ac607860709190dde3ac91bf1bea46dc1bb851921e95a5643a8877002948ae91588dcad272174b9688949e030f647805691921e13f46444f0186aa3bc47808c9aad130da4220568788963f5274bc35d1d2d5a163fa85ef0ff1529e1b490bd08b20ff48b583a7087656bc220848f092200540618199123a05eca538660ad07075c00a551987da35e21d0d38f0742528a56dc4a115b54ddea4886d726ed080e34c8c2c81771d1c27f850700563c343168db710b636f44f796ff11ea080c55c8abd143a29d47cc87a10cf24ac405d85d51226268450a857f0ffe35d46628e65199d42969ba90a52a3109d632087fd04e959de6048c0d00063012b3aca350c8559be6048fe3187959a680688e8accb1d3cb32401197c631141aa8010accb0d548b25663a9265e72b2bc6eb1e85593636380aaa977117c7ef905111ca20cca5d564ba9a2194473380ef81de43d29eac3552e513f963788fe499434f5465090f4ac8f307c6098c1102f20e7ab1fd3d9276d5896a5f84ccac2b4df40fa4af78c5a2bbc32093ed01b6034c57b526585964992b08c69d245641128e0c7512381582624f849d0029322e28f8c8aabdb14442b254d1a8ae5342af1c78d0f16090c2908072abbf03e43688650ab9f17044245027a04e3142ae3c6eb1825570660186eb181d56c66218c2f0dd6308a760caef0d463b02ad7c493087556a62498014ab3b2f6c34c8bdc9faf075c7eb542183da508426452f787f24424a5992f6ab33171432a559382d21a4aac5d4930926132a6c5c1f31ed1346e06e822907b20d547908d1b1b1542268a18be91742422460f88cd1b2e3fac6ae88d10f52303c5dd8bd3256a0f5c621804504ae13cc11485faa1132fa41ae8c390c720194616862d0d3242245e98d971a56303cb8e8c42a1131a64316835d07b645949388cd10e8e1d3c10e908918ad425660d86a31851402684a86649afb563cafc90090d3a) (ReplayFast.packedGroup 6 0x1cf2550c32f06a2025c31287432bde5a0495d80fe915b3aec02f979117e1174e2e987af0ec5174ea86882d00ca1e1491e817f105e20943fe8f0f115a57bcb6e8aa1155e2a9c7cc8d15205e4cfc0e088f30ba6120481392b715ba2c7c90e8bf0915b2094417923d1e1e11eca86878500ca05fc41687fd0eb2524c81c88ac9e1f1b44597c1f1234d22b64568c4f18ae30acb818c0d165e30da456c40f091a22b45e68bc5248e2f045e38b2f8dd65a8c75c48ad915a2ebc5da9287175122b6597914317c6309c61982570c9e41144568aad2f7253ea597d29918422cbc5768b6b17ba300c42d848709124b0c35393051912319468e8f0f26ad4c1619a845125754b0e24388dd00f63d0c557860316f23e6495b8c88a5334a1c600885b264d4a1e9438697115a399c87a52878c0e237403d8ab111e64eca246cc5117a612345dd4a9f86aa0f6454f5111a222196a942c2c9065941f6aa69789002938263d78d089413047c89d4795955a1e54504421b8476086a63ece09205d1e1641794b307fa20c491e882519e61ec43c292c30759223e5d78bb517523cb42e9cbaf0dd62eb2093c257024d156e5ca86eb1725049e788899507ba0a1c09383bc81ff315c5fd8bb9173e4a1c5f3835d2e065b42032c8310042174c07f8c7d111e156c032488f98fa1d647b987fd104a48f42e980ff18fa5f540108c4d18aa2fe461a8be510b631b455c8abd1ab23e647558c1b111e147c75c8c0a9f1f526461c455b8eb2008c7c7855aa0e71ab473f420d97fa307c5d08bbb17a60f7c06e820c98fb008441280ff0ba631f46288c4d17ee2f346bfd0c119f931f6010882d104a03fc2e98831247a31f4a9580ab1836314c62a8bf9186a568c5e7885b0d5a112c6cc94031cba1014373847b17ca220c8d892992a0e084c87a4c7d98fa0084416882501fe174c41887fd0156306c6298c5517f230d4ad18bcf173a216c35680dd08963664a018e5d1f961b9c23d8be507ae4a642c04c7d906251fc63e95e1250931f641885d3004651fc91e809724de14fca9e945b239259ca2add0d521e903fe4189319247a5adc37c80ff0d1e16540b6c16d21e9067e9c680ed074d03fe07f88312632174c91e88250df21a3c0cb819f0df21a3c01090d50cbe2474839865b0e76156ca6784052b45067e3ac93048047165428c802281ff20c498c80ff0036592c05540ffa47a03fc05580f9232503fe91e80ab20fa464c91e819f10624c64b58882f104a03fc93794ea8ba7174cbe880aa8ba731f46bf86ff0df648f40b78831263200543498595105e524c2e94d7f904a31f437387fd2faa5f446268c3518363aac5538d15004235fc62a57d1a47a05bc41897d0afab20b462957d1a8fe1a4c2ca8d43a83a37d263ed23d02de20bc63e949324c931f691e816f1a865074418882d19425f4487a937f034e31f2be8cca10b261a540ce817700e6160c87a541d86ea5072be7c1f30e755f2e247845f1fbe5f0c47457c9879a0c6cb7357c38b8e132426381a305f201cabdec8c907a2085499e57bb86aa5c72bdccf11282e595e0828accac3b0414a0b552b81ea54f2a76c0f72c394c9e34e96569dbf1b842dc85c70fe63b7c965515b86aa1d1c1ec915aa48b095c4c989c314d22ae41418f672e2a53b4ac351ed84ae0f6499349a782be269a63dc67b0cf2060c26a8c7aa35f0d548f65187892a13226e9cdd3071d42e64fa89fb133a24f44868061199e1bb431a918c9dbb1eec6288a6b248a2eea763ca4d0f812206a3f864d0ca254ac28d8880949b02ac02188451a4a1eec016802100863d94b3f958f149a193434b88dd155a2abc5538f0d1f3234547638c4b18a23b746074ec7ab1e0f1c8d78ed525122df2526c021008659fcac7917d1882010c0108c570c72199c7638c4f230e31246bf8e9515762ae455e8f0d14ea3e64b498a4c9d8f010c627802118ae461c62486390cce1b9c6d1865b0a5a36f47e48a691e1a29d45458a4da17222543038ec68497293412580712e815ece26784c703924d2abd8cc4b17a63144621900b1775010e02180aaaf5b3f7c82884950b8e598abd5c44123520b3a9bcd48f1fee210c9bc57a397464c045e5579f864e09b2bcecc5118ae303c55a8c42af231c6c02f95ef2d022facb608beeaf1b4a6c6d6578594722bba53ec35514f95dd661c8c1f185a2e84a878be8aeb32ebc99d8c2eaea712042ba54779cfe1904a3b8b96a2f34b349fa805f22f24afaba1c09503da1c14a3456afaa7612fca4e94ea8abb15745d04ff59fea30c2b52c8011dd5551e5ee8baf1862551c619566597363bbc5cc563390fa21fc00a550f86aa49c29e9cb93182230045e28bdb27a62eb27facff5182d080e1018c1ea93f30cc6188bc7175e551c5ee548dad4a2e629bbcc191756305c9808bd8a6074304178ce4f001f003c17852cb8cb619840ea90db0e3217b43f951c597d2307c6168ba1216e312c5e986992cc928f651e91969feb2e64612919717953ad65f78bed171a465c5df4887aa1e221a69dc579291932164108c8511a12086681882094830d5c4f84923849a3cca410d1431246527c410495989023a5a410c92311fe256441088cd0f6e36a460a8bab17b22e445f68dd70e8e0f7474b8d3b2ea5248e4ac8821119a1ed43db8a411d6a3fd45ff8bab17b22e445e18ef51bae1d1c1ef804506aa))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x48c691891431a794f2e24b849900294ece1b39648a733537c1b952319a7a48c46819106a4935f045e45231a4622ee41ee8b9ea4635bcc1ee8fc59732201c5cb4e69a966132426381f11b1f0d340394d7b8e12241a5fbcbf7039a006a5fbc0c7039a05ea5fac1ed2e591dde498929104561dda569cdd510de2b4a5f8c66d17f12fbe111877297db21bc6874beb83e635ea5eac2b7040d2efe3168e68974f363c7834b8da1ae03c256ec20904891bde64d88c31e3919b633692cf0cda1bdc6d48bf68def2fac56e8bed01562fbc316866d1aba43048a18bbf1a062e9c5c683df01ba2f54966804504ae2b1c5649301043a04145fa95350cc2197c24686f70f212b766818adc96eb04745664b1f8a3e5db43138dcb0f2601c4a6b4add9aba19b49678add17e23f145d38bd524622fdc5df9143171a0f6412b8beb0c0e4ad42798acd239e0414b858a0495bb3f145d38bd524622fdc5df924917fa450c5c6885b07b24b3412b866d15ba2d6c58f92cf17d6011446692b52e86507c28c8acd02422fbc08280ad282e373c4e189c71e22087c8e08997194e2aec4878f1505121e94817932316e949268a1866d259e3f145d38bd5177e0f649188bf704ae4ad4566950d020a2fd4af99416a46336a43364fc5880e3d2c3364e05a1ee56d49c68bf38eb603c2336c9df17e62e9c702866d22862e349248bf727322fac7e28d5d17f62efc918915317ea340c7bf8bd504ae43529ccce05249215049adc7c1119949268a18b8d17e62e9c4108bfb2a1a340c6ae8bf517aa2efc918880704ae4354778503589e64ad2702cd031c0a3fac5d38bd504ae19b45f99035020a19842968db914d2456c6ae8bbea06b38145ea8257119a1ed45f58271228635744688b8d259a48c41eb80451b9d3816acb8bfb1c0a010c5f74e05ab2e2fec7028bf1190a19b2702cbfd2b2e2fec5fb885b17e619b437588f515762af47868f9922a62fd43ff8eb917d6340cbbc93988cdb19b46818bd48cdb02ac5f78e0517fa450c5f98bed171a35741d7862d0e8e2d6c58f8bbf259a492406e89ef1dfa231c35186a5157628d44da8bfb27aa208481a902f020e19b405f5249977e3ad696691649c0b381475a8bfb1f8b357468197791b2e492275ace0501564b24a868bf517e220845fb8bf3292e2efc8a18eb5147632747bf9779174d38160558bef17da2fcc5f58e0517ee3f1434c92c917e13f165f6862d1c8a1ffca868bf49c0b2fcc0558bef17da20845fd86a317d614143168e450c821ff44038a3517ea27b470288730dce240c33c85711f8a4d6a9c4d73f2f251e66461879907794a1e111928701c94e160f983ef09994e069b483aa82c718b433d867928ea058c040857ea6b71c5438b944ea633126c1f684c6a60b0d3c31087b9203a22fc4138837107e371472592c59e4e07c42fa921109960cac00a52c3a3c21ca294cc6f1279502ce51b80b315dd4a361ad80d707254a1e46088c512412da65b487710ede088cb485247a47a578a90ec1bb0382580a901d4570c994776a1691d7a3ae59728d3c35d1226243c4a0953927f945e640088551dd5452e875866b11b9150e2a18640a1eb4e0432150dd986e181c6274c7b804e31ea59ec021167943561ee9202a18f1d1cb4950a1804e431a813c1012ccd07460e890a0884f20842134ec79d8e122a715c74f1c5538761d7938886e30dc470e421b86d6086a635d6631fbd2b6e1b78ada86e70d9caaf410186e20402078c0f121e905ae0b590f482e305c487a411d823a43d2073c0e721e903ae07590f481d303a487a417782ee43d2062c0c521e9032606490f48187030c87a410186e643d2056c0ad21e9007600e810082f700740bd417d803a05f200dc01b02f5048600d8120970359945ca4883aece5dcc8e79762895b0d9c63584ad079e220c5c08f72895b12b42584c6b812e31ac03383672efe370a7a6cbad0d462eaa75ed3d915e531ae1b3955f022e2d4425684ab298a43541348c6b21e9385611a829b053a1ecc0284c7d8c2a14ec2b24aa19e9a3ae254fcf772dcd29fe07a86d11c29174e2e98c2c8ab7156c5d048ada20a4d6a447d0c1091906865e2807d17dd065e0d0819724c91e168a18b9a8ba7309c4568c208ab72e3c5ca855b23b9123668180ffa59e03fa0f3ca7f175903fe07f950d105a01943c2923d105e20943fe81e71e1e12342e98bd3185a2eec5f48c1f0d460d541ec88dd258a326a2e9c48d1e1e174c5e29247270a2f0a2e9c48d1e1e174c42d9143176a2f8c60c8c270c9e0d5494693b68ba7550434b8b2e83cf03fca86882d0f0a20940f3848d98ae2f445f38bb92e062a7a0f3d50d105a209407f80650f0a1ff402f81e70ba6223c47c8abb15722af47888d591f322a845e38bdd091a2eba550d045184e22b686e8c00911f019491e8b450f060ddc75e45d39d76223caa088dd248e2ab45538f111a2a23e499f848d86aa452a0f3c48d18ad03fe4669143259e174c23d950d0f0a0194418923d105e20b441287fd0f0603fca4981e703e2132c1a8831926be2cba0f3d493115a132c0cb81e7087a575ca0e82c90fd2005429e8528915b0d4418c8097012610ec38c85e79cb6197a07fc47b0bce22b40f884cb06a2025c31294050e861b9c34b80ff18fa08322f3c445293a068455084cd07ae179c75d917901fd179eb5787430bce) (ReplayFast.packedGroup 6 0x4d440fa48cf8c7249cca9e90b7119a233c6ae8d0311a22f4c5f4840706aa5ec2467c7b11aba340c46755458e9e3c74952527398963144400863911ba1a8c939553d8042010c62b43f787ee234aa58c0f1074d38863288e210ca516ce06e8ece89eb13d42d954598e9e496a6d8c3c710a236c44818901093a553284ec6992cdd409e7fb937f05f25eca7e3c77b0ca536c6a588c508fdf1fbc672cadb0d8610823f7c7ef0d2e1b14a3f8fc72392450c08e90270cbe17c43878ce50a7e4e746d84fc7989e008462890d30b2a50ec1b38851213a366437394590cbd1fbe8a18fc721a616543f795452a793f1e0108c510c9a32849ce95e72d3532868e48b7495b70dbc8698fbf239232840bb8adb0d26497c00a95b71f8d555e5f18a0d17c14f2632d86610e0a594a9a4c44b08154bc67838a5314a228e47e98d59143a238446e892705d24bc200cc60700314bc6222802b0cf619e40c284d526922d8c97853498c0e465c57780cf26922d4c5d18061008a286c2a885d50afd47be8f78b9102f22eac9e49646a3df18b43208a35147628dc51c8d1514162944556855b11c223741749557177647bc6285557a5321bac7838b3b15f2555a666cccd0afd592e2229348970b21545c25627822e376c72f8b6d0e0200527b1cd591ec5588e3d792b499df4e041218cef0ca60e9c28c9368a7030ea49c083acabdf225444f82df0616415a591c0e3000e2c8a58fc51f0f5e15bc2b585e5163d57b62bf8678a9f70874686534986ce4d22541c75b15054e064648a8326d135de6bb84759fee11d4a7d4d779aee359407c84770caa1e2428c93809aef57bcaf68d7717e71d745f955ef8caa57b62909726a9f71b647fb8d65048653ec1d595cb91924da4abdc5190f2153ee7fb82430db2359432587912b962fca8f3c69d23cd535e3c787930eba1d6c423883b08ba05acbd55479984e1e148cb8bcca8eb450ca3c865b0cc21c14a7d94752132535aa7dd6271199537e79e83bf2ce551e646888cd244a588c8a193611aba51de8a192b4a8eb196c33087051da74264b2985250ca5127e3818edb093e23446d48901120a3b4c25c910ca83f217cbad540580e6515c39c85bd0c994ff64e289ef2de20d545f053e788e251e29d3c32b2af5127e24f9086a67707b400a4d3591c619bc3ec449f9a6a1274384849f002a233446884072c5e18543e04d35893a127c00a87090c324b1a520c7470a0a34d4520464f8c9e2e241ee8bbca4932e8c5d68bab19a22e1a918cc0117822ffc6688b8ea42f309460b8b9917962ecc1ef8cd095ef1a8c57b51d797260374608514fa3ae3d4a883caad157641e449950ef891e5e3a865c0b317be2f848658feb1749432e86590ef2dbe2fa2877ce131aba234433692cd177a0f5cb4350cb8e9241f652e8d590ede2374279930c9ffb4f9c4454ffbaa9a50e471280149ff305543d04ff1adca36527e2c5392bd93c1638094389bb71c146ed4e218b864ee218ac7a3062a1e72709cffd1ff641f264bc3f707d64ad2403c8d31bbe0fdc95a40b3900e4ff464b924911b234f405990cb22fa384ca6f87fd1fd6340cb799231220e095c1aa88cd22863f1495a8045005a2b349d38105282e373c4e182291b42287c8e08b3316de41d431a806a992f23646ae8d3c900f236469e8d97219502ce46c8d3d1aba23640598f0521dd02ce924940511b234f405593a70c5a1a8c403917d21961ff44788e21283e3fe4b7980b30f6a4ff47f88c3b28ea3b5464b94768167236469e80ab274e501440390cb22fa384c44687fd229e214443288b5166e2dcc2fc86a3073e294c5288a39232e02ca8a7c62d0d4623d46cc8abb147227bc1c28aee9ff323c43db8407069e57bc9d188bf03b621442fc8db29c43492446c8d3d21963fe47f58e209ff3236469e914f280a02ac9d386a321965ddc7fc93fc9c435bcc46c8d3d229e501405593a70c5a432c3fe8fc5009e4cec9fe87b50c42388490b88b5221e222a403d0cb11b234f43738f0521de201ca0280ab274e1bac351862d283e453c90b8d5d27fa49247f58ff92de64cec7e2480791b23c1487790cb1a7a2234b25941f229e340c403881d220e3fac59b96f3246253ec1aa822922b64912b25c8d91a7a3c1487790cb0ffa1bac9d391431b2e233401696499aba4ad2782cfdb21950236026808d1e0a07a472f910f002957be1a793a322b20cac266559783b61caaa19c34f0c4250ca83fc6a920fd55e627d9456aabf515c8c846898c321a22a7dcd5d24913fe62829777081218b4a1390cd0ae6033c3238a3b193a37f4abc4fdb9ff23fec7ed54eb86aa35b420548ab83da22ac30f958aa9bf206c4068c3aa2b322dc853888aa29f23648be94751f8a4564a0280ab274e5dc46ae924901ba453c57a8efd146a2bba8a7d14f22b3357446c94df21de51d48658feb2de648c4681910718762bd412b8d97256a2b347e7810522b1537e8658d0328ea35746cb88cd0e06196c95a93612446535e3668650a29f501446c80ab274e1a8cbb894751f8a432c1f8915f27fa35747f5924924625bcc06e8cd1008a190c3368a3f1af225948a754c5808a43d2a3ac8d91a7a1024a3a549d8d4602caa4cc7c90cf151d646c88d11a79516e1a694569c3f0d7c70f544f8b7e188a156c2ad1d25507e61788071861501660b880718294ff660388071809)) (q (ReplayFast.packedGroup 6 0x32746168aaf285a19b4672955c82332eec6ae8bd324862eec10680ff188635745e98ba118ae20842a98c51015642dc60f88910406046424794ba8407310c6ae8c1f015642dc1068c390406450c74848918e8e08a45f48c9706aa095c49091af13220a0c53488911e392e8661c80ab185a08a45168c5122be5ddc1eb83f12ee928b6516950a963b50744654ac78b7e159a516ca2d1559266e34b86c300f6214458e4911860e206c40e89108e2303dc677454f82822b3207fd143181e083461c8bbb1742153c60f80ff1042010c6288553185a080c007860718861c447f186299a46473a07fc54f13360dec106862917d20d54b8d8ba117760f7461c80ab01fe5dd410e96a9238903fe2a7899b06f608343148be906aa5c6c7c78c571872303c5d080ab185a47bc27980fe933718a42a78c1f041a2f4c05590b713360ff46078d2b188642243a3866d08b241ba4cdc54f17a602ac85b8c2d0c522fa41068f8f18ae307c61c8c0f1742154c8f7979d0eb213cc7c6866d06ba03fe2a98759177631445f483dd008a083461c80ff04ae1e444cd821d0a5a0a1c6e78999020a295ca2f86648c53153c1068f8f18ae307c61c8c0f17422eec1f88ac709e61c44282850124ee31442a987591da62f4c1b380ab00ce30b485b92f111a63efc3738fbd014e3e7499e865b2c2a0474595853d0c5200549e594b328020c6c2624ed398ae2e841bd83df01ba3efc3368119174f112c95f4099af8e0262563c54f041a3e3c62b8c1f1776303c5d08045158e25747698ba717a53b4e1f883df01ba04dc3248105147235e45568f530cd92e9e1f8854f041a3e3c62b8c1f1872303c0558c2d216e47bc32092771476310c0538c9d29f52b1e51b8d590c92033c06e8ac717a5153e681854e951f3d4c5e9454f9742303c5dd8be907ba2a3c5d3852d04ae153c3298b45256a2fcc4cd87a92f6d266e5dd8045041a30e462885530c0e12342a88791141e08744cd454f974e3bfc54785210a322e9c2968bbb1da64e5c34b851909e6303c5d080450aa6350c981854f0cda315c5038d591ea62f4c1fe8cee974f2a3c1068c39181e2e845dd865b0cc21b9c0ea90990ca2194c34b84f31eae31443038ba7239d3d5e330865b03aa426432985212ca63b4e59088cc951f3b4c547865b0cc2075484c94a29dff4d843284ed3951e312e32d866103aa3b4a547c52d1776310c5f48d5d17a63d5c2fdd15b14d108366ae8bbb17a608346288a8f119a1ea462182291896303c46883d722862e8495a804509e617ec12b92a4951f35745e980ab216e08346288c4b177636a46218711151e08a43a38d0d14b6459c64bceff17d12b1eb2588e085e303ac328420d841a310c563888d0aa60bc462b8c4b1776450c46883d7192e2fa412b8d5d2e862f4c95a83550a322b346a18105213219b41de865108963d8c4e14c9791a2325c28c8ca0958f340c1068c43015630b446883d7111a154c2468c4b181e307c8a18ba1177601141788c570eb22fa412b8d5d17a60d5406e8cd1158e2b24336821d020a350c88a8790a0273bdc534420d911a154c10691b318ad0836408901320c6450c6ae820ca0c7312c446876528e9404e3b2840f189622343e08cf31a12588276ec1ed2b15312e6258d5d17a538260e7801a87430da43b083a101e20eaa625cc4b0f6a154c8d98d0317d231449678c431776315c9358edc989733cc6848bd31896103c7048d971dbb315c1bd92cf2c41382641080870aa5312e6258c57104246cc2a94c4b8cda2fa45dd92cf188649ac2b9cd9718a1158e8c4840903e61334264953b05ee01cc0d481a50e8615cc2b190cc960b1fd43fc85ef0b2d2b9e0018bb08aa731446258553155a27146ae8bd315ce303cbbc8bbb1efe4b3c6214ae795ce2eec6288553155a3c3462595dd25492b9e8608b050aa62ab44e28c4b18a2310c9908ae6960b35748098e091896154c55689c51dba36c4786947521822c1276ecc57119a4b3c76e501398ae35742a98aad015630b460f8bd31472450c8098ba09c13312c6288c570aa62abc7cc8c391c123e446074e099c125de45dd4e099aba2f4c6258c510aa62ab478689c51efe310c6288e092bba2fa2667d795217d2c16aa28bba919f0874403d0bd0cd9154e6ae88070aa6315c6258c4318a22f4c6818be922862e841ed88d1080e2eeca5596208aa7233c60f8c850aa5201e4678c1f189631446ae8bd31a062fa496788cd06aa1ec45dd95dd04ae0f645389143256a3f348318acc8aa7233c60f8c3915ce450c5d08ccf217e2c148608c0f18a22eec30380451b62312c62b88011d722a2c7e9855309e63c3460f88070e9e3c74b188be8900f36c46078c4b18a2315c4008eb915163c343a78f1d100e2fa2582c8cf183e2b9c8a18ccf217e303c3b28ba11896314462b880118722e0c5828db117a62bac84088dd0d6201844fd935121822eea9a8c607008a3ae4b359082a17f42fc1fe8407009e2c7a667cc4b18a2233c5738c57100230e460f8b83160a36c4621950b1cf230b434b86b30d6229345dd864d09e6438452d8a5d197e2a246618cc5256e50a444a8571127201842ff89a5143615f40058ccf081e59ea573d143183e314462590f1177635745d08bd307be307c4668d0317d257745348a7122b63f346218ae7259e595cb11527387fa11bc26384cf0392) (ReplayFast.packedGroup 6 0x4644b7e87089edb2a549b1434b8eae203c1a54f4d898e54ec0c04f2990f65cca633cb3f15fa319a670ca7513ae2cfc57e8c2917ca470c0af816122c6469c4068e2a98a3241cb0486890c320d3425d94570e7d30b63d693a2934f022457e8b3f1556275cb2e958d055e05744d34c1f8f5a0d3c1f682a48697275c8e187cf069515ce33891d303f659e22b1c60721050d2e8b18422856b00840448d590896444c4704089856a158c6ac942d01660d2c24f89d70ae6112c4708697011233844088c2f255a308a607c2e729ba01a2044cd9710e6240c23d965d054e022432642b58ac60ad46ac8c4301da50b44088feb18a115ce1a582b51ab2112c2b98c2d15e6307a2b9c34b1ab2236424f8c0e8697158c15a802118860d2c6ac840f01561934a16967b102215cc96e4d058a425d02670cc33255a309a33acc9b04ae58e22b1cda108960d5c15a90c101da23441eb8391019e127c0108d5911b2238434b86511d750ad615a88d1080e01f215ac2b50ac62aac4eb8da108960d5c1bd8d031fd6450c74c8ce10722033c8c98f29162236a461191c11666360c80784812cba36846818feb22863a641c880b10306087c067821d1a0a356403589130b3a1a9c4d088e30ffa203413b830d06220ee47888abb11fa19d450f8745231e340c8a188cd1b2e48946254f299b42112c1ab8e99072233846828aab13ae35645d28b8716262eb4807848101a24704b2e82d903f6458c48686a71312238c40d822e9d330dec3278ba507b62e1a15ac2b51aff3fac67e47ef87b63db215ac5631556275c6d08d59089650b447085b1056a1d94b4583b51d3a5724619878515f234443598c27127224643f789a512da2f8c807848107b659746708cf104ee35ae03f8164856b0ad46bf8c2e856b35fc15a4ca18eb2385a15acd59089623c447086b31a221a5ca1687fd0ac62aac4eb8c2315e230f4ae4970120d62bac97a842f19fa259c4ce82b5273a328432642b58896103c5ef969d201e120455d92a12cba3c44a05825b04ba0ad22b1c0ab0ac52bfe5c88aff07be2eaa57fc44b06ae0e44670837b1622474477a45639b42112c1ab856315fe3044611914317264d247398bdb1d322eb2607cebb1ea52bfe2b1837b081e2bfc60a8da911e22ff6860962895ff35642258af28ac7112c1ab80030e8e287c2b18c11184e2bfc7f5976695ff368452e82290c7e0e522b1cd590c5a30647a9862d13ae368422588d906ae0dec2078ebb0ce2107c7f5847b1dea3d342b18f5b07be2e42555cb7b1b422bfc5558ce11fd62d3c1148da916dd2bfe5bd8d0316ae2ddc5bd8da11ab2112ca16906b0ffa20445b98b6f0eb22bfc670821d0f1a5e4c3d88b6700fa34445c1849f16d52bfe1ec83db169e50bc5a54aaba2863fac5a583df169d2a3e4d0967c93371ff4a1640698ed201a226cc4d709b116b62d785ad11c516a602291cf160e16ac2d488e28e270d1c0f9944b099a4dfca73442180e201b437143f786ce2d4457f91b086970d2c01080ed0842293405583f70d8a31446218c5710221c4c4e28cdf09e63c343a3947f15563b4c3b086bb1872349486191bf181e14dc303868313351c4e010834b1886108462880ed01560fdc38986c518ae204435d8c3928fe293434b8a8b155a2a3c16190c3237e303c75c88512876022476943f7804203b434b834b07ee1084055947f0d861aec2038c4318a21d1c61c8a4d1a4a409460797971896181c373870b24461c9429f8a531e1a2aaa5e9d47f225a4654311c91d0cbd154e2888f3d0ca510860108feb01d90fde01080ed273e008407683f5069629341fb80ab28fe47242a98bd318a21eec60786bb1872181c3628c570d861a5c2108bfd0a6e1b9c9574553847a0d9c1d490d301e10fde055834b004203b462883f518861a5c362947f07ee4e7462b805106920a943a3821d14bd0d2e010834b21123a64076434b86960084245906f01d90d2e0108d6b0eba1d6484480ed2c9a02ac2a9884728fe1b0c35d942f047e0d2c7f6851f00a20a7c13780970652188c7944d6b9ad600847de90890156154ca3f8065047e5e4a844c02118a93ef60108fbc9ad7008462a802101da02aca3f86c71ad541be3d8848aa0c7192c6774fbd81da31527cec5ff0dd21c927c7c4492cf93d8e1b3957e958f316c3268653168a013c07880730a722b1a7abcd5927dd176e29a85d50bb619e22d3c5a711cd3bfe0d481a52b2616540664ed381d6194a547ca8f17f939ee9e58e7a960b007c3b08b049d230bec0d280729c2f04044654c639036318cb7b4e07800630aa691d67f2b62348c00191049b1b11bc6c68fdd09d1348e61386eb1865333ea3c8c32992f2ee46278bd12f3231225ddd2cd2db12e8670393b69123385c47b420d924e30c208cc61b0a3a15ba07fc7592eba20b4b9f878b26b21474289809713922c12076c0ff02321ebc44885531c22046407f87af1122154c3ac8ba10f1a1e2c289851d041a333c0768aa301562c12076c0ff023222441068ccf0156083407f81191122154c6678c1f0eb21ebc5d0878b0a2614743c6824300e608ec076936918ae3e3c27990b70c8228e455688e1088a10aa5d0c119112212342a948919b2e03fa101c0ef0ca1046607f81191b2e154c101915318ad080e07f8d5d17a604646cb855318a22eec6218229041a30e44088d85145a))) (q (q (ReplayFast.packedGroup 6 0x24e44d28935131624644b689d706ae08bc74e967d017a059403f81b91fd902d62b98089189a356404488d9016a50b422588e10b621a5c01182e70ffa00a410e82b51556275c1ab8b9d222630d4333848b15c6420460d8939134a03945db8c0f069e287c16e8be507da0a9414e805104c649e461f8d3d04463a74217967d015a245216ec02300523564a16844b11c216c41738aab123225b404489d706f6103c80780bd02ca4a8490e87ee81cb0dec138805e816b008c0448aab08960d5c16e80b5173a356410e8229187e36847398c1b07be0e440678cf120ea03941e5929d11c50f2e3fe880d0a99039660d8b3f005201ac8e09193185102d60448b9d05ba039446c837b081e2edc05a8be507b60f2a05ac3ed01690f2e6ac844b06ae2aac044802301ca0b746d08b9d20ea33c41c880dd1836275c5f2900f090259740fd82d90796238c34b926087972edc1a78b3f043a1ff49d1943300a20a7c72681ad0796206c4068c3f0a9b493c62343cb8052246449a8c0f12da244c50f863302c90b76011802901122aac4eb8d5914ba112c1ab8b3f173a122c61482dd176e1eb43dc8c3f181608ac11191c10e8e287c9b891d322c6268449a967d0d523ab216ec0890046122c6148aab1b423564225835704520f7c61f907519e21eac16e8c0b0b5a1a9c02288e30b5616941e585310de621bc4c08a050a990f2e0448023091636841ab844b045230fc6ac8c2915560f7c83a8cf105ba1a9c471880d044a00a459f821f2382244c4d089d72cfa057c4868a23121e1eac60580450b5a1c6c2b9813519ce319cb2e83050512266467c85a885bb2cfc01491c100d5039630c80e501122cfc2e58095004600a42b98aab1ab2112ca1688e10ffa16c4173848b18521aa48ba89a7188e4d8cb4a822911760d3c5db4191818e1992072c619004608740448da1089623641ab837b081e2e740728c1b01ba39cc9a48391176e2f941eb834f054a0a7445f80511e9a0f2c70d40e581122e7430c8023043a2aac4eb8da11ab2112c1ab819117ca403c24083db02aa59740fd82d90e02039461f8b11176e0d3c71988bf117a1ff443a88e3188e1a5c3488ce0832308740c88bb7045230fc38080e58c3203948538793069a1484a2b8f2700e506461a783ed054a3c1402840e59076211ca2b8f26807f07cc01f944a816b0d3c9e584cd1e9a07b4a19801501630144be9403f8c32429c45e90a926fe4cda011c35700462aac2b98d5908962384a1685b11b420e5401380e50eca06447b68da106ae112c1ca8d5911c20644a168f5b056a02244eb82dd12e6108c0dc80b1007e1a8c521816512d6273c62a8481016900fe6d0835708960e544eb8d59285a0b7421180b112e623840c88f5b056a022462a8c1b090200fc071894d139a02d602983e0807f344c6ac942d0ffa0394044880f188e1d647c5835713ae25cc15a8c5509022f942418da108960e5416e8423016205540dc8023019e3d6c1eb8aab02460f7c0288bb7183e1eb411a878b2fa6146450f87530ea2040463380cd0b9600fc00a402381ca36841ab844b072a35644708191285a344c7ad8573056a022455589d7081e18f405a8b5905aa203c16e8973084606e4338816512d6253c07183db188e306c6148be50eb2008c70b4b59816a18f43b281910d2e16c43fe80cf004e0f5c48c936312a21f1c071812307b60f7c60d8be5176e0d3c3d686550a3e2c8e02897d322b103966d0835708960e546ac88e10d2e033c04480e50c7a49d248ac91912da1a5c0aa867102ca30a40d6842f24be553c00a811d16d903966d0835708960e546ac88e1032250b42d8802701122aac50f80e501a22cfc61f8ed72af903961ab8a1f1ab250b405987c71b42112c1ca88e1032216c40138573056a2aac4eb80e51666310c9b182dd12e6108c05887530ea2245448b896d12a226945ac8af301c503966ac844b11c20644a1685b1004e2aac4eb8357076a039448c893912da25444d28b232cfa1a8c66c4d138ae602246264573811236846ac844b06ae23842b986671f7a0e540678d129f7b15cc4eb8d590896022415a888d20d62bac470942d0b622aac3548029127226947de8671131a0d5c1bd840f143e01a413895a29ad71c6c7014573881e0dec46c8d5901122234a1687fd1022112c47086970ae618e42d88aeb20d62aac4eb8da106ae2bf46149503187e10bc3ac848b0f1a08747ad83950322246449c8951134a2c8c1ed8e1717c915ce6ac8aab01122bf415a888d183619744ce896727de31542b9844b11c250b44eb8da106ae00146b583950c7a035c66c8a1f16b2107a6b5c0291ab250b4408844b11c216c4575906b1556275c1ab89191272303c4b6898d134a287c1178fbd017a07ecb564cd99ab24fbc22588e1285a275c1ab863d01ae287c0b281b91ad52d66241848516b233626b5d65d2b1a35ac5ac45739ab2112c044922d11c115566ac844b11c21aa4a1685b11556275c1ab85730aa93fb613b965c9f7b112c1ab841f2cf20c3c13b4555981e287a15ac0891f7a0ad46ac844b189a00843818edb188e20044718697212a196c9b6864d0aaa1794a924d138d2e194484a434b95563564225942d11c21aa468985b11556275c2258357069615cc50f4fbd9ab2112c4708697056a00840448da106ae425494b83d72e222f941ed8b9d03e6) (ReplayFast.packedGroup 6 0x24fe01083fb08b20da46a78495161e24fc0f4817b00362c5e07483a686330c64ab24b1380aa238462c89e0961f11648c3490188b23b42467c7b7245d201e26782f90639067e0f9819f26cd1ede9b480f70f6d1006381873c833f1884a1a871300a71c04029403b8eb620bc2c5973e807307cc9b34037a6d2067a01acb3f007200ec01a87450e9e1d1c59b8b33111e201c3d28851006e2d1c42d8da9167500de48189012b4e553201acb3f2dfe29c44928807006a2d3c01a96ff14e23f3459f803707ae0fd4aa5403791a22cfa01acb3f162e00d420088d0806b2cfc58b96ff14e22c4c01a8d53163500d659f8dfd161e3f344928039006a00dc1ee83bd050e0d74467480794e23f344928b3f007200d401b8b63162e347c5898b67050e08746a98b1b077a0d744034b679b562cfa5b1ca711f9a2cfc5b18b1b2a960f5c1ec8f4b16252d8e6818b3e96bf38b4bc0954c90e721cc7b0960912050fce22c836925024fccaa6437187e60dc20a2c24107f20d3c3d6938d054a0a745af95372d6a1d54b878051028a37a25afc3f90f5a09041a782a5271a52cc236883919961e4c3ad95150a3a03a40284b5b8a7204025acd279047e3fda5abc0550d3a411447086790cf60ba42d2818526c52d4e5969446969f2c4c99483df22862c3a5a5c791165b1d743ad8ed296230d7cad94ae3af462f32413c8652f52136c59c447185960b0c0b881670b1601ca223c8271042338c5e78ae308e2111c4744afb86ae4592571c82719c6208461f88e719ee384469b87ad2d4d11c64108827181623a44109153183614143a3882719c62f3c446845f17f239041ab8a8d0c5a2b8c238834f1dfa2edc52d8ef295c7208422f8bf9111a34dc7208a8d22a6306c316882719c62f3c1ab85050e8e187c7d196f888e30154410845f17f2223469b8e41151a454c60d862d104e338c5e783570b3a111428287470f8e2bf459f84711176315442891451dfa231c5348a5b13ba2fb43ce879f0ee614bc0fc822b22c6552409a841e888f34dc41388210c3a2b8c61f8447176e1ee49b54ae38eb24052238c4711a6e117c41388732e1232e4a5c444784521d1c4109153183622347208a8d0c5a117c5fc8357088a3bf44da838f208234dc30e882108be2fe41ab844522a6306c4138e73072a2e740679751088d2aae3dc93a2951b309c4108c289497286c2bf4a0f9ea6112c55689b91485281635a9128804b015401292d70095015602a8b4f13be2dea4f5c8371a6e3d124e7c3290279269e28f8b449333448caaf49818c3200524a8c6cd11a910a61a784288eab1ecc12083a51192388c9b445e1a8664c1441e8d3688531014737421982d601ca054d4c901ea5342051cb450aa502862f893ca813f090402c409d900227aa04dc7ad1b8d01e624d8e3f1af501de3d990f680eb25ac080405580aa2dea02cc36708de55fa02bc367013501566818b57134e02740558b6700ea01dc02b807900aa01645b1862d01522dfc4108b7704e20d544c0930113262dcc50f800f0e8e086204ecd5d16a6450c5a583df0142027404f8b4b256a26645668a0f020a4faa050c0a916fe273c5c180210eaa25445b5882116ee028404f80a30bc221446d8890312021b9c5028b630d322a343fe88e9233201c465c87f708525132502c0a916fe178441091531b6117860548b7f00ea01dc02b807900aa01644108b7725622a2c78692cf04321d1c78e85e0939f273c9678b6e939f02a45bf882116ee216c9588a871a2a2a2c78689c504e21d1c6db8f1d049a2d5c4e78b5300fa3bc45ad89d18ffa41424e7cfa5280125464d380a916fe4b3c46883d700ae016403a807700f2015410c822923662542054c0a9134f35745a940a981522ddc05080a3134e2a2c44e8db110b654345c149a7932a26042f04999a06a292a3f7c0dd1c7102a604f8d5d16a6365c5af87ef149613cc8a1964916962d8c05580dd16ce38e40548aee8fdf01d403b805700f2015402c8d5d16a6281c5078089124a2d6c4c08b5707e249dc247978f043209343f74981814202741ec911e92d71444326495180ae01e402c807700aa01d425b80a1014644ac4c9899514ba2a2c9e08b7f10422ddc6d887ff1131245649f8bf68fdf08a4050809d050903febae93f72d7220b43c5973f01fe16dcb058ff72e4d1ede28886528b634c8c19b45a98caa13cc8b645738eb22cb22aac3672749153616096bf228d122e9b492f6885f2bec39443cb83da1cdc8de434b87f6512a16ec2c308810ad61fc8dea849701cca2b8d92830f03745204165869201ca076c2df2bde0cdc4d68a11127a15fc0ac86ed0cf903964ef80ec816b101c1a787b71a7e400415282090495022604482b500463152029c7050029008e0448573167e02d401180291556275c6ac844b285a238417385b102ca014cb2e81fb01ca09c411493630f9e008c0148d59285a112c47085b105ce2aac49882b506ae0dec1a58a1f00be47a46b540e59ab250b422588e10b62008c1738029155624d40448b3f06ae303c2aa80e5143d014e01180291ab250b422588e10b620b9c55580b502ca24644e889510112048c6d083570902014c60783e10722287c31e943e82cb02244eb8da1089623641ab837b081e05fc35981871f1230d420f83d703e611ec76c40e580463564a1682e7089623842d88aab0052)) (q (ReplayFast.packedGroup 6 0x263e72790568a5314a4a0e484386d2366a36cc98f11d623a436c849d28e23a6a36cd0870db22f3c48189052a42553418f8e0c8db35f0c0108c29188e1a5c2e38c4d1a9a30fc6b288430db2068c60d84cb0c5a3ddc1f695609eef1d3c5f28355260248ca6a6cc47189a214c3a787fd0eca403442482f91b3e59445f28f7703ea10145db8d4d1de13ddea909211120d263e475869711d21ff48a98cf7212220d461f817f0346263c5e78f77092a4d7c3f289029eef1d1c0108c29183618b45fc8f77093642a49164f7786ae0084614862d0992132c9218f7707da0d42921c74717ca46bc919d165176e10145ce522d94b628d47448558931f00846149153183618b44759091033a069c0bf8cf7187e1a5c47487fd0aaa353c5b38c1b0e8e42a47138a5b146a13fc2838cd5043a0eb41fd83f9173a2edc32180d31aa911de0d38477074d097e4a0898f04bd31e663c852125ed48961ee8c9a9d3f2a7474f87f6a3df46349519200a3d334dcaa951d3ab3e57aa8e8c2af055634ea8e2c65126562b32680cd011591470e5008940a36b0254049853f003e09ba8d6c06113f545d67868f991b6e0b8c8ba92a6a34f040408e933ca3474b54566519b8b86488c62551958d661ca2201c4030e21463e9e195dca2bf450c8af5187a59e45ee95a88cd2dc62b3496a8e5aa2eb0c1c756516d954240ea5acc7b324de269c6b28b58a2cf2dfc49a89ff122614d40839466821f1d6c08797bca2c701c4a0640658eb201949c451618eb2491a8afd2731bb20be47fb515b81e219428a3c2b11c6544c66e288ef1fee0d34bd94ee1986a1b9c3758ee1185142ee29090baa25b197ca5e86b8a2571d643f942958a3e171c2df829524f133be07b83e919dd38163d683e71c0944a69259580895712aca91511f81f22fccade8072a22b1d64b9f8790a2171eac93c510791ce23a436b8d3683ab075472d4da38e9e216c6d188f515762ae47868a750f3a175487550958e9e216c8838abd26264c8c18790952851441e42d8f99194e225c1838eb2a20b1d6c3ae80e89bdf025c1f693cb1bdd42ee41c8792856b08cc15a5033a71e46a277fc19318fd3afe1b4848f08b20f947b19033079a0c8485d4091abc2024432d42ed82ea3bfc387809105da071c33242ed892605d4387868f0d86575c75f82ed2b15430e0a086529dff124c77f81750b2a45eca29947f0586575a798c0b311b93bfe0ba8eff1d7e507424991949dff3cc4a0e81d703aa44b477f917a9e6302543878f309d3b314c74e8c3ea17f0d54b2c4eff82ea10f48ca858d207e3bfc039415b940627fca94822300c2056c48750b982ee1a4a85bc47b1e2942a65b38efca143203c4068930a133463469d5095add22a22340c6810cfa36b434f8934a113286c2278060a0e32edcb098be4a0df158432f50698476358282dc3db06aa2aec55c8abf1e22356452b8adf23ce23846d5848720f6097478a4a4b943a356475d892711ba238433d86791032205c0c284db0baa01845255057a3361ec400750418dae3fdc69b91b4a06b10240f994af100d2eee5dd866c8def336c63b86f6a02b095c02283dd1472265478682870512279c16f8af68317062c06d90f4a00324344984ea9987a20846204b11927a24c2076c22914ba35646d08ea9072624d40688912806b00d45884055806a01540764c6780aa319a607c055181d3fb602a93629fcb01548984fbd806a0154a4e477780aa1dda017c03500aa00ba488c05512213e9601a8055283d3e8e01a8055220d3e8601a8055217134ee02a80351a752da602a803516d13e2601a92449bf300d402a8df898f700d402a8c7a9edb0154bc645d7806a01542eb4f6180aa4a427a5c05522c13d1601a90709de700d402a8fe480d7015401a806a9db300d402a9232840b00d402a820495ef00d402a8af69daf00d402a90a09da700d402a92689da3015401a91a2837f00d402a81be845b0154116465d80aa1972756c05520ad00c601a80309d4700d49e2497580aa00d44ba404180aa00d40204103806a0154081455980aa00d42ac49e180aa2782740c055006a494a737c0352b0d399602a803520d1390602a80351d4538e602a80352a7138ce01a805522c5388e01a80551f41360601a80551b01385e02a94829c070154a404dad806a474a6d5c03526dd355601a80551aa927de01a805513ed2de601a8b789ad701549774d3f806a01547404d1f80aa36b2396c03500aa1cb2689c03524a1339e01a91e899c301548d64cd980aa00d49364ccb80aa00d482d4135806a015409a4c8980aa00d48ba4c7f80aa380a634c03500aa49ea632c03518fd09e601a805504f1310e01a910a84f700d413d4917806a245a006c0350019243e01a890e936f00d402a89b6922700d4489490d806a24325c1c03500aa31924a0c03500aa250249ec055006a24f24a3c03500aa251a49bc03500aa24da042c03500aa021248cc055123124e602a893880c30154030493580aa24d25bfc055191124c602a893096f70154673490b806a242a499c055006a24ca5bbc03500aa39925b9c05518d12dbe02f866c96d71164ad74b67ad1e2fe25b1c7b90ac92d3e62a8bf9187e2f943a38fd8968f0084a4b475587f21d5258bd369162d2cfe0f4811502992ceea0c8246966f2fdc3304b3381d22c6e2b0814c961f11bc18e88072a01) (q (ReplayFast.packedGroup 6 0x315c32f86610dce14b497582d197720bdcb818ca70f4a095c8e6427fa59e0b446ae88cd1a06450cb1197430ef609fc56642d1919a4b3c168875b17271d74a9a96711f8d0b4617b92cf1dba0b444478ca10a3214840168b932595328617b8edd05a2223c8608c570c9a2d143c8945d1dbe350465096dc85a3430417b8c571a060b4276ec8cb259e3e34a0e851928ed2d4e28f8b5285ef0bdc4664e3594d22a246dd89e7218e325e48792a885ef0bdc3d787b52a1a31043dd8bb9189e340c5f38c492bba29a452e8f7f192d0826104826885ef3f6c8a182f71bcb23447d988cc85ef0bdc64bcd5d17a10bde24f8c0d173e43045dc8045189e43741bd950d18920bdc46688d12c460fc42798be7239e3794aee42f797720f7c1bd849f186e00840f38ebb183a18b48cb80dd192e28fc87a849b07e225940ed8137099a132408282f7297e0f4a703c75b09ce1e2a1b5c36b27bd363641c97469afb430402f4d71a02e2382642c99f170530ae4008a77155a452a613c19b17ed309606b80df2001308e49e90a0978b2ab44934bad87f63c925c9d4450a7e17cc3f94b4780be2fc2587c53d20452c1607a85b495d3147c5968f8a8c3b1ee430e856e8b6b10142da426f84de461443b87f4922307140e681509153470c29a488390a643ac9e791a5112e3e845b245d3a19a46020f3c0ed2a1a277c5d681e7184603b40d08883185622a45e28229093e174c3368c27184a3dfc52d8a6519b626fc488914317260f7c7ad844511d223ac81383f12bba2f6a488c0ed110630ac0d0849f03ce24442228a8d91d24034274491183ce308c0d08c2713be03b44418c2b11522f145d68c251efe29944df849f0ba619b41ab8229071e0f648e348a9893e338c8af8b0f168d220e076950d1152220a1f9c3fd07e522a60d08db1184a309c0f38c23102203b424f88d91842277c5d6837b1efe296c64e8cbf155e33146be906b1ae23cc41538495088a450c34b862b9e0610fa0d0cfdb01db06845468c2b01da19b407289df175a079c6118d5d1a062f145ed844b11ad068607689df01ca22346ae81a081db18ac22289df175a079c6118d5d178a08a44888c2b01da308422d88a9184e204490383d707be0f645c98bdb21de123ca5f9384915318ac22e949301da30842228d5d178a2ba44888c2b01ca277c5d681e7184622345828c85097a22a487e88d7068e09a48778bda91af08a41aa83d9071e3f546d0881d1f1122a645488d6990b20a430f89df175a079c6118bc5045222ec45f96950f6a07b47af84cd081225449e94b05a92620a4249849109665a54600462b9aba2f144ef8bad03ce308c48a8bdb160a1ff4315847b1e0118ae31580ed18422ba4582909303e220ac6424b059aba18ac57489df03ce2c147038d8d09220b246d34e0781da30843158ae92d2a124c0f68c85990a132a6c6c1e713be2ba46ae862b160a03b46108c01190b0cbc6ae8bc513be2eb448a8bdb07b20d540768c2103ce308c114874704ae0a0c4c98a5d1242343460884f32405300645d86190c3e3b7400a4b0580e20d341618b0521c524561f88d79091e245492a462b922218aa574c883184a079c61189111856277c5d696b314b6336c0728fcf1d662f6c12683f121dd24460768c2113be2eb40f38c23151a208447f8c851c6a021c5e28c11184a08a47bf8a65137e3f7c22f88e51fc2123c17c8bdb206a4f545c949058d621acc58840ed910624146138d971802277c5d69143172601140f38c23151a30ac574822907be03b44e2899513720a1c145933112223bc2076c60f1822241461391431726277c5d683df03ce308c1148d97180201145468c2b15d22ab41da9081277e2dfc4d79311132629743a580ed0ee613ccb2440ed87be230c3a680ec920b03940f38c23120a381a515c8611705241638d85d30cda357438d8a2a8c1f183c31c871b13be24146c68b0f90420ff42378b0f26ea068c2744d8d951a208431c871b03ce308c6128db11c763634600490581ca183c4ef88210e362412307c0e51856079c611860f1a0618e45ed89df03ce365c8a1974d294e597a315cc2b01ca079c3154f77808e56aa727d1c50c993836a2a88f698d713ac635410f8eba043a6cdcb7f16f1353655192e695931d6c3ae88470efe03bc0b5865526fe10f20f3d1c703ce220e6ae8bc483cf079ca868c2511060dec61583af259e2b248a1917a95934b3c60081e7093e30846088eef1fb6309a441d2cf03ce430444141e783ce36a461341e79aba2f1486092cf228603945d68d0317b60f640f38bc521822eb45c983df1a062f6c12b8ac9256a2b3428c81051a86505caf98c24959330a48a18d5d1591079e336835d0902079a564cc2921822b2407288cd0f520682564cc2918022e4c8608bad008a2f141ef91d701ca340c5ed93d304ae0d5410e8ac9020a197c33086e716563ccc6128759091a5aa46a18c6b8a7a583a482c5d30341220e5468bad18020dec614849f2a8630844c7866d0c0e30941ab8d0317b60f64b0f95dd231e29bc23d8cf914ae24143739143230e220c608863b1e0d291e3ff8a468ba730a44108a8d11fe5eb48288fdf178a03943fe85c718d611ec2478bdb1a9a30949898abd1f32174c1aa8c29151a450c5c983db2ef2079a6a6cfdf20a2171c635848f17b611ec3fe88ff178a263c61189df2e55) (ReplayFast.packedGroup 6 0x43045d7417382e634b49d841a1816a2f1c31c8b9518062bb44468d2b1fd630bc1e180ab175e079c5848747008a18b49d88f471c8a28d451d821d0442206c50590bd160e4c6c3368ea3144502d631c820d016a02ac0d040b5956a03941068b9501ba18b457780b5146a28fc93b90c119b626fc5ee93d5043a5aa4aad4ab59fb608361bd8c33041a2ad2606ce4307e23d048778d790bea3e0a55acc33156a03925e8c0ab03cd02d60288b95180602d4bac4b139aba23c444688d92cfe2ad4478862d0cce22348c487b100be19b47f3949f0eb2223c6a18c6b25952ad6601863901562ad40f343eb8c7202ac6108c03156a30e41f5820d804230843168639161232b43218a392a1a2ab410643eb87d612b62568056956b18b43518ab5185e2bb444691eb17a22e5444691eb11e218b43518ab5185e2bb45568abb276e2bcc4938c592166347447b881918622c4c3ac8643146a28ec51f8cdb132e26fc5fd866d1f1a3efc6fa8bc717ba0d4c9ea8453181a303c77e4c0d972a2bb4022864f28d63db43d24bfb889e3222589cc590d46037406d8c8916252f468608baf259e300c8a18b950d4618b451c90150c862f746a98cac97731bac351862d10b63cb447a8b8f17522aec55c8abd14723c346ac8a1d1f32190432192e118b24adc0698c7a973f2374493919d17322dd6603901517652c063758f7121bd19ae5c78b91172e5d8c5ca86992e3911a67298ba881db00b4335846901d919d64ef8ba888d3277c410846926b503b6016866b11a2101c1eb866d1aba340c9669143093e010c07691b301ca20845808b7526ee19d45f18be1177a2e2c5eb8ba5152a03740228f8712ba3cda33acdb1093e03942408ae3173e14b433a8c45241a2ed233ad48d01ba19d25cfc49f01ca196c33086e7020a32d447e4675973e2ecc60380450cea095c6804b9f893e03943a78f8725124d125bac62d182e2f64b209767231e3062580d1430d9e393a56dc7d90fb615e42bd8577055e0ac41558aa91dfa28d456d8b7f0d4a521a56dc13517061bd49a24aa986ca105c48788fd0dea2e0a526ccbf1dfa1f643ed836313d315ec2bb82ab2001256631685b28cd72344204802d1a0609fa17bc91313410b863ff8f7f2016296c319863519b632fc6dd92e11c56325a13fc8d107ae23343dd87af093e03944108d5d236636c413f847b11ca19b4966848117c62f84bd38bbd17be2e9477891831fa909fe410849f119a1eec46883d71aba46cc072827f188a2ed45f18bcd1f9e095c1aa8f1e84ff208424f88cd0f7623441eb8d5d236636c4072827f17662f845548bca84ff2084021849f119a1ebc3dd88d107ae35748d98db122fa03b4072827f15a22e945d18bb1170e0d543ff82e111fa4d1447d8abb157218cc31a825d04b63c4453a890f15be38ac5c142e1919a1ebc3dd8bb10ffe2e945d1835515a22084021849f11a20f5c6d8917d01da150407286f305c2296c4da8b411f263354279822305ee3bd4bb38ea109fe4ff450f916714ee29a47958b85198a34842eb42f78d9e1932170ccbf1dfa19cc5c2427f919a1ebc46883d71aba09fc57a918f17bd09fe4108043093e23343d788d107ae35748d98db122fa03b42a080e50ffe09fc5de8f7f0452296c5328d1519b632fc4f6892511fa36ec91d8b851c561bd44a386730cd615ec50185da84ff208424f88cd0f7623441eb8d5d236636c4072918f04ae4b3447d88e50dce1244249962f0c2a0052016c2e11b2e0b84bbc802d183a0bdc05580ed0c5a09fc6208bb91aba2f446818be706aa5c0c89348ad82e210f23f5cab9143a2aec51c86a50c86060c33d42e19a060b822fdd3951d990b8617089df17710b860168c1d05ee02ac076862d04fe31043a385fb18ae2f9c9c5827104ae37f45e882e107b225622fdcbe70bf62e7a129c86304a63c522fdc9df181a09fc620802d183a35745dc8d1b17a100b62fd8d97005917ee13f82bda286340c10ace4f03eb59248cd88cc811f369449e9724805b0bdc13f802d17723104b818d031aba2f9c0488bd0805b09c417b802d01da09fc6208c4f2e06315c5808407204a3034a3a8c3721ba348c4568f2d15762af434f869b22e900b613f82f718ae07d4b3b977905ee315c13f81f52cee3104b818bb9005a2f44b00809117ce0dbc6728fbf11020fc4877848f08b60854047826881231d1c2fd8f1c805b2ee417b8c5704fe31043a3970322862e7c016978321ae2f9c1ee82571e3a29c47e6808b17f60da486980f1057900b63f582f718ae09fc0fa9677189e450c624802d13d21b9cbd2402d908a0fac6ef96fb005a5cbc75f864d0a6e45fca3f86c3220611acac0809105ea125c26247eb84fe3d943f58845005a23323f5c2f718ae09fc0fa96772ef23d9428884f30d76464c5c68bd12c0201f456d82e083eb09fc17b854103ea51d4b3f41f58a82450c13f871b194207d43e08d0883eb293469291c919a62dd401691a30a2a488c8aa87eb03ea37bcb274cd38c9a334c95a4ca185ee15048a18c4f0c0e09fc6208c571c9e1a5c3618c4b0a5a36f45378a570e4a1b9cbcb42d1a8ae195a13fcda9218235749679143173e30345dc804505ee5c0c13f8c1d18ae2f441ef80dd1942041409b895b1a2a5b2c13f8c1d259e450c5cf8bd101ba2ee41ef8c0d008a3284082813705a22582650c2f72e06))))) (q (q (q (ReplayFast.packedGroup 6 0x121c49e842115f24284622442198b2249c25b4121816a01f424f80e511b218e481581e71a0636a48a18bbb04ce0f1c13686e70cbe041432d852d0de61bd4351862d14723c4478683eb2aae16945538d151b6a11ec2d685cd11a25d0c03d9653024217e429f87390e82025c2108e49097e28c412290470f2117362d686a30c5a28e41f5943d06aa20045ba948c8b5b1a8c3168a3907d62e6c6049015176916963518af311ba590c1748e9927de0d5467f8b83127a2dfc8508817188909b6351862d2e1a445c55d8ab9147235641f58b9e84cf36a424f8759111e2c7463593c880fb4b3c6cb82670cda02d446c849f01ca3574bbc807d093e29aa133cd972ef2099a135c26b04da5e7c194901084cf340c46c8639016a357424f8a6b0156079c31680e504ce169457380b5093e03941aa86390156079c316885b2286352c3a28b1d0a724f222d2c35522862e6c61e8bb504521d1c6b693d4816b357405a455b9e1a30aa1f5c02b004e191a1e1ce0908810ede3a3855a841b17342ec807a82e72f5c5d4961f180d02d60b98fdb041a4b3c05a81730c725434af840b5841a340c0b9802103ce18b405a86ad2286543486092cf1d320edc1e18cd1232e19b451a8a3b146e34cc24a8cdb1f32294400894732d990ede10681732182340c8a18e99259e02d431c950d0042079c31686ad0f62384c1db866d089633446a892492462485c5c580df01ae1d3c7ca920d2df22a9c4da852f0b5a3362106c6090b4a340c0b9802103ce02d410683eb180a30f4777860e87d718b4356874707d62ab4a858be32f7630221f5c62d147227bc1aa83ea841b5de4106481f93da1e82106c5a50c12340c0b9802103ce18b41068bdf15ea2ec461e93010c1f543461d420d9a0605cc01081e70c5a02d4356860f17c6450c5da820d1735183e3a38811145a42fc92d46098b4a340c0b9860f0c121ec67098fe88c1f54348be460982e600840f3862d016a1ab44f78aad1c2619b422588e32a1a02ca2d2cd0302e600840f3862d016a1ab45de8ad52ade2f242ad8bcd1c26365c9668ca88ab718b4356950b282a20445168aad155e356492d8e6d03fa3c347cc82cd06c213fc283800d121e431c71a8a1b1706214c376857f2c2113569ed864088ab18248d343c397022e3a0b9c173006202d407286390d5a3fac05581e70dd6115402f83c288ab354c01843f58dd634544f688f9062e501c33d81b91bf10f0e31c866d0156079c31683af122a11145798d99154e34544f688f9062e19e433d81b90bb237e20b9cd5d02e506865e080dd171d05ce0b98aa71a2a2ab451c80b501ca18e405581e71f5a51e20b9c173006206847f38b6e834302d407286ad11b218e4470844511ba0ba401880ab03ce18b437581a1259e29ac2ae951f232e28d492a89ed1e75068631c80ab03ce02d40728bb9034230220b9c031016a039431c86ad07ea40940b988dd11c20ba48a180ab03ce1bac0d08c0917822e3c42d8dff232d068605a80e50c7202ac0f386eb0d5a3cb457c878528f228d451b8a391a2a29446b59407062e4a6449e4173a2862ac452b8aad1472039431c80ab03ce51e42ad86eb232e3c1c5e04031816a18e40d080b50d5a03940b98ab91ab22374375862d143a19e42d288e105d219ec0c28abf14ae2aec78680310eca0f0c01584d500c227ec2858f0720062df45ab43c382e62aec51c80b50c5a55b20b9c0b501ca1bac3168667006218e4356817315de190406784f307865e2c695921b08123b547fa43c381ca23d4428970d205e1d64447878b0f221fd43d88aa307fa24020b9c0e50dd618b43568a35147227b455688dd11c20ba433d81850ffa19e42d2857111f223d418b81b910a21f242ec912b096d00c60b980b501ca1ab481581e70c5a1bac0188ad917ae2f7c1f587471aae28d451c8fd114da206c40e8d1513da2dfc47c83170cf606e45c14031816a0394375862d0d5a00c455d8ab9157e28e46ac8a1d14ae237479888e10cf219ec2d287c7030a0ba41e18fe315c224e43a389e313de3f641aa8454806302d407286eb0c5a1ab447c88f521be11ec428866d006228d451c89ed155a19e433d88dd14423cc2018c0e5016a1bac86f866d11ea214447c847b0c5a1ab4307881f0062291455686790cf62374510c8e10ae205543fe84451a71207e42d909c806302d435680e50dd623d430787c720f20c5c316888d006230149f694070c822e0c27b8a13144215fc33c961113e6207c55882e911c100c683c86eb062e18b47f18ae10e8e501c018460fac763f8c8bb43eb97ae3f8c5ef43c3980a2bc47838fec806300c44a0420d87ba08a453e4173816a5de46cb80e50c7202ac0f388d9259e3574535914311b2099c1aa86eb0c5a1ab42ae8e9901ba39fc8b283b724e258fc95f8a35146e1da417384531a2a29440b98c3c834302ac3074173862e3d1205ac0b5259e357431c80b5041a02ac0f3862d185e1d1c584817311b259fc3dd8baf186620445e381a1235e2f72106c173186630bc40880b50c722364055967f03ce1d1c316820d17ba33cc5e391af2ef22eba106c639161233cc0d0c1731866204405a8bc7041a2ab4471844b034108365e389c51de24e745d741a1981a19b20b9cd97016b450c31c8bd1034230cc05a8bc70c7218b43518b1318720fcc336950d186205cc1f58bdd2c3e) (ReplayFast.packedGroup 6 0x454ca49843b1b4e50748498b350ca510d63fc8435237e232c86981771bea05ac06380c322a62dd43288e212946386c37047f9a37e1fe2254d3272cfd129e25484a700291fe63fc8eed19151fe624a80e522a600b45ba8c7b03ce434c3af859108661fec3fc8851171621d42f487fd111e4c9c963967e9917340c3d7849501ca31ec8a98b75191611eca0e8d43163a11041618ca1019a04148a18e212992365c535855d1a460d541ed8f6a994359c432f85f12ce5322e1b490d308b22e342154c7b96ea5e6c2c986c328fe1a54a4982c317161104464944886eb1d841ba4c57a0fa5b7a62ad08d00e5313e6678c188fcf1d7c3f3816b08810f0e1e1843a81c7038c1ca4c4981ca3152620c57b0aee400261ccff710e530de8d2893087a30d9c1e8941b267930a65bf93ba984f1d847d44c2197e61e04a44471586e612ac08b87151c31307629d8014981b00344c24c078eb655ea5f4c3eb0af92f9e302893097c70d6c4894be1a91e067427441e783ce30a25efc79f0f4a1d4429a4bdd905a33dc69b8cb90a3a44525edd1c32dd92f66820950897af0c4c6fc4bd1a05a1582081c85d02052ef630292b28fe3121c9ee424788b20da41d583a707f2091a0c8c7610ebe1fc42f685eb03225a225dcc36707ca0dcc6a484c5023e58525d2c46f215d2e8ea998df8973f066c00d4b9b8bfa217444a496b823e1992439c96b10e516963d985a4914b309c22148a394ea1f7a41ec8a3114a20f46e28d370daa4b125c5c32b03ae17d400a4b89a12e560a04dc34f013513862a48adf020e2dca238c6210f5622d210cc2c9058611c400a8587288608620b2cd3709c2131c0f88164805f3d9c83d802e97031b4c2e088ee96eb1244ad44b6f902e2c4258fc34f07f2131a589c81b16fd2c368d98ce31bb20bf47254b099ace456a1d1c3a30ca1233e0f989511e9252cc6a288cf21992c1e81490e895f31dc41c488de95eb0d3ca254af18f6609043d890f71619063e0c789e095db225c9698eac8ec71ecc3b14ae18ea6244a56cc495210d2b5620280e702910dd61ba9484956b125c2654aa38eba322a511c06f1e1d21ce32686510a3603bc03943158e8e36e418a825e8f5f2ad45f387af15462fa424f8bdd00422f6c5ef8a2313be2e946ae8bbd045228b45f1887321952ad65518be914463a6caa68717156a47f446883d71042127c3d78bdf13be2e948a191531aba5eb4b0497a7177a4b344818fd5063e1114265934b11d52ad641087af1bc92a8e5518be710422f8c0768bdd11e22ad45ed9437157627143d78bdf1446277c5d291531aba2f847bf8bbc956b2a8c0218be695471ebc46c90e71546365c5eb4aa38f5e288c8a1854104291ebe6ae8aa317ce23343d48be31446450c4ef87af259e393c34b8be9256a2eec28c8d4317c237ecb6f47af9446450c4ef804f093e2ad45eb87af0a3e365c9104ab5954636a45f3849f17ba00845ed869d17c6181ca868db128252a8e511914313be013c5518e4f08ea461a551c8d901da208458f851f08ea1932511caa3156a4b3c5118bd6956b2a8c4ef8bd900fa2f9c0078be10e9e450c5c580ed015656745ed862d1aba5eb475a8bbc95472f7c5ec807d17ce20845f180ab01da56745ed862d13be2e948a18aa317c235745de95851a5a3dfa551cbd900fa02ac076959d17ba2f6c31689df22863574a86958517d228d402f83f494fb0c6421f4a2397d22f6403e8be710422f8c0768bdd0156567499f8f2c910743ac715857b110509ee5298aad15763f4439288dd11c209ec2d58e169443356450e93e893c74c2460d491599d236b20e4c6190c3e24eca598d45039207c42589212880307cc200490183e60fa422c848f09911ec688295148f2f21fcaa6476986aa33fa3b3c08513651d363d5851f0c421a842b7823f009d1a86a2b926e8c9f15dc35086788c531014855460f87ca187c30c93cb1cd11826bb28fe08b9b0d3ca5745ad878e20844d145a5847e49e225bc6b129e511a618b8df88843329c7868abd18565c32133d30704cd0fae4898a1480fb357403e426d802a18643809434831700742b04121872626d44de8efd1a661d9c323407d9a0601f205ac50521c101f68a189df016a048403e935a816b3fac05a864f1d322e8a05ad02b03ce1a8c316807d02423fac05a8aad138a28e4136818b0e8e39fc5cb418b8d4618b41f58bc917822e245d1874d0316478a136c6a30c5a28e41f589c50c7227bc57a974f06aa0d7c5e08b891746335c0c5c22715ed02d6090807d016a3fac815826d081e079c351862d111a127c07293b715e60ba4210846915aa2f245e08b891746206c022818b13c111a679887c70c724fbc25b974f06aa27bc77e89ab118e2aec52d8a35194e3f347b384691b9a332c78e44b795e22bd47f685af2df1108681581e7276e2bcc17481210d463cc43e3807d1fd62234ab793ef0e8e1d4c5788c05172e2ec47f68af70b5e16ac314426d83ce1a8c316807d111a19b4966826d1ea623849db8ad517922f045c48ba3089e113440d8505008a24e4b7c929513661da44c9931084db4b3433680b5093e0394556826d13723c444f78d830f2e022a136caad154e26e468a8c6d1b050486860807d016a36a48a18d032056079c351849f01ca2eec13383c704da1bd43798121155a2aec57988dd2c8636d41748453233a)) (q (ReplayFast.packedGroup 6 0x10863ed91d10fb1100e296922687e71bbc53641f5a53236aa043d50d010e19d40fa8db1093e00840f388d11bca101c5ec8bb3175e2ed4b52802c842b1944326854f1c9d07d61d78da90429042612d825d0e9e041c0848ed916e62834319857b09f225fc5374087aa1a021c016882104e223345ec87c0810f127c0439121093e0f7409181f51861021e1f983af042a00840f387651b52021c544914321e5021e3c280310cda0224a66943d1002021a1f9c257006219b409183dd03ea35745e592b501122b344e1961c83eb0ebc72783f31b6236a40fa43f384ae00c4336835d2b1229c47e683bd020a2b34b2443d986ba077c084847f02be0ef47888942878738ac22b8cf914f50bb602292e48417082c52c42bda99a29a20a0cc850565021e61d8403173100c615e808700620504410802d016601f46818e1301ca277c8be87af015658b46088ae5182e2eac60a93271e3a29a46ae8ed117850af60a08d9700620af210ad143042905064ef8031010e050446c804311fe450c22f8fdf11ca41440768a8d1fee401c8068de505e610ac2a983c31d9905064ef80311a061ebc207802d00fa050460c9139175630541f98d3f178505060188087108a00b46d889df1a061ebc0a0849f119a559c07281e705da2b9c8be80031e3a108461d42ed8062021cac7802d22fa311462b8c3c828300c41ec814103ce450c17680871a0610ac21697a511021c2caf0845b05762dd421d442d85da10ac6818e4f2f2e2f4c3858b748857340c1b4941d1cb6198429c84e525690f660188d032502450c6f2871707b2507472d903687b3390c940954d064a450c24a83f3088610ec89e94a32925099e4f388828283021c6d8802d016612a40724031a182099c05580871a060f6401883d92286099c05581e7010e340c6d881410c5a01f401688ff08be550c4729051293e2f84072847b09221bac03188fd21162aec55c844114720d4c54a8ff482830f6413380ab03ce021c68187af182e2eac60c95dd14d23564215802d2a864b3c0a0442b9832416460943d984ce02ac0f380871a061ebc24f80ed01ca01f46d48c17203e2eac60c962d08423c72018c8211c2600b407280312b8e47d2178d0591eb257720a0c14101c9099e8a182670a32194c5a2875b1f1a3cf2133c06304ce59c4329941d2dc62332133c65f0cc217c4967853e8333528c329852509ca312a0b5c9b1262105065ff8179182630640438db1182e02ac0f395c722f223d40168abd20a23e64ba2408782d6021c8a18266810f05ac076807d028242140b580ed00fa021c24f80e502825a8460a80031756340c6eb8ae50f5e35746cb8bc322863bd45ff835507b2235c5c8845308a2011486a91ed1b9e26440848cdb19964a0a0b5c1410156079c3e38d030f5e103c0b5802d1d7601f45728c13210a2eac6eb82f1182a06643a38bc31dea0d541ec8d3f183239f407295c711ae114c2288f8914ba35646d091c1143e34349df8635126201844ce890d13f625c47a58509056e416c18b42f182d600b403e8141210a1d64246950d01ca0bc4428885b0fea309c60c82c31a560914b5442f182d600b403e8141210a340c6eb87af17562b9405581e72b8e23d455d8ab91e1a0bc43d487a51e3a30644608a4a85e3018c0b5802d00fa0504842848d0eb21e2c3c68f971bea1574122419982d600b403e8141210a02ac1b48459217a10ac8b5968908762dac07e819902f63824074416ba0a205ac6488c7505e2232c63a85a7033a3244410842d0fca10fc1958433111217d421ac5f30cb510ce43e84a6885b31d44ef816b19220bc4a0e88e508662dd42c887fa85e323243f3416ba0a2324463a9265033a3f7a0a0c2f1086a340c8df8141085a139c0b587e089cf2d14036806f0ebe144428c84e709ca312cb4f86610cb654ac07a94c9222204542fa8718885b05048df82f1086a10b403994a30d0a14543f0d41d0fda2c7228ad1bf028210b403994a30d0a0bc4869875f0a2a162c1b4864d0a522c3cb4f94531e7a515c29c8015022a197c3cb81cb21b6509c86696d68d0b030c869875f0b1656ea2aec8c9283a139cab9442d886a050422d82f9858610ec21f88c9283a55cc64084eb166d050617884350fc222bc3f287e322aa232c7c68b1d087e10b40398c75212648f417c81410aba14a43298539227a51d48b186850cbe430c96d455d8a221394a3a865b0d0a458a0a0c64d0ca2139489e866102824b6a216c06d26be4d0a178c43520221fe416182c9111e0bc4464941d085a16e44578073168a139432d80530ab922be2e395168b731fcc62f858b168a01ca2aed1530b72145459a8c5f0aba01cc32881a3119a22bc26545b98c9a2d242e385b90fe515768a98515166a317c039934d115e2332178c43520221fe41618d0321a6157417888731c9d157621a8c7b087a1fe416181a900e6528c3fc843520220b0c7fb802d18f610f40d480730b861a5c2228df521a6340c3d780cf171a03ac72192b51b2e29ac2ae8355195d31ee3fc84352022434c161816b0186528c039488f85920b0c176973128fe00542f6925f217210e486947f9886a40443fc888f21a6030c221488f911e2324a0e87fb09ce1932447c7f9086a4d7c447807317160bfc21d843f06d2450c89e4b8ba926369a3fcc6510ff2223e2e385b90fed1fe621a865126be) (q (ReplayFast.packedGroup 6 0x24615396e700420194aa694c310a2047c00a8879001e311c8898c4d124e2004660408788762e7c221407d86b63102032c00f18a5010ea0e88ac807b1fd410c87f28063039c066402d8592128401e4013801e2bf45fc8c4702c20574620400f9aba003a008cec31d71003e0088da9001e008400880ab1fd600c433680130d76017a009c00f0156010c2a080310ca258ac3264011801e00840728031005a004429b807d00ca1a0c009407d808615046f2402d801e02ac021854100223b1c468959108124ad2008c00f00420394018918911a634941f88bba801f079c008800f0dce1bac74d8c48801f003c008871b00fa2f0c02180310cda021c60a80bb005a3aec044844b15120244a868c1701663e444718c19155a27147788feb17550246007807d178600b404880108177010c4108c190176543489f80e50d2e3cb205dc8211832413c6d88c170e36450c5c880430a8205e460a905d006219b41ab8ae503ce340c54687af088a34dc1ed859d1faa2eac20380ed02123e1c3ce8633017629a2084c3db008600c433683570a6214bc2a280bb1c4e1dbc5348635193a56244f38d211db204244db81df08fe070a076c3db008600c433683570786489c29780bb12ba270c5348a892b122264084832f077604e423d915c817729746d08ab7168233c414082232001021e00780110e3601f45e181e70086150404380bb005a20848a190c1131e05e46d88b9117560114681922717560f7c60b80431b623064018866d06ae2b943d793771bae3c748c7863507b229c423e8ed90562087c4a440bb9786079c02180310cda02244c98a0714d22a24048950d2286430490b8b9117563e4402283df1832115c93b87af1bae34841ec8289050e08947374091806219b40448a510e36010c2a080e51afe591a043c71b00861504018866d203e5434072898f005a3aec67e92af1fd605e203ecd03228600c4008871b00fa03943d781e70dd6010c2a0866d256a393c56691a30b860414b2985252182021c016975327e9021e018866d090220848a988d11b620f5c78988fc80fb010c2a080868023003c02185410022304c03e8087189101f68a18d03006219b43d784810a662f1c0218541172a4ad472783db159a192c0828199077643044e189c70112329c01691532ab5004600780110122450c03e409181da236424f8031111a2ff4273407d801e2e44018866d01da2f0c044899308960d5c24f80e503ce010c60c8da91fd6417460a8bab15fe3bd402283df11ae26d41438fd50f5e3bf4128927d122a05aa008c49f01ca010c2a080310cda23448a188cd1a06085420392b5259a1b348cd851916425b62007c04300fa03b40168821002230cc0188533178e18e40f3862d0cda450c5ca8cad148230bc860800f175e551c618804507be0fc43a78f951f0e2a544ad852d14d204dc2a78e0b2d55004603e802d104203b431c81e70c5a024405d8c4f179a34cca868d03002102ee05d80912a1a010c0f3869900fa03b431c862d0a8200c4681917d259a27c4b7c8d330a0a190c5e4914301ba19aa05dc07d005a18e404890c1001e079c31688210062340c96687af15c636c402195090c0e1a6407691431d32523406e8e7f22ca34a451d8745088a3e6446584e911d2068c3fe8899065e132cb96849d1cb6553432f409183ce1a6403e80ed006219b407286eb017635f404840bb81ca1bac021869900fa00b4410862d006219b47f18a3714a23c1c3c281871799024603e80431e5a3aa2021c0310cda024413f8bff00fa00b40768821008630240f3977302e60394ae080bb1782216c02f8fa7218210b205dc09104fe2ffc03e802d08de0ff40768c03104230240b980e50086079cae086992ee6216c47a8abb15722af455f8a39143a3e6452b86412e6e19e47ce80bb09b21684baf8cf5199905ce6ae950d04fe02445ff807d01da450c5c780310cda0b841ae83af005a010c0f38c030d325dcc4108c09178206841ed8d29088a2a34860817284ff09fc170cd030f5d09fe8a188d1012209fc96788cd0f6a54346d8917d1aba1eec018866d06ba127c01081e707ae1574546844505c218b457194eb08650b865728c1517562f0c60c82e1182d1576018802d00fa2b2a13fd2cf04fd153e46c80ed07e2232408091351a6e466427488eb0346201a13fc0911b2e340c018866d09ce450c4ef8d5d04fe017a273c02d00fa44e2048c4e7012235746cb854f259e29ac07280312ef619b22a7c0310cda236487880ed00bd024696797791aba340c3d78d972a1a36c42a78bb5187a02445e6454f9a061ebc6cb802103ce357401892cd2ef24b3c46883d72a1a45f46d888cd0cda15745688bb117661ffc2a784f30aae337c713866114b618d4319810519b632fc63b83bb2b1238ac23f8b728a9f357496791432a1a2d1432985530a9d157668187af1b2e450c6ae8031259a4b3c46883d72a1a45f46d888cd1e3a095c5388fcd077a041433085390aae2d14329854f877e03160628ecc89cf139c043cd03010e1eba273c0e51aba139a28ac6ef1de5139e018866d1782139c468840719f9139e018866d01da340c6ae91430f5e4b345e088d1171e12040448407138648945d444a98e9e4592253ce330855123601081e688672e5c8938b8683ab4da4a20853903aa1982216c747180910ae340869b0cf9) (ReplayFast.packedGroup 6 0x26e4323876d22a1109e224893082af1ff41f8876509ce1ffc4ef867713c63124007842719c60b843a495eb1572383c4eb8abb1e1a26e424093451582202c40483fd042a48dc20485cf19ce24c4224900f081610740ab81d1055e23ec6dd824d1db210a414045cf8e920ac4111825b1291109e3b284e707fa0fc420387491016277c62486770ffa1ffc4f1800f14d6338c10a85cf118e3e544d59345137e296c653847b14f6109c20482291a1a4a0c8a8824d0056541c946872787be07422e7c3fd080e1d244058a6b10121ff43178a7b004e344c67389ff12621abc2e78409084e23f455d8a39137249648a845cf8d5e18bc1149151137626d44de8c9d194e345452b8cd7250636ec47e824d0a6a11ec2e795070e4e07840e84a7b8e920ac41118a7b08120944970894914e129ee158842711fa2ae44eb8a7a884f109c36488e694f73de420e4a6d87fa344c67389cd12625e1c1f08f2a94d718b434c89ef268a29142418485213219e24f1c35719c6085233bc76509ce278c3ff4423943a29d421186770ce2129a211ca1d13ae108c3e882b10855296647e9345157218cc4eb841f228e1072525c55d26a529069e5952c945f1a2cabb81e6944336b449a4425918a19dc21244a78fbe19e41588633094d283e50e89d7231a05747dc49e39ab609fa4efc7651fb61ffa4d1ca1d134615ec33c49a3943a287c3d083631c65263e069802a8bf70f9c1b388ed2d6a0e9c23b8233047a3fdc2fd47ff87e20b143ff819892ff0fc440082c492eb14d441dc9ff1406243c12c89468e9b1d3c4338d0e8d431a8453f884715d11a863a686a11076442a4a1ca1d1c3e2a541b08c410271245662f87c2920b1a8c3168a208b6328347e48a691e1a297450e8a7515161dc43ec8cc51c56469444b857b16ca07ec2d8452b84ae57ec29548ffaa9a047caea48e58c5a499c57948d7880a133c0d2814c91a70d5cb3648d180a650e400a432796a20c9c1b948cf80a6397a014c029113d16c618288ce840b230c102433b8b620cea2dcc75f0b71229600f83e88fdb0f94452400186b2000209cc8c502710e863af83a0852b1ecc14a471980da1fb201ecc2700791c3e3ac96d48dc301b451746678cce1b82371c6670e311b7633386e28db7199c36e401b8cce006a0bdc66702f505f6333817c8d27199c36d45978cce165a0f3c69303cd1a3e34781e682ef05dc0f3416d82da079a2c7c58f03cd1b0e36181e68d8f1b1c0f346cb8d96079a343c68703cd05a60b481e682df05bc0f3417582ea079a362c6c503cd16262c481e68d931b240f3470b8e1e079a37fc6ff03cd1bee37d81e68df31be40f346c18d82079a35fc6bf03cd1af635e81e68d771aec0f345938b26079a2cac70b03cd16162c281e68b1b16540f3409d8b1a079a02ac80110a6181c44a8a8914ea5a942468c49212a2a1c68a88f50de2501c5458fd31bc24f3c04e82db120a01ea014c02900a9058e3518162919f0b5c7d041098d620422466c00311ad22b6429916c8bbb002c2ee48a586ce5f22000c0011e95094e2438252911f1d7c6354889a49a535a443d36516d11ede9df897483ab1edc0ea47eb8c5a1faa440c44d17f50a5614a926e90432324564480786ae283a3fcc06f165d1fb617f9464868b1eb41a2464f8c5a193a1fbc07123d1009e0138c2487d30fa41fb408d8f720232035c02900d51f9e3d98cea8fcb0fe4907402b80563b4a116c02904591f8e02995d88fc3125c9d747c587f6233a3e1c75f161d03fe3ac80fe80ef0f9c03b47c18052303a3dfc36916d51ef61f293b28f774dfcbe147b58652221a1b6c8c906d91ebe3d99768867f124419f43ff87fe2bc210cc2cb04310b9e36b8d9280d30b9c0344573906215ca10dc75d04351ea66e297128d171a2c0f346918d22079a3c2c1b118c91a5634a81e68dfb0f1c16283f103323b5458c8cc48db30b1420392a705011a6e3ad875d02391a360cc8c4910b60ff413f85452f6a18bc68989af13fe14d42e791248d0b045ca7b4683820204741ea40318ac200c2340c3cd07ca0fb402f4023a1be008c55c400f801e268a33ac00f13c519b600790708cd7003c7704601801e1b622f5c00f1d39169e00790a88abb003c5b3454f801e319a2a2c00f169d14de007921c8a67003cab5428d801e0a32292c00f1f9513a600786fc8493003c12444e7801e34f226cc00f0d19129600795fe8943003cb30449f801e571224ec00f2c05115e00795028867003cb224431801e568a216c00f1b5d1036007916e8813003c5db4407801e30d21fec00f15f90fc60078c468787003c20642e1801e2f92162c00f18990a060078c0a84ff003c60d4215801e2f3a0e8c00f1739070e00787c48343003c3de4199801e30fa0c3c00f0f7d05e600787c282e708ccb4b416b96da125ca7241398cf219fc0dd93a88213206ca66961114a21802076cca3184e0b2400a954d0b2217ac072c5610cc902ae6ac8f308123003c64340878c3615a2010c4a506de02441ea802120922d84190826901225462010c36f094a02441ea802104220c842188cbc80430244a8c8fdb06de1294221809107aa00840e880872d8e0dbc252946e812312941b780210122229421d409186de0084252809101560c9494940bb8eb6232a055ccbd059e01b45fb4091894a0dbc01080ab058a0242055d53f010d)))) (q (q (ReplayFast.packedGroup 6 0x103c1ae814109be1f7a212c74f1d663c74212435d8e9e103c1fe8a69194e356453a8abd11ea455ca0386e70de205043ef8e930ae2286c345806106ba420410a4141861e0502156c74f0c6e30344d48a1704a24b847998a690de21bbc53a82ad1705129e3a78065080e0ff4375903b15762ae455f8f0d14ae2a548e08635094e102478e92e105c224347f390a124020742253d03b1572356455d8f0d0e9e06641fe87fd028a1eb410a9081214224340fb847519da1a7437583fd023a59c42b082e1257a074482d828088eb1d6c28c878a8847055c0cc93790845112616283f108120a34aee8425849a0b842478fbf06de1a6c1ea44238ffa191c20386eb07e221943a7842517e20c241fe87fd1ab623b4162970d088a20144018cf508462ae2212cbf102ae06641f88309080e1b143758ff705aa11d410a869707fa1d3c4328d5b058a200c7718ab913ae287453a84a7143e1f442bc8423084a11246444a338f5a09046fb8c210f25278e5f8855d06ae381410a49df8d9629aa4a4c0fd041524fe28f864d152e2d1423a8ac700e2199a234cbd10cbd0dce1aa8bf100420b82184c15703320fc4184846904fe24fc5f8855d114a01944bf8949080e01943568357042a0fbc5af8373189211ec37589e311f12526032827f091a312420386ad06ae08541f789e32f5e0dca452c55d17e20d5c10a83ef06a611bc02c8a330476229458b493f86120d4c0ab81990ffa2b341708355042a358422c83fb20d24e4458b806f127e23b44ef8949041524fe56682e106aa08540ab819906120fec818840908d209fc46288c3080e0fc403286ad127e31248098fce959b3f9c18449e3918a230c55d8ab91472356477b864311c20e1410a44698612055c0cc846917e215741ab8cef042911a618496d3042a0d541b5cfe705c10c261a9815703321ff423482e10aba0d5410a845906d60c2434b847500ca25fc1ae8ae90ffa055c0cc84690aba0b841aa821506d60c2423a806512fe0d741a9963d0cce1ff40ab819908d215741708355042a0dac184847500ca25fc1ae869708b201c42e18a97159a3df21aec6c30d8e01cc1218341057e2a1460380f086130dac0ab819908d215741708355042a40c4204845906c20d7c0e88353080e0fc41fe87fd226601944bf8801101e278c2468c4906120d7435990a1121a1344572843d03ce1a3c2f68b7495cb05bc0bb875d0476440415f83408613123462483dd080e1b9c37886ef0d1e1a2c12b8ae50f563f3c1408a71194e01144928abd0512455c1848e6e95cb05bc70395e30eba05da1aec3f1101a0d541ae840707fa003c76a8d99157e385c52b81e12329278e23482e106aa08542ae87fd226601944bf8fdb07e211a4170855d06aa08543fe913300ca25fc203869d101a0d741fe8c490dd6278c0078d99030a385a1b5c27f080e11a41708355042a15743fe8ae522660194356897f02ae0664818840908b20d4c1b58ae707562ba61058acd82aa278e2038fdb1892003c53f436b84fe101c1aa82150ffa44cc03286ad07e22034407815706c20d7c1ae81d103320ff42468c49001e095c4f18acd0dce1bc437791570d1e121c1b54ae784fe101c03286ad042a23141fe80cf01fa190c6a78a39189209ee375827a95cb11a41708157033215741aa82152062102422c87fd15ca338c0324ae58d2e09fc0ab8355042a0d841af835d03a2066420383f107fa2364407880d0d261234624800f04ae278c37886ef159a455c23d84871b120dae2a780fd09a20dac0bb4acd918a2aec55c8a391e1a356432186411b2a23842698ed693c7203476a8d99157e385c52b978688d3055c0cc87fd13c601944bf846907ca2b345718067028a1152571c3e51c0a418c568ca9708a92b361a983e5028a2b04033845495830f9488491290a421954499cbf31ee511a64f1806511860d4c0ab8199080e0fc410a835717e200842478c49158211a434e86ad04fe2b2c0f384430d1e15c415386e7001e37b476a44699582278c10a835717e20084624848f00ca0ebc0e888c502ae066420383f108d224cc73f827f1596495434784450dce003c6cc4acba27a195428c81770eba3efa499c35717e2230c1a9840707fa28d451b8a391a2a32fc5288aad25322384499844511ea10ec37382a70fbe2b262b8868a9583278c10a835717e20084624848f00ca25fc0e888c502ae066420383f107fa1a5c560827f20e628d451d8a37147234544cb8a51155a0cc494c88e127de24cc222837d0706428447b9255127a40a4189830921d20a0c2044ac18d2e08541ab8bf1075e07441a984070ffa11a4177c48f0d861b1ca49859f00e610ec17782bf180e05da234cc4906b60d641ab8065101e23141fe86eb1582310433c8a1d14a22ae494c833108d223e2560c065118a41fc2298aa70a6627b4a4c49e38ffa41444f18bf0956f28d43758d5e951b144c0e14a7f918a1bac9c188f4817702ec0bb481f903e28d253dc48f087643bc9f984c72092341a535c6c900e5082eb4491a90415277e049820b2b5d25260bd86c891f7585c75941578eca139c0ab87fd20a22fc2405d23705c120269a3840682af1d944ef84e70ffa20240ab45cf937233845bf85cf22a2088c6894809880e312437586468e931c2c2ca80148cef0f5c1ef91b103a1191e47488e70d9234da2e7c0df1472) (ReplayFast.packedGroup 6 0x1ff405d8037001600240458157180e1e445c9879282af0bec74882d081170b8404581d1165a1f142e68791042a10243368355043a07cc326865328ae033cb0c839308f64902045c3f10246194c5a280cf223e1ae410a8d472a6a0d541ed8c490f220d1410e8409072633747e7403781761484004800b0ffa055c01b8c4901160d341a3945700e61c240f8873c81171a245fa9609002a3ca426589070e6a5c2201bc5210a320b841f888f1001e00dc141840904ae3f3c5388ca71f9a2af4101877b053e10dc03983010116192c25082150cda0d5464d830988f6132c26381f30785022e18481ed03e607441ee808b17e20aec6008015114e32dc39c443783e21b44184c4cb0e7a11ec743429f869a22cca2b910103e21d0a101c5210a321e343ae829f069a515c1018072853f22dc8ac832b064a132c18095ac850717343d6834f185a01448ac8329053d00de47885210f0e1e0401b834f185a0d148ac832b20bd00de3c08787043a23c4290851905c20fc420482571f9e29c44928037116e456419584cb098e07c40f995e3078500de197834d050601cc1eb80370cd9055e1f880090176002c3a787fd02ae3124381865b1bba21e462841578a4227ac03294b3042a524c5f88089157229a44e182e10ffa437c3738157020a198c2968ddd1d4e17cc616840882af0854170940b0a9209341eb866d07b61eb41a7899903a102ee00487fd0175002e00487fd001602ee9aa84e6801700243fe86a112fe4d54032400982ae066433b897f00ca2f641f88677058a200c402897f00ca02ec624848d0612101c3fe827f0d320024140800b058a123413f862d07e2214c3a7860119c6117c10a827905c2169c33a8f87146a29a4297864313ce009a13cce2d09363a343da95068017123413f862d0e9e101c1fe81d10c02338c222845f042a53ac5f8919705c228d471689ed086d00262a080bb1892055c184848d07e219dc16288051006101c13f867514d21d3c31689ef14ee27c44f98efd146a1a6442983fd2df2190c4d486ed0dd2142c004800b0af6134c33f87df0f4e060c18682788a17142c4fa89fd0a6a28324d4c62d0cf21e842bd850b030646b247dcf8b0f5a0d3c682878a914705740af8c228cef02ec2afcfdb189110e633c92a30e5110de24686990c5a1b9caa687a10cf24634181815f1a750d760f78ad4855b1eb445f9159116e0cac192843f087605bc4648e59068902ee3fe815703320c24156835d0cee23ec1f8874f001e26a422f88ed0d961b24039823f0abe0fdc3a482a7057e02ec23d843722ae1a5455c8571114502ee21c88c9017610f221cc8cb0f1a1e4421c87b32c161a524d4c15703320c24156835d0cee0fc413f88fb20620854007840700ca26a4170836f091e0fb41e78f8511421a6c08f811d0e9232f400a858f02de14f43458fbb09e126a63a783fd13522ae48ab940720f2121c4a3893d1706286c85093ef08a6037c5568aaf137248644f78a79072a344c0fd8e929353203440783fd1ab22a549f790a116fe339c4d49157280e41e42438b8293532aec78689e691f72fc40ab819906120ab41ae867707e21d3c007827f080e23ec032897f0d5a051410a84332ec2112c55786310c5e3664a018a790de21bbc4c3c483101123ee3fe86469013251c2a78a1b2e9519de1f8880904fd129ea4788e90d9252421aec35d17e210241f8800f055a0c240ab8199080e129c1d7848f06de261c33b8f330332093488c83d48cef09fc3178631075e2fc420383fd0de21bbc5bd86771bf223ea33bc27f0c620ff420386ef0c5e1bc45bd86e71fce07441b7848f0606285c4d480451d66197c32d8a710d3614b44928f8d2f52085433b929a942f0a9c187930b0876019422286ad280526a614086e70c5a18bc318874f07fa26a46ca8a6914ea1f7c749857114361a54006817503ee00540bb853b0eb6426a4d4c6e70c5e18c41b783fd0a5a5bb4aac89ff1f1a243c10a95630cee087cb9e49878e9e33d44f78a1f0de21bbc55d8a691746455a253c35d17e210241f8874f001e0ab413f8309080e0b8412b842308f612242438d4b1e663acc31686310c5e1bbc5348a71170625042a78da114ea3f3450989571d260a9c0fd8843042a19b4a0b93d50215108e20482e12b4a0fc21aec40907e2003c3e88157033223c402f83e506ce32c422a42ad91e20c240ab819907e21ff4211806512fe203c40682ad17e2003c253835d0f5a102402f95c31ee60b82253c065094e051410a80891572455c636847b05c21a6c9de44a791e2102402f84a70fa3570c17044a791922b8c560435d88ea23c403284070f1614841ae840900be4da4af1910907ae129c1f282e0894f12047ff435d87fa05141a2821502fe02245bf8ab922ae501c09a42ad884601944bf815703320c2420383f1001e129c032880d101e1ff41ae82ad081113765ba8d4c86bb1d3c207863907fa1ff40a287ad042a11d4a0e835d084a02b40bb87d115762ae426e89ee8fa323d48ab86e708f61a3c21e86c3292513763a7880d101e356453a9081214224644ce863709be13747f844258eba3fca1aec215101a203c31c83fd0ffa29a46ac8a9521020d7485080070016261a156c74f00ca109465382ad135515e61538842855b18e41fe835d000e002c156435d994e2af447a86f1280e455c5348a750e9e)) (q (ReplayFast.packedGroup 6 0x1cc4304834d0bea0a669e584ca82af0024728800900165c44004806502ae1eac3d6840905321be4624800b092e0d1c9c281d105021b9c3fe83c50612183c398821507be0d2a1e2c00b00ca055c3d587ad08120a6400486f918920a0424b8347270a074402286e70ffa5ce410a83df06961a5c39984cb03520f1413f86dd01ba18b4321953b147e0dbca7443c58e66125ca2b9619180e467c341434b842a003c0e883f10e9e203440783fd010e2fc4225808906ae33445348a5904fe2df43a6852d19121944330817f0d710a66029800882af002400583f10ffa055c9e5829910a2219445b8c49068e35ea14cc00b0ffa00240ab93cb07e201943a7880d101e1b9c1fe8705002a0d1c9c288bf116e0744310860f0e621cd443d8281042a021ca98952f099631245f8840907ae11140448a69157256245be874d11fa14bc2428c890df22dec06c863511a5055e30c85f51169021e004800b0ffa0dbc247808702ae1d5c92a843b02de0a64039834d0576300400a85f506950a66247836f02ae10ec3ab861f0532005437d833d8b0a1a2a0abc48f06de524c30f8157088605d437c82f70d160c242c28014810f1ff40058009010e524c30f82f70612014c39c4309868e0ca445d42f7a92643bc25f88d482af524c30f815705330d1c19288ba82af116c167805304221cfc25f90ee810f002400587fd091e0dbc92a843b010e0d341a382cf209229ec1ea84c3039a00540298d0a810f123c26581f103da006c24784c7099607b40f8808702ae22ec30f807305760cb41e287350cbd055e04b836f1c9a0c941ea843f02f6031a043cc01002a17a42fa8738801700243fe82e10016055c043848d18920cf4728806512fe003c17b8459061210dc2938298886f1af43608d8f08150a660e88309091a1d5c14c862108e222fc18f80150df60d2e2f7868a853340c4204825707e20a04ac48a6f14e2258c4928289065e371c14c4309a062102422c8369091a31241f887ab086e0a045388257124a0c241a5806f00e2149c0e8804507ba0a1c10e83ab01fa31c47be452788b207cc1fd867709d72dd42644289808a0f74144434b86120fc42468c49086e29bc4b187ab05320d341a380730eae07c433b801485330a04818840908b20da41a584eb03a2076c0f8804507ba01cc09d824305310c2622c8369091a1af43608073069a090c1a596070a4e03f49ca8c010b32222c65b869485ef00240ab8087067a3944032897f091a312400782e107e21ff410a83550d120bdc35e86c1292601cc1a6840b0f5a102412b83091955102e85388bf16ea3b2217bc2e1042a021c2468c490012055c19e8e5100ca003c1f8880f12fe103c005827f07fa15943bd81d1081626ec6538a790e9e53ac37c868f05ee247467d8d94886f1eb421b477b83e619dc3bd81f3068e235465d46778c321bec39f4565810e123462482e10aca1224243847b042a00240ab833d1ca201944bf83f107fa1ff42228453214224f42e5867703e64ccc3bdc0150eaf05d437f868e8cef19dc00a84d303da0f0c2644677891a0d1c26382ad078515963fe800902ae0cf40438e5100ca25fc34482e1042a0d542468c49001e0fc4407800b04fe0ff42b28677088a114c47b8f1521422aec788921907761d5c0e893d5020e07e44864757891a31242e684228d130854170866d07b61eb41a781d1214e2dd45f5467786aa3944032880f0aca102c0e881f30df21cf22b2c48d1892103c1fe89bb136a29e468a8c7711fa0ee437391fb05ef2304318862f0d1615c43ef916904020bda19ec08702ae00243fe84e70d7e5022159c9e719cd0a7e18182b2810f055c04389d100c9021e1f8800b02ae09fc407829f067a021c1fe90a112ce0fc4170840f0c5a1a8c624840907fa3f3c4a18a68810f0a7c624800f12fe002419e8409001609fc35183f1101e02cc46c862d02ae0b841fe87fd02fe1d3c33b80730c3e021c2b287ab1f9e352c1408a6906aa0d7c51b821515ee11640e8933300a650d22b2c61f07e21d3c2048c490c5a0ff445f88b5068e5cec00a85f50be6526c2b282811a963f3c1af8a69286a28dc06dcaf703a1021e30f840904fe076c0f681f303a2013c1ee80db0a161eac28e8471117e021c1a385f3002919de0bf827f0c5a01c41a686dd09d6076c0f981d107ba036c28585498c423dea285c1d104fe531414044eb9976562c8ac8c01002a229c65b873e89a71eb41a781ed1b8e562a19ec97f01661eb414f815700121ff41a794331b8e4564a499333050607c419e429f92fe384c0ab420399b656220abc00b04fe0b8400483f107fa1ff45f8855d0116080c273806502ae1234316874f1dfa27c44da89f3053e134c1a781450d120854b04934917d60742269c27f091a18b46a58408853f219c43487c9114652d20abc3f104060194406880f0aba2fc4005827f05c20ff46248481053e1a8c0ab8abb0176113c63690df1a32428443686f512791286a59861f28690a7e00486f9053e1be4b0681f10d821cf214fc6950d1e1af414f865a886f3f3c204441f87b6074214fc4eb24b9080e00487fd27ce23a2045c7ff011600220abc62d243227bc3ab87cf0f9a38cc73540bb93b22aec20f841d02be05743e582af126223f4379893c801702ec004800b011725fc7288064801702ec004800b006f01bc03894d08017) (q (ReplayFast.packedGroup 6 0x1a440b78bf0898711ec24084c529262fc2260c00f264d004e2e587fd07ae123410a8879030238bc45e83fd00ca11ec24a82810bf218645f884070d3a41148ee95bf155e0ac415582af002605840af8b830a9e13d45bf44bf80e605bc34744bd85ee12ee2c986fb0d1512ce539839488e303d4a64444388b61174a6844358de21bbc479889d05c64c8c3b3833a8837027434543cd9a6e11cc22f8dc5164e187cacd94e72d062e221e2c11503d2503c488870b03b1062e5aa818a86bb054c82681e71cc243e42b3434b88521ee41a789ce85f7325c6dc42bb9fc21d0a15cc6430c9218b4279848d0ace3eac624429992ea36f214ac16f03cd0a2e026851306ba1f9a101c6bb24dd030e5ac87b30a3e193434b944711924af45f98aa30eb6030cb39852d0a7659c432f86e70406019455192bd0f66511c3ad96710cbe59cc29d851f165a2fcc464864d0d2e2d644d3821503a2312424696091a8e553433394ff22060d0c2e3829505c21e4c262835507b6086e10e84451ba5080e1e388f515762ae47868d592bd23664afc84452e5106d607895df04360ae4a6841b19226289a0d4c3df2cd208520abc62d0d15022e004808a824309041f395fc81f705dc34740c7a6f62fc205dc62d07fa28744d187a117e20554220408780e201b436e400b84fe2aec55c8a3913de45143218353042a033c90a80fa8013002c0048157010e09fc06386cf28ae139c1a680bb270a048435086d10d9a44a432f865b0d724ae2090c009010e09fc063945702ae1ff430c843509f502ee043827f0012031c36784e70d420a0400586d10d9a44a410a83f100ca2034a2b834d05aa1aec1fe87fd08f6126c24793cb18922fc4853800f0112112c1ab87ad14d202ec3a78a5908121e74970953313de1bd431a8ed8818f0024043827f0ffa4d54004808704fe055c9b984e70cb61ce473386190a7d021e0ab800900161ff40d480c711de0194090873f0c1e187c30c82152796132c264834d068e0f5c1f78073002a07440438bf1023e33440b481d8824306a43fe8009018e23bc2738157001607c40f981d1010e2fc4090849b092e4f2c25d84b922b2186445d87ad0f5617bc17d821506ce0e9420d9128824318e40908215163e12fa090c1f303a207c40ed88ef00ca02244ae844308121fbc0da8280818f06a431c800900160fc43fe869703621afc7f086d50c5a0d34101828b03b607b40f981d10532131c1eb83ed07ca102410a80dd0a161eac0cc822902420d4c1ab8bf115364c2c00d817b057609a40638e1c85331d3c0f981d1091e2fc414c8e5504290a663168afa851700240d88fe1069a1afc316800b0d2e06a41f884cb1d62133c247821507de2fc40e880dd0e9e3e54b3a4203917e429c39b82988363139c0d481570012002c3fe82032e220a2c0d888bf22b21cdc55a41b18516312434b8639065e0d3c1a690cd05ee46040e881b1042a0f9466484548517312434b87ad219a46040e8834b065e0d3417b81b1042a0f941b383a5047708ec22a41b18c5a1024140804507e21d3c03280dd07be0bec5f8848f15de43d451a8a3b03b63bf44cb84c905160e0c0d8434b8f5a102414090cd23020744022863907e2030406e83df05f62fc424784cb03b604ec9c9896085f710241ef80dd0502011403280890896257426140c1842a0f941b383a5047603042aa42f78d7a1b04039420389ce055c004800b0ffa06d63d58621117e0d1ca19951d009e11c4b888ffc8353055c004800b0ffa0bdc59384e7035218843d588bf09821d020d4c1a908861024b888c49001e2c9c0328445050243348c081d1008a080c22d846b17e2085404483c507be257455c8485036a23f2101c63905f606a422190cd2302074420482812e2231240078b2700ca1a5c22283f100e61af41a581b1014e085423c80dd21de2bbc1268203146906c6316804507fa0f5c1f2821501ba2bbc69490f5146a28fc1ad835919b62594a998b7d026e06c476c434b888643348c081d100ca111410e877d06960f341eb83e5042a03746f18aee879b18b422183cd091e3dcc23c43cd88120a04866918103a2011431c84bf099a03741ef81db21e90d2e1a384bd09660824b9c90ef08f10bee0d484432e222c9c1a584bf06f60bec03984790b865c7c1b78793097a2b741e642fb869a0bec853951b0f25110e72f83ed0f5a50cc04d80511e5e01ca17bc52702ae002400587fd2e220d2c17b8e5f07da0d3ca198b228697125c259915885ef149c00580090ffa0bdc45a88b70c320d1c25e8a0900290bde3fe8009001618e41a584bf06f61024b888c49001e149c222973b08860d1c1949385117e371c17b81d10c42560c5f880dd07be01941ab8391011226d41e28ab913aa14dc91f44438696055c00580090ffa005458580870885149e1a584450c72055c004800b0ffa1eb43d58409219a0a048c081d1010e01145f88443279612fc1ab80dd07be39cc4de896309871fbc09b81b1078b10241ab8e73137629e465383f10e9e0a041e2862d0c6218bc7ed874d2a6631240078808897f08541f2860f2d925ce4184820888872fc40e883f10e9e102422280970c323c9c39f84b5097e130489d88bb22fe1a6c2f786910c5a0f147b98214878b03741ef88d28697055c00484e71a6e187c39c41578012002c3fe815709ce4f9c4778fe10e66) (ReplayFast.packedGroup 6 0x26ac7138a891572296c53c88971dc631b43b88b410fb62e1499181eb8446175a0ddc66d05c2004c0cc8c49093e0b1410a83d718ea00cc582827f03d61b2c0dd41eb880e0d540e9c62d0dd63eba0ddcb0503de01340738f6906ba533c32c868e833729746ac8af883171ae442485c10575039e0b792650356039c2c681e682d33f8415d87f90b8201ca071c04d1ed214dc0a98015031606948ff401380261d94170866d07ae08541aa83db03a207ac6248169069e20dc4238839104a01940f784c307e205fc0e883fd0ffa09c40cd8b7517e20224225942d2b7e477455c8a67155a06ec15582b1055e23dc68c89b9127a2e0c3ea894b131227bc1178d13017a038a0cdc1ef069e1ff4262844511be2a9c68a800f11ed05a60f58c4905c208541ed81d106aa004c3fe866d07ae0b140e980650982101c0b481e903de005491e834307e20f1c993819b154e345483c8ee308f21b9c0c087bb0b761a2a0cdc06511be115c2228b75098d05a60e98065042a004c3fe83d702d22ae46ac808911be2fc422284ea82d3074c0f584c1080e01941628c4905c208541aa80130ffa19b41eb907903360d0c00a84790f7613240b4848117e21174a49923d0b760fc41e38ee3264e1b9c2b24169880e4c4c47c83f10dce1bac91e81690d1d11e63fe847b16ea4c4c47c88f71a322fc41f886eb10c624dc5c1844b285a56fc8ee923d12da267c556827702fe26e490283948337101c26784cd26fe0bfc23d8b7511f211e437386eb03361a3a260c1d300ca07ac1628c4905c208541ed81d100261ff433683d703e6130400a83430ade2ae42cc8d91098916661eb87fd042a074c0f5806505c20f6c0e881f30026130400a866d068615bc55c82c5189216640f581d318921ff4032937f07ae085417083db03a207cc00984c1002a19b41a1856f15720b1422e9493247a17042f483f08adf356404488df17e2111424884c489830b840e9806503d60b1462487fd0982111446f8aa71a2a15bc41794930b3347945f8456f83d6074c62487fd00ca130422288df154e345417f937f05c208541ed81d103e60b141f8884b1dc617042f144c18cda0b84009821507b607440f58c49058a074c032856f03e61ff41eb93c70b3248f403983f1146217042f48ab91ab2115c3ab93b7098209fa2f4cee30bc71b9c39d459987ae0b8410a83db03a207cc33680130126014c29b94bd167d15be5ba8bf101122ae48f241d385c208541ed81d1002619b41eb8d65108211cc2b785990daa52bc1a180152842074c6c586248b3320b40f580130ade11ec62482e1042a0f6c0e88d6503de0f1c23982c50ffa101c47b8abd1f32166475c82808b330b8410a83db03a219b41eb804d0f6647fc29b80148adf0b8410a83db03a235940f7847307ae132229bc1151ed107ae0f588370a6d07ae00996090cda0f5c0f5834f1072060227ac1e91ad2045417f95a103b1107602687b30add07ae3fe82c507ae19b400982e1042a0f6c0e8960903d6101c03284f5083a4a041978f4c89eb01943fe848d208a2ac452b869d2c121b9caa687170686131c266818103b654ec3958e430c0e3934140804d0f660a8a20ec48d208a2abc7cc82c520a6241a0f5c1f3099a1eec1a180150e1207aa009c7fd05c219b400984f5091a08541aa83db03a214dc03285990e0e07cc35c955f04fe1a8c2f4890708f612545f8844b11c62a9c4ea841d054e50d430885e310961d643fd45e98e0e21f42f48a310e7d1ae61a482ff295d1666170821500ca0f6c0e882c5012e101c2cc82812a9a47dc32f8b2b0be614f42b080550eba0fc456b87fa8b330b8410a83db03a2123433687b3009a41145578f99012e04f4197889f0bf214ec2b645379aca11cc30044f580260b8433683d7189213d410a83db03a214dc14087b316a609fc2cc86b91ac91cd602680970a7604f484f856d221e0cbc82685f90bc6226c348867515111ae60f78473012e025426484af291e1a0e0d3909e8b331ecc02687af0ffa01947558aa71a2a166442585c10b8a4c722ccd23d03de166447c90df08f62fc422e84c88b331b9c3758593213e069c345453780260b1427a8c490ffa14dc91e8f510dce1bac2c98695033a1a2a2c2cc650e5514de27a8013058a0b8410a83db18920f5c1f883c70a6e0154032456588f61eec3454537858a07443fe8d6503de14dc55088f68a6f3594239847b099111c603684708a4f01343d98615213e443c83644f59892004c170866d07ae0b1410a840707b607440f984f51aca48f403283f1078e130413f85270a6e01cc51886110e7514de3a787fd00e20d24261954116721a5c3518ac8898348f41e38d6500ca07cc16287fd29a222bc1a484c10f06130c32686972a8113060f980710692448c26184c1049a1b9c79945278dce1bec351906689eb101c00982c50ffa01bc03684f5065e394442584071ca20194170821507b60744624885b097a02a413f93b715262aba27ac2e1042a0f6c0e8866d09ea142e239862889eb004c16287fd00ca0f5c170806f042a0f6c0e881f31892130c38084c183e6216c47b94a92a81004e3fe82e10cda0f5c1a787ad106e211c41c882502fe0fc400984c1042a101c1ed803f03a1130662483f10cda0d3c17083d7042a01941ed81d103de13042618595001e455c3a7954115722ce434b80890ae2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x500c5c1881908a62dfa2a1c62d0dce180c1aa87a50a5a150c3318a351472041468a8c77155a0f049f18aeb20fe347a308c065058a0b841f8808b124e550455683b101210c1e2fe82e1042a01943bc8bf100661c6c008866d07ae16ec1f8808b20ce55042438259891239920c6c2e1042a01946248033000e0b14008866d07ae1de45f881f307fa09c403d808b102206642dd8259031a2ae455e8d591f324bec470418da7c623d437a86f30319096603d877917e2200440c881706aa0ff423d8b7511ee500c2e58abb15722af42298f111e1a28747cc893500c2227450d8ead060e0f0412c91c11b5a244c2bf80b70cfd17a61a4845b058657da2ddc75903e616ec5ba85e908b64f1a2f4c1f305ee17a404e949301ce01ca2f4d69f002a1bfc34545bb8b261b8425e418d80f6206440b8085170626cc5bf833708a635c444e40079892019414082c505c2085400880330cda0f5c2038607000e063437886ef0bd218445c193e315722af455f80891f32295c5f8872f058a0a0430386970d5a16ec13f4611842a019462484070bd20b14140860707fa184435986b116fe114440c90188c23004410a80651892101c33682e100660f5c003818d0bd20b14140860707fa09c403d881710322dfc229908128062abc5538f991a2a10d22f4c85b058906361628281080e181c03283fd0196063434b86ad0d6209fc2f48b7f1e7e2baa2f4c2c50502101c303806503f22ae455e80891f322fc442d85bb912a292444e808b03320cbc733864d0ca2148407a80eb00e6524c160459990c628aa0fcd3e320f228ac47a418d81961cac6d98a51149e218c4308d591a2a2bac46e907916dd032e84086b31e69001e203806505020b141aa812304e2076c065805b08a642040ee818d03122ab45578aa713723c447cc83950b320b1468a93e30502181c377808513660cec75b8d1527c61bbc4a0898b12ae2044117800703f2042c21a83c08197101c03282c507fa048c065871f0de21bbc6328863090e550440b88191fc9032e2038065058a048c2dd8abb15722af455f8fd31ab23e645758a57058a0a04203860707fa048c13880cb0e4916ee9f1907911ea2184632459990b614cc47a8445157a133c7cc832f254d149e23a842501d62c6a065c76b16fe24d43568fe5125626bc4fc807f008e0cdc06590828a1752bc47783491fc113aeac483b111ed130e87e84c10ebe41ba260c7f3192a0274039447188ea109407d441f86962aaa1d9c52701c5004e47a8ee70e49004601980111fb6107c20383b30cda00cc008816900ca004c10a81990ffa1304238827e898319b4019801102d2107c624840700ca08541eb8013069e02fc3fe82e1098220a484981ef01ea130c2758a6711f211142258ab917e2533436380e689d71b9c37586c70d164b7432b44c18cda00cc0088169083e312420383b300ca004c10a83fd03321ff409182e107e2438452d8a63193a271468a8a57155e3e8c1da93bf210223dc243848918d111c63568eab155a271451c86410c9223041c68774883f00cc1eb866d0026066400882e1042a0d541d986b9083e09fc1a7944b26fe07cc3fe873d0df218b43a38e26883f07cc4a8847100e50ece01980111fb631241d983d70cda00cc0098011069e02fc274937f15010ece1eb866d0066004c0088215069e05a403281990ffa131c314847b21260fc48be915703362ae20b4c34f0a16371205fc04d0f724fec17e82a480670b8420f821480230ecc6248013017e0a0416281990ffa19b426088c109d605a4203801122a609fc42d8f80802302fc14082c50cda004c2758169080e181c17081990766312401984c1118208543fe83f1078e56e475c801115162a2454382230456271453a8d150ede1f6c5c285d71dc505a60f98169031513ae1d98013093d13061d98013093e02fc14082c50cda0b8400981990766312427584070c0e048c3fe8271006613045038a8915723ae483c8861078e24f48a9892909d253c2260c013017e0a04170821506aa06643fe8a1f22fa454c13f84e909811596a668a5089d707cc0c5849f02d320d40b444c194ba28dcb75923480671ff443193e315722af453a8f991d72225c203832f060a3314a57803307e10ece2468013017e0a04170821506aa06643fe83d7076609fc862950d07e10ece1338845076611e676d84068767099c032848d058a08543fe86072a161a747758aad155e2ac442889c51f32295c75b832f076611e423d849517e256fc8ee815d02c2057c16b88871f4911e648484c50dce565a1d9c2ff115e213a133c601037722bc69b40bf842a004c0cc87fd05c219b42a081bb091a099c203847907e221148be80bf04fe0b9c0adcd370c0102fe162885306aa0ff431c862d0d3219d477e89f1118e389c7c38a6914b627cc28384ff0bb60a344f3877113fe0ecc0ad80bf121d11e6a8681ba84cf3b6c0c541bb8cda004c0dd818b2366127a0c5c1f3031621120ddcc490a820b1410a83fd002606643fe82e10cda0f5c203849f03760fc41e3900d22fa0d7422b862d0dd63a547718d7515762ae455e86fd1e1a287453a8f99059a0b5c1334457809a1ff41ed827f0d8a364c326807309e60d2417e90e10536296c12683eb99b636da1edc54107fa18c43178da31c6a297453a8cdf0ee22e1411183eb26290d761aa8a1f1dfa) (ReplayFast.packedGroup 6 0x4fbc62c88e1126224d41c589fd13f208c4b7688c119ce096c3d340838f8e056c03282c511e2001c2a082e1042a0d541fe8011006619b41eb849f0eca1d8c42d827f11ea2aec55c8a391e1a35640448aeb27de3164498893512ce26744fe8a1113f2058c20386ad0a660e2c1c48231118218bc673825b12e21e9c15b80830a6908c651c91de82c72fc450e87c70b7618b435191c102c6190a0adc0110a0234dc4768011220e14040ad8c4904fe18440cc85010cda00cc008800709ee013416282e1042a0d541eb86250d9601cc1a485d90bc6076c1fb823105721b9c23442b98cda1404365807300220f5c0198007009a0d2430885e307ee08740cc82c510b60f1434b84f7080e17f447a8db3157617e44e28a391e1a18fc15c45fd8cda1b2c039801107ee08c44788d370bfa1514314867f2d0a0052341c67f2d0a12ca33fc8c90ebe05dc22046298d9601cc04b849109662324a56462583a6101a308c5011a6e19b40198011000e0f5c3d7807303de1a0c47645fd85c208541aa83f122fa44dc77145e3a30a522a2ecc04d22e23da2280c5010dae09fc364862d0b8601bc16285d90bc654345f8866d0066004400384f7080e0b8462486eb1fb215143a290208bc7117c84845d98dae09fc364862d0d2e1674170821506aa00441f8808b10a61d3c4f78efd14ee43ac82885438af6022c3ed8a350c5a2fc415882ab004e190a280c01111cd13de2858b272372186c69b44b3858655cc5ba86872bad07e6375862d0d323c1c5298a51149e28e450e8d150c8219e477188f503f2140427b85d9223911fe2c98b7488f310d447b41e38c0e216c5458a9114723c340c68a571d12037c783872f0de20c444bd81e283f7216c1fe87c70e9e022c7968eb90de22a2c5448f0d1c1e0b420c6cf0d1472216c744864311823cb437882d081971aac9698648800f032c624800705020b84008818d088a34dc22f8bf127ce1674162885b07fa101c30391e515762ae455e8f0d13ae3e6480782e303f6191a0c6c01111d2001a065c0070022414424680070022441c13f82c50196101c34c82810c0e18b4170821506aa5c740cc95090c0234dc65c85c3222a0fc4045867510a64c7a065c011006619b49f3850a800f001c03282c5031a11e40cc881101963b6c246806505020b142038eeb10a2390a065c065058a11e40cc8811000e063424a848d050208541fe866d04e20fc48be89e503362a2456c84070c0e1a74a858a5f1dd63adc7368aa70446214442c8857066e140c4f68909135a26c475686e7127a36b406581af0cf511e6003818d092a019414082c5002211e41f88055210e101a23cc75903ee553494041f7859221fc3fa418d831a0664032821517e20224534844b000e123414082c505c20ff400881f70116205c40c88010eb207ec23f88510fea0a9c23c967888ff2fc40448a6908960d544f384b32cf25634b3e830f076211fc4cf92ab170512ce5f8844b091a11e64ee8ab31a2211e2188c9e705a21d4448942d193ce1e7c3ce825d1db107ee0af815d02c22dfc49a8fa513ce244c3a8852f0f3907de162828100ca08545f880891512112c003848d05c20d541fe8033024650b45cd8aad03ee4774adf81fb06220c1480d41fb82c2057c4dc844b170625044a6856f0ea607ec47284b283ef08545f88065285a2a9c4ea8aad058a02245448281173606340cc8a690896001c24682e106aa0ff400880330cda09c41d8847d08fe0a3449e89410eb226b4168967902c2150c42887f3165615bc0fb875311ca251413f821d180e5f122b7cdad191e244a2a1c9e71db21e92168c2a70fea214480d82d7066d0636032821517e202245448a69000e123414082c507fa0b84408942d155a2a9c4e28823218e1d1c66a8cdf0b4e088c27c8635136e153c23f95be800f0b14624885b031a1a5c019800703e631240328281058a085424f82d108a22bac40c8aa7203234542fc85e311e90b4634b80331892019410a80110cda0f5c2a18ab9157a02247cc8bf105a2225404587590b761a8c13f8e6716390b4603282151892150c55c808917e22af47cc8a7515761a5c01981f300220b8433683d70bf217f430182d10c221a8c13f8e670e7650742b7808b0eb2110c9c380528adf07cc44b832f0ade014a308c3fd00c2286c38d806505c208541aa8011006619b413883d70b7631fc1f8808b243250a42be8ead060a1f72168c27108a61aa430882d08a871a5c01981f300ca085400882e10cda0f5c9f188f511ee31b43738bf10a8617e439d45438dce18a41fe812304e218942a146298d2e1ad4353827f1cce018c07d462588a61aa480c86118b76022a2a1cead1a3e2dfc44e892b1eed0c1e9f188f516f223da168c8df20362a9c68a93e311ee0cec2448766831b001c624806505020b14170821506aa0ff43368271031a17f430183070332204446e9541155a2abc2438489138a26e47cc8085127a225c4d9833700b60b5422882df0eee0e5427984e9019e0b42183c2c518920c1c30185fd00ca0b8410a835507fa150c47a90670a662aec55c845108a63c3450e893500c2279c8e08a1b1b5a57b22a1c2c518920c1c30185fd0bf20b8410a80650ef22fc401981f307fa004433686e70dea1cec30885e928ae09fc312854314d2329c6ac8abd15d641fc9f18d9b11ed18961d8825d2a82)) (q (ReplayFast.packedGroup 6 0x9cc0888408884f1b2416287c7011612346248471157229d4875857103ce055434586e70b5a4f3c55f8a5715763c344dc89c5080e11a413f874f0b3a109c5f894091082066466f8ef10ee236dc6ba84e908120874126832f009a101414d442793ae0ff415582b1228a00145368ce7084e403a238c48d058a31243648ee30dce1002234c6d72a2e441a050ce5f0e46028462e440191ce23ac17f868b0d1e32e4ad043f78b261a2a1d8c45906d20eac1d383f922d65a220cbc619003e507487e89c10596065c22e85ed23aa1cfa186c01f012e160c167403383a20b84019950f04290b4604583f11892003c76a874f2b122df456987d9279e1bc418684db11510a76059840703320fc4b0d8eaa841f1af417b94b3069a20ac1e584ce83d30a6c14e87b900a1056e46487610ebe52c2076c2412b9631e206ac3a728624da2066c3a511924da43c88a2f0a26582a01fc6a32aa1007601e8c6e802305bc15190fd02ed001e0038fdb01da19b4003834f05c2004401983d71892056c2238065019a2bd45f58445003a066401f88bb0c3e1864a4980d505461be40b1c53f0cb503561408747042a2fc40448a6917da270c23d835507fa048c06a816313b2276c4ee89c513de27cc55993710c5a09fc0f4807f10e20b420f4c633024607a410781ad0dea005419187f70ae24b74986867c841f2dcc4a0940b12ae042a0f4c15f02ba19c45c188e3103a2dfa0b1c21517e202245348bed13860ff424e965d02be0a9c16887f710e2165c4a084d112ae2dcc085940a81ab18d40b08de6807f2fac57a834f2d2a21d49d3870509262cfc33194352a763a448da88a7053900765f581f3069e1eb4616820f2efa00fcb4a93a700a62cfc33188d7003a14fa066c3d70cda00cc008800701da056c22380650f8e3124140834f042a0ff4170840703d2058c3d681990e8e0fcc17d805b01aa05fc066907917062dfc1da881d04563b12066c0110546001c223806501da08540198abb157228e40448bf1184e50742b08177019a033c075827f09d2358a151c58d0ebe1fca0bfc48710e2097470640d5a1022a9c68a87f121022a9c68a90791562295c1aa8747155a27bc78689b9138a1acc229817f07e62e0c4a0893705461b9c1d8874b072a335c06a86368763267c3e3827709862fc4240914e85471d1c1fe90df11f22fc41d88c27098236e43af852f200602b45f7891280b71d1c1f9806506aa0ff434e86eb2ea60a8c02d845320fe14cc5568aa710e227bc68a86350c6641e42a78b8316e6088c4a2899f056d0a8e375874705f60fcc1518aad1576479c83c831716210a8e3a382fb138a0a8c1e6c81d04561dc2151c3550e8e27bcba98939126a0a8c4d28dad10e20adc111825b12dd0bee9df8c6126e10a8e375932711ea0a8c55d4163869e058c45c42a39e1a1d1c40d89ef13ce2882107c7ad0a4d07a6223840700ca2144b4a8875010607a408a8bf116ea1314222820f03b205d434e86eb0a65083e20380650dce1c2c34e853282c7111c032834f042a2cc4ba0806f00e2184c1078bf1010621440b1420f869e2dd40b1870d2d29058e3fb90fb230a1d64107829c82b7312407682e1042a003c0ad8bf10106001c00880330cda01940b181f30a160f345f54163800e01945f8866d069e004401983d70546133c26381e902c50a8e203800700ca0fc4624800f00120b841fe8011088a191c240874f0dd657ac55c89d714ea283c807815f0841058e25a959b095e23bca2794e682b7001c336834f07ae056c856806482b73124007800700120fc410a801105c219b40ad81990f5a058c344840682c7056c0cc840f0e9e0d541fe932705462aec55c89ef1ab229d49719081096e237475587db123224e40b19263134a0a7c3a442a3a64e23dc76a83b10dce058c44988dc82c71a5c356847104fd056e3a7819b14d22ae427540ed8cda001c008841f0065020e0449410800f0b8410a835507fa0044019866d07ae0b14003804d02b601940418c49091a058c13f862d0d460bec20383b703321ecc1c482a32ec2496c5f8808b0eb258cc3fa80ed0fe50a8e3a2874f07e258cc3fa87f301da461415082a3068627221c4c1e90a6d0bee0f9909f071210020b1c0831892001c019866d07ae0ae40b181f31ff60d0cb7a42b98ec6030a0b1c083189212340ad8065080e1a74019866d000e01342a082c505c208541aa83fd07ae0664408950b155a2abc4e28f0d1f323fec1a18a2d0e8e337c863821d0446496c26b829b0c6a093417d408382b623c424f8083078e022c1f8815b00ca0b14019866d000e0b8410a835507ae1ebc3d980c304fe0ae483386ad0d46058c20342b98f66150410a835507fa0ae420381f3213e038c1c4c1a70bb10ae63a78fb50d5a1bc43778aad2a82496c7018f0d090e2f6c6ca416383e60bdc071c73501c5020e0ad8065006619b4003804d00220f5c04186e702c61a5c15c87b30eb2372c13f86ad0d46101c2dd81f31b16533c34742b982b623c424f416382b623c424f808302b6001c008803305c219b43d987591b9609fc3ac87b31b961ebc3b28065058a23c40268541042a0ff41eb885b0ef22fc40b188f708f60ae420386eb071207bc3f3807309de0e2e04e960e8713132422e85d885731d643d98dcb0f5e01340f98119076601ca0b1c35515762ae47868d5915d6) (q (ReplayFast.packedGroup 6 0x1bac0fc88f505022aec3d98a390f1610948cb851303a21584145431f858a312442d8355080e0ff40cc874703a60b045f8848123ca3c5455d8abd04b627144dc89ef1f3254a47958ce7186d06961738d3703320b14326865111da13cc0d287fd19be2fc43748a5a818b126c48195211c5a09e42fa8885063e441c8068a411a6e4dfc2e28655077e3cf406243439c5a126c48185f5106654844428685068654c4bd0931882a70fec0f780f302a51b2e8a980c28d9335dc2378f9b0eb220b4a15824120624da47d88b152c16145c62f960f0db643642fa8fc30d29148e4168759052a148c89f44b390762f7a14ac82d052a277c36484b28d0f20b4323452393be1b2c36494fd2c16148c3f9960f21b217d49f28694864f1b14347913d0caa146419381010efe232a07fc9df01fe428c1218239151a4da2259c7590966164c37045b78d0e4da423795370482454c3879394864f1a2c47685b71a6d0c6e18d94ca84130c9c1048b508c3b1d2430e4707a72a469a37fc48f2615184608b8c5d07122db460e4219822e329c7d5866482eb117c2478a9b06de40e4a56930b059208640ba816f02ee005463a80730ebe1fcc2fa8610857f0fb42c088a1057e154a374cd1523c91b5e30384348d731d2435c46d58c5a1a644b44579a626215423d857919891b4e22f903906d231bca5680fd048d1afe2c686948d730fdc347817500291a9623783691bd6252471446898b1a4192064d76f01923b92341c68b0d1e2cacb2a42c1852a117c36586c918ea01cc161834905821a0a14ac45f11da3c2c14a858d0b261fa4a0e8b752615185617381d525ed13de37386eb0d8a135a0c5c4f72366062a0b2c68907da185439c86d302ca50e49e5468987da014c24b87e116da16040b288c90cb244d230ac3ed0c2a186c344469f88de0d9ca9387e11fc2014cb3495cf0e711a269e5816483771b3c98b81bb11cd1a1e237942a8037006c7ef467f8d7e376200dc6d52366006c2fe46718d9e376217fc6cf1fbe454c3238e51262e0bfcbab8d37145e5662336d7190fb518fe268854e8c53243c31446378dda06cc394462992aa2e0c0858768856f096c15b89708c4b47045708a1e88e71ba423944659c8a0a02105d4a108ca0da42fe8dc52c7a0674105461d8c221a3c365807281d34da407483a88c2752849a789de8c231b2420d4609a6ea1b2c3649215212117f623288e8894f523c25386cb1ac91416316874f218a1414722876f06ca1a945268a5a8bdb339c49845e186b600ac876877288031afc37c84008bab1be47df869b0cbd05ee30d851d02f5172637985d50cf107060e08bd68b831be432d417b813a172200dc46506d23f8435f90b5003605ec074850a8b63297451b8a1f21da335a2d6ce6511e9169637f80148a6f05b434745278482070a165c2cb0085146e53a867521d615c4288c6f90d7e1a2a285cc7101fa44ba280c35917c513be1ab8dad1c6626847c7893489d71a7c92b44db90263aba233c09d03ce004600881752d29069632685110a36069489e846689af4b7c3454467a922507423491a111d9069689e84d7034a119c1df8c3889af3c2c93282bf80da30e200dc2bf192656bc00d417b803e44bc0bd8093211656ba261cb0900e512d602881a1054912760f9895088e71bb45c14469909211a2238d17d07fa101c0cc83f10116214c2d8446980e63fdc32881a511d9109e937851f0f660ae44d3884724f21694039861d05225c7a20cc7c70116153c19282b11f6e29a2192d2e10a9d06a646284190cf5055e3e3808b07fa1f644f487da818f09fc31687c701160ff44d589ef268a29e452284850fb610843528b7681830b845258bf0801721943e3808b0e9e0ff421381d103520a0406386970d7e1b3c3698fe1164e09fc3168e4503324dec5f8800b15b629dc4f7855d06ae0302063c157064a371423981f1018e08547ef855d1d62183c1a380531e4d031e1ab80c6864b59a4a04821506070d5c5f841579ca20a040cc88650f8e022c3a783031ab609fc2748c9f21c2296c37c8cbf164a055a181c1990f8e022c3a78e2709e6193427441a986061f1c045842703a206a471e8dc483531784204966911de502472881a9042a11145f8923903310c0e21385e1009e1024310886511e21f1c045874f07fa1afc3678fe1164e182436a827f069a20fcb9d862d1ca20664234888b06060cac1928301043a335452d8d1519b632fc77e8b7d25c21f649e78e2b06a6136c554930b17e111a60cc827f0c5a21943e3808b0e9e0ff42e585f30ace13cc72390e11c4e13440bd8a5b1a2a336c65f97151f9e4b849e782e115522a6c5f844278e9e109c69b85cd0812356c13f81f310ca11a44778743106e22c430c81992db639ec405821488d3356c13f81f30d7e508c31683ef07f60b8478c8214884f07cc36988d485771f1c2d6846900e20b1421381f305761b4c2fc85c1170259a422f821517e20d5c0f9827f0f8e022c3a7873d0dce1be433a862d15122ae49a288992bd611ec197938505c1109e20384710dd6109a238c4070f8e16b4234827f01160ff447a8ab9143a29d49e782a7084e19d4316869906a62ddc33d8bf102aa117c2204427858a1f1c045848d189211c455c8a7521d615c455d8f0d138a1b24234874f0d161b9c213821508de23b4420819919be1dc46db8d7509d2) (ReplayFast.packedGroup 6 0xf1c045819901c6101c1fc82c504e209fc7c082810222074435281a502661b9c0b295db2a4e17ec07e97570d2904368a98199014211bc30080e3080e31241fc82c504e209fc0868541022204cc160816506ce576ca9387e101fa18720b2cc4917e206643a3885b04fe0ff4170855d18da05fc55d8ab9157a2afc4e28f0d13de383c7cc8a571b7a36dc4f3862f001a138c346413390b61bac0e986992eaa23d2086c1990e8e0b1423786011892216c1fc828103423e043fe88ed021a0d9ca938dd10c5a277a086c46f11da0fe417081f913be0d2411e854c81c706ec72880a1214a45f40cc846f0c02312433f83c707e2022c162827f003618b45f880e30a821a7c2ae80c11c4e19b47c386f30dea3a3c15791c281c72fc413f83fd0a0a0a02050c0a11ca202848d980a107e2022c0cc8215058a038c13f813307da5f2c5f88357021a0594140413381c609fc05092c918920fc48be83c70116066410a82c507fa001c17083550a36270c53488231b6e279c08682810316074456f84010c5a19b44f78e2729d629dc27f82db1c5643ac27085d702824d12086d321218a296c2888cbf29c1038e0dd80a1842a0b14050848d06865434170808b07e20d543a7885301c62f64a84827f0c021a5c3168d3708be27bc77e859d14ee150c87540e3858a0284a8683f110a612343a7821506860b841aa808b080e0664071827f0c5a1a6433689ef1dfa3e1c71382a714ee14b4279850721d6150c2b88529261d038e0508267220d02860868c4901960f1c1f8808b080e085416280e3014209fc0fd86111fce0a045f888a5115a04ca0fdc3f10e9e1b7c1f6876504e231241e3808b080e0b141fe81d104322fc41ab8a3d02660a040fd8abb15722af44dc89ef14ea3e649e782b1055e0aac6738989135a08bc19b915117ce226a0fdc7b3233e3b5447b86e708f616043ad85390a26232c332878f09e213b408f83c921f2163c1698569002a0a4419641338e9e0fcc75c8a8b15122a1c90c89ef14ea3454318932520ee2022050c10d01960fb462483c707e2022c20382c50d960a044568eb90d8a2a1c0508d15292a0c9a071c10d1892032c1e383f10116101c10a82c5000e0b841aa813304fe05d414087b303f6101415d87af00e607bc2da81a701c507ee3a7827f05c20d543b2827118920b141fe81d103f62fc424091f91e2a2aec55c825b137227bc53a8ce727aa4f3c4c481fe83f7101c3a7827f05c20d540e88a3d094d05d61f882c503f61a5ca844133821a312406583f10116101c16286cb050222b43629508821b0b140cc8c4901960f1c1f88407021a09fc71d828104e2022c10a83fd02ea18440e8821917e20d5c23c86310c5e0a6452d8a35149e26d4099855884330fb422f848f15360dbc7c288a1261640a49e382ce834b06641f8808b058a0ff437e8ee31d2a35d418282d7157e141c52b97871d5905d616281991892032c1e383f1080e043413f8e3b050245f4045821505c20d540e983db06b9043631c81991892032c1f8808b080e085416283fd021a05d42a08611057e11ec2478497279636d45f8943915762ae455e86e70e92271450e8a751f320b3437e8e952a520ac444141758332101c162828109ee3dba086c6390332032c8be8c4907e20f1c0458215058a0b841ae810d0a820b9c69b81750d8a11a40d288ed00da101422b417581160fc46d1840707fa11c437586350c6614d479989ff04b6243a086c407058a0a0445686c50332101c162828109ae1b9c7b740cb819604343ac81751f7e10c20bac10d019610246248407042a0b141fe800705c20d548a9827f08620a5437581f90c5a1a6442d825711ea352c78a8abb15721d442448f111e1a2874a0b87a50f42176c2e480b7107504360658407021a454c13f8c49042a10c422f836f1fce05d436a81d1146a465a086c215019610240cc822918920b1400382e106aa454c13f82570e8e482c6db40cb9892101c10a82c522a60c7c42d80cb227e1a5c086861105025b04291410d84fe31240e88687156e465a065c2c518920c7c42d83af22a609fc1388407042a06643a383bf02ea2fc410c80cb0246184408b83e1050205ac4e986070e9224bc33280470805032e10a831f080e31248a9827f03320efc0ba8bf106ae0b1442d827107fa07441f580dd08f21504318862f0532296c51a8a4f150e26d44ad80cb021a04ce06e86af22a25e1c324929904461bbc3b6854f264a0b3455e410da3920b14a9486310a8203740ba8bf106ae1d1c1f683af04e20ff42ac8f61004a1ff44a98ce704461dcc52184f30c76111494c88ed021a277c099834903b613146f793cb0e9214ec3e194e28433312418f8215080e454c13f8199077e05d45f88747058a216c1fe85610c22045c140816b1f020fcc3a48813102a08644dd8abd1e56322447b4561842a0c7c2038c4922a609fc0cc83bf02ea2fc41ab82c510b609c41fe81d101ba0fac2a084790c6218bc14c8a5b146a2a1c4da952901963cac9a085ec8533345466d940720ee0a6223cc74710b63ebc4f791650e3a2a2c55d847887d7454c13f821503a20374624831f03320b1414081a100a20fb489f91c90d2e166c90f824d07d628d21dfc747058a216c375862d0d32074c7d38a7f17e2055454d431fa2a609fc6248407042a0b1400382e110b60c7c41687590c8e)))) (q (q (ReplayFast.packedGroup 6 0x2ec02c86c51bb102ee6ad810c80b30fc48be81990116101c04f840918921bac02c82c51dc635d455d8ecb1e1a09cc1464059818a0164170809f0812032c5f881bb080d02de062846f013e02ec07184471f3602dc14a80fe816f031423780bb01c63e6c34b8169088e0b14624827f080e027c204805905c20ff431686eb03f205845f88fd921be1d4455d8ab904ae216c7888f0d143a502c3d2867b016e06dc2e484b282c309fc02c82e1080e031405d81691892038c375862d08de3e6c34b836912d208e451a8a4f1322087404f84090c861ca40678e2907ae0fec12b81d102560a1a071c0c5017605a4624809f0812016417083f102c22fc40b280e3058a2b0c8fc416988de345c0864165989201640b0855d17e205d420341618176544406240bb813e102402c82e1018a11bc0cc80bb088e0b143008c4902c215745f8816510b6449a0b2c46f088e1804624809f058a102417088c110b65b3c8f241618176031430480c506d202ec223846f0c02312413f84070d3218b436a8a35194a11bc223860118921bac13f869906d20ec4714815507f61e843698a1d08f6579205dc0c501763f6c08640bba2fa0fc4045819904fe101c04f840900b20b841fe80c51892058416283c7017605942ae8bf1090256e48fc8b430bfe181455d8ab91d964864707822117d10596237836902ca08746b083ab1fba142c2fe41659d961dc4731857881770584162827f080e027c20480c508de016434c862d0dd603047718d751d2a0da455c83350a0e29d49cd80ba82c309fc203809f0812016417083fd018a038c06586990c5a1bac2ae8bf1018227bc4d5886d10d62914327918d16ee19e433d857b02c2057c2a78d55049e081a065cba50415031602c809f000e102410a80c501962f646ad818b081a0664162860117e208a47bf84452769032e065816918920314203809f0812016417083f102ca0b145618ee32a121bac3624165813e10240b280e317e206ee37591d282d3032c10a809f081206641148c49018a101c04583f122fa356c16283c71efe291c7658a5b19b632fc16840c5813e03140b4818b03760fc42238e1117ba070a0ddc27f02d21234316821500b20b841aa809f08123f6c98082c48317117c7ed860082d3032c04f8169168d05d637580c682d301641708407042a031462483f102ca0b141aa809f0812001c980827f0c5e18c41708355013e10241f88165058a094c04584490846095c6d1817514d229c4244854f12823684492821f125a4f548a44165906e4142062c27f018a1234316950d0332085402c82e1013e1024045917d235d031606280cb888e032a062cc49033209fc10a805905c2027c204923707e1016602c80c506ce0f940b286131bb2338c23b85c70db50596237922f221244c2062c0591ab6101c02c80c501c62d7c62486eb042a20dc8288bf106ae0594063c3f1001e1d3c0634165813e33dc9fc96a71a6d031602c8447042a06648be80c516be3122062c059080e0314375816517e22a6c7f38d5b02aa074413f91970d32207a0b2c6eb088e002404f840906ae0fc40078ef114b6345466d8cbf1dfa23f4b8a8e2b0c6a18cc2428418802f005c52240c581c6016604f80c502ca01641f2823a82cb031404f821502ca12345ec95090c0209fc34b8d3708be18b465c85c317e248241ab83f104f212a40e84165818a101c04f82c51892032c1e3808b07e205a437581651dc505a604f84a70861059655c8a7508620dbc9e886fe818b101c04f840903320594246810d042a08a4a86808b22fa1dc45318d3304f203140e8919704fd05960cc809f189205942378059043a05a41e3808b22fa3b2c47b847b17720c6cb9c416982ca0d9c04f805907ca454c10483d123922b120b2cc490332027c20482c5042a10c41b786ff054e032c1e383f11efe398c662411b961a0162086c46f0c01027e04f834f1fb605a408688370f5a38449b58165031607fc08d418b906e5d042df897682cb1eb4708883702ca30b20b4c46f1b3a3512086c09f1ab606ec086809f02d207fc0c5800907e2074c20341ff8c22107a0e9c27f0332027c0b4828109d243845318d331dd2191a086c09f1fb6062c0e981ff023620fc1a787b91b9234dc08689df11d5046e1a787b91b9234dc555915911de5cec195811a821b027c0e981ff22fa062c10a827f080e07440868a3d04320c0a0ffc34f0f72372469b90ae83a7027c7ed8c49013e06ec0e981fba2fa0ff40cc8215050209fc274800907e2074400790e10b6603749ae8a5b14c618c4317853119b632fc6998eb30fb61f6490f82010b462fa20e9c1bb013e45f40cc8215050209fc004895903a106ee223809e8317062c0d2d2c91891062e04f91b3001505961a7883d22b24dac195861f1a6e3b24ac1400b80160fc2099c1ed09321332086c21504fe45f4170840703a20d5451e402581ba0d544f888c722ca34cc4b189bf0d561abc32293d5045627dc0128107026d038e323883f1b8a277c71e40a196ea132a04fc2c5014211bc3008c4901c6101c0868755013e40c414082e117e2181c42d8f4f01161b242db410d814211bc30080e31892043404583f1078e04cc0b2861505ce576ca939595187105960cc8407058a0a040b28eb90cd62a242b88a75170905960cc82c51ede0a02099c10d22fa028423786011892) (ReplayFast.packedGroup 6 0x312400383d700ca1ab410a81d107be10241a7801122ca0174071800b0c5e18c40e8874700ca1ab41fe8089100e29445348ab9043a088c94c833103d2344c2a7824d13fe21c405fc5350f4d017600580650d5a3cc45568aaf154e3c3453c8d1505a100967ed800b0072101c13f802505020194356821503320ff478d805d05c20d54b8e86310c5e037c0ba405d801601942038f1b103a1d1c62497350d5a0ff404c805d02765c740dd893103a2339c7f3822325822fc202ec11b00ba074204ccc49080e102467e809917e202ae7f381d0804b09fc01c802480933f9c67e8bf0804b3f6c005854100ca101c356821503320ff44468c49009210243dc834f036e0b8401281d1069602fc0268429080a04f474188b927f6178c130970f043a51ec2fc93c72582076c5f8872f1b4e02ac528402583321d1c20380dd004a05d60058065080e1ab41aa92bf08a2112c09d8c4903321d1c1fe973502fe06940ba89310f8e088c9a0825b133a2f544dd41b7836e08520ddc00b00ca101c356812301ba4afc222844b17e2123c015cb0724a9004600583ed069e1ee403286ad042a0664462835706b20d6c5f8801120e61904ae681d10056013416a93fa80230ebc51a8a3907ea2ab479888e1002223720dbc00b111a0ff40328199080e1504624804908120fb4356808d03a2037402e813b257e069422580e397e23efc247875f0b01017600583ed0e8e019435688c506ae0d641ad80e317e229445348ab9091e0cc494c8f550c7e1602024c7470d5a5744114973500ba04ec490893516fe264c5288a69157224b44d78a2524760cc4988842f1706077c024405d918a0d641ad805d00563d1a0d2c00b00ca101c356819901160fc48be829d28c2496c31889f682cb07cca9788ce82c353043eb810507760b8208dc35706aa0dac5f8410b8bce10ea065c3911b82238a04fc34f203a0fb409981e904ca393402994388073002c0cc874704fe085401c828109d2027c7ed8c4901960f5c00396ef0c5a1be472f81d107be10240fd834f02664724b4a810b105620a425e93cb0301042e37c82a3023a197a065c00b0e8e01941fe871b111a312406586310c5e042c08d82231226058411581750d6a24d20b0c4530d6e349a08dd0ff19ad042e005888d0e360ff40328c49019618b437c862f0c62037431e81d11cbe0b846ab80df81ba037c40e881b16fe009c4aa928704b6270ca0b83b9037a042a065c7470b625c7408d8efd1c4e476c5038a690d6a296c40e80d717da335c11180ca813f1d1c13f80ff013e157a07fc8c506fe0e04698409f8e8e09fc46285b114d22fb4503835505c20d5c5f8888d01fe34bc7678d3108121ff4045821d091e2fac04f40ff80160d6c1ac88c50e8e09fc03283fd0e36037c1c383851fde3e7c35a8aad076a032a01ccfdb007102de005835706e500e613f82150332312405b83d7000e03fc01c862d1bb6170402c85390a76047400a8497228100e60058747042a019477e8a5b079a00e2086c48f17e100e6005806504fe1d1c77e8a35140a296c50f8a691326001c1d78541042a223408686430d2e0f5c3a3803903a20f7c20487b9286640741a787fd10a21dc48219282821b1d1c1fe80df01ba035c1c68b7f0ee624ac4d789cd005601241f0971504a20ce414240ff80160df41c0837f06b60d64462874704fe019469880ff0056207493f855881ff002c462838102c2019205fc34f080a02fa05bc0b704fd01761ac88c500ba4fbc35b80df021a059205bcc49033203fc05b41758c62339c01589310c9234b4b7b40b78016085403281750016019410a813b016d062e35a8c628277114c35b80df257d02de00586210a821d1c03283fd016e18b4318862f0df24dcca8e87410d2e07440ed8c6301ba2dfc49a892b13fe244c943895d14d204ec2ee804a816f002c2a0874700ca0ff450f8efd12ba270c5348ab914b626d45698f552dee2dfc4958b8323c23d9c17080b703a20374790813b0452012a086c4530d6e043432140ff801608540cc806501fe05d640e816988a208ac90340ff83321d1c07f821482cb36fc72040ff80160d54170835b06b2231403280b703a2037407f802b02c34fbc35b8e7681ff03fc322411b88a61adc06f8d28821b28fc51c89bf155a0e5c3b688e281ff320c51d87fd193a50cc3b982290811038e52e8a371ab24a1c50f83b527de1782065c061126228a4486860d09f214bc2a540118ffa11140089254818b05bc8498010814318849b987431df6014a04fc34f07da04cc0f4969504ca260445d40598df2197a00dc45d0141002e02c8e5100b2002c33880c500b2002c852809f058a19fc1f88409003609fc5f8862d0196587c17040cb80b2046c00540c580b23954005c059013e002c36791531fbe102410a8199081a2fc411483571ab60b1417f8f7f2016296c5328d15197e26fc0d28651078e2e140678cc50ce60e5420888fc801701648d9800b033209fc10a805922fa0694162809f08120fc47bf8a5b197e022c02c83c7170a33142b882a7018a18b428840c5813e10247bf8a5b201646bc7ca835305c21bfc5f8400b80b246cc02c819922fa0314246800a818b022c13f821500b218b4062800b80163122062c09f08120164b8891af05c102ee5ba801503da132205bc3ef033d016605b9153018a02dc6bb80c5016e)) (q (ReplayFast.packedGroup 6 0x7420d9c7c700ca0ff40d941fb893a4644a4980e283671d1c1ab8089089650b45348ab9240e2ab45538ad31eaa08ac11189c513de2754155957104150006008805d00ca066440882c504e6206c40e87fd0f8e08541fe86390e8e06cc157802d05c20d540bf81fb155a2a9c4dc8f111e1a27bc68a8ad30c6a18cc7b3893d0a9e24c41119331000107ee01682e102ea103c3e3819900ca0ff483f88e1088a038c10681d103f64644aaf8179069a102a106c93102fe0d543a3829d04ce270c534820c855f085403283fd17e210cc1ab92c1155a2a9c11189ef13aa082a0d9c1990e8e019440882c5103620743e383fd11b61aa4142893103662fc401682e106aa05fc466840903f6074414e82670cd2270c55c8dd515be2e0a14ec8c71356287c7e68ca7041b2ae456f8ad3127906ce3a3808914d22ae45698f5519124cd45c140299022542c55689c50ee22a9c4f68aaf1f321a747368eb91d6e0c2c01440cb8d3a1744106961080bb066410a829d058a016c00880651022101c246950b155a017455389ed155e29e47cc89c507fa18e41668d8519be088c06583f100aa220a065c407091a019434e88112a162ab44e28aaf1f322a9c4f68747059a361466f8ef11e1a431c3e3802905021024279822300ba2ac452b89d51e220ff48fe96090196114c225838315da2fc492d8851010e18d43198dad12120b842a789350dce06cc91440cb8f8e123403283fd0556032c5f840298c0e136c27c8028819701948fe808705c20d5406542ab86ae496c6d689b7151d0a767ed805a85330ed49df908116fd016e02d8158852b123c1b78fe724aa10ec81483190995077e71193e11279008e0328089157223e4011847b0bbe0b82043c36f2a321f84bdf40818102077c614872a80b7066402d80108017002c04342918016199a13bc00b0db9098600586928043002c01041eb801617aa0eec00b0a65060600581808373002c2734195801647620c1c00b09490566005849e80cb002c032413980161b92055c00b1099016e0058c49080e085403283fd0e8e016c04583f1001e27940558139155a2abc55389c51e1a29e468a90e50ee2330c9e78f5503d623d209cd32713ca1d1c9df8e7921021a5c49c8b7f134a036437386ef0de21a2c5c185711672330c18996e114ed036676a8f33157245a4b7440ab8e8e0d5c044844b01063f545348ab9240e2b4c7598f5520ee088c12f405b801631243a3888d080e085403286390f8e060c20782510dd602aca669045264e294455c8aad154e2acc437887111f2271402e87710ede088c09c805b01b104e60058065208a2a9c4f683fd0b4213f4b08842b0c6a06e42a740d9801601941fe893516fe36b45c19079049d02ae005840718921bac20787c70e8e223403283fd103604e45568aa715622acc7868d1514ae2b4c7aa88f904c2016e0558df900b6002c032808f073d02ae005806508a61a740ee815920f2065417080d9015509863758d1511f227b440d881d0d3a01841428a1b170641e40dc826107e904e60058065103620743fe84070d3a103c3e38c49111a0ff484088e1050a111409c805b05c2123c1b78fe724aa40e421d9029059243a413483d529de0474b4a8915002904e648c896d126a1bac3a3813914a229a455c8ad31eaa23e461491f1170504e64fc874714ba04e48e08a1f0a122fbc6d64139943a368452e8139070a0e0c5b293aa84a309440628b750b2a087a0c1c00b0e8e085403283fd17e20d5c044844b14d22ae45698f5520ee25040428b83129e2694148829511be14949038aad154e09dc4f789d52cf2060ca1f429588960d5c40e828521021acc55392bf1ba627540c191f28523002c032821517e2112c1fe8279050a237c2929207155a034411589c5110d0a1640e8b1284f3112c1ab86b301b24afa016c1ff1bb65a54613817503fe376c3f18041005a05e2139c6bb0b821be439e873923224dcc0f886191bba14fc79e865684a3094406294932bae10f4161941d00e6163436381e684cf0d543a38935127236b44d28223056d032e32686530d2e033c06542618c661a742bf867c84a31b0c4148466849f1a741fa423b8dce1a5211cc0c5087a46a45ba8749043f164c34a42198e921a52105c63309dd081e45d8c010c3e0b245c54201903a237c172877083ff424c36881f108ba038c39e413d86de1f8409e41fb8b9a1274a4941d3802206ec1a783ed2c4e06f40f48b2b043a2a647e08cd4837b196c0298efb2a6106ee05094a5286506de0bc8041ad2a22d445b8619008105d605094570d9a20ac1a681750796562cb4a41a5814252940bac6212af2028209ec0530cb503fe2c687fa8087010c00a40e3ae42014a06fcc6d0fb60b6c4f0409983e2006a020c3470029004600580110332127c162800b00ca09fc24686a30e8e204410a8e6d11ba2ab44e28a391b0a01040058065091a2bbc13f405d88a208ac80240398c5a1892012d2a717bd0046012800716be002c0128007075e019413f8039080e1ab410a819907fa31243a38011050213a478d80ff2dde207440d86310c5e0264138805d03a20f847f389cd17e210cc2e78aac80bb002c3a383f300ca1ab406e921f146a28ec51b8d1519b632745288f5519ae4a64024c2230a9d004601c8c49004a001c203827f042a004430880488023002c2a081990e8e) (q (ReplayFast.packedGroup 6 0x4c00080c703da019404489c306ae312438281df04e650d408a82af0e7a187c1a788d704ed077e38281ed1892024c6ed89510e7a0b84368945723160d340ef8408818f07b431080c683bf211c3d683450eb24562063c7050e8102e65f880010026002410a81df00ca02244e1844b06ae312405c827f0d4609cc15787ad018d0abe20490cd23164604170427384fe019466881d08173004c0008009042a077c140806501122ae4534844b06ae312405c869702c61eb4204827307e2022c007874f2a661d345be8e3111c614bc47e8aad090a27bc31a832484e71b4442394570eb25a5427d86192d1a005205cc06508960d5c328864d1cce326406785210b2e0e4405c89bb136a26e41f8808b001e29e4556874f1a6a3e520efc06508960d5c62487ab0d4209fc35180c7802e0fc4045800f018e1d3c7184163a8ae0d34368884708ea22fc853873102c502e600a8759104a5a7a021c62126ce1ce40f88053108e0d1c2a4402f8136524c2e640098172312410a802f002600040ef800f008610240ef800907e209fc37c822304e60a040e880dd008a0abc4ae8a69026e3f3c759810505c209341b7848f07a90abe06e874f146e368453a93cf0fb20a9c2b8868b0d2e1b0417b8643108e0d044628f22855b1d3c14e8a6915723f3c5f681c0853b356453a88dd0fb21a5c564404381361eb402194930d82211c21b42738df207cca1a873d0c3e186417b949316ea1f4a0efc6f90eb2209406281df0b3e1af4347402f989202e40178012848b1eb41a78133002d00be13f86f9000208545f8822300ca112c1ab871b005e0b8472f81d101ba149495f87fd00121a5c11d402f81122ae44e18357090200bc04142238df24dcc11186c1108d08ee37c84bb0d162cac2c68665023e509408e42238df24dcc2a4834d05ed086637c8682817309cc0094043869e026ca4982ad108e07c433b801a802f20940204013800202e4009805f042a312413f840700ca1ab4204801707e200240078eab2a822ab45578aa714723c3453c8d151d124f3ca038ed5061e1bc46fc832506aa486200bc40700ca1ab45f883fd0eca005c55d8ab9157e28e46ac8f5714ae3aac470844508a2088a00bcbf1104a1d6420380650d5a501c02182e106aa41e409d81df0c5a1bac47a831710a21fcc2b884390cf2005c63241df818a077c22e94930982027443b821883bf077c1224043a80e0ebc021862d0dd60fd447c8317149e4b0c6fc41df83be0d1c3a440138172312413f840700ca1ab410a80010476103c00983f10012003c3a78eab2a824c9c5568aaf154e29e468a87db0fb2501c76a830f0ae21b9c3788df917061a543458355142605bc0ca921900e616742be4013869e101c03286ad07fa1eb43ac8825041a0b841aa829d111a004c55d8ab91472465c7de40138dd61ab447a801310a22414528429d904a1d6412284452926374c233821d0b861e4a122c0c503be49942ca874904de2dd443b92848477101c03286ad042a00043d68bf108660d5c225808925822ab455792bf1572087453c80d720ee501c6f983f1001e1d3c81d91572432261a111c88d0f8e3fb42d585af0e4a1904373862d03bd010e3ac8825091e010c06288510b3e23d404e823a8087031481f87f50fe6130415182c90b261174021420d904a17a43ac848f010e00ac2ef9685061a524a0fdd519010e00ac2ef869b2926163c29e851709e100ae2478fe70055077e06281418d2a16342c9941d2e5102e600082150172017c6248bf1080e08541fe806503be0fc4004800f0e9e050455d8ab91e1a356453a958925c6083430587da82832fc42038065264e08541fe80010c72455c0a0847b053a0b820efc4090002088c140821507fa01943b2888d0f8e1d641288fbf0dd61a74170835503be2aec55c8abf20b63c447868d59143a533452b8c9b2102479c5ab8489090e3fb446085ab17da16120efc8250eb223d412288f881733124157840f080e0ff4032863904160b840fd835507e20024007874f264e050455d8ab91e2227bc6ac8a75210212dc971820d0fb61f64030899d09be45a44c280b907790506993874f06aa501c83c915703be121c49b820d155a2abc4dc89ef14f2498c3ed814105b211441c7420da10212dc10642af880e2fc40328089157241dca03844b13c618e415583f10012003c3a78ed52076455ca16808308f6120c55682e1085a251c4dc89ef0bbe33c4268898485571eb43ac8825249a109423a852100460d1437386eb0d8e14da14ec26710423efa133cfe7091e0dbc7df919f05de1d6c34d80fb1596387481e8748848b541423d8851192a00f41228c072202507422e843c8447147c3d592bd0446511c5a2806329be232429d84dd1111088e5968b452f6d0836971893084170dbc24783ed0f5a3f9c2c08f85114237d423a908b108e11748749029087d07068ab8ed503823aca0fdc759104a23ea000cfdb000106ce64a8c5482170bcc22d8d9f0e66042a09ec13d091e021c29e85de82d3025c43a8c008093123c530400198920004008805d033200b631c821507fa1c6c03283f11da25b7a000cc4902b20004008805d042a09cc0cc81b317e201940b4802d0e8e0b841aa817f03f6237492d8aad154e18d431989c51e223c3468a87711ece2b4c02441fb97e21f1c03283fd0d2e1a9c35481fb041a) (ReplayFast.packedGroup 6 0x10d45458a89152226e46ac8a5720ea2bac04d8930808f312400082c510b608540328123008e2fc40448083157210b447a4047842a046c091806500020b14203805b084e0a0402a83f10c0e18e41388c4910b61d941fe930705c205ac83c93e3280e23d447b8947127a10d44fd892915162a2454880471fa6356452b809b0ac505ae1628281080e181c1fe806515762ae455e8f111ab23e640b3908115d61b645de8eac81eb4f8c07a4167a0f641520b1d04511ba1a8c60940f595d603d20a6c08d0cb5050604685c080432a7c010413785c60cec44e412d8df2397a086c1f3080a4f1c05440f598b2039c2cc802c81cf2bac62c93ef16fd03463ab84bb002902e635d926f0baa02e205ec06d10620be205cc6bb043102c620281f30b7620c491e82f708ba039a055c40503e61ecc1d985d8813f4c1c010409b8b3a1ac4a4988dd0ffa16ac2f4872500e61b9c0b7814081330fb47c280210936021caa694d48127123c04385df0b2a01f629e865a80eb1d640fb84952a9a24247129632806328045ef402d96fe3ab4183889c8047126ca7c85de80271c9c10a4001802600045af80068027004c62482150002001c1eb816503a20f7c204834f0266008c3d682450136058c03a803100a209fcbe98f2f01ba014c00a807300fa186417b8f2680470664000800707ae059410a81d107be10240088065005a00041eb800702ca004409e8bf1011229a404980510045024e31081bb2866023404f8b630b8a0bf405540758c4250cc046809f0f122d8a018c7ad0d4202c43f14023869e04ccb4a81bd0a5a2cac6dc824d03a60a6c64e8a99155e266c3fb40138002001c10a8c490026008c0e883df081200c403a820b210a083406e807c80eb31242038013004600c437580650d3a085400081d107be10245f8843308962ab40ee8a39001e465c155827e806300041eb8007042a07441ef8409069e058c3d6840700ca04dc5f8803104fe1ab4403821d03d20a9413280510e9202343329559023e047400a858f008500c60328089157241dca03844b06ae074431c82ab084e0fc404580510e9e455c46f8c1f08f6120c556821d0bbe25044dc89ef072a134406889828047004c62482150002001c011802b8246101c03283af1fce2fc467e8575011209c4241848515720f84a03893d1395008e1eb8c491fce059c5f8803119f9004e2038c49042a0194000800707ae00440cc8747012607441ef840900561bac011807505020fcc17d809906de021c8778013124602e41f840998dd6019434e81d1042a0ff45f884330aea0d5c22591bb155a120c24281e1025a26e449e893104560e5203ac7b9011a3f14330865b0c2e0262011c5df00460432015c215000207441ef84090c72101c1fe8065000e0ebc03a8281017a2fc424780870056177c2ca858f29261b0c34540bd8e8e0fcc1ab8089089629a455c8f5520ee2e0c49b899f05322ab455389b913de2754931831504be3b6475980d1017a0e54115967c80eb023432d87490fc2040403a86c70aa5024e62483af07ae048c08b8e5f18ba10b42f8816b0dc6024c0e581d702a2053439191b107a645cc89d804d01ea0dbc1098b2b0522248c03888af28a20fc20b5ce5f0e92059e08b8fe702d62fc20b1c2631c2904de24781fa823321943a792191d260ac4489408d8a7214ec9e585de80630dc41a787ad022e1d24332808d279617cc29e85e5020222e4423816d0061023604681170e921994595834f0f5a177c8b9853d0d1600548258d8d09e902e63af96950b2243ec22e802a8133047c37140438a72426a000cfdb000100be4dc83930429004e251932e80132e8447a40018026312410a80650172002438d8001111a010c140809904fe1a8c01781d101ba2bbc51a8a3b147e336c4f689971416259403e8759104a4a7c08c8053035a07b4269849305761cfc204800b008a04dc08281d902aa059c3d094b500e61bcc2b8949b037e2dc429684f102e101f60328aef146a32fc31683fd07e2022c007874f1d823bf43ec845108a60d6403e411993da18b41fe80650eb2209400b82072d2a1eb42e581b3032e00f43f9840908ba49542b885910fde0b84a5a80ad035e0d546c0402f84fe18b408d802f0cea287c1f88745104a4a7c1368493056d00be53489c302363f9c01782e10812326c7e7847b07e20adc3ac8825253e09b204cc0010026002405c8043189208541fe8065055e110c15f83f10116003c3a780990d2e1b44a2b8163108e0a0c1a6811903be1ccc1478a691c021e72147c2d50e9e35646d08a7511c64f3c3ec8453054e15dc2bd8301126a140410e87871c6e0e4a04cc443055e194464c864d002a2dd42908347028e0264147862a8583024c08f84a322750afe4129695057e309ca6494d10b7203ba15fc7592d2a32520dfc1bf008a095497487a48507026c4238073047e0a0a15dc49303da187c4559493007a13242cf83c2856f1c140f68115286a1cf40ec861f033a09da157c70503da254439e945b2b15081eb4a801516ea0d1c04c8847040d077e26784cb091e0f0a08cc1f328964ccc265801500a6247a021c0c70f56010c0ef8119009e067c1398a192925046602186a10f5618842b681190a7609dc00a8347013109cea8e81f32666014a0efc0430d42026c1a7901d04ee07c4886809881732fc410a80b90012))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c62488f503ba2ae42228a1d1ff24952041c40f00020b1442d80650df2012c4bf83f10e9e368c14e8a69157257740e0404b8122012c23f86e08097024422d80bc8073017c207805b04fe312400082c510b60564016871b042a019404181d101ba00e44bf83f10e9e58fc6d186f9053a29a455c88f511ee07049f18258807309fc0e880dd04e2312442d871b07fa019407580910c5a1a8c01c82810c8628d451d8a3f1472345466d8f9912ca2ab447a88f71a3a4fbc07386e70dea25e44d78b8303ca04dc18985470f4900e631680dd04e2312442d871b07fa01942a080a905c20d5409d80390de61bd4055893712822e0c4be892d01ce07940258aad154e257c6c08107026102ae12e84871e2902a63d98087091e31f428985de81231be417b841b097d020e138805f00b609fc6248001058a216c0ac802d0e36085403281232c4e02ac08d82e10502020c37c80b112fe0fc43a78da3053a270c5348ab91a423d9c2d6408380ca04ec624885b07fa18b435180390de61bd40418abb157226e47888f0d13de35648e089e718b24edc31487c12519020e42d93e312822e0c0738aad14723c34744831080730194351862d0276312442d83fd11ea07740048abb1572114440b89b913de24d43e0928d0071017e02d827f18920004162885b005a0854032843117e202240418ab905c223d447b962707da1b9c23d81d10b02037404d85250d2e1a8c4bf858d0d15016e0008159005a3124162821507fa019401e840f0886016c20480a90172017c4bf83f101de0d5412b80d901222f12077c001058a0194624802d02b200f4221805b081202a402f897f07e2368c05c81d1081e216c1708ddb091e03bc140804501ea1a5c49390672a822ab437a8df9132a4a6a07ac4430ca244f492a40efa57a49bc782913d28ae32cc00a405f80020b1442d8215260e017c170945706aa095c85b80bc81530004162805b081200b40ac803d0886312442d871b042a019408d8fe701520b8412b82531e2a11ec24480bd12fe0fc40488da31e6630ac732405b805a00f4207800102b23124162885b042a0ff403282b9027a0a04170835500b602e4077897f07e21d3c6d180d9124e3d0caa0925b155a1bd424386351e1a0c444a040d98e9e216c34b86a90d4e19440678b2908a224c44ce80d90cd227bc61540ef8886017ca2b80eb906217a202fc6511cce44f4a0e9265088203bc16194d080b704f4170844303e61014054810d069208fc19f847b16ea014c47b8f1515760934788829b02c204fca9a8663274214f4075403d8002056462482c510b60854032843117e20ae4044808315720b8447a88f72c4e0fb4373847b0cb6160429e8519225a194a017c0dd0d5a238495f8aad118a28e4839402d800200b4218805f08123124162885b080e0854032802f03a200f413f86ad01ba016c1d7835504ae0f0c95f8f15088a11ec26484c7205229f202dc0dd080e019435682c51892216c170805b052a111495f405b8d5a230c4629073146a28dc68a8cdb14a2501c47b879f25322f5a01ec02f000200b4218840918920b1442d805b080e0854032807f05c20f0c1aa82571e2a11ec01e821500ca000495e851f019e44f43268697257e111421f8319098d01fe00082c510b6101c032836f091e4c1c4bf83f1264e01541338281233e55a4a368872805f00040168431058a1024624885b00b61d94203821507fa0194091811b1fce0b8412b82531e2a11ec244802f04fe1ab409d807f1e5a078c37792b7177a2c4203fc25710b601fc55d8ab91e1a35649708f1d15d631643a8802702e101fe42d940700fe25040738a01008f2ab47868bde805f00041628065005e00f614081c300aa0ddc1f8402f842a046c00082c507fa019495e851f24de033c5968697257e11142298451028e310c18c807b087e1ff44bf803d0f220bd497f402d84e2101c624821500ca011c13f86ad005a074406e809b17e200bc1708093232e18b41278a34805f085406e840700ca1ab46248001058a216c1fe8355027600bc2a08f2d031a05ac3788a8b155a03d2017c065042a101c356800101ba0d5495f845102763124162885b00b61d941fe816d102e31647a19541155a1bc4377848714723c34017894720e63a244858a032dda380c3d341718d5a216c0b688170c0a01ea0b6c85b12622dfc49a807f13f22aec78682b30461026e1ab8ba6805b101c032804704fe1ab41388c4900020b1442d821507fa048c08d813b005a0a043038f2d00f61bc440b88191fca2dfc39789af14aa293c7cc8d15026d00b603283fd042a00041628c49080e016c023827f0236184401682e080ff41e404d402d82761ab4138885b00fe2a2455c8bbd27c600b440c845125760b7c6e9407f8a8204ec356885b0eca356457580e718b224c449a89f900fe026c55d8f0d13ce339c50f82310ea2009a04dd3e3280e2e0a03fc04d0f661014138807f20f212247568abb157a3c547888f99049a0eec44e82a1020a17e411a828b0839011e6248001058a016c2038065084e0a0400c8001058a016c2138281080e181c1388c4910b608541fe8065008e074404d8bf104f202245448ab90db20b8c5de93251d59026e02d8427008e07440328001058a101c140805507e2181c1388c4910b608541fe809305c20d540b5907927c6501c47a88f7127a) (ReplayFast.packedGroup 6 0x36942988b9b0a961ff44bf84f30d11008e01280070002001410a806501520ae40a08bf104fe1a8c22581dd0dce0532008c001000a00940039627002100860028025000e0f5c00081590936008400984091142008c0d080510b3609943818ddb2bb1008e012800700020564010801308120014381814c8043019410a8025000e0014000815900422fc422582c5153e0fc4429849b033220449c2832f203500467f38430800b00440128007000a126c24683d7000200ac13f862d0066008c087802f004e060a019c40700ca123434e8025000e08540e88013232e102451c8099155a10ca017d1b116b63172015c025000e0044002840700ca123434e8001058a085404f8bf10112281c528802b0502181c02a83f10eb237d48cf81010a3200bc01181d11e0e1cbc373812f1eba1544b19852d12d500be00081c3236d00ae0328407000a123434e8025000e004404f8433155a26e410a8bf108960d5c95e851f084e033c3268b4508120e541488013043a171c5a54011880e0194002848d0d3a000401282c5042a06643a388111cda066c2798a89042a066400082c5091a01945168229081208744088011004a001c1eb802300560a0403484b480570094003849b07ae028c2c04005800205642038065005e09fc3568001058a312442d8025000e08540158033008e2fc41408089089600143038f2d15122ae421a94028057101c03286ad00561bac3168f1703a1011e2038065005e09fc3568001058a312442d8025000e0f5c10a83fd00662fc4218843306ae02242258611011a2ab45578a5115720774a0181d1147229e494c9325280e1b9c23d81351d122504aac85811426010c08c858d07e100ce01280071fce004c0498408805f00041628c4910b6101c0128007042a019403f8bf108620224002842715122ae414088f50dae23da013c48d00ca101c34e849b0046541c3908b0b0642084c6b7887f159e1b9c01987fa804b009c01780248073116c847402f80020b1401c8214804b009c2468065080e1a7402d827f0c5a009410a806500020182012c02700ba1254246805b04fe18b403284070d3a000402382c5042a0ff43ac802f081201340e88e7f146a28ec51b8a3919b63e645288aad1f3a411407387fd13fe040c0fb954d121258cc0d68b8306660954012404d804e12542468065080e1a7410a811b1fce09ac02f8407091a18b4026800103861d64032869d236e01d42798274809b1d642468065080e1a746a197cd008601d437380338ae21ff4915402f80ba009c246805b04fe18b403284070d3a00040238765058a0854138809905c20d5402681d1006628f40178e7f0ea6114451a8a37121608bc63b8a51020e262431b8f9d0ed224f2026c065000201740138495091a101c02382c5080a013414080750ffa20bc91e9045292607bc55784c51f3201a61978eb6809b12543d9804d071258cc48495130a72350a02ec027091a016c13f862d00ca101c34e8001058a08541fe8bf108660d5c044844b2582026cbb08aad154e04ec544802f01ae1d443a7875313aa07442b7890f13420174204822500d659f45de815f1f4901761fe87530ea2245c4c6890f00ca08540448a89080e00041628271004601a448582e105be0b6444f965d0bfe38e202dc04700ba016a030c97f07e202dca2c405fa072086c1ba405d880e009c2468001058a019404f82e100ba0fc417880550812030c140405d842a009c00082c51a86146402e805f06ee070c95e864d034e154a02fcd430a321f0c2688759013e0b841aa84950c72123403284070d3a1d941fe84270502181c02f88512c661e5c775891b0ffa2064603878b043a0a4c14b8dd3088a114c262806103b6071c4fd872f0cca1434529852d2299017e246869d1946242400a86e703ee3c1c3fe856480bb350c28c8b45247a01d202dc0650002009c24684070d3a10cc55689b9042a2fc404d80cf258208740448a891386011c16292bd050201541f88df500b60b8402f86530ca201742908291081243340a58257020a029202fc4070502181c1ab80650112270c544816714d22944503869d0136112c1fe81d119e23e743978637025604944a08551014a1e6c188405d86f237d43ac92bd080a194c59f80c90a4258cc10b8b3d16561fea02dc7590936040428c8c07150619543c787fd247a070c75b81a307da4be2023c02700020b1410a805d007300e456c8bf0807301940448a690e063b6c32d960507e100b635e882f02f5009e02d827f18920004162885b02b200b410a805f007210240138281008e020c032862d1892216c1fe835504ae094c09d8d4b1e2a1d443a9848901221bcc5c1854f01ce035c9ec409180ca1a8c624885b07fa23d40ee80091576114440b8f0d12624d5c49e40838502103c13f8c4900ca0b847f3809103a21bcc37a80dd008a2bbc51a8a3b1a2a265c47b929b1bf1011e2078001058a216c03286f9009625fc15683f0804f000416280390812017c207805b04fe312442d81590eca00b410a80650a82020c351802705c202ac4bf83f1001255046d18c2b0dea37e47869532804f18b4624885b07fa01941aa825704a604ec6a58f150ea21d4c24480270de6251c5c18a03008e039a013c0650d4618b4624885b07fa23d40ee80091576114440b8027126a27e411840ab80024c1c0ac409180ca)) (q (ReplayFast.packedGroup 6 0x213ad11f0001007600e800082b7056c000426fae920002135c4550001035606a800084cf4eb4000419183220002132cb090001098e58f800084bf0ffc00041c98392000212ecb8d0001091e123800084b35ce400042559f2e0002129c9010001093e3e2800084970ad40004245a0d20002121d0a3000109068948000847f210c000423d8aaa000211dc7550001015e02b800084734e440004145828a000211bcb17000108d61f4800084673d8c00042318f7e0002117c573000108b61d0800084574e6400042298f7a0002112d1610001086e9b4800084331fb40004217abbe000210accc90001084e97b8000841b2b14000420b8e320002103c005045907eeada800083ef3e3400041ed89b200020f4d4410001079600289e083c72d7400041dfa7fe00020edd71700010766581800083af5b4c00041d5ac6a00020e9ca850001072ea638000838f52cc00041c198b600020dfd4b70001019e0338000837b2d4400041bba8c600020dad3cd000106c62318000835f4e3400041ada21200020d3d0d70001068681880008337362400041979bd200020cacdc30001063e6a28000831b0f9400040f981f2000207bc0f7000103ce0798000830731bc0004181873a00020bdc367000105ce1d2800082e300141f1416b875600020b3c3a7000105961b4800081c30014070416188c200020a8c459000105361cd8000829711ac0004147873200020a0c243000104fe1208000827b0fe4000413b87ce000209bc3fb0001034617b800106d203140f380d1013a40ca098c6f90d1504be000845906d208e2078c00106ce47f425588a129a623fc1e740ed81e203b2096caad019e5e12095c00103e615cc9c6875902a62ccc91e90ce81d353d400040e5800209043d881f301ca01c441787910b7a170c28b836d0e7603a402982c702e503960008241296650ac7d89369247a01cc3f2888f2d7e3f5c25740bd80021be403794b32c6a434407280bc824b1bec2d2402f800252cc49d8d452b360cac99d402b800202cc0278033018e5c5ca6d802b0016170ca59827716763be2015c001018e5c5c059804f29b64dcc64c805327964504734850f234d007e000811b069e577c017802b03d2566cb8784b1003e07b44a8848a823700040f98beb15ea046c0eb84af2966187c38988d482431be435d85c126e632646ee864c823700042508af482332a740f44113800252dc036809882230004866807d275a316ca3183c50d2e1b0c96e93b900e63cc4b4a8aa481cb163459580e4812f025c2ca85930d2a0fdc0ca819d212652e207fc00126d21634464834f05d603fc3f9832310520602087c00125ee4eb42e18c5a821b0004bdf87bc807b21d401e410783aa0002081c0012146480a075c7fd01d5033635480cc820307cc38194352ed651a207ac00103e60fec24d87ed1ce903c600080a3225201c412540ef9ae60002076c00107ca12b2075c62d09a9039e088800081bb1c5400040d98dda0f6206bcb7f08e5033622788e281930004412875905464da4465407f8eb201fa04ac00106ce0f948848095225102f637c8a2f0d2a1b04b0640b980020f9409680670df2016c1b382412b6a1f840909581279a03f480486bd16561a4204fc00103e60fec0a840958a4201c43ac882f049602e2037c6bd00de1d6404f809d012a48f4b074095812a1bec9f8869081730004af185270f2102de00083e500de07c43608e690cee4f2a03bc0010eb20f9403b8ddb234e5c5c28980430cb61f0c2c58ea527965c8a059c0010226589c2e940b180020d9c1f280a3225201c4b9c87211a92047c9e696150482589200bc7ab018e005a055c001028a0d9c1f2816522320f42053c001028a1be41f2812d0c1e0f440538067234e090c17b8f27225245fc2c486908153000403981390ae6428c34785572ca9028e00083e506ce01b4236937d2e920c7204fc0710eb248f404e945081371634a284099800252cc03981390486000406683ac81270004aef94d100e244a42358243108e0d34603830126d24614b0381b5223e014c3258c9926761cf2048c001126656d2009c00500250226000814506ce0f948849129108e1484568408780020fe4120938101f248f4076408380020d9c1f2910922521b0c560407f9ee6000203ec00107f61c4203ac0010d86027451785a9075101ae0028af3031e2bba030c221263606c499c405f80021be40f983fb041e1cf2026c00100b60f94026405d8002183c1f281330ffa46f4059405b8002376cb8b85c0809b083c11d4047a7961a0201ec5930bed00ce00095df1bb600cc9e584970e023264aec94050d9a08dcac040338002183c1f295df2e7239a403888af280a0c24029402f800208f41199457098500ae000834f0f8a0fe449d8b1f1be2187c36688af074607b464c88bb1c9a07a2013c6c31b25009600083f902b60d3c46590d726d209bc2c6973f175a07a2011c24d08f61a02010c6c30e92106a009c69d04f50046000820929d9001e00083672392434c07895d2800b0dec000c025000e001499680250022004c2048005000e0f5c000848f010e1604380807c8003008400082c51892216c012801100261024011828103a2001438d800707ae08540328bf1007a0224225827f140e2a2455c80dd11ee4c9423d84850b021d6c75e82c51892216c47a80651cca) (q (ReplayFast.packedGroup 6 0x2fc4003827f0c5a1514011840900020ff4032827f0c5a2fc420386eb0d3a06643a381d1007a004c6cc89ef082a29fa000c18d02f606f408b822b000208d4bde887502e608440dd8c8c80470ff40328c49080e09fc011828102f618b4375869d03321d1c07380130212074451c89ef23de2bbc968836506c613fc4c789130fc2207450a810d2c22172c2bf402380ca0ff40cc8ee9002328e4009400797e231240028407111a001c204801105c2157401181d10382099c0dd85c3052100462048c49080e009400881d0804b01941fe819917e21bac34e8747007a4c9c47a8d99103a206c55d8ab9157e111422789c51e1a287452b8233126a5c54970879d043a36b42e48d0d2006009201ec3fd00ca2fc4375869d033221bc438803d103a206c012804911f22ae455f8d5914ae07d4688404987fa0194644888103c23ce201ec06507fa21c443781990dd61a743a39045299a2ab45538ab9138a27b483b88f919aa06a41188940804b01941fe8199103a206c0128ab9157e356452b92f3010207fa012c06507fa206c40e907711f2023c3db8c891562078496c400780ca0ff45f88199000a101c34e8c490dd60034138800705c215742a2848121be18d43198abb15723c446ac94cd277e4bcc13e828512622734486825b22360f040b88129160100360328c4907e2003c97e400782f6084c4148071027a0d3c08787e1021a21d42c387f713920462002c06507fa06643a38c49000a001c13f8025018a0fc4045800f007a0b8402484091f9e29a46538a5d14ea383c55e93c121ca1f643ed822109fe0a9c006823f143611ec8d588fc80930314007808b07e205440b2813d0b9a4fcc092806503321d1c02484e900a2439452d8cdb197e3acc3ec824d0ae2078c17b8130809304f4a19937304160bda01ec0c502a205940c68a7a804b001c0028c4917e20094170855d007a102412b8199090209fc02483f10116003c7e78cab14d20f5c1ee8a5d03a202d40cf828080930664240874700be074491289c7194e3c744288049050213a47ba40498c420284b8382f6807b01941fe8c49007a003c04583f1027a00942ae82e1000e09fc00281990e8e046c37c8049050213a4028935d0392389c87285310a5e18c452d8cdb197e3acc4f387d9049a244c0f18a1505ee15f4793963680931be480e93730d7a00ba01ec025000a04f4107811b0df2188c3474025800e001462480250116003c0cc827f00b61be4b2d8280804b02dc849804c800f0484002c0651892101c003800504fe1ab40128ab91ab204bc798402582a204bc032816507e2022c0078f3122ae2abc23d8c72800b001c2038c4900420b84012840904a20fc47e78f0d15760ff40328199155a4efc53b874707e2022c0078f3103d61acc0024025800e059412582130d860992010c1d702a2123c92a82090091001e20381990e8e31245f8800705c21574010827f011a150403a840904ae00f455d8ab91e1a27bc6ac8f1d0f4618bc012886f2515023603283fd04fe1ab424081990e8e0a042748f1b07e60becb8e8e8102fe2074318844f16fe24d45c1894f20f22aec55f8a3914ae192494c80e080eb101c13f854101ce01d40e8402580ca06649df802480eb01941fe86ad03321d1c0bf818b007a2aec55c8abf1e1a27bc6ac8a57004a4a6467382a9127900f603283fd03321d1c0c5817f090241dca0388f9127a251c5018025155a3c344f78e032dda36e2012c06507fa0664947827d12610086003855d05c22fc42038c490042102412b802303a2019407b813717e203a408890cd029e2ab40828f112815008e03283fd033205fc12b848107ba489478a89c31e2221bc52e8d59157641849df92f320ee2c42010c00700ca0ff4138863918922fc4170848103321d1c01083f10116003c8ab954103262ae2010c13d0046086c0d3858d01fe5a5443b870b00421a540e396c5039e065a011c13d05c22fc40cc82130d86027441481e7004a01d40aa844514b62754807400780ca06640118407000e09fc356803d07e23cc45568aaf154e3c3453c8d151ce20b4201ec18d02f600f4115810d279608a48a0820c80470194203800704fe2fc40cc802305023c6c0dc817b0fc2043401ec875012d008e032840704fe1ab40328541031a05ec20381990e8e312404687e10e9204342e58617007a0fc4045800f1e624bf4aa08aad0de211ec2418f0d0b02395c4a384d1049a280c05f400797e207dc0328199031a05ec624800707e2003c0ef8a6915724a0c011915683ef05ec10986c30fc21d2419e810c81d71a8c07588dc82ef1d6404e882f07162dc434a858302ed074ea498165033610ec0b7970481f708f4033870680c707dc031875b01f5058610b94d081a304fc3d6827b2176211c07c81d2818b03440b080c482d307f40a8813d02d103160b280c505ba0342145c1650496084c3668264846308846d68efc840f3254100824701f2424a100cc95003a309c5ba824701f206ca0ffc285170505d60ff8174836f05441188493059505d61578175036d01260a8804922d608ca0b4c18f069e02ec0f8909302d107f624882c9047d064e6ac88df032629743b882012ae2081c48c926303fa287a104d029032d054e37a848911f10006104800081bf054c0004005800a037a141ca97000109ee519800084f324fc000420f841e) (ReplayFast.packedGroup 6 0xae4013864d257a102413a8b450d2e095c3fe923d198e0a32009c01100020564624885b01460904013800100ca101c13f86ad016201fc23d897f2a81004600082c4801f01943518bbf21c9002e09d80f0800f00fc13f40019fb6019462480070026022c0079327080e0fc43a78001028a1024008827f0d4618b4005801705c2352c7e7835f14d228dc6ac8a7511c61f6c3ec82db0aee15ec76b8aee802f05440c681b104a603ea009c00104aa002a008c0650002001c62480110116003c9938093080d0046005800101a210240eb81d10eb220947c58281008a001c6248093260e101c17086eb04ae0f7400888512d2a23d40db8abb180e26549eb401182ca1fcc00e8b3116ea55d40d681b2801701941fe8007001609fc3168bf10002312400883f10116003c3a79327080e02ac2ae85a7018227bc55386f514ee0334210401180ca00040a28409000e002c13f86a30c5a2fc4624882500260044055801705c2157414090cd0902095c01181d1008a0f7491286f7138626449eb8e8a8047019413f86a30c5a07cc06f80250dce1cf4a1a861f04ed004603283fd0f8e09fc35187651892223420386eb264e004447a81dd05d20a0455f844f1fda295c7844013800205142048007001609fc5f88c49002602ac00b82e10aba0a048668022804b01941fe8481026e07cc04f8105022a502c13689c31e220d1c50f84cf088a0812011c3fd00ca095c240862d004607441ee92251d2e270c3a98a371ab2275c4b98af68047019409b81f3013e041408a940b04da270c1a38d5928fa133a009c3fd00ca3124438886f000220943ac81450812001c005827f0d4618b45f884070dd6004c51c8f1115de190406784f304861e44141821d00460b842ae825721be502c58081270fd61e12011cbf102f6063411e91a7038e162c3e18e9f008d004603283fd080e09fc35187ab249a13cc00892d080172fc40008089012601f4170855d080e002c0e8400da926066c0b780fd03b201ca003c065000e00040a28409189200342078151025e0fc4045800f0e9e008420386f904460ab4140402180ca059413f86ad1d565504557847b14f25362006c007000205142048c4917e200341f8808b001e007c20380a70fa1007e1fe80650e9e09fc3568eab2a822abc5538a791a2a1f6ca0382b1082e04d4689925a801b01941fe8bf1000e09fc000814508121d94624888d0f8e1d64412807f05c2157412b8481003e31b478a8ab907ae0f746ac89d703a24a3c4b9805f080e3aac7f6859d0132003403680f30436072c04d401f80022144064400d826e044a003c001024201f4203800703a1002e000814508120f7412b8c49111a120488d8f15138e3c44007886f10e2265c55d8759104a41dc7c58085050226cc176400780ca00040418c49000e04bc1f8808b001e1d3c005954111ba11ec557823f14f24e6a005c06507fa1d3c20786970d661ac40058ab91ab229d446f87db05b60792005ced50dce018a003c0650002051420482e107ba095c624888d17e21574240911b1e2a270c4e38f11001e21bc4388d5913ae265c55d8759104a25cc83b8f8b1cde0a24140400580ca0ff435a86b716fd00060328005004a09fc31686a303320004003800d1892002c00f808b0045007e03283fd02f213a4140827f0c5a1a8c0cc84090e361d1c446802b05c200bc0e8802300423fbc968881b06c2007c51d402f82a2038c0fe8137286a186405d402b831a06c416090930081002e03283fd04fe18b40cc840902a2103c3a38621018e09cc027800b07e2022c007802b05c23f3c6a58a6906be297453a906121ca1f6c27984ff0ace00d429d89a1053e0052015c18d0055002e063862102a207f407180a1002a1d04005853b03e201cc2e194da804b06640028001000e00346248065049e0664204815102ca1d1c0ba8033055e0fc4045800f05c23f3c5348a5d14ea4f0487287db043a13cc15381730c9a515c1a0810b16ea12e430c90b0801b01940a8816502d2063c2e68263011607c45ba828b04fe1a8c316800d0047119413f400d8e0204f4a198e1b26e61ea40da4007801a1024002800704fe18b45f8800103321d1c624802305c215742408257143e3a5c4e183d707ba502c0e88105033e433404f402380ca0ff40cc840904fe18b4351871b0e8e22340c6802b01660a0427481d100423fbc9688e4506ca28ec40d801f94160182006c005000e0004032827f0c5a1a8c0cc8c49001a157400f86e700424074a1993730b8e00ba010c27f2e3a0a0200fc06507fa18b40cc87470aba27bc52286a317e203043d0885110de21c40ae815f203a2e0c1408285193d0036032834f027a09fc0cc817b00ba04cc3f088d108c9001e000824f03a22fc40cc8747189200cc170855d042e1204003840904ae48944e38997194e3f3c78e83f110a2424c0d2828102f20a2419788b6800f00cc09e801e800301941fe800503323124203869d0dd60034000840f02ca0544003827f0daa28d45538eab277e20740354007880e1bac0cc874700420b840038409007a21440128022807b5b3c47a402580ca1bac3fe90931056533407c8ab92a0a091a011c00702a207f4100875f02b608b40db916b002a06443fb400782a204f4125815b040e5a542498183038a065a000c06503320014203869d18921bac00687c7111a)))) (q (q (ReplayFast.packedGroup 6 0x400880031db6101c00b8759000a0b84004840904ae01f446581d10436041c1ee85190f860a040e1878b2c1201143c782250ffa08740a38181029a0a1c06a899503462a2c03484c4802f00040028009000606640c3806500220ff43a3881105c2102412b848d1db6101c34e8a2d2a160edc7368227155a2abc558827f09e63c347cc82cd14ae07048638db903a2013c29680170502181c281872d09d6035a00bc0012d850026001800900ca021c13f813f091a3b6c00987fd105e058c09681d4802737d410d87590f22317c27287970cb50036008806504fe101c30386a3001a058c7758aad1562217442f8a3914ae2bbc392872f03121bb4632400d80220ff403286a30c5a1ff440c88171d161e4452884f30e4a1cbc96886ed14723f9455692f280130664138800500060ff403280110e8e204417087c7091a3b6c203869d2a160edc7368aad155e09fc2798f0d1f32431c0148281020e194c869825c800b01fc008800100ca000c2468a9f080e1a7424d81950332542c3a38ab11cda295c2798005030e0194008848d0d3a045c08f804f2c66242437386591e0e15ac1404005802201940cc8003091a2a7c203869d0e8e39b42798195093606340bd8e3f114204743e1810c8007000400880651892056442d8005001a0b84001897f07e21d3c00981a10011004e00880650e9e0b8442d8bf10aba1204afa95410cde2ce2001c001002201940ac8003050200140068013038608bc170840904ae43343ac8c4910b6005c13f801d0c5a1a8c0fc816502a2101c00c818308f6224200cc7590032059c09580fc8033019413f828107ae04dc0e880fd008a05ac10e8287132628dc6ac80ea802f019400881610032101a009c011000201941fe82e11892216c0d0813d010e2fc413f91e50d4607e455d8e5d080e28e4786844d13ce039406d400d800205640c68003000a003400981c30035004e000806512fe07ec13780cf088a0244760827e800b0004032801107fa000c1408c4910b6004c4bf83f10e9e015400b8409003e0b8401e8fcf14d2329c7868d59157a2a2c6da93e3256e472c44a892720d62de40028efe803f00040ac8003002e070c0c6801b835e09aa00bc001002201941fe80030502004c1f88055080e31244bf8da30e9e216c0ac81a117e2005c17095b923ca12043018ab9104e2ce46ac857d20d64bb4844401784de052c0b080b880270044000801308120034170825702b2000c0e1822f219a312442d801704fe007402581fd0e921ae41a881770272068c0ce821f00350076000801100ca0ff4170825700060a04624885b02b22fc401191e507ae0f7455c8abd157e07446ac8f9914ae04ac36c840706661ab428a8f06802f0b8403e822503a21b1c1ee802303fa1ae2009c06507fa0044000815903423124001813f010e09fc006855d17e20b848f28ab910b62aec78689e71ab219746738013080e01bc0ea92ed18b24a3c49a8a1f0ea2244c09e80bd0df2019c07e86bf0159004e0328d590d5a3aac3fe8e8a801b000403f81588007000400880651892216c0ac800d00260b8400183f10e9e001c004c4091f9e156c01e4007800201944bf81a101861574003400380220004032801305c205643ac801f0812095c0068003002e09fc35185411892216c00e93b70012550455686f30dea121c78680311281007603280110002000c0ac8759003e1024006801704fe1a8c316801305c21504624885b0ffa206440b802103fa014c01281d1009e0f740158abb11ee009c23d851d0c3600746c385668057102412b8f111e1a3c743d2852d2d761e62013c01107fa059442d93e31a3a23dc0a9847b170600e4b4c8b7e804b05443ac8137048a08e411b858b00850086008806507fa205c40c82e104ae216c5f8855d23ca39746a58abb1572113c3a88f0d143a2dfc3d289ff0bb5007e09e81ec802f147c081401380220194000800d0006312442d8159002625fc00b827f0d464edcaa08aad08f63c3412c824d0519005e0c6817b035a00dc12040138002000c0ac8001012a0634059806700ed0036000800302b2080c37c805b03d20b84006801307e2005c09f825f027a06d402c4017802201943a78c4910b610247e7829d14d1004e0328011001a016c17086f91892216c025802d17e215740e391e5090208ec55d8abd2a8210247888f990d2e225491285f92f9e0742006c0110002019402d82e10df207a4624885b0ffa25fc3ac804b005a03bc0e3840904ae008c1eb83dd02e607440a081be8007000400880651892216c0ac840700061bac34e932711ea1ff44bf8819102e2aec55c87591e1a287407784091b324b84006827904fd003600883fd10b618b43d0818503ca104c71984150ea24d12001c4071892005c00180110002019442d897f07e21d3c00f8bf102a20082001c01100ca0004203801704fe1ab400982e11892216c0ac80031e865504373847b09022fc40bb81d280070194008800102b21d6400b827f00260b8420385411892216c3fe8819102e03bc2048257000607441ee802303fa1d2435c817701520674006847f0d29008e1708bf10aba5af2001c00102b231240918137000607f411c874902ed000e032801107fa1ab4170885b00062fc42ae91e51cba113c0b68abb126a3c444a7940b015e038200bc01305c2000403281590a3e) (ReplayFast.packedGroup 4 0x47c0ed932d002201940008199000a0fc4429874f12fe000c24684070d3a01ec73685f909e60922005c06500220004001800507e2214c4bf848d00160a04775800fa592101a006c199000a0fc4001848d04fe13a4007400b802200040328199000a0fc4429874f12fe000c246854100160b84964800987fa019400884070d3a0edc03d8e851cda17fc30290c8800b00040328011002e002420480050006123476d8407003209fc12a855d00260a0486681c3042a181c1178df5043600340e8804500361ff40b1803f0f2a3baa00dc22f0eb2381ca28400d84362fc424682610eb2048c09b800d007606040a6807303de06ac0a481cd02f9004e12a848d1db6098400981d100ca004417083dd091a09fc316840704ae2fc42ae80d90036058c01f8aad155e1d4c3a88a391e223e6457792250196034c23e854e803700441fe8065091a1d643fe8819102e006c3a987511c6637d410d851300861e442b8821d296a291451c812715dd004e2468137004a004c417923d1062071c0f780f3037e06ac59f817d0435004e00080251db61d6424688cb043607a48fe80130a26010c29c858b0e2e189c0a08181029a19840be856700e6050c0d5401b802201941fe881710321ff4316869d1a9623944f7885110be113c52287f316fe15c423986788033)) (q (ReplayFast.packedGroup 3 0x4c0e181af04d20ca4aaa4013831a126c10c813301ea06540bd87e100f204fc0fd88a1002a17bc0da96710be62d32006c00100060024076800100ca000c02b824d000a25fc2468407057a0a32005c01105c2214c3a793011e3a15745348495047e29d49e8400980ca0044000800507e2214c4bf8003091a002c204800905023bac2038ad90e0604045f881d1001a351c511865b020a5014296814b00260b841ee852a8027063424d8219098d002600080650022002c2048199000a0fc4429874f12fe000c246854100260b8478e800914d22b6452e8d5914ea2fc49e080cd2c3e088431a81568027002c001819501ba) (q (ReplayFast.packedGroup 2 0x141f88009001a0004008806505020154007400180ca000400882e107e2214c3a7897f091a004c00384091e3a095c5348a711f9a002c462867500fa351c56c81d1020a2fc41ee80a48027004403282e107e21d3c203800705e21022006c06500020044004800507e2000c0c6849b00ae00341408055080e) (ReplayFast.packedGroup 0 0x6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462266 : (runProg 6 (evenMask 217) (s2462266,get4 s2462266 0) p2462266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h51 h52 h58 h59 h61 h64 h96 h105 h107 h108 h115 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462266 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2755,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z804 1),Z3645,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1416,Z4104,Z1416,Z1416⟩,Z2022⟩,⟨⟨(R u7 Z296 7),(R Z2853 u115 115),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z965,Z3816,Z965,Z965⟩,Z1547,(R Z2302 u61 61)⟩,⟨⟨Z472,(R (R (R Z3258 u123 123) u125 125) u128 128),Z472,Z472⟩,⟨Z1105,Z3935,Z1105,Z1105⟩,Z1704,(R u107 Z2413 107)⟩,⟨⟨(R u6 Z635 6),Z3479,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1272,Z4012,Z1272,Z1272⟩,(R Z1876 u5 5),Z2577⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2777,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z849,Z3684,Z849,Z849⟩,⟨(R Z1452 u61 61),Z4132,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2054⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2886,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1001,Z3861,Z1001,Z1001⟩,Z1571,Z2334⟩,⟨⟨Z521,Z3335,Z521,Z521⟩,⟨(R u71 Z1148 71),Z3952,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1736,Z2444⟩,⟨⟨(R u70 Z673 70),Z3521,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1307,Z4031,Z1307,Z1307⟩,(R u6 Z1912 6),(R (R u51 Z2617 51) u52 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2796,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z886,Z3733,Z886,Z886⟩,⟨(R Z1479 u125 125),Z4151,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨(R u65 Z396 65),(R u57 Z2926 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1037,Z3886,Z1037,Z1037⟩,(R u96 Z1627 96),Z2359⟩,⟨⟨Z556,Z3385,Z556,Z556⟩,⟨Z1193,(R Z3974 u60 60),Z1193,Z1193⟩,Z1799,(R (R Z2486 u108 108) u128 128)⟩,⟨⟨(R u7 Z706 7),Z3572,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1348 u59 59),Z4051,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1947 70),(R Z2696 u115 115)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2814,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z925,Z3780,Z925,Z925⟩,Z1512,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123)⟩,⟨⟨Z442,(R (R (R Z3181 u58 58) u61 61) u64 64),Z442,Z442⟩,⟨(R u6 Z1071 6),Z3915,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1659 1),Z2379⟩,⟨⟨Z599,Z3436,Z599,Z599⟩,⟨(R u57 Z1232 57),Z3992,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1841,(R u121 Z2532 121)⟩,⟨⟨Z752,Z3602,Z752,Z752⟩,⟨(R (R Z1400 u32 32) u60 60),Z4072,(R (R Z1400 u32 32) u60 60),(R (R Z1400 u32 32) u60 60)⟩,Z1979,Z2727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2759,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z821 65),Z3654,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u96 Z1420 96),Z4109,(R u96 Z1420 96),(R u96 Z1420 96)⟩,Z2033⟩,⟨⟨(R u71 Z302 71),(R Z2857 u115 115),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z976 u52 52),Z3827,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1553,Z2317⟩,⟨⟨Z480,(R (R Z3263 u123 123) u125 125),Z480,Z480⟩,⟨(R u7 Z1118 7),Z3939,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1715,Z2418⟩,⟨⟨(R u6 Z644 6),Z3488,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1280,Z4016,Z1280,Z1280⟩,Z1883,Z2586⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2782,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z860,Z3696,Z860,Z860⟩,⟨Z1456,(R Z4137 u60 60),Z1456,Z1456⟩,Z2062⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2892,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1009,Z3874,Z1009,Z1009⟩,Z1576,Z2339⟩,⟨⟨Z533,Z3351,Z533,Z533⟩,⟨(R u71 Z1155 71),Z3958,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1744,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u70 Z679 70),Z3531,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1319 u122 122),Z4036,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1920 6),Z2684⟩⟩,⟨⟨⟨Z163,Z2802,Z163,Z163⟩,⟨Z895,Z3746,Z895,Z895⟩,⟨Z1487,Z4160,Z1487,Z1487⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u65 Z408 65),(R u121 Z2943 121),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1045,Z3901,Z1045,Z1045⟩,(R (R u96 Z1636 96) u128 128),Z2363⟩,⟨⟨Z574,Z3410,Z574,Z574⟩,⟨(R u96 Z1200 96),Z3978,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1812,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z720 71),Z3579,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1362,Z4056,Z1362,Z1362⟩,Z1952,Z2703⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u51 Z2819 51),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z947 u115 115),Z3786,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1517,Z2277⟩,⟨⟨Z450,(R (R (R Z3206 u122 122) u125 125) u128 128),Z450,Z450⟩,⟨(R u6 Z1077 6),Z3921,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1676 65),Z2384⟩,⟨⟨Z610,Z3443,Z610,Z610⟩,⟨(R u121 Z1249 121),Z3998,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1848,Z2548⟩,⟨⟨(R u96 Z771 96),Z3611,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1404,Z4076,Z1404,Z1404⟩,(R u71 Z1994 71),Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2764,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z3661,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1430,Z4114,Z1430,Z1430⟩,Z2039⟩,⟨⟨(R u71 Z310 71),Z2863,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z989,Z3831,Z989,Z989⟩,(R u96 Z1562 96),(R Z2326 u125 125)⟩,⟨⟨(R u107 Z504 107),Z3320,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u7 Z1126 7),Z3944,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1721,Z2422⟩,⟨⟨(R u6 Z651 6),Z3508,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1292 u58 58),Z4021,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1890,(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2786,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z872,Z3703,Z872,Z872⟩,⟨Z1462,Z4142,Z1462,Z1462⟩,(R u57 Z2074 57)⟩,⟨⟨(R u1 Z373 1),Z2901,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1022,Z3878,Z1022,Z1022⟩,(R u96 Z1614 96),Z2343⟩,⟨⟨Z548,Z3372,Z548,Z548⟩,⟨Z1164,Z3964,Z1164,Z1164⟩,(R u51 Z1752 51),Z2463⟩,⟨⟨(R u7 Z691 7),Z3547,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1327,Z4041,Z1327,Z1327⟩,(R u6 Z1925 6),Z2688⟩⟩,⟨⟨⟨Z189,Z2806,Z189,Z189⟩,⟨(R u51 Z902 51),Z3759,(R u51 Z902 51),(R u51 Z902 51)⟩,⟨Z1499,Z4164,Z1499,Z1499⟩,(R (R (R Z2166 u105 105) u108 108) u122 122)⟩,⟨⟨Z424,(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128),Z424,Z424⟩,⟨(R Z1054 u69 69),Z3905,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1640,Z2368⟩,⟨⟨(R Z578 u108 108),Z3417,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1212,Z3982,Z1212,Z1212⟩,(R (R Z1824 u44 44) u52 52),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u71 Z727 71),Z3585,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1372 u123 123),Z4061,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1967 7),Z2710⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u51 Z2824 51),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z951,Z3792,Z951,Z951⟩,(R u96 Z1522 96),Z2283⟩,⟨⟨Z457,Z3211,Z457,Z457⟩,⟨(R u70 Z1091 70),Z3925,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1687 u105 105),Z2392⟩,⟨⟨Z618,Z3458,Z618,Z618⟩,⟨(R u121 Z1257 121),Z4002,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1852,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u96 Z781 96),Z3623,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨(R u96 Z1408 96),Z4082,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R u71 Z2002 71),Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2768,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z837 65),Z3668,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1440,Z4119,Z1440,Z1440⟩,Z2045⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z2882 u52 52),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z995,Z3839,Z995,Z995⟩,(R u96 Z1566 96),Z2330⟩,⟨⟨Z512,Z3327,Z512,Z512⟩,⟨(R u71 Z1139 71),Z3948,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1727,Z2432⟩,⟨⟨(R u70 Z664 70),Z3514,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1297,Z4027,Z1297,Z1297⟩,(R Z1901 u69 69),(R u51 Z2610 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2791,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z878,Z3710,Z878,Z878⟩,⟨Z1471,Z4146,Z1471,Z1471⟩,Z2117⟩,⟨⟨(R u1 Z383 1),Z2908,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1031,Z3882,Z1031,Z1031⟩,(R u96 Z1619 96),Z2351⟩,⟨⟨(R Z552 u44 44),Z3378,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1187 u32 32),Z3970,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u107 Z1774 107),(R (R Z2482 u108 108) u128 128)⟩,⟨⟨(R u7 Z700 7),Z3566,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1344 u59 59),Z4046,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1940 70),Z2692⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2810,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u51 Z911 51),Z3763,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u96 Z1508 96),(R u107 Z2214 107)⟩,⟨⟨Z433,Z3158,Z433,Z433⟩,⟨(R u6 Z1063 6),Z3909,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1650 1),Z2374⟩,⟨⟨Z584,Z3427,Z584,Z584⟩,⟨(R u57 Z1225 57),Z3986,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1831,(R u121 Z2519 121)⟩,⟨⟨Z735,Z3593,Z735,Z735⟩,⟨Z1377,Z4066,Z1377,Z1377⟩,(R u7 Z1974 7),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2840,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z957,Z3806,Z957,Z957⟩,Z1532,(R Z2297 u61 61)⟩,⟨⟨Z466,(R (R (R Z3234 u59 59) u61 61) u64 64),Z466,Z466⟩,⟨(R u70 Z1099 70),Z3931,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1696,(R u107 Z2409 107)⟩,⟨⟨(R Z627 u69 69),Z3470,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1263,Z4008,Z1263,Z1263⟩,Z1866,Z2568⟩,⟨⟨(R u1 Z795 1),Z3635,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u96 Z1412 96),(R Z4087 u60 60),(R u96 Z1412 96),(R u96 Z1412 96)⟩,Z2011,(R Z2751 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2756,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z806 1),Z3651,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1417,Z4105,Z1417,Z1417⟩,Z2023⟩,⟨⟨(R u7 Z297 7),(R Z2854 u115 115),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z973 u52 52),Z3817,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1549,Z2304⟩,⟨⟨Z473,(R (R (R Z3259 u123 123) u125 125) u128 128),Z473,Z473⟩,⟨Z1110,Z3936,Z1110,Z1110⟩,Z1705,(R u107 Z2414 107)⟩,⟨⟨(R u6 Z638 6),Z3481,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1274,Z4013,Z1274,Z1274⟩,Z1879,Z2579⟩⟩,⟨⟨⟨Z35,Z2778,Z35,Z35⟩,⟨Z854,Z3689,Z854,Z854⟩,⟨(R Z1453 u61 61),Z4133,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2059⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2888,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1002,Z3866,Z1002,Z1002⟩,Z1572,Z2335⟩,⟨⟨Z527,Z3337,Z527,Z527⟩,⟨(R u71 Z1150 71),Z3955,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1741,Z2450⟩,⟨⟨(R u70 Z674 70),Z3522,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1312,Z4032,Z1312,Z1312⟩,(R u6 Z1914 6),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2797,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z889,Z3735,Z889,Z889⟩,⟨(R Z1480 u125 125),Z4152,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R u65 Z399 65),(R u57 Z2927 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1039,Z3897,Z1039,Z1039⟩,(R u96 Z1630 96),Z2360⟩,⟨⟨Z558,Z3386,Z558,Z558⟩,⟨(R u96 Z1194 96),Z3975,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1800,(R (R Z2487 u108 108) u128 128)⟩,⟨⟨Z709,Z3574,Z709,Z709⟩,⟨Z1351,Z4052,Z1351,Z1351⟩,(R u70 Z1949 70),(R Z2697 u115 115)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2815,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z926,Z3782,Z926,Z926⟩,Z1513,(R (R (R u107 Z2221 107) u108 108) u123 123)⟩,⟨⟨Z443,(R (R Z3183 u58 58) u61 61),Z443,Z443⟩,⟨(R u6 Z1073 6),Z3916,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1661,Z2380⟩,⟨⟨(R Z601 u5 5),Z3437,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1234 57),Z3993,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1844,(R Z2537 u115 115)⟩,⟨⟨(R Z760 u32 32),Z3603,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨(R (R Z1401 u32 32) u60 60),Z4073,(R (R Z1401 u32 32) u60 60),(R (R Z1401 u32 32) u60 60)⟩,(R u71 Z1988 71),Z2729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2760,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z824 65),Z3656,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1421,(R Z4110 u60 60),Z1421,Z1421⟩,Z2034⟩,⟨⟨(R u71 Z303 71),(R Z2858 u115 115),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z977 u52 52),Z3828,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1555 u32 32),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R Z496 u43 43),Z3317,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u7 Z1120 7),Z3940,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1716,(R u107 Z2419 107)⟩,⟨⟨(R u6 Z647 6),Z3491,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1281,Z4017,Z1281,Z1281⟩,Z1884,(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2783,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z863,Z3697,Z863,Z863⟩,⟨Z1457,Z4138,Z1457,Z1457⟩,Z2063⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2895,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1013,Z3875,Z1013,Z1013⟩,Z1578,Z2340⟩,⟨⟨Z538,Z3352,Z538,Z538⟩,⟨(R u71 Z1156 71),Z3961,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1745,(R Z2459 u64 64)⟩,⟨⟨Z682,Z3534,Z682,Z682⟩,⟨(R Z1320 u122 122),Z4037,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1921 6),Z2685⟩⟩,⟨⟨⟨Z164,Z2803,Z164,Z164⟩,⟨Z896,Z3754,Z896,Z896⟩,⟨Z1488,Z4161,Z1488,Z1488⟩,Z2161⟩,⟨⟨(R u65 Z411 65),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1048,Z3902,Z1048,Z1048⟩,(R (R u96 Z1637 96) u128 128),Z2365⟩,⟨⟨(R Z575 u108 108),Z3412,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1202,Z3979,Z1202,Z1202⟩,(R (R Z1820 u44 44) u52 52),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z721 71),Z3581,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1365,Z4058,Z1365,Z1365⟩,Z1958,Z2704⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2820,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z948 u115 115),Z3787,(R Z948 u115 115),(R Z948 u115 115)⟩,(R u96 Z1518 96),Z2278⟩,⟨⟨Z451,(R (R (R Z3207 u122 122) u125 125) u128 128),Z451,Z451⟩,⟨Z1079,Z3922,Z1079,Z1079⟩,(R u65 Z1679 65),Z2385⟩,⟨⟨Z612,Z3445,Z612,Z612⟩,⟨(R u121 Z1251 121),Z3999,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1849 u108 108),Z2551⟩,⟨⟨Z772,Z3613,Z772,Z772⟩,⟨Z1405,Z4078,Z1405,Z1405⟩,(R u71 Z1997 71),Z2738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2765,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z832 65),Z3663,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1431,Z4115,Z1431,Z1431⟩,Z2040⟩,⟨⟨(R u71 Z311 71),Z2869,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z990,Z3833,Z990,Z990⟩,(R u96 Z1563 96),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z506,Z3321,Z506,Z506⟩,⟨(R u7 Z1127 7),Z3945,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1722,Z2424⟩,⟨⟨(R u6 Z653 6),Z3509,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1293 u58 58),Z4023,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1892,(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2787,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z873,Z3706,Z873,Z873⟩,⟨Z1465,Z4143,Z1465,Z1465⟩,(R u57 Z2081 57)⟩,⟨⟨(R u1 Z376 1),Z2904,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1025 u5 5),Z3879,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u96 Z1615 96),Z2345⟩,⟨⟨(R Z549 u44 44),Z3373,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1170,Z3965,Z1170,Z1170⟩,(R u51 Z1758 51),Z2465⟩,⟨⟨(R u7 Z694 7),Z3550,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1330,Z4043,Z1330,Z1330⟩,Z1926,Z2689⟩⟩,⟨⟨⟨Z190,(R u51 Z2807 51),Z190,Z190⟩,⟨Z903,Z3760,Z903,Z903⟩,⟨Z1500,(R Z4165 u60 60),Z1500,Z1500⟩,(R (R (R Z2167 u105 105) u108 108) u122 122)⟩,⟨⟨Z425,(R (R (R Z3102 u108 108) u122 122) u123 123),Z425,Z425⟩,⟨(R Z1055 u69 69),Z3906,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1644 1),Z2369⟩,⟨⟨(R Z579 u108 108),Z3422,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1216,Z3983,Z1216,Z1216⟩,(R (R Z1825 u44 44) u52 52),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u71 Z729 71),Z3586,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1373 u123 123),Z4062,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1968 7),Z2712⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2834,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z952,Z3801,Z952,Z952⟩,(R u96 Z1523 96),Z2287⟩,⟨⟨Z459,Z3231,Z459,Z459⟩,⟨(R u70 Z1093 70),Z3926,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1693,Z2396⟩,⟨⟨Z619,Z3463,Z619,Z619⟩,⟨(R u121 Z1258 121),Z4005,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1857,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u96 Z784 96),Z3629,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨Z1409,Z4083,Z1409,Z1409⟩,(R u71 Z2003 71),(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2770,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z840,Z3670,Z840,Z840⟩,⟨Z1442,(R Z4120 u60 60),Z1442,Z1442⟩,Z2048⟩,⟨⟨Z315,(R Z2883 u64 64),Z315,Z315⟩,⟨Z998,Z3840,Z998,Z998⟩,(R u96 Z1567 96),Z2331⟩,⟨⟨(R u107 Z513 107),Z3328,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u71 Z1142 71),Z3949,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1730,Z2435⟩,⟨⟨(R u70 Z667 70),Z3515,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1300,Z4028,Z1300,Z1300⟩,(R Z1902 u69 69),(R u51 Z2613 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2792,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z880,Z3712,Z880,Z880⟩,⟨(R Z1476 u125 125),Z4148,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2122⟩,⟨⟨(R u1 Z385 1),(R Z2909 u128 128),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1032,Z3883,Z1032,Z1032⟩,(R u96 Z1621 96),Z2356⟩,⟨⟨(R Z553 u44 44),Z3380,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1189 u32 32),Z3971,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u107 Z1777 107),(R Z2483 u108 108)⟩,⟨⟨(R u7 Z701 7),Z3568,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1345 u59 59),Z4047,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1941 70),Z2693⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u51 Z2811 51),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u51 Z913 51),Z3775,(R u51 Z913 51),(R u51 Z913 51)⟩,(R u96 Z1509 96),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123)⟩,⟨⟨Z434,Z3178,Z434,Z434⟩,⟨(R u6 Z1065 6),Z3910,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1653 1),Z2376⟩,⟨⟨Z587,Z3432,Z587,Z587⟩,⟨(R u57 Z1226 57),Z3987,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1832,(R u121 Z2522 121)⟩,⟨⟨Z739,Z3595,Z739,Z739⟩,⟨Z1378,Z4068,Z1378,Z1378⟩,(R u7 Z1976 7),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2841,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z959,Z3808,Z959,Z959⟩,Z1534,(R Z2299 u61 61)⟩,⟨⟨Z468,(R (R Z3236 u59 59) u64 64),Z468,Z468⟩,⟨(R u70 Z1100 70),Z3932,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1698,Z2410⟩,⟨⟨(R Z628 u69 69),Z3471,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1269,(R Z4009 u60 60),Z1269,Z1269⟩,Z1869,Z2570⟩,⟨⟨(R u1 Z798 1),Z3641,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u96 Z1413 96),Z4088,(R u96 Z1413 96),(R u96 Z1413 96)⟩,Z2016,(R Z2752 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2757,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z811 1),Z3652,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u96 Z1418 96),Z4106,(R u96 Z1418 96),(R u96 Z1418 96)⟩,Z2025⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z2855 u115 115),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z974 u52 52),Z3823,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1550,Z2306⟩,⟨⟨Z474,(R (R (R Z3260 u123 123) u125 125) u128 128),Z474,Z474⟩,⟨(R u7 Z1113 7),Z3937,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1707,(R u107 Z2415 107)⟩,⟨⟨(R u6 Z641 6),Z3483,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1275,Z4014,Z1275,Z1275⟩,Z1880,Z2580⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2780,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z856,Z3690,Z856,Z856⟩,⟨(R Z1454 u61 61),Z4135,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2060⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2889,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1003,Z3868,Z1003,Z1003⟩,Z1573,Z2336⟩,⟨⟨Z528,Z3339,Z528,Z528⟩,⟨(R u71 Z1152 71),Z3956,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1742,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u70 Z676 70),Z3524,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1317 u122 122),Z4033,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1915 6),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩⟩,⟨⟨⟨Z161,Z2800,Z161,Z161⟩,⟨Z892,Z3737,Z892,Z892⟩,⟨Z1481,Z4158,Z1481,Z1481⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u65 Z402 65),(R u57 Z2928 57),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1041,Z3898,Z1041,Z1041⟩,(R u96 Z1634 96),Z2361⟩,⟨⟨Z564,Z3388,Z564,Z564⟩,⟨Z1196,Z3976,Z1196,Z1196⟩,Z1803,Z2488⟩,⟨⟨(R u71 Z714 71),Z3575,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1356,Z4054,Z1356,Z1356⟩,(R u70 Z1950 70),(R Z2698 u115 115)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u51 Z2817 51),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z929,Z3783,Z929,Z929⟩,Z1514,(R (R u107 (R Z2222 u105 105) 107) u123 123)⟩,⟨⟨Z446,Z3204,Z446,Z446⟩,⟨(R u6 Z1074 6),Z3917,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1670 65),Z2381⟩,⟨⟨(R Z602 u5 5),Z3439,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1235 57),Z3994,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1846 u108 108),Z2541⟩,⟨⟨(R Z763 u32 32),Z3606,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨(R u96 Z1402 96),(R Z4074 u60 60),(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u71 Z1991 71),Z2730⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2761,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z826 65),Z3658,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1425,Z4111,Z1425,Z1425⟩,Z2035⟩,⟨⟨(R u71 Z308 71),Z2859,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z981,Z3829,Z981,Z981⟩,(R Z1558 u32 32),(R Z2324 u105 105)⟩,⟨⟨(R Z500 u43 43),Z3318,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u7 Z1122 7),Z3942,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1718,(R u107 Z2420 107)⟩,⟨⟨(R u6 Z648 6),Z3495,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1283,Z4018,Z1283,Z1283⟩,Z1886,(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2784,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z866,Z3699,Z866,Z866⟩,⟨Z1459,Z4139,Z1459,Z1459⟩,(R u57 Z2070 57)⟩,⟨⟨Z368,Z2897,Z368,Z368⟩,⟨Z1017,Z3876,Z1017,Z1017⟩,Z1579,Z2341⟩,⟨⟨Z539,Z3353,Z539,Z539⟩,⟨Z1158,Z3962,Z1158,Z1158⟩,Z1746,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z686,Z3545,Z686,Z686⟩,⟨(R Z1321 u122 122),Z4039,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1923 6),Z2686⟩⟩,⟨⟨⟨Z187,Z2804,Z187,Z187⟩,⟨Z898,Z3756,Z898,Z898⟩,⟨Z1490,(R Z4162 u60 60),Z1490,Z1490⟩,(R (R (R Z2164 u105 105) u108 108) u122 122)⟩,⟨⟨(R Z417 u105 105),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R Z1051 u69 69),Z3903,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R u96 Z1638 96) u128 128),Z2366⟩,⟨⟨(R Z576 u108 108),Z3413,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u96 Z1204 96),Z3980,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R Z1822 u52 52),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z723 71),Z3582,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1370 u123 123),Z4059,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u7 Z1962 7),Z2706⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2821,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z949 u115 115),Z3789,(R Z949 u115 115),(R Z949 u115 115)⟩,(R u96 Z1519 96),Z2280⟩,⟨⟨Z453,(R (R Z3209 u122 122) u125 125),Z453,Z453⟩,⟨(R u70 Z1086 70),Z3923,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1682 65),Z2386⟩,⟨⟨Z613,Z3446,Z613,Z613⟩,⟨(R u121 Z1252 121),Z4000,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1850 u108 108),Z2560⟩,⟨⟨(R u96 Z775 96),Z3620,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨(R u96 Z1406 96),Z4079,(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R u71 Z1999 71),Z2739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2766,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z834 65),Z3665,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1434,Z4116,Z1434,Z1434⟩,Z2042⟩,⟨⟨(R u71 Z312 71),(R (R Z2880 u52 52) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z991,Z3835,Z991,Z991⟩,(R u96 Z1564 96),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u107 Z507 107),Z3323,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u7 Z1129 7),Z3946,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1724,(R u107 Z2425 107)⟩,⟨⟨Z656,Z3510,Z656,Z656⟩,⟨(R Z1294 u58 58),Z4024,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1895,(R u51 Z2606 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2788,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z875,Z3707,Z875,Z875⟩,⟨Z1466,(R Z4144 u60 60),Z1466,Z1466⟩,(R u57 Z2083 57)⟩,⟨⟨(R u1 Z377 1),(R Z2906 u128 128),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1027 u5 5),Z3880,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u96 Z1616 96),Z2346⟩,⟨⟨(R Z550 u44 44),Z3375,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1176,Z3966,Z1176,Z1176⟩,(R Z1768 u43 43),Z2470⟩,⟨⟨(R u7 Z695 7),Z3563,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1333,Z4044,Z1333,Z1333⟩,(R u70 Z1935 70),Z2690⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2808,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u51 Z905 51),Z3761,(R u51 Z905 51),(R u51 Z905 51)⟩,⟨(R Z1502 u32 32),(R Z4166 u60 60),(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z427,(R (R (R Z3103 u108 108) u123 123) u128 128),Z427,Z427⟩,⟨Z1057,Z3907,Z1057,Z1057⟩,(R u1 Z1647 1),Z2371⟩,⟨⟨Z580,Z3424,Z580,Z580⟩,⟨(R u57 Z1220 57),Z3984,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1826,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z730 71),Z3589,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1374 u123 123),Z4063,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1971 7),Z2713⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2835,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z953,Z3803,Z953,Z953⟩,Z1525,Z2289⟩,⟨⟨Z460,(R (R (R Z3232 u59 59) u61 61) u64 64),Z460,Z460⟩,⟨(R u70 Z1095 70),Z3929,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1694,Z2398⟩,⟨⟨Z622,Z3464,Z622,Z622⟩,⟨(R u121 Z1260 121),Z4006,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1858,(R Z2566 u58 58)⟩,⟨⟨Z787,Z3632,Z787,Z787⟩,⟨Z1410,Z4085,Z1410,Z1410⟩,(R u71 Z2004 71),(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2771,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z845,Z3675,Z845,Z845⟩,⟨(R Z1450 u61 61),Z4121,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2049⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z2884 u52 52) u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z999,Z3841,Z999,Z999⟩,(R u96 Z1569 96),Z2332⟩,⟨⟨(R u107 Z516 107),Z3331,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R u71 Z1144 71),Z3950,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1731,Z2437⟩,⟨⟨(R u70 Z668 70),Z3517,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1303,(R Z4029 u60 60),Z1303,Z1303⟩,Z1905,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2793,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z882,Z3713,Z882,Z882⟩,⟨(R Z1477 u125 125),Z4149,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2124⟩,⟨⟨(R u1 Z386 1),(R Z2910 u128 128),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1034,Z3884,Z1034,Z1034⟩,(R u96 Z1624 96),Z2357⟩,⟨⟨Z554,Z3382,Z554,Z554⟩,⟨Z1190,Z3972,Z1190,Z1190⟩,(R u107 Z1783 107),(R (R Z2484 u108 108) u128 128)⟩,⟨⟨(R u7 Z703 7),Z3569,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1346 u59 59),Z4048,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1944 70),(R Z2694 u115 115)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u51 Z2812 51),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u51 Z916 51),Z3776,(R u51 Z916 51),(R u51 Z916 51)⟩,(R u96 Z1510 96),(R (R u107 (R Z2218 u105 105) 107) u108 108)⟩,⟨⟨Z437,(R (R (R Z3179 u58 58) u61 61) u64 64),Z437,Z437⟩,⟨(R u6 Z1067 6),Z3911,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1655 1),Z2377⟩,⟨⟨Z590,Z3433,Z590,Z590⟩,⟨(R u57 Z1229 57),Z3988,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1835,(R u121 Z2523 121)⟩,⟨⟨Z743,Z3596,Z743,Z743⟩,⟨Z1383,Z4069,Z1383,Z1383⟩,(R u7 Z1977 7),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z2846,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z962,Z3810,Z962,Z962⟩,Z1545,(R Z2300 u61 61)⟩,⟨⟨Z469,(R (R Z3237 u59 59) u61 61),Z469,Z469⟩,⟨(R u70 Z1102 70),(R Z3933 u60 60),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1699,Z2411⟩,⟨⟨(R Z632 u69 69),Z3472,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1270,(R Z4010 u60 60),Z1270,Z1270⟩,(R Z1874 u5 5),Z2571⟩,⟨⟨(R u1 Z800 1),Z3642,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R u96 Z1414 96),Z4089,(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2017,Z2753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2758,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z814,Z3653,Z814,Z814⟩,⟨(R u96 Z1419 96),Z4108,(R u96 Z1419 96),(R u96 Z1419 96)⟩,Z2028⟩,⟨⟨(R u71 Z301 71),Z2856,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z975 u52 52),Z3826,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1552,Z2311⟩,⟨⟨Z477,(R (R Z3261 u125 125) u128 128),Z477,Z477⟩,⟨(R u7 Z1116 7),Z3938,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1710,Z2416⟩,⟨⟨(R u6 Z642 6),Z3486,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1277,Z4015,Z1277,Z1277⟩,Z1881,Z2583⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2781,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z858,Z3691,Z858,Z858⟩,⟨Z1455,Z4136,Z1455,Z1455⟩,Z2061⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2891,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1004,Z3873,Z1004,Z1004⟩,Z1575,Z2337⟩,⟨⟨Z529,Z3341,Z529,Z529⟩,⟨(R u71 Z1153 71),Z3957,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1743,(R Z2457 u44 44)⟩,⟨⟨(R u70 Z677 70),Z3525,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1318 u122 122),Z4034,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1918 6),(R (R u51 Z2620 51) u59 59)⟩⟩,⟨⟨⟨Z162,Z2801,Z162,Z162⟩,⟨Z894,Z3739,Z894,Z894⟩,⟨Z1486,(R Z4159 u60 60),Z1486,Z1486⟩,(R Z2142 u58 58)⟩,⟨⟨(R u65 Z405 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1043,Z3900,Z1043,Z1043⟩,(R (R u96 Z1635 96) u128 128),Z2362⟩,⟨⟨Z565,Z3390,Z565,Z565⟩,⟨(R u96 Z1198 96),Z3977,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1806,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u71 Z717 71),Z3577,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1360,Z4055,Z1360,Z1360⟩,(R u70 Z1951 70),Z2700⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u51 Z2818 51),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z935,Z3784,Z935,Z935⟩,Z1516,Z2276⟩,⟨⟨Z448,(R (R (R Z3205 u122 122) u125 125) u128 128),Z448,Z448⟩,⟨(R u6 Z1076 6),Z3918,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨Z609,Z3441,Z609,Z609⟩,⟨(R u121 Z1246 121),Z3997,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1847 u108 108),Z2547⟩,⟨⟨(R u96 Z768 96),Z3610,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨Z1403,Z4075,Z1403,Z1403⟩,(R u71 Z1993 71),Z2733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z828 65),Z3660,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1428,Z4112,Z1428,Z1428⟩,Z2038⟩,⟨⟨(R u71 Z309 71),Z2862,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z986,Z3830,Z986,Z986⟩,(R u96 Z1561 96),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z503,Z3319,Z503,Z503⟩,⟨(R u7 Z1124 7),Z3943,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1720,(R u107 Z2421 107)⟩,⟨⟨(R u6 Z650 6),Z3501,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1291 u58 58),Z4020,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1889,(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2785,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z868,Z3701,Z868,Z868⟩,⟨Z1460,Z4140,Z1460,Z1460⟩,(R u57 Z2072 57)⟩,⟨⟨(R u1 Z370 1),Z2898,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1019,Z3877,Z1019,Z1019⟩,Z1586,Z2342⟩,⟨⟨Z544,Z3357,Z544,Z544⟩,⟨Z1163,Z3963,Z1163,Z1163⟩,(R u51 Z1749 51),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u7 Z688 7),Z3546,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1322,Z4040,Z1322,Z1322⟩,(R u6 Z1924 6),Z2687⟩⟩,⟨⟨⟨Z188,Z2805,Z188,Z188⟩,⟨Z900,Z3758,Z900,Z900⟩,⟨Z1491,Z4163,Z1491,Z1491⟩,(R (R Z2165 u105 105) u108 108)⟩,⟨⟨Z421,(R (R (R Z3100 u122 122) u123 123) u128 128),Z421,Z421⟩,⟨(R Z1053 u69 69),Z3904,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R u96 Z1639 96) u128 128),Z2367⟩,⟨⟨(R Z577 u108 108),Z3415,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u96 Z1207 96),Z3981,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R (R Z1823 u44 44) u52 52),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u71 Z726 71),Z3583,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1371 u123 123),(R Z4060 u60 60),(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u7 Z1965 7),Z2707⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u51 Z2823 51),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z950 u115 115),Z3791,(R Z950 u115 115),(R Z950 u115 115)⟩,(R u96 Z1520 96),Z2281⟩,⟨⟨Z454,(R (R Z3210 u122 122) u128 128),Z454,Z454⟩,⟨(R u70 Z1089 70),Z3924,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1685 65),Z2390⟩,⟨⟨Z616,Z3456,Z616,Z616⟩,⟨(R u121 Z1255 121),Z4001,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1851 u108 108),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u96 Z777 96),Z3621,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨(R u96 Z1407 96),Z4081,(R u96 Z1407 96),(R u96 Z1407 96)⟩,(R u71 Z2000 71),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2767,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z835 65),Z3666,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1439,Z4118,Z1439,Z1439⟩,Z2043⟩,⟨⟨(R u71 Z313 71),(R (R Z2881 u52 52) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z992,Z3837,Z992,Z992⟩,(R u96 Z1565 96),Z2329⟩,⟨⟨(R u107 Z510 107),Z3325,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u7 Z1130 7),Z3947,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1725,(R u107 Z2427 107)⟩,⟨⟨(R u70 Z661 70),Z3512,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1295 u58 58),Z4025,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1900 u69 69),(R u51 Z2607 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2790,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z876,Z3708,Z876,Z876⟩,⟨Z1468,Z4145,Z1468,Z1468⟩,(R Z2086 u43 43)⟩,⟨⟨(R u1 Z379 1),(R Z2907 u128 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1028 u5 5),Z3881,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u96 Z1618 96),Z2348⟩,⟨⟨(R Z551 u44 44),Z3376,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1184 u32 32),Z3969,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1773,Z2476⟩,⟨⟨(R u7 Z697 7),Z3564,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1339,(R Z4045 u60 60),Z1339,Z1339⟩,(R u70 Z1938 70),Z2691⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2809,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u51 Z907 51),Z3762,(R u51 Z907 51),(R u51 Z907 51)⟩,⟨(R Z1505 u32 32),Z4167,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R (R Z2169 u108 108) u122 122)⟩,⟨⟨Z431,(R (R (R Z3104 u108 108) u122 122) u128 128),Z431,Z431⟩,⟨(R u6 Z1060 6),Z3908,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1649 1),Z2372⟩,⟨⟨Z583,Z3425,Z583,Z583⟩,⟨(R u57 Z1223 57),Z3985,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1828,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z732 71),Z3591,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1375,Z4065,Z1375,Z1375⟩,(R u7 Z1973 7),Z2719⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2836,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z954,Z3805,Z954,Z954⟩,Z1526,Z2294⟩,⟨⟨Z463,(R (R (R Z3233 u59 59) u61 61) u64 64),Z463,Z463⟩,⟨(R u70 Z1097 70),Z3930,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1695,(R Z2404 u43 43)⟩,⟨⟨Z625,Z3469,Z625,Z625⟩,⟨(R u121 Z1261 121),Z4007,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1860,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z792,Z3633,Z792,Z792⟩,⟨Z1411,Z4086,Z1411,Z1411⟩,Z2005,(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2776,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z847,Z3680,Z847,Z847⟩,⟨(R Z1451 u61 61),Z4122,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2051⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z2885 u52 52) u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1000,Z3854,Z1000,Z1000⟩,(R u96 Z1570 96),Z2333⟩,⟨⟨(R u107 Z519 107),Z3333,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R u71 Z1146 71),Z3951,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1733,Z2439⟩,⟨⟨(R u70 Z670 70),Z3519,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1306,Z4030,Z1306,Z1306⟩,(R u6 Z1909 6),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2794,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z884,Z3715,Z884,Z884⟩,⟨(R Z1478 u125 125),(R Z4150 u60 60),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2126⟩,⟨⟨Z391,(R Z2911 u128 128),Z391,Z391⟩,⟨Z1035,Z3885,Z1035,Z1035⟩,(R u96 Z1625 96),Z2358⟩,⟨⟨Z555,Z3384,Z555,Z555⟩,⟨(R u96 Z1191 96),(R Z3973 u60 60),(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R Z1795 u115 115),(R Z2485 u128 128)⟩,⟨⟨(R u7 Z704 7),Z3570,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1347 u59 59),Z4049,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1946 70),(R Z2695 u115 115)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u51 Z2813 51),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z919,Z3778,Z919,Z919⟩,(R u96 Z1511 96),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123)⟩,⟨⟨Z440,(R (R (R Z3180 u58 58) u61 61) u64 64),Z440,Z440⟩,⟨(R u6 Z1069 6),Z3912,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1658 1),Z2378⟩,⟨⟨Z596,Z3434,Z596,Z596⟩,⟨(R u57 Z1231 57),Z3991,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1837,(R u121 Z2531 121)⟩,⟨⟨Z746,Z3598,Z746,Z746⟩,⟨Z1389,Z4070,Z1389,Z1389⟩,(R u7 Z1978 7),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2847,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z963,Z3811,Z963,Z963⟩,Z1546,(R Z2301 u61 61)⟩,⟨⟨Z471,Z3257,Z471,Z471⟩,⟨(R u70 Z1103 70),(R Z3934 u60 60),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1701,Z2412⟩,⟨⟨Z633,Z3477,Z633,Z633⟩,⟨Z1271,Z4011,Z1271,Z1271⟩,(R Z1875 u5 5),Z2573⟩,⟨⟨(R u1 Z802 1),Z3644,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1415,Z4102,Z1415,Z1415⟩,Z2019,Z2754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462266 ok2462266)
