import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2472733 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3293511) (lf 286739) (lf 286739)) (lf 125905424130211) (lf 1144019871287591070) (lf 7181492323)) (node (node (lf 1302663) (lf 1105937) (lf 1302663) (lf 1302663)) (lf 102816082665643) (lf 8486466157489704943750) (lf 129758144315562)) (node (node (lf 118208171532435) (lf 17046839422) (lf 118208171532435) (lf 118208171532435)) (lf 797232803100295312) (lf 8781650092566125297862) (lf 62129856946225)) (node (node (lf 1286293) (lf 16913006716) (lf 1286293) (lf 1286293)) (lf 34638710399019) (lf 14698586317) (lf 3195139))) (node (node (node (lf 303109) (lf 3228003) (lf 303109) (lf 303109)) (lf 56628003282983) (lf 9445602264933595545776) (lf 130307766132901)) (node (node (lf 1204243) (lf 1785991) (lf 1204243) (lf 1204243)) (lf 4094042157) (lf 129206509478091) (lf 68726792429645)) (node (node (lf 119307280507029) (lf 98967321215016) (lf 119307280507029) (lf 119307280507029)) (lf 33538661720085) (lf 1744981) (lf 139654621610198)) (node (node (lf 10671579287) (lf 128657222615126) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 1135030265628426396) (lf 3162383))) (node (node (node (lf 9739988966106397196292) (lf 10201636888) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 22542605918217) (lf 13624729795) (lf 56631426072614)) (node (node (lf 46732801122323) (lf 17046757502) (lf 46732801122323) (lf 46732801122323)) (lf 1433647) (lf 7315529805) (lf 1135037413527748780)) (node (node (lf 7969822186296669536392) (lf 116560312827956) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34088618967078) (lf 51682885648454) (lf 140754468831420)) (node (node (lf 106113677893785) (lf 15033303136) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665309) (lf 140202833862863) (lf 3244321))) (node (node (node (lf 1417349) (lf 15033475168) (lf 1417349) (lf 1417349)) (lf 128105521160357) (lf 15369674949) (lf 136904835899561)) (node (node (lf 6641530511650192507012) (lf 1786001) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226795) (lf 7449747535) (lf 69826438291503)) (node (node (lf 120409073868947) (lf 125356808634426) (lf 120409073868947) (lf 120409073868947)) (lf 106115288703145) (lf 123709622493337) (lf 141304359002361)) (node (node (lf 11476983971) (lf 136355146301546) (lf 11476983971) (lf 11476983971)) (lf 8523341883) (lf 6510215200) (lf 3326257)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (lf 99517413531813) (lf 106115691389089) (lf 7181459491)) (node (node (lf 1695903) (lf 11275395112) (lf 1695903) (lf 1695903)) (lf 129205167038635) (lf 15638143173) (lf 68727060930667)) (node (node (lf 963857191810515078) (lf 12886147096) (lf 963857191810515078) (lf 963857191810515078)) (lf 3959857203) (lf 12396644407632502292496) (lf 62129789599792)) (node (node (lf 2214846487) (lf 123159530176596) (lf 2214846487) (lf 2214846487)) (lf 279256166205571098) (lf 16980336797) (lf 3285391))) (node (node (node (lf 1351813) (lf 3309935) (lf 1351813) (lf 1351813)) (lf 6912598055) (lf 9445602263833815416992) (lf 129757943210148)) (node (node (lf 1812127763) (lf 15301927012) (lf 1812127763) (lf 1812127763)) (lf 7315365933) (lf 120410416439491) (lf 139104127639781)) (node (node (lf 101715094462601) (lf 117659019165736) (lf 101715094462601) (lf 101715094462601)) (lf 270245118056103956) (lf 46734747664404) (lf 16712016057)) (node (node (lf 14966579351) (lf 139652339056726) (lf 14966579351) (lf 14966579351)) (lf 68723570860061) (lf 53332690001951) (lf 3293455))) (node (node (node (lf 237585) (lf 12080685108) (lf 237585) (lf 237585)) (lf 252227970163589128) (lf 55530505150531) (lf 16040911047)) (node (node (lf 46732801187861) (lf 11275477032) (lf 46732801187861) (lf 46732801187861)) (lf 3154468903) (lf 1679563) (lf 62129856929871)) (node (node (lf 32437539397651) (lf 125356405981236) (lf 32437539397651) (lf 32437539397651)) (lf 34088216215574) (lf 14564384919) (lf 8523726910)) (node (node (lf 8264866511433774596240) (lf 126459138850916) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557138605) (lf 122610245099679) (lf 3227941))) (node (node (node (lf 1679533) (lf 15436128358) (lf 1679533) (lf 1679533)) (lf 6789194545579406164104) (lf 56630687883331) (lf 1925227)) (node (node (lf 1237015) (lf 15302008932) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 7449731143) (lf 131407411994831)) (node (node (lf 1286173) (lf 136351925076026) (lf 1286173) (lf 1286173)) (lf 136901614280873) (lf 15101272217) (lf 141304358772929)) (node (node (lf 55528088969251) (lf 16912449648) (lf 55528088969251) (lf 55528088969251)) (lf 8523341855) (lf 123710025113761) (lf 3309885)))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (lf 6641602578041397330052) (lf 141300197744801) (lf 55531981545509)) (node (node (lf 139273) (lf 12483354682) (lf 139273) (lf 139273)) (lf 129205167022243) (lf 1044949476048404616) (lf 59930565189677)) (node (node (lf 31338296188949) (lf 123155503644696) (lf 31338296188949) (lf 31338296188949)) (lf 417827) (lf 15101206733) (lf 679987)) (node (node (lf 6375596059) (lf 14227996756) (lf 6375596059) (lf 6375596059)) (lf 105016045559963) (lf 16980385997) (lf 3211529))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (lf 127005338443943) (lf 5570601027) (lf 1062977070777794724)) (node (node (lf 10403094675) (lf 15704580202) (lf 10403094675) (lf 10403094675)) (lf 15906218155) (lf 981897982156300482) (lf 139104127639725)) (node (node (lf 119307817394325) (lf 126455112319016) (lf 119307817394325) (lf 119307817394325)) (lf 103366241058964) (lf 119311307415701) (lf 8389492796)) (node (node (lf 53328528793629) (lf 15705260138) (lf 53328528793629) (lf 53328528793629)) (lf 11658900734477227950124) (lf 69825364418591) (lf 3211543))) (node (node (node (lf 368669) (lf 1572997) (lf 368669) (lf 368669)) (lf 97318121824393) (lf 11953940561512599404548) (lf 1071984270166769830)) (node (node (lf 99516071190675) (lf 12483436602) (lf 99516071190675) (lf 99516071190675)) (lf 7449468967) (lf 15906513101) (lf 62129856897071)) (node (node (lf 102815008792731) (lf 136351522422836) (lf 102815008792731) (lf 102815008792731)) (lf 8120639541) (lf 123709622509781) (lf 17249067247)) (node (node (lf 2885984291) (lf 138553766936676) (lf 2885984291) (lf 2885984291)) (lf 139101174472861) (lf 9371954918371161129118) (lf 3309863))) (node (node (node (lf 647185) (lf 1089648) (lf 647185) (lf 647185)) (lf 8560118009301034123400) (lf 13893165251) (lf 495455339819909162)) (node (node (lf 5838675991) (lf 15704662122) (lf 5838675991) (lf 5838675991)) (lf 62125695672361) (lf 14966989007) (lf 140203773452495)) (node (node (lf 4093878293) (lf 14362869846) (lf 4093878293) (lf 4093878293)) (lf 136902151184537) (lf 14967070923) (lf 141303956119745)) (node (node (lf 55528357437477) (lf 139654889193596) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117051) (lf 15101206689) (lf 3178821)))) (node (node (node (node (lf 873787397950718084) (lf 3211615) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 141300197728433) (lf 55531914428452)) (node (node (lf 1187977) (lf 14228185172) (lf 1187977) (lf 1187977)) (lf 3020251173) (lf 1663051) (lf 62129722662989)) (node (node (lf 252219172996677640) (lf 10201464856) (lf 252219172996677640) (lf 252219172996677640)) (lf 1482805) (lf 5704933395) (lf 2040023)) (node (node (lf 10805829787) (lf 14631485526) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 1135030266031145164) (lf 3244301))) (node (node (node (lf 1237127) (lf 1187845) (lf 1237127) (lf 1237127)) (lf 1035923583082487942) (lf 6644359235) (lf 56631493189671)) (node (node (lf 29138736029715) (lf 16644104312) (lf 29138736029715) (lf 29138736029715)) (lf 12684992677) (lf 5436448843) (lf 1135037413930598572)) (node (node (lf 119309428007049) (lf 138549740404776) (lf 119309428007049) (lf 119309428007049)) (lf 4228276263) (lf 52232641470535) (lf 8389492796)) (node (node (lf 10625756950164884652048) (lf 17047437438) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 106115557187757) (lf 123710025195727) (lf 3195163))) (node (node (node (lf 1286289) (lf 14362386518) (lf 1286289) (lf 1286289)) (lf 128104447402121) (lf 125907840311491) (lf 16712016103)) (node (node (lf 99516339658901) (lf 14228267092) (lf 99516339658901) (lf 99516339658901)) (lf 11879702695) (lf 1695823) (lf 61030076833839)) (node (node (lf 120409073885339) (lf 116560715481146) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 123709622509721) (lf 17114718399)) (node (node (lf 6644129827) (lf 136354877866086) (lf 6644129827) (lf 6644129827)) (lf 9298023808193998979228) (lf 53332689952801) (lf 3178801))) (node (node (node (lf 9961593105864873607174) (lf 16912523388) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 58827831894059) (lf 15503843527) (lf 130307900137643)) (node (node (lf 84023517438318590189256710) (lf 16644186232) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 97318524526761) (lf 16040714443) (lf 1076488969238724782)) (node (node (lf 1286299) (lf 15436611686) (lf 1286299) (lf 1286299)) (lf 1116994424494424216) (lf 15101288661) (lf 1157564758855778496)) (node (lf 88255274378863047984037892) (lf 140200551866527) (lf 6913040483) (lf 3342661))))) (node (node (node (node (node (lf 548883) (lf 3342663) (lf 548883) (lf 548883)) (lf 99517413499043) (lf 1144019321196232862) (lf 6913024067)) (node (node (lf 1433735) (lf 1187975) (lf 1433735) (lf 1433735)) (lf 129204361732267) (lf 15637995717) (lf 130857655943338)) (node (node (lf 711652314142883974) (lf 92369177608216) (lf 711652314142883974) (lf 711652314142883974)) (lf 864788446912544912) (lf 1712209) (lf 62129789829200)) (node (node (lf 1548445) (lf 17047224446) (lf 1548445) (lf 1548445)) (lf 34638576115755) (lf 16980336853) (lf 3219847))) (node (node (node (lf 565253) (lf 3178861) (lf 565253) (lf 565253)) (lf 6912548903) (lf 9445602264933595545760) (lf 128108474179749)) (node (node (lf 1543675923) (lf 15033171975) (lf 1543675923) (lf 1543675923)) (lf 7315267629) (lf 120410282221763) (lf 68726792429613)) (node (node (lf 88520954929289) (lf 102265856147496) (lf 88520954929289) (lf 88520954929289)) (lf 270246767524986916) (lf 46734814781461) (lf 2039929)) (node (node (lf 12819095707) (lf 14362214486) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 1826911) (lf 3211535))) (node (node (node (lf 9740061023700435124228) (lf 11274616837) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 2066251531580122365960) (lf 111063963566275) (lf 60480052314150)) (node (node (lf 29139004497941) (lf 10200743953) (lf 29139004497941) (lf 29139004497941)) (lf 3288719399) (lf 7315497029) (lf 1957999)) (node (node (lf 7969822190145161576584) (lf 117659824472116) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34088618967062) (lf 51682885648406) (lf 2089087)) (node (node (lf 123708011454621) (lf 136354475212896) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021045) (lf 140202833862815) (lf 3277089))) (node (node (node (lf 1679493) (lf 15301640197) (lf 1679493) (lf 1679493)) (lf 101716705222793) (lf 125908377247941) (lf 15638241449)) (node (node (lf 7822122132367603810436) (lf 15033171985) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452267) (lf 5302214727) (lf 110620845065368920025317422)) (node (node (lf 837756402579759250) (lf 126456320278586) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288703129) (lf 16711885013) (lf 141304359002337)) (node (node (lf 93469629776035) (lf 138554169589866) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705583) (lf 15101321433) (lf 3178813)))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 1597573) (lf 1597573)) (lf 125905692598437) (lf 141300197744825) (lf 106993846205060452603936802)) (node (node (lf 1695919) (lf 12080021511) (lf 1695919) (lf 1695919)) (lf 102816082649251) (lf 15637979273) (lf 62129722712109)) (node (node (lf 1253401) (lf 116558433779736) (lf 1253401) (lf 1253401)) (lf 3557187619) (lf 12396716465226540220432) (lf 62129655382064)) (node (node (lf 4228128799) (lf 125358553464916) (lf 4228128799) (lf 4228128799)) (lf 270248416591036442) (lf 15101239501) (lf 3326211))) (node (node (node (lf 1613957) (lf 3342703) (lf 1613957) (lf 1613957)) (lf 88859811084653856798556166) (lf 1597507) (lf 1062977070777794724)) (node (node (lf 5570224147) (lf 15435874311) (lf 5570224147) (lf 5570224147)) (lf 11879686315) (lf 129206509461699) (lf 130307900350669)) (node (node (lf 119309428007063) (lf 14631108648) (lf 119309428007063) (lf 119309428007063)) (lf 103366442524836) (lf 5704810516) (lf 1153058409375531192)) (node (node (lf 14966841503) (lf 15034171488) (lf 14966841503) (lf 14966841503)) (lf 68723570810925) (lf 69825498701903) (lf 3326223))) (node (node (node (lf 368657) (lf 12482723845) (lf 368657) (lf 368657)) (lf 252227970163572744) (lf 55531042021443) (lf 16040911015)) (node (node (lf 83417800140907063963435012) (lf 12080021521) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228243499) (lf 15906480331) (lf 62129856929839)) (node (node (lf 32437673615379) (lf 126455917625396) (lf 32437673615379) (lf 32437673615379)) (lf 1515577) (lf 14967038151) (lf 8523595838)) (node (node (lf 8265006124671624773776) (lf 128658162139236) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557138589) (lf 140202699612367) (lf 3309861))) (node (node (node (lf 918828892453732484) (lf 15704342533) (lf 918828892453732484) (lf 918828892453732484)) (lf 8560118009301034123428) (lf 56630687948871) (lf 61030076801067)) (node (node (lf 1677910035) (lf 15435874321) (lf 1677910035) (lf 1677910035)) (lf 8781505959783715651750) (lf 7449862223) (lf 131407411994799)) (node (node (lf 4093878299) (lf 138550948364346) (lf 4093878299) (lf 4093878299)) (lf 136901614280857) (lf 136904298930329) (lf 141304224751841)) (node (node (lf 55528357404707) (lf 17046683760) (lf 55528357404707) (lf 55528357404707)) (lf 11732696719070832476190) (lf 141302345490593) (lf 3211583)))) (node (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (lf 8412490009117514285188) (lf 106115557171377) (lf 59930162274341)) (node (node (lf 270353) (lf 1572871) (lf 270353) (lf 270353)) (lf 837765199746654370) (lf 1044953874094915720) (lf 68726792478797)) (node (node (lf 252219172996694036) (lf 125354526933016) (lf 252219172996694036) (lf 252219172996694036)) (lf 417811) (lf 1008921229322190992) (lf 6577340466)) (node (node (lf 4228112407) (lf 136353669906516) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 16980385949) (lf 3227913))) (node (node (node (lf 319495) (lf 1105925) (lf 319495) (lf 319495)) (lf 783718705347707014) (lf 6644342851) (lf 1892455)) (node (node (lf 10403111059) (lf 917511) (lf 10403111059) (lf 10403111059)) (lf 11879686309) (lf 1053955576194228418) (lf 139104127590605)) (node (node (lf 119307280490633) (lf 128654135607336) (lf 119307280490633) (lf 119307280490633)) (lf 846777897163456660) (lf 14295802005) (lf 1024060)) (node (node (lf 53328528793625) (lf 1785968) (lf 53328528793625) (lf 53328528793625)) (lf 11658900734477227884572) (lf 12913153249393488019486) (lf 3227927))) (node (node (node (lf 630813) (lf 14227767301) (lf 630813) (lf 630813)) (lf 128104984289447) (lf 13758931139) (lf 136904835916005)) (node (node (lf 117108257235091) (lf 1572881) (lf 117108257235091) (lf 117108257235091)) (lf 7449600047) (lf 1679557) (lf 69826572574799)) (node (node (lf 120407194837147) (lf 138550545711156) (lf 120407194837147) (lf 120407194837147)) (lf 3825541145) (lf 14564384981) (lf 17249067199)) (node (node (lf 6644080675) (lf 139653278580836) (lf 6644080675) (lf 6644080675)) (lf 139100905971885) (lf 9371954918370892693662) (lf 3162411))) (node (node (node (lf 385031) (lf 16643981317) (lf 385031) (lf 385031)) (lf 8560118009301034107016) (lf 14430036163) (lf 486447590205374506)) (node (node (lf 47830836371475) (lf 917521) (lf 47830836371475) (lf 47830836371475)) (lf 11215841098488869093392) (lf 16040730831) (lf 140203773452463)) (node (node (lf 10805813403) (lf 1786048) (lf 10805813403) (lf 10805813403)) (lf 136901614182553) (lf 14967070875) (lf 1157564759124410592)) (node (lf 55528894308389) (lf 140200686117039) (lf 141302345441441) (lf 3195205)))) (node (node (node (node (lf 1089541) (lf 3277151) (lf 1089541) (lf 1089541)) (lf 2751782947) (lf 141300197728417) (lf 486444291670442020)) (node (node (lf 1319057) (lf 14362001415) (lf 1319057) (lf 1319057)) (lf 4094009387) (lf 1486230763086635074) (lf 62129722662957)) (node (node (lf 88520954929301) (lf 136349643374616) (lf 88520954929301) (lf 88520954929301)) (lf 33538661834773) (lf 5839151171) (lf 2089191)) (node (node (lf 10805829783) (lf 123159664394326) (lf 10805829783) (lf 10805829783)) (lf 103366643761306) (lf 1008926177527169180) (lf 3260685))) (node (node (node (lf 1368199) (lf 1089553) (lf 1368199) (lf 1368199)) (lf 1035923583015338118) (lf 3615931174303144902723) (lf 61029808136231)) (node (node (lf 46730922074131) (lf 16912449543) (lf 46730922074131) (lf 46730922074131)) (lf 15906218149) (lf 5167996997) (lf 1067481769849749676)) (node (node (lf 6789122479188201341064) (lf 139649252048936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4228276247) (lf 52232641470487) (lf 17249050861)) (node (node (lf 123705863954589) (lf 125359358771296) (lf 123705863954589) (lf 123705863954589)) (lf 106115557187741) (lf 140202833862875) (lf 3277083))) (node (node (node (lf 1417361) (lf 1785861) (lf 1417361) (lf 1417361)) (lf 101716705222821) (lf 125908377182403) (lf 136904835915945)) (node (node (lf 117108525703317) (lf 14362001425) (lf 117108525703317) (lf 117108525703317)) (lf 12819243183) (lf 5436465227) (lf 69826438324303)) (node (node (lf 102815008776339) (lf 117660227125306) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119913) (lf 16711885015) (lf 17114587327)) (node (node (lf 3615787041520735256611) (lf 138553901154406) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 1564735) (lf 6510329936) (lf 3211569))) (node (node (node (lf 1302673) (lf 17046683653) (lf 1302673) (lf 1302673)) (lf 58827831861283) (lf 15503909063) (lf 130857723322570)) (node (node (lf 87421443301523) (lf 16912449553) (lf 87421443301523) (lf 87421443301523)) (lf 106114751783085) (lf 14966972615) (lf 1144045712696787118)) (node (node (lf 10805813397) (lf 15705047146) (lf 10805813397) (lf 10805813397)) (lf 1116998273120665752) (lf 15101288653) (lf 1157563659344150720)) (node (lf 88255274414894044227608580) (lf 864796144299262110) (lf 7181475939) (lf 3162439))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565667) (lf 106115691421881) (lf 6913024035)) (node (node (lf 1695879) (lf 10201653272) (lf 1695879) (lf 1695879)) (lf 102815948431523) (lf 15638077639) (lf 1941613)) (node (node (lf 963853893275631750) (lf 98966247473176) (lf 963853893275631750) (lf 963853893275631750)) (lf 864788446912512144) (lf 62128917192783) (lf 62129789829168)) (node (node (lf 1302559) (lf 117661971955796) (lf 1302559) (lf 1302559)) (lf 279256166205636650) (lf 14698586269) (lf 3227907))) (node (node (node (lf 1122437) (lf 3342701) (lf 1122437) (lf 1122437)) (lf 56628003266595) (lf 9445602264933595480224) (lf 130307497435301)) (node (node (lf 1812111379) (lf 15033491552) (lf 1812111379) (lf 1812111379)) (lf 4094009381) (lf 129206375243971) (lf 110016382146554406048989228)) (node (node (lf 101715631349911) (lf 12886278184) (lf 101715631349911) (lf 101715631349911)) (lf 270246767524986900) (lf 5704925252) (lf 17249018089)) (node (node (lf 14966579355) (lf 136353804124246) (lf 14966579355) (lf 14966579355)) (lf 68723570860085) (lf 53332690001999) (lf 3244303))) (node (node (node (lf 11342651529) (lf 11275378728) (lf 11342651529) (lf 11342651529)) (lf 252227970163589156) (lf 1613893) (lf 495452590436827174)) (node (node (lf 46731190542357) (lf 10201735192) (lf 46731190542357) (lf 46731190542357)) (lf 4228259887) (lf 14027432139) (lf 62129856929895)) (node (node (lf 7969822190145161560200) (lf 14631206964) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 30789681332246) (lf 47834259308566) (lf 69826438225983)) (node (node (lf 123708011454617) (lf 138553498501216) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021037) (lf 122610245099727) (lf 3178789))) (node (node (node (lf 1417373) (lf 15301910628) (lf 1417373) (lf 1417373)) (lf 128105521225897) (lf 8412670172895966150788) (lf 16712016041)) (node (node (lf 7822230220957683957892) (lf 15033573472) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819226791) (lf 6375989323) (lf 110621361574202983892762670)) (node (node (lf 981871590655615122) (lf 128655343566906) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184565) (lf 14564368537) (lf 141304359002305)) (node (node (lf 1351717) (lf 139653681234026) (lf 1351717) (lf 1351717)) (lf 69823216705567) (lf 15101321425) (lf 3195197)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (lf 125906229469349) (lf 106115691323553) (lf 1876069)) (node (node (lf 927837191354318982) (lf 12080701492) (lf 927837191354318982) (lf 927837191354318982)) (lf 129204361715875) (lf 1044953874766020804) (lf 68726792478821)) (node (node (lf 18143619768341) (lf 117657945423896) (lf 18143619768341) (lf 18143619768341)) (lf 3557187603) (lf 14027448525) (lf 811091)) (node (node (lf 6375612447) (lf 126458065109076) (lf 6375612447) (lf 6375612447)) (lf 279255615845777434) (lf 16980386005) (lf 3350935))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (lf 96218610196643) (lf 4765294659) (lf 127558718357668)) (node (node (lf 3025491222364862709779) (lf 15436144742) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11611234469) (lf 129207314800843) (lf 130307900350637)) (node (node (lf 88520954912905) (lf 123156577386536) (lf 88520954912905) (lf 88520954912905)) (lf 103366442524820) (lf 14564368581) (lf 2072701)) (node (node (lf 8191210140627843104918) (lf 15302606948) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 69825498701855) (lf 3178773))) (node (node (node (lf 630801) (lf 12483338298) (lf 630801) (lf 630801)) (lf 97318121824421) (lf 55531042086981) (lf 131407143297191)) (node (node (lf 83418980732527781374738436) (lf 12080783412) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449468971) (lf 14027432133) (lf 69826572574823)) (node (node (lf 10404224882845128286226) (lf 128654940913716) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825639465) (lf 14430036119) (lf 69826371108926)) (node (node (lf 1335331) (lf 15301738596) (lf 1335331) (lf 1335331)) (lf 139101174472885) (lf 140202699612319) (lf 3162407))) (node (node (node (lf 253969) (lf 15704563818) (lf 253969) (lf 253969)) (lf 8560081976655523119240) (lf 12027664488512300269574) (lf 495455339820105802)) (node (node (lf 2080579607) (lf 15436226662) (lf 2080579607) (lf 2080579607)) (lf 1450033) (lf 14027448523) (lf 140203773485263)) (node (node (lf 2214830101) (lf 139650460008506) (lf 2214830101) (lf 2214830101)) (lf 106115288604825) (lf 16711884953) (lf 141304224751809)) (node (node (lf 55528894275619) (lf 138555109113976) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405487) (lf 17248821465) (lf 3277119)))) (node (node (node (node (lf 1597587) (lf 3162451) (lf 1597587) (lf 1597587)) (lf 8412526037914533249156) (lf 141300197728441) (lf 59380406698052)) (node (node (lf 401425) (lf 1572999) (lf 401425) (lf 401425)) (lf 1053937981860438178) (lf 1044953874766020744) (lf 68726792478765)) (node (node (lf 252215324504653832) (lf 126454038577176) (lf 252215324504653832) (lf 252215324504653832)) (lf 3959840803) (lf 5839167571) (lf 2089209)) (node (node (lf 6375596055) (lf 138552693194836) (lf 6375596055) (lf 6375596055)) (lf 104466222637226) (lf 16980287693) (lf 3178765))) (node (node (node (lf 581639) (lf 1089543) (lf 581639) (lf 581639)) (lf 8486285992611741450374) (lf 5033746499) (lf 61029808365639)) (node (node (lf 84672462880915) (lf 1106032) (lf 84672462880915) (lf 84672462880915)) (lf 12685025453) (lf 1053962173398221003) (lf 139104127590573)) (node (node (lf 119309428007061) (lf 11275206696) (lf 119309428007061) (lf 119309428007061)) (lf 4228325415) (lf 118761551593620) (lf 8389492796)) (node (node (lf 53328528777241) (lf 16644784248) (lf 53328528777241) (lf 53328528777241)) (lf 11658900734476825231388) (lf 12913288357382309134366) (lf 3277079))) (node (node (node (lf 630829) (lf 14228168788) (lf 630829) (lf 630829)) (lf 101716168335497) (lf 14295802051) (lf 15638257893)) (node (node (lf 99516339626131) (lf 1573009) (lf 99516339626131) (lf 99516339626131)) (lf 4058562945784431853606) (lf 15906480325) (lf 69826572574767)) (node (node (lf 102814874558611) (lf 139650057355316) (lf 102814874558611) (lf 102814874558611)) (lf 8120639529) (lf 119311441764505) (lf 141304358887647)) (node (node (lf 2886000675) (lf 128658296356966) (lf 2886000675) (lf 2886000675)) (lf 139100905971869) (lf 9371950412022486253726) (lf 3195179))) (node (node (node (lf 385055) (lf 16644087928) (lf 385055) (lf 385055)) (lf 1400875) (lf 15503777987) (lf 495454789460115498)) (node (node (lf 5838659603) (lf 1187952) (lf 5838659603) (lf 5838659603)) (lf 11216124826914795126800) (lf 13893198023) (lf 1144045712696983758)) (node (node (lf 10537361557) (lf 15033958496) (lf 10537361557) (lf 10537361557)) (lf 864792845361676440) (lf 14698504347) (lf 1157564759124410560)) (node (lf 55528894341157) (lf 140200686117023) (lf 141302345375905) (lf 3227973)))) (node (node (node (node (lf 73733) (lf 3318163) (lf 73733) (lf 73733)) (lf 56627600613411) (lf 141300197630113) (lf 59380406452260)) (node (node (lf 1450129) (lf 14362402902) (lf 1450129) (lf 1450129)) (lf 7315234859) (lf 1486246156383649867) (lf 68727060930637)) (node (node (lf 84122774184073) (lf 138548666662936) (lf 84122774184073) (lf 84122774184073)) (lf 29140480991253) (lf 5839151123) (lf 2089175)) (node (node (lf 12819112095) (lf 125358687682646) (lf 12819112095) (lf 12819112095)) (lf 104466155389082) (lf 1135030266031145116) (lf 3293453))) (node (node (node (lf 1630343) (lf 1187973) (lf 1630343) (lf 1630343)) (lf 1384489) (lf 13356277955) (lf 60480052543558)) (node (node (lf 29139004465171) (lf 16912539772) (lf 29139004465171) (lf 29139004465171)) (lf 15906349229) (lf 7315497035) (lf 1135037413930401964)) (node (node (lf 7969714099905612644488) (lf 102266661453876) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3422871575) (lf 47834326425623) (lf 17249050813)) (node (node (lf 106113677910169) (lf 126458870415456) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472891) (lf 123710025195679) (lf 3178785))) (node (node (node (lf 1679505) (lf 1785989) (lf 1679505) (lf 1679505)) (lf 97318121808009) (lf 14295867589) (lf 15638257833)) (node (node (lf 117110136316053) (lf 14362484822) (lf 117110136316053) (lf 117110136316053)) (lf 16040468655) (lf 5436465223) (lf 69826438324271)) (node (node (lf 120407194820755) (lf 14631256122) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119897) (lf 14564384921) (lf 140203773386943)) (node (node (lf 11208532131) (lf 139653412798566) (lf 11208532131) (lf 11208532131)) (lf 4228341807) (lf 6510329888) (lf 3244337))) (node (node (node (lf 1433745) (lf 17046741118) (lf 1433745) (lf 1433745)) (lf 10994520702001000833058) (lf 118211393151171) (lf 130857723322538)) (node (node (lf 118207768879251) (lf 16912621692) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783081) (lf 16040714439) (lf 1144045712428351662)) (node (node (lf 1319069) (lf 1572976) (lf 1319069) (lf 1319069)) (lf 1531963) (lf 16980386011) (lf 3162371)) (node (lf 95119098552483) (lf 1144019871287689390) (lf 6778806339) (lf 3211591))))) (node (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (lf 125906229436579) (lf 106115691421857) (lf 7181459523)) (node (node (lf 1433759) (lf 11274616839) (lf 1433759) (lf 1433759)) (lf 129204227498147) (lf 15638077637) (lf 62129722712165)) (node (node (lf 963857191877664902) (lf 102264782405656) (lf 963857191877664902) (lf 963857191877664902)) (lf 434227) (lf 62128917192781) (lf 508967238280806448)) (node (node (lf 2214846491) (lf 14631469140) (lf 2214846491) (lf 2214846491)) (lf 279256166205636634) (lf 16980336845) (lf 3260675))) (node (node (node (lf 1220741) (lf 3285391) (lf 1220741) (lf 1220741)) (lf 6912532515) (lf 9445602264933327044768) (lf 129757943210180)) (node (node (lf 5570207763) (lf 15301640199) (lf 5570207763) (lf 5570207763)) (lf 7315234853) (lf 129207314784459) (lf 110016824881924623227781164)) (node (node (lf 119307817394327) (lf 116559507521576) (lf 119307817394327) (lf 119307817394327)) (lf 252230719546621972) (lf 5704925204) (lf 17249018041)) (node (node (lf 12819095703) (lf 138552827412566) (lf 12819095703) (lf 12819095703)) (lf 68723570860077) (lf 69825498701911) (lf 3260687))) (node (node (node (lf 6198790635083801870468) (lf 12080021509) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 252224121671548936) (lf 46734412128323) (lf 16040927463)) (node (node (lf 46732801155093) (lf 11274616849) (lf 46732801155093) (lf 46732801155093)) (lf 7449485359) (lf 13758980293) (lf 69826572574827)) (node (node (lf 1269787) (lf 123157382692916) (lf 1269787) (lf 1269787)) (lf 34088618868758) (lf 51682885550102) (lf 8523726942)) (node (node (lf 7084274890716363292816) (lf 139653010145376) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100906021021) (lf 140202699612375) (lf 3195173))) (node (node (node (lf 1679517) (lf 15435874309) (lf 1679517) (lf 1679517)) (lf 128105521160329) (lf 1630279) (lf 1117020816129425576)) (node (node (lf 7822230220957885309060) (lf 15301640209) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16040452263) (lf 6375989319) (lf 140203773485287)) (node (node (lf 981886983952629915) (lf 12483166266) (lf 981886983952629915) (lf 981886983952629915)) (lf 101716973658265) (lf 16711950553) (lf 141304358969537)) (node (node (lf 29139809902627) (lf 16643981424) (lf 29139809902627) (lf 29139809902627)) (lf 8523341871) (lf 17248821471) (lf 3277117)))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (lf 125906229502117) (lf 141300197744817) (lf 59930162520133)) (node (node (lf 1187857) (lf 12482723847) (lf 1187857) (lf 1187857)) (lf 129205167055019) (lf 972891882010476680) (lf 59930565189709)) (node (node (lf 18143619768329) (lf 14630977560) (lf 18143619768329) (lf 18143619768329)) (lf 483379) (lf 15101206735) (lf 811059)) (node (node (lf 2080595991) (lf 128657088397396) (lf 2080595991) (lf 2080595991)) (lf 105016045559979) (lf 15101239453) (lf 3178761))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (lf 127004935774371) (lf 5033730115) (lf 129757741613220)) (node (node (lf 10134659219) (lf 15704342535) (lf 10134659219) (lf 10134659219)) (lf 12684992683) (lf 129207314768067) (lf 139104127639757)) (node (node (lf 101715631349909) (lf 125355600674856) (lf 101715631349909) (lf 101715631349909)) (lf 101167217803412) (lf 14564368533) (lf 1024108)) (node (node (lf 1318945) (lf 15436824678) (lf 1318945) (lf 1318945)) (lf 11658617006051033448476) (lf 69825364418639) (lf 3227925))) (node (node (node (lf 368645) (lf 1572869) (lf 368645) (lf 368645)) (lf 128104447402149) (lf 11953868503918561476612) (lf 15503777959)) (node (node (lf 86321931657363) (lf 12482723857) (lf 86321931657363) (lf 86321931657363)) (lf 4228243495) (lf 1712333) (lf 62129856897103)) (node (node (lf 1270031589472165906) (lf 12080513076) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 3825639449) (lf 999917878962077846) (lf 69826371108926)) (node (node (lf 2617548835) (lf 136354743648356) (lf 2617548835) (lf 2617548835)) (lf 139101174472877) (lf 8265145767599913156766) (lf 3227943))) (node (node (node (lf 385041) (lf 917509) (lf 385041) (lf 385041)) (lf 8560118005452542083208) (lf 12027736546106338197510) (lf 495455339820105770)) (node (node (lf 47830836387863) (lf 15704342545) (lf 47830836387863) (lf 47830836387863)) (lf 62125695688745) (lf 14027448519) (lf 140203773485231)) (node (node (lf 4093911069) (lf 14228652116) (lf 4093911069) (lf 4093911069)) (lf 136902151184553) (lf 9150593986187843240088) (lf 141304224555201)) (node (node (lf 29140078370853) (lf 139654620758136) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405471) (lf 17248821457) (lf 3350935)))) (node (node (node (node (lf 1597603) (lf 3162463) (lf 1597603) (lf 1597603)) (lf 8412526040113556504708) (lf 106115557105825) (lf 59380406698020)) (node (node (lf 663569) (lf 14227767303) (lf 663569) (lf 663569)) (lf 1417261) (lf 1044953874766004360) (lf 68727060930661)) (node (node (lf 252219172996694024) (lf 128653061865496) (lf 252219172996694024) (lf 252219172996694024)) (lf 3959840787) (lf 5704933443) (lf 2040039)) (node (node (lf 6375858207) (lf 139652204838996) (lf 6375858207) (lf 6375858207)) (lf 104466222637210) (lf 16980287645) (lf 3195149))) (node (node (node (lf 1122439) (lf 1106053) (lf 1122439) (lf 1122439)) (lf 1035920284480454790) (lf 5570617411) (lf 61029808365607)) (node (node (lf 1220629) (lf 16643981319) (lf 1220629) (lf 1220629)) (lf 15906250925) (lf 1679437) (lf 1135037413930598604)) (node (node (lf 101715631349897) (lf 136350717116456) (lf 101715631349897) (lf 101715631349897)) (lf 4228325399) (lf 1761367) (lf 8389492796)) (node (node (lf 10625473221738958618640) (lf 16913219708) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115557187765) (lf 123710025195735) (lf 3162395))) (node (node (node (lf 9887797121271134814212) (lf 14362001413) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 128105521160359) (lf 15369543875) (lf 128108608659625)) (node (node (lf 117110136283283) (lf 14227767313) (lf 117110136283283) (lf 117110136283283)) (lf 11879702699) (lf 1941709) (lf 69826438324327)) (node (node (lf 120407060603027) (lf 12886425658) (lf 120407060603027) (lf 120407060603027)) (lf 8120639513) (lf 15101272279) (lf 141304358756543)) (node (node (lf 6644097059) (lf 15435956326) (lf 6644097059) (lf 6644097059)) (lf 9298010295745849426076) (lf 1843297) (lf 3309867))) (node (node (node (lf 647215) (lf 16912449541) (lf 647215) (lf 647215)) (lf 58827831877675) (lf 14430101703) (lf 131407546245291)) (node (node (lf 5838725143) (lf 16643981329) (lf 5838725143) (lf 5838725143)) (lf 11216124826914660876304) (lf 14966972619) (lf 1144045712696983726)) (node (node (lf 12684861595) (lf 15302393956) (lf 12684861595) (lf 12684861595)) (lf 1116998273120764056) (lf 122060489179290) (lf 9482770506747171569856)) (node (lf 88253503491431971867082756) (lf 140200551866543) (lf 9445746397715736690848) (lf 3293509)))) (node (node (node (node (lf 172037) (lf 3195235) (lf 172037) (lf 172037)) (lf 3154452519) (lf 7121298999747529801888) (lf 130307766132933)) (node (node (lf 1712273) (lf 1785863) (lf 1712273) (lf 1712273)) (lf 3288703013) (lf 113813212455107) (lf 68727060930605)) (node (node (lf 101715094462613) (lf 139648178307096) (lf 101715094462613) (lf 101715094462613)) (lf 33538930286613) (lf 12470386349580669698066) (lf 1892567)) (node (node (lf 14966595743) (lf 126458199326806) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 1135026967093543068) (lf 3326221))) (node (node (node (lf 1122313) (lf 10200743941) (lf 1122313) (lf 1122313)) (lf 26940786663461) (lf 13624713411) (lf 60480052543526)) (node (node (lf 46731190509587) (lf 17046683655) (lf 46731190509587) (lf 46731190509587)) (lf 8707709976289488486564) (lf 5436448837) (lf 9298226494919463764140)) (node (node (lf 7969822190145161576596) (lf 12886376500) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4228177943) (lf 52232641372183) (lf 16980484285)) (node (node (lf 123708011454623) (lf 128657893703776) (lf 123708011454623) (lf 123708011454623)) (lf 103916399665325) (lf 140202833862871) (lf 3211553))) (node (node (node (lf 1286277) (lf 15033171973) (lf 1286277) (lf 1286277)) (lf 128104984289445) (lf 15369609413) (lf 16712016101)) (node (node (lf 117110136348821) (lf 1785873) (lf 117110136348821) (lf 117110136348821)) (lf 11745452199) (lf 6376005711) (lf 69826438291535)) (node (node (lf 120409073901723) (lf 123157785346106) (lf 120409073901723) (lf 120409073901723)) (lf 66524279021593) (lf 15101272277) (lf 1153061708313116862)) (node (node (lf 11476967587) (lf 15704391786) (lf 11476967587) (lf 11476967587)) (lf 4228341791) (lf 53332622835744) (lf 3309873))) (node (node (node (lf 1695889) (lf 1187847) (lf 1695889) (lf 1695889)) (lf 10994736874783114616866) (lf 127008023044291) (lf 1071986469458493610)) (node (node (lf 118208171548823) (lf 17046683665) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766697) (lf 16040845519) (lf 62129856946257)) (node (node (lf 12684861589) (lf 16644571256) (lf 12684861589) (lf 12684861589)) (lf 34638710399027) (lf 15101288605) (lf 3187075)) (node (lf 99517145063587) (lf 1144019871287689374) (lf 6778806307) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p2472733 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x232458f8b0711e202dc078824095e3146c50942418696027404d81150482157c47288d5068a0d1c38883db0a8610942d389010eca2bc447e4b07962a1e542a888c903e623340f481f103ca23c45848b07163a0caa583c8f10aa223240f881e903e6233458a879511b22c242fd851503ca2c4c47e8b07118a2c6c58c852708962c3a58ecb13163a23f2589c8e511b22c6c28a85fb0d1a1854225856916262312584c5fb11b2145429b81e50bae15bc29285270c2602dc1978331160e0e7c5844b07826a2c1c19847958aa223240f988cd163e1e54593c36311a91e56478879511fa2c46346872e8f2b154446481f103d2237459488d9118a23c403f805d00b220f459380e3002a028405884b30f2a155c4724795963621fc41c808f1632112c002877d0efe1e5402b81b511c22c442bb4b278aa223240f988cd162a2c7c0f28b269653154c46e4b2786620f341bd4b258446190258fc551119207cc46681e511e22c7c47e868d06562c8e1cf87369643145c28c8a0e963f154446481f3119a07941958b1d879a235258dc5fb0d1e113430a4b198bf6185429585250d1e2c6a58ac8f10bf62c5458c4b1b8a2e2c3a58cc6150d0e23d258bc8fd0d1a1cc258ac551119207a40f8855b11ba158c2b688d9118a113422585151627149c587c87f1072023c05d80c5141d2c1e1e188d10cb70c3c389455183ca027404c8b0711da154447c865b04e60dbc46a45518aa223c447a8b0b8bf6288e34386148aa32c1c22288ed144615423c0c8310f01288e04f80990cba11ec24845518aa223b40f2809d0132288c10c865d04d9288e46e81e50c262c2c07888c5161e0db446a47838f06112c5114a1d943a01e2588c5a30bb92c3e04e80990cba09ca585c8dd11ca2c2c2a18b0d8b4e1c6c4804b0b813a026c388834506920d2c1a883db11aa233420f839f079a2c2639888fc8aa323b432e844503ca027c04e809904da09cc10c85510ad2155c24888c511ba119c28a8afb81e215122a8c8d9069615842a888c511ba03c41a2830715f52c1e47885fb11ea1a1c36286150c7e1c140e7829f047a21fc41c808f0c7e18f43818705085a12fc58387830f021e5c3f9800500ae113c05f85190a4d2c1e161808f0fb60bca582c30706852c0e33a866f097a126a580c58311c12bfe06183249523031c5484afd8a5e0cc257dc8cd06c2235257cc2190c7d2bde2be88e095eb171c4704ae988ce2ba430a4af38f2a015a578cae311e92bbe1f8842495db14545734aeb87b60e52574c4450921284e3bf8a1295cf031c2934ae5818e0c92571c6890e5d20a603c86e30f5220744144805905e2012570c43f098e1192540c3d115012b7e26884cd0c4d2b762c88a8d0e82164c5404adb899212c235fc4d700d6164c35f4ad989a6119256bcad315ab1ad45104ad38e820f3c5104ad18336069c2124a218b122882567c36d038a050a566c3cd06592b2e23089f98aca27e2564c35115152b1e116826e958b0f8454e4ac3857201aa560c4610a692afe16f823a957b15b43954abb952a214a3d5c0f10f552ad63d388270fd91f9641887e48f571eac55a887306ba2a2a551c4df15452ade2998330902f20bc40b47ab90ae1eac38e887a950b008c00f852a94ff0edc19547ab956a21cc1ab884f108e1c7c4338a7f067e0f84542884b10860edc1b0832b041a2ada3c6c0790f1a1eaa3c4c7a70f12206c2d94ab581e22ad255cc867156f29d44314ab58e32215a559c6cd0e8d2ac636f8746955f11843134aad8d9a2aae2fc863c955317e4366863e954f0b940464aa588ce18f2551c4e10e8d1ede41787b695431d2c27587488f7320c43dc4a9f8d2e294254ec5a70e952a6e2a084e90e8d2a663698746952f0f0c1cb4a958046007c5484a938cc618a2548c5150a512a3e2e284ad0aed2a3635a806a9517008400f8a89860e0c9a543c3f114092a16010801d048d2a0e257857695030f3c0354a7f94f621ba53ec361041a09aa53dc6cd0e9129d62fc8a7494f3198c4378a778d2e218a53ac02300421862539c5f90c3129c641687ce94df0c24536c021003e0c9a535c461092d299603c8a650f4529a6354874094cf11ac2a084eb0c7929963c187b9029d298e3d28a61905a1ffa52fc7690aae16fc2fb4a5d879a10a252dc3cd0e81296618483a50645295e301851b0e252956183834d064d294e269806a94a317e430b4a4f8d3a1a7c02b4a4d83a61e843d1877f0f061f143c081f90bfa0012525c805105e1fc2522c4fd148929261488682948f17ec343866e948b0ba40464a438d8a26f2520c281073128fe2928467088a110a51ec0f701ea28e251dc911018e251a51cc227045227fe4ff8004946f1e8403c4a35816e149a519c1e50c5d28c605b8326945f0fbc1cb4a2d81e20d0a515c223068128a626b867a944f1d443a04a258b9a172c0464a238f020012506c00503ea2832510c58700d5287e33e8683057a132c0354a1d8f46286e02b8a198f061e5a50bc6c50c7d28563bf80c114271df40024a11895e1a02507c005141b015c3be882f0f29282650487a094172014504c82f101d281e35886af00d528161db839694070f843a44a0188e212a422149ff80f21e0441887a293fb1e8c03c49fb887e19ea4fcc0dd0a6927de4fa89f706aa083449249f786960cac4fac351127d27ce0b1800700d5) (q (ReplayFast.packedGroup 6 0x13740c4816d08de1ffc41687c1036d178e5bc88e10b06236428a88e910fe023c41c85f90bc6149422587ac8bc7119c46a88e10b061d5c5bc85370afa23945af856f0c66236428a809f013602642f189010b4e14942a1844501d2124429380b702760db433345e391f218cc04f809d013602643b285e30a4e149405b84450922199c1b68429084e04ec1e683db01d22c144664b6f86120c8a2f1c7650bc52d7e47488d90bf2145443f808f10721494222844b17321eb65338b5e8eaf23d438b88ed16de2de447087570b06236428a857d11ca1c5448085a70d9a150423387ac96df2de447087570b0623645b7876111aa29744668aed17152e2634d861696df1c5c47688f512021b3447087570afa239458b8b788eaf23d438b88ed17261c5c47688fd17122e545b788e90bf21a5c5cd875717312e6e38b8aab11d92e6604f809916812e5e2fc85e6972b158c5c4c0cb013e026c02c805d171216825c9c6cd0e2a24025c8c627171f1454222852496df158c5b74b898ace2e225c6c46709292e2e2b688c494ab07cc52a4b7996f223e438c88dc971317dc3b888d495eb0f6c57a4b8782de17725c0c6010dae2c1a5bcc8dd163f23d43cac7950aa62c7a3cac8e100fa01fc46c8b810afa239438f871d11da1bf448086cd170e23c43a488e107b60f8446888d50f2a0ef439d8b78970f1b3443f808f1072180459b863f0e92065c2d583390e26145c28c8a38970b08341344b83818e14aa5c0cb1f00b201742ab85a096ff1b0c33e4b7d86da107a58fcb1f11fa01f403f871f0e3a23b437e89010d9a2384571872f0e661d2450188f10d0a0e7c1ed88d116f319ec2ba8396963f2384065887f0136026404788390afa160c47288d90e3a240458f854f08ce1c7c47686cd0c7a190c38686030e922acc29383e90b5602dc51c813d0176231258fc0e90e3a240404e809b0e3e23b43668b7d0e920f6c1f088d111aa2dfc1de88cd083e2de4183836d163e0d125bfc09d01360f0c20f836316f12df604e809b06960d4446a88cd079a107c5bdc3db0e912de603d888316ef040c5bac0b3072d2dce0f983268f2b027404d879496e31b0c3a44b6f8cbe29ae04f809914d52db61068b6b8cae18b252ec09d01360d9452e4b698cae189a5b3c343147a0d022f1c3510bc623325b2c7a500f1090612083f111a92cce00a816116511d5e222861484831d5c04f809900fe01f4441805b11ea1c7438d839511ba23b44708b6511e20a54300801703be120457188fd0e76160c46c85150a4a1114317848f11d209045994b658eae0e5c3a888e10aea19ec39d8b5711f92d7e3208a3d0a892d663b488d495eb03a41a147578e7a2d0c47e45e78d2e1852065c8d515ea032c47c8b5f11fa179c1f888d116c61ccc466839f06ca1d5a2f3caf5019623e43b3809d0136179c21247558d0a18a22f3c39f16be1ccc47e40cb8bce237447a8b5f11fa235406588c515ea168c04e809b16620d5c07887110e661cbc1a188e1073e1a1434483db0ae21d523abc09d0136107c3ab842881972d6446a80cb0136026406e83630aca05125accb5911aa2bd45af88fd119a2d8c46883f10bce23d404e809b00fe01ec2e785710e5e1ccc3428689073e1d5647884250eaa19ea5b1c3a50e651cd634287348e6f0e9439b4b6184460d125afc5e7019601fc03d85830b1a173a5acc0cb16a715e44704af58bce032c03f807b0ba615e42ea45e78bce2bd45a988fd1202168c5ac4b258bf22c925aec6970e5d2d6e387863e96b3027404d874b07b623543bbcb430849179e2f3871911f1179e57a807f00f6179c2e8857316a624042d187230eee2d6420584150e960f841cb88d096b32bd45a988fd1202168c04e809b0e961ccc1ed839f083d2d5e342872e96ab15cc1cb4b53819601fc03d85830b1a174251bc6c50c0218f23bfc77f045228da5a8c30706452d3e34287408b7f02dc2df4b3f81ae0cc22dfc4450a69032e02e805901962cfc2df85c70b352cfe47a80cb1202168c59f47ad813e02643d68494969b1a1430a4b4988da298e5318078967f2acc38f88ec947f031c19347ad8cbe199447488c90efb17e458345e3813a026c1a58a5d11a9032e03f807b0196178c2e940cb91b2237428a85a300fe01ec441883d0bc623942e78b3f0ae215cc38a856f169228fc2a18b1501d202dc06580b5039a0062065c3190216145443f88390a8615042928b15014610b4002877d0efe1eb40658b4b82da17725a4c10b0a2a168c441883d147e150c58a80e9016e02d400c81cd169128fe28a8a3f0a812d26466851510fe20e404785430a82149458a80a301ee10b406480050efa1dfc3de81b70bb92d1e18387128bc7178c59fc8d911ba2cfc28a85a3168e2cc44624b478136026409e8b45816e2c525a1c39f0e6529ce0f98a729683119c2474b3f91b2168c07488dd167b14542a14b3b8a2a149259cc8f5166f1b1c3a34b358bf62cce3438616966303c42a14b2f87b61d2a596c30f165714543894b29896615da593c5fb0c2d2c7e11188c8963b1b5c31e4b198d8e2c5e2d38746962b14542934b13861e0d0a584c6c3160f088c31f479587b60f8421283bd11a1154636b863e848323c42a888c903e62334120839f11aa0f3458b42418aa2232458f81f3119a090459388c48483154446481f3119a079419887950aa2) (ReplayFast.packedGroup 6 0x1cc41cf841f035e17cc2fa8b75092a193c1384bdf97be30461de877296472afc46c87650ed226444ca8bdf0d2e2c8a55fc103181e1cd40228bcf13122afc4cb85a713121dcc1de841f035e177255fc89911b221543b2871b0ea226444ca898d0d2e29445ec81e50d8a09a44c78bbf05222afa607c1030e2e1c543b88c0d931a265c605c99118132fc44c44c078e0a1c2434e8a08971b30143848bc50a062e32602cbff0c76065c2a34bf983c20e525fbc29507292fc63668b16946328c400c4be5808a15b40a14a25944a261a5e1c307178609ca5e8c0f112152dd601f8045121603c41ab81168e6b040c29b889917a22fc4331889911b221545fc899516ea0e7c1dd83b900d6117c39a862697a3040c29b889917e2262c5fb899717ca263438b89911132040c29b8bf9132a215434b877317a201142b481c5028a107c5e3c0af178d2fe61de8b75883e2dd40cd810897a3041c0cd8bd097ef262c5fb80e90ece1d944c98991132a1c6c34b898d14a207941358a7f04322504183835106892f964c8898b0bf218cc5fb81030a6e22643668be10ede265434b8be5008a2f625f2c105020e2fe40098be497ef040c29b889917ee2fc620c8b7517e20422600c69713292fde33289930cba26342fc899101d2040c29b837d047a226446b889717ee265c3b28769132a262434b861703ca29fc4a0830706a20d141a18219045209a40228107030a2ffc5dc4bf7932219744c681030d9a2f843b78be697c32c5c4c44103930a040c5eac71f13192f46591841e8207261411e88d710a6225c46c885502062f54306866317de1c644a08993060e0d445f0871d132e18ac210842305da0bfc4c886cd0e0a1c24342850317a2242c5fa874113292fd61a886cd17d60c1c3a483e907ce2fda5f5c2270c0a18fa5e8c6630aba01140e08bd1092d18ae46c8855073e0ef41dd83b9064618ac4ca4be18e32236442a8beb05da0bfc4c8871d132e1b34382870909822f84504c99711ae225c3b985d70e8e1d245518509032e0f9c5044beb8cc62fbc4a083070e32264c1a88beb1802264438c88d917ea265c36689950ee61d1c2d18b43083e06fc601c8990aae23641ca854f08ce11dc31e808d0c020a3c4c74c018cc61c644c98bef12820d4418388d910aa1d943b4899517be0e7c1dd83b9064618ae03581e508be1cc4342862a97ff1b3c3688ab580f22ad41f54beb8aba01140a08143016e107419381e504e52f564c2898b17aa1c744cb899117c71b345f58995077a10841768b4f0e092f765e9839697ab2f74081898517aa2f8a5fec6d70e8d2fee2858a09941201e25fcc98b11b209ac0f286170d2e26545fac3bd0ede2f7a5f2c08704752f8e4c588d910aa264438e89970d9a2ab42338be50aae1dcc1de8be317bd2fb6148839497cb265c3a385a30a9d2f7e1cb8bd3083d2f764c58103130a15740228143037a2f7c5f28995132226145ee871d132d2f7e2ae80450286107446b885313221c744cb86cd0bf208f45ec86990d362aa455682190452119c13481e50c321114216844f091e1fd4281882d0e121f741794a3181620e5a081c985047a226446b8853112e236442a80e917be18343318bef12820c1c38e89970e32264c081835106860d141f483e70432089c518890b17da26545fa82ed13222fde36687050e121a7c55180790f4620c4527c7970f8e293c0fc80c3064d2fd6210826b17e70e7c5e1c1e5064528c633180ff0aba011407e827104de0bf4100808d003211dc5e141038cc62fbc4a0830701d228c4485834f068a08645f4889916ea040c5f8c1a1072d28c65f789410cc61574022871913260d441838345043209c4137841d03ca28c40a24be9873e10645f44bef841a29fa5f6c3bd08462dd40cd810297d71a5c382873105da0e7c2104be5808a157444c88d910aa0ef4210842305fa0bfc0e0808d00d611dc286848f08a62b625efc98b17be2f944c84be9864607941354be597ca2f9e5ae899497cb0ef444c88d910aa2dd4081819b083e2f8e17f8be19442261a5efc991130a03f402280ff13162f6c4cb88d910aa2f7c4ca83bd072a0e5c5f08687131e05e41448a2102c92f863668bd897bf265c5eec6cd0d2e2f625edc71d13092f662fc86170e0a18fc0f282ed17af08641344bd58e3226125e9c19902e607225e8c45f00d52f3e02281c50ad2050a5e2cbc50c792f3630a870317971114281848e97931c140f282ed04d12f1e1db83bb01c92f1638685449787115c2494bc188be189a5dfc39d072a05dc50f4bbd876e107a5ddc6850e151ae6342867c8d6f1adc03486b897731a5c381870514a2141414f8bb785e62ed603c8b0d0fb12ece2368bb18fb21fee41787fa975f185c30e85fd089d2eb618783e1070d0ffe03380650d750ff61ff808707f92eae5c3873297530fa42d8874a974f165c2ca806a974b16442c9806a974716942ef8ba189ba15025cfc32f065605fc0714b9d8c021c4a5cdc02b0c592e561008628954f00ec5534b93804e00ac29a4b8b914202325afc5f90bf62752586c82f0f411ffe21f84b28f83178c47e88e90f5b1cbc34b88f48bc723a42f1875711c215f45bc858311b2145429b809f013214943d68445118a15bc247846715f51eb64768b7911c2160c46c85150afa2394292844b0a4e2c34085887f011e15042a185db0bba))) (q (ReplayFast.packedGroup 6 0x1e84413882f0f861e3c0218115022e030c0dc462b94322ba44c6425b930a2f544c28991149a08f4081834b06da242c1b0894102e617cc4cb830711b218ac3fb898b0cc6096c2128ab51411096e176825b18012ad644c81bf0e8e168c5bb8c028fef17e45568aa917ae08a430a842d0fed293e2fc898a8c570e7c1de89950e621a5c4c586630c55293611e810306960db44858361128205cc52685f3860e0df446b8853112e1d0c2f98bdb01e20d141a182cf0e3626345f58bc508d611a4527818b1569293e08b8113008602e43c887818f020012504cbdd08491fde46b885317ae294430a81f50e0a1c0c17984bf0fbe113c3fac81d0fed17ce361875f0e3a1c6c2d18985131a03c41a2863b0a8d05ce081836112820c1c1b7836d12160d2c1be823d11ae225c0b980f1068a0d0c1678a4f132e0fa42f9874717c216bc3b78079132226543d087f5105e1a7c34e87d914120bcc3844a4f82060d2c1b7836112820c1c1b6890b02e603c41a18345082a0df446b8853112e1da44c485f30e360e5c4c68147178a11a42358a4f0a3a14e451c8abf83161772527c0f1060e150c2d48a3904a302e4056417382e6262c331810306960dbc1b08941082a0db4485823d130a2afc38f871d072a263452782511321293e46c8855130e1cec51082ad0c5109464cb899317d60c1c46b8853112e26545fa8749058a1fd434f825105e620c43ed47f58e5e2652128c69f149d05ce081834b06de0d844a0830706da242c1be817301e20d141a185f30fea0b3c48580f1132608f446b88970eca1da438d8991132a26244c68bb904a2062c5ba45f3843214dc2f989970e422ba632e8b8c8be7235c44b87430e362644602898c82e7040c1b08941082a08f44c2871f0e3a263455f8991132e235c44b8be70ede26242f98172957f1c74526c9970e3e28964c68a198d9a26423fac99717c21dbc3d247cf85e6015c50c87da8f4b2f9c4c8473580ae113c3cc85f5905a1fd20b9caa9045205cc55645f3930e236442a8687131e0e541448a2084bb0b14161834084a314dc2fc88d7112e1d0c3b28769180a26542b78bc50d2e119c5e641738bf2294430a87050e0607d421682f30a0a2eca081c8d910aa09443318bef12820c1c2f9890b069e17d417f8103073e0eec191806b03ca117c3164103820617cc48580f104a22fbc4a0834f060e097433185f505fe264439a8993068a086417e88d910aa108c1cb8395035e05cc5ba806b04de117c10086270d560a5239ac72b0e2e1c542b38735131917d61288bef128217cc485834f0206198c12e88d910aa1084213839f07760ee40d7806b08be2f0c5ba89930e56159c313862d17a607243558201073a021c14a45f384a22fbc4a083070cc6097446c8855008a2af44c983510be60bf417f85f500d6117c313862d0d560794100829506460e7c1ca45f58776070421145f388422fcc1394251957e09744c581030be6242c07885f513260d5c526899117ae0bf41768537047a235c44b87050e161b0c512850309c2265c3908be30daa1e942a38ae908ce094432847a58b621d1403c834706861e94188882d0f9e08aa55fc25d1316040c2f9890b01e217d44c98357149a26445eb82fd05da14dc5ef47f390621fca526c421084e0e7c1db81af12822dd41838323157e0d122fac25d02061c5c38a86650e5626344cb8567181517ce4c5825d020608f446b8853112e215402285f305da0bf44c88bd717d217d44c48bd90e36265c2d387050e161b4c36a85030a0e2ba407b80f500f21e8c41887f3175e07941378a7f0c9e250424881f5088a293430a4ae98a86151c3868ae88beb01142fa8bce97b3263444c88d910aa2f6436186c5131e2efc528829103ca08ec1374be9820614dc12e8abd131617cc4c88bd705fa0bb45efc65d0e421c14512c89911b21b0c512875e97af1a1434b8995178f0ef43a045f384ba2af44c980451316040c1be88d7112e10841cf83b712820c1c2f94abd8cca2af255fc1e517ad1cd660489968beb15a40e28145178e108a2f9c3510646079413982690cba08644c68991068a2aa41a085f901ee2ffc31f425d820614dc1be88550e6a303c4c985f305da107420c8991072e17d43318bef12820c1c1a88abf1462242c0788343068a086412e89970e422fa43b78995180e2e36361874517bd0976331899105da14dc46b88970e861da438d856f131a2e34602825d18031d543824abf816205d407245f58be610641ca8991083a0bfc1768103181e264c29b873506fa235c44b8855131617d41968941060e0d44518890b01e20d0c1a282cf04322afc4cb872107d21974591826f007e2dd408a80c317d2175c3b781b9132a1ef434b882f0e0a1e84369807897d326245f085a70d862f7e2a384670ca12c8e0ef8216957f235c44b87430eca1c6c4ca898d0d2e30143824a31808a04ea2fac5f308320e541cb899105fe0bf40818c0f0a6e226446c8855016205d4072806b14fe07fc0f282951462114c252844308ea26343908a510eca30022f9c103181e264c39a88d910aa17cc4c5866317de250418383510bea242c0788345043209c45f48b75035e107a2fac663008a09cc13881e50402082c1938323016e0e7c09d839503820b7c14a806b0d562f022f9c103181e2afc59189910a6e1c8432e899311b22f7c3b789950d2e) (q (ReplayFast.packedGroup 6 0x18bc33e868108b613e456d4c678d5219ec3a084c90306166a632c3710e55318e1f0834298c30bbc3844c5f87ca0f8c50e4a6389d2298c2374c5d812e024c2ef4c5b8b2e165462cca0715021d025c5c8e11715315e42d889f11be24ac4da81f306b6311262ac451000a1fe2627c43909ba149c29280c1097e313a629c5f90bf626bc37389b098a30c243894c4f88a21fc43fd8a130c0a11ba626c7b316c9312e0db8c498f161f0a623c03509c611bc0028802988b0c24389832716de17f42ff80c901820e845098af3188711342924c418bf21c4a61fc95d187b26e461b8c08987724941ad893e98730d541a88920986f26e44d58c358b4e2662619c30f068130c6141867e985f13c427d8494985b0a445df4c2b8a0e141450e4c298a8603c448b4c2781be0f2c1964c2581e2151a611c35706aa240a610c2e305ce078a60fc969181227ba27bc08b09ee1a0c44e8292983b13ec27b8442983706a408345518c02154260acc1513ca1a344e94c1993ca27ac4ee8c178d8a19b260ac9e51816274a609c68d0c29303e4188821181717ec30a4bf597ea277c34689cc973700a45cd4c0987c21d2a603c9d312762c944ee4c0589fe1bf4601c0870ba530060148027065d290e52189be97ff086c1a24bf58d121a5c4e54bf381e2243a591c1810a6922b6065858111592b7618082b7055619f2454c013115123065b1872f0d2e252245ec7130c8214f41a248b98cf6227436048b58cfa18bc44cc1df113122c60f98a58915b15c42c2889d00d522a606b88a5865e0cb415c8212914312bc221489d8cf60ac43414899855a084244ac1f114a122463b78adc803321c400c488d90b22242444c85511192216428888890f321e4442488390c2220a440c875110120ce43e8832906321b4418482f909220ba416c8411059209e434882690432194410481f908a207a40ec84d1039205642e8814811b20f4046480b907a202a403c83b100d00de0128036805b20d401647ef80361fba41bc0291645011e01280468083024402040438122010a020c02f0081010e0178042811b20dc046401180220232007c00f01190036006808c803322d400c4891913a0062446c8990031222644a8018910b22f400c4883914a0062440c8b9003120ce4608018906322c400c482f911a0062416c8850031209e4568018904322a400c481f9112006240ec8910031205645080189017220c00c480791020062041c083003102060408018807b00f400c403b8076006201bc037003100b601680188fdf20cc00c4085810a006201cc0390031015e3f78056800b1fbc00247e18fde1f8203cc81d00f1200640e880a8fab2074400479b904e1e6a3c5c8270f151e1e41387868f3f20b43cf4785905a1e123e4c82d0f911ece41687b28f5f20b43d74793905a1e4a305c8310c151f4e41888068f9b20c43ea47c790621f1a28fc82f0a3d1ea641787d28f4f20bc3e6460b903e182a3cfc8210c15147e40a851e80f31ea403c479b8f4e01e202bc79f00ad1e663cc80568f171e6c02b40058f1600123c3c78700091e163c2800497df1b345ff4a3d806228f251cc03314712af61b98abc97cb0dcc5f240f9806203e217ac09505e90bde04a82f6836f024c0db41b9812606e2066c01f01990bce04a82f283ef00840fb41fb804207ea0fcc02103f108ae019822a88db00d4236446f806a11ba228c02308a1113e011844e8a13025c2844041803a0102285c0970a15010e00e804296470ab45914bc78eda2f1a5edc36514fd2f661b08bee94bb1db452e4ad980562b62240c03d0901144e04f851281c3009c07040e3804e038a072c02701c90c0604e8300860b027418241c78136071a023c037008d072604d81c8948b00f452241078072041a082c039020908e601d8238846700ec119410980720422073c02701cd0c0e04e83028397026c0e54237807608da11dc03b047508d601d823488cb00ac23242178052085a109c029042508560148214842300a41084bd381362f4a3ffc4c70ffd2b860158ae0979b1aac3144bb9808a050a081cbcd1322040c1f88997113223641f683ef011a0f6c42a8bd9132a0ef43a08bb90e3e26145ed8989174a1ac44c78be98d8e1d225edc8d910aa2f6a5ecc99102060fc44cb889911b20fb41f7808d07b62f625e6c99102060fc44cb889911b20fb41f7808d07b62f344c4876f132a2f6639787490d0a1a243618bd9131d2f6e2d38b7b166e1b0c5ed898e97c712b43404bdf8a1a123a5eec5a70e992f6e4c384ad0cf616245034bd9930e2f5e256867a979f15f44c34bcd9322040c1f8899707b61d2408183f1132e226446c83ed07de02341ed8bcd0d8e263c3618987151e12b41c98682979b2a744c24bb9977226325e1c4ad0a012ede2d68bb6977329ec4c84bb3869e28b25bbc3e70e912dd602281448f47082c31447978fee1b6c03c87a310621e5c39786950d26015a586c6ab0cf6131c31341a5834a0e5a574c2a1053e0c8a55aca070e812936144839494332c3403c4a0985620a523fbc3ad0e651e8616982d106811e761f487898b5a1d2a061c0c3075a0c92315c78900f117ce02b881d0f39096e386861482e71a24398410382060db4485836112820c1c0b9823d069617cc4cb825b01e20d0c1a28219112e214c46b83e707d21e8431587468f43169c2d780790f4e) (ReplayFast.packedGroup 6 0x20ba684c51f143233dc3de84c118d9341e4fe8a1b0d3a253a0c7c18f0152053a682c2c50491340e0cb8d018b4a27f267fc00f103d33f6007888099f7142c2ef4cf9814614742a14cf79436147c4fe4cf58dae2762679c7c3036d1eae00f801d0f560452678c4610c6133be0db8ba299db2d8c053466b8cd609fa675c0c1029d2a6e2d78a9a99c713a42a04ca98b5e2ac228fc5ab1951029e053851f12aa254c1f08ce299d317ec4a64ce399c624fa673c94f0d9a252a672c94d0d8e253a671c8cd109231644a78be912992b5656a874099c328644fe8cd50a4e1494226844b15e602fc3c04b1381d22c4a66eca1913fa337466fccd50a4d337606280bb15e6111c3c04cdb89361f4c4fe478399b21c4c30c83150f0533662ff85fd0f0132c62d38b3c8a3f029c28f89c5138e25d41f08cb10e9133260ca8342996323944308c591913270436389be8a3f322428f893913e232c4664891c99af2b9c66ac5170a321e02668ca1916ca1e142238af29993031c1ac88fb11760c2419383e1059932ce0f08292996324e41a6893910ee23ec45d810b05a20f8412142d198d232840f382cd19920f941f1874505a1147e644851f014d186e06480c115e61e645098793043a0104123451f8a3e186a653c5151351186e49d861b13de1c644d485150612260c480887d15ae162456989d3140e27945b7c5fb0e25186e48088ff117e21ec43e835b1996274c56b89828a3f2dbc28f861b187224da30dc34d0a3f0c24658861b194e29b46508c69064e031c6688c45194a090c1f283e305a216ac50c878f0f7a1f6457981b70bc2141c020851e85a332cc0db85dc84870c2419380c7018231a46508a6d0e921d2c2d685ab05a232ec50c89fd0f1e1ef43ec8af30f7206dc0a785e1071a141c0ea804105ea090a669c793008133461848a6d199e332c0178033048d333e048809504950b4616382d10489329e01081f303ce07bc6508c45194a3324166874507ca0f8c6548cba994b20d443f8ad7114d0b363a585ab0b5a1d2465081e700420c241664c459076023c56b88e6859b331416685170a4a1e1e2198712859b1e1c3c287bb16ca053c166461b8612231c4648843108a221c56b892f194a0c9c622870d0a46186c3428ad2994b23244228ad7125e221c42188c7194e07b46528cc8859b0b341c64ccd94322bcc226852a999332843a387490b5a16ac1f18cbb94322d945798447198a1e12658c925196216b42d588d511a6224c4278a030e8a332c65d8cc899970c240f98c831889332665083090e820e7c1c3838514ca331628c80c10a4d111e28b84470a4933061848325018222dc47b8c4d86861e8462680f8997b149465ac4450c5d32c6184874b07ca0f8c46a88d3112632842ee8cb3036e32c46604cb38f7a2864654caa30bb52dbe654834d14062dbc60485a7196a1d5c6598589140e3314363871913412dbe5018757195232f45b7858910a2281c65b4b6f8e820e7c5b74cbd83ca07cc6648cbd0e820f3c3ab8a2100562194318865310e21b344344cc983e61d5c6648cbb997e2b5465f8589197533260f981e512ee2b6c3144cc78d9a25e2662c7191345330e4bd8b3712f933063a0839f15c92b6e56d86cd12f932f665f8cbd11d21aa447a86c711e132fe43286a910da1b1c4384cbd8b122b5c65dca071973273436389ca996f25ec363897c996b1d041e78757144232ce38c885885df1c1438182ef185532c6342858910a2288450386b512f625dc657c5fb195b07cc30b4ca99952280a655c2870cf932a64928ca5908a232449a86c71949329e42288c903ea24bc56b8924994b31644994ca186120e8c648c0c9064932260538c91191232844f84ca38022003401d4ca19812327e2d3830914061d144d3893913da0d6c1a08223193b1c7c4ed44bd8cde12f433a4c9b8d5a18ba64cc6990a0e1c0a64bc1f316692ce659c88f0992b07cc5b74c9383e61872648c0a7191227c460485a70e32269a647c9e9191b31ec4ed4c8b8b06265a644c5831912249a532c2cd14c9322642a88d91912262c56b896e9913215446c81f312de264459a898f18b3161c2c48c58814f251405389aa990b19543164c7f8c0618144ff4c798d8e280a633c65318af26f436689c0814f029c4dc4c3d85da1c22053c0a7187a24ac63f8c670b5a16ac4c3885b113e237c4db8c57135a31e44fe8b6514321ef46428c8715ce149429380c9143612fc6364c8786b631a61848c68990b261c46f889f10b60d6c18485170a321e140f3832716de032406383a1036e286c2f085071365319e49589870e8e315c4d689b70d86319c4d88b371365315e1ad8723061207cc62b8c83864e320638685230c3131fe38c89b498fb26cc63dc6cd140531e61f187490d861b7463389b098ef079c0f78b2098eb145c28c8a1295b725dc3298978814f25140538ada98e7214446a897b0e82165c5034adb90ba23844db89b118b625ca053c92b15b6029c61e4c718e3e26ba637c8eb1156287228fc2f50495029e05389ad03e62cd438c89e6814f0c24290853706b626b442d88df0bf607cc38986170c320c8c19380a70d1e1a4421883a30a3e2bca2dfc1f30c3216fc1934adb987a26e442e88e1136e2b6c4d8871f135e1b5c5014c6d836e1782635c62d0c4e0aec1084c69874207bc1914adb974e1ad43a082b9055e)))) (q (q (ReplayFast.packedGroup 6 0xc841ad8c87061229b40538073179e32846b18d6703e6355c66783271436031c64087910e2601042fe85ff048e00cc50a4d678afa26b26b2cab5079e2e926b1c0a70b4632942ab8d5f1ab6358604d809f0bed357e2be885c9ab7164c4484ca590b2237456b8998979f0d6c5e781f3192a0e7c2c688d910aa164c55a8b35131d2f3e6ad858d131501ce1ad830914da2f3c28a871300e607cc6ab85fd0bfe333c50a8c45806a00c42a2407395da31140398ca5113d01ce1f08be900e5311662288de80e716bc2d883e10e921b540394d5d8f1e01025e7c58d179d356e6ad88d910aa2b5c4c34d5b8b06164c42e88e111211e0e4f389e906b621bc4598309190e16344c88d5b139a07cc19380c7190203043c187910fb60104125824705860bd26adc59310e223d44484d5980ae204a50ac30918d232841938a1515e5355e22686991925355653483d11121354e0df84249aa3160c4d94d4b814e30246a58cd30ee9353e1ad897e99a725f41f08cd30e921b344bc8d4d8e3e25c2669c3e10e9216bc2d8897d1a9a0f8436386d512e6160c4bf88d3112625bc039cb6519a601ca6a6c97d07c21d2436186c70d9a0d641848d4d12e6160c4b780c7064e07cc4bb4d4d8afa26c464f89ae9a971dbc4f689e906430f8455087490d8e1b3436a89db1a9a353c47d88bb0b622d944db87930082352c039c9fd0f9a1ee4643835b0612145465081d90e262c5418483210182091c0a781d700e535366a68d4f8e3e269a6a6c9b715da352e2bc89948d731ae43854d498daa1d226a3cd3b1a8b35045798d438d3a1cba6a0c3a90e6534fe34f8d3d85e21c2a69dc3a71a731a7c3984d37854e1cc2699c3a70e6134ae34a8730821f043c12446538ca618a2688c30f0686313428c8ccb8146149a053c0a7128e25544a78c091406169c4a186cd1a1532d6302821d0c7d327e3548655193e19f263bcc7b129516d632a8aae814f2d8c00180a713e216d43b6898298931e4c3cc45b5800624ec47f88bf10f627bc1ad8d2b132e16d466589d29833176c0c685e08b6b000c4f88d2b1892271c49d89ef132e34446438309014e1cec49d89eb06b632d43348c190b6a34da60cc35b11fe22fc43d83271832149c29584c318ed32d6306893b11fe21ec4f28cb50b6a1c4c2928433088a18bc44c867d0d86186c40bc7990bea114230dc50709861c0a2dac0c711fe22fc43d870d0a2a145c4d48d330b6a141c30d8d388b6b26a42f0818d036e1ef440b85b509ce13ac31e8d398e3e2772699c1e718ee31d428387bd1a6532d6193852b03ca32d269bc7130a4a180422289dd1a6b19543134d338bc206340db4c858c121c4a60cc8ff117e21ec19381e50a561114293870d18ee12ec6428c189893000c4e3893b13de265c6248d11190e0d6c18489eb11fe21ec16685dd0bb6141c3c587c3036e062c1a14d318c0e1c4a624cd1106b623fc45f887b0612031c19389eb18922b9a697c0a301f134b62fc89dc9a57000c4f88c678b0626e2001cc9d014e000c69589c513820f843a486c7137e1b0c1d287310d0a1a5c4dd867d18ce327a695c76d12e934a63ef8d2785e61c22692c65f0c51348e1ac8ae49a43146c2a04c9d96c6327268fc2f10d3e1c1268ec69d0e05332604a87089857025c6154c9d8006029c6648c9c9a3714542a04c9d9812169c4d389e907c21d243668c9c99931db46644d1999aa1c4a68bc43908dd3326664897c9a2b1cec33d4cc987c22a743a486cd0e2e1c644cf4cc188ce110a001cb630005327e44c862898db032458a4c4998ee141c2ed4a6583120d0a443c9e10bf6273a166c5dd0bb606240db85071891000e00182cd138a160c4d542cd859a302240dc1b70f361f0a305c17501620382166cc9f00060f843a48583186e26cc3668c708487088c619402f8446275a001c003138600bc60441d986120c941c3838501820644532402f925a0d6c4c488e310be228c1848d11190e33144e083e10e922a8436a8cc919a227f43cd87b91036053c2d9838d0a2a0764389400398120c242d685ab0b4e000c4638843110e24dc4938c3907c2280c6628c4d18661e840638ae713fa0c9c0e78cd4800716ac2d6830900060d6401788d7112e264c64383e114062bfc1a18c330f4203ac10d89fd13221ee43e686c7029e01ce13f838c805f0b4401783e1059a280a017c5ab0b5a00bc1f180728007169c2d585ad0612090c46b889713260d6c1f08a03189a0d0c61987a10002000c05180ab044627f44c883270e261b1c0f9860a84870b442d385ab0b5a090c43988b707c20d345018cc107460e844f386d5143230ac3de8c6c84870c241f08243006200cc1a4424386b629bc1214d1383ce0c9a66bc6a90c5d2bfe18483a315fd0b364f386d505a201cc2d685ab116e0d6406382d113fa21cc184832703ce335a039c0c706b216ac2d68309005e01cc1668326805f031c1ac8309190e29bc19381e719ba00c4017811485a3025c04985e084870d6c16882429a230d6c650429d874e1cc414e83849a1f063c5d64c618daa3182686c3e507c627f2676c6a31129318e074834b11170c3c63140a799da029c4aa894711163022683c74b07c60f94399872f0bb6147c1d384c11439222e2d389430b5616b4465888b108e1ccc39783a707520f843a48d070dc2342e38f894a919b23340068011001e) (q (ReplayFast.packedGroup 6 0x2400385150ab7156c44646f1804e00944704115909a002c00480070de6009c0148b430661018e0058009000e018c08a86f0880b0cbc20283308ecf10bc24d46f1800e0024005876710f2018c38a88810e3a2164378882f16c620746e18733073e2d523b3c009000e002c6ef882f00c6168c38d871d104e21646d18da7011a0b046e08307107620d400d85430a8203dc07a8d8f05bb1814389411587e60fd46d0808c80c70454013802500160024003802905ba20bc18380630ebe0f6c1f983f50e2a1c74440871b10b20424600882704760d041a1822301e22114420836d04d2103409d46f396c620ba031c009000e002c16e882f060e1d0c3b487650ece218443c8881003230045b1871b0e3a209c42c806317261bcc0788da48de720ec41a834313e61bcc5f7846b178927ce2d48abe80c7017c03185a0907b03dc2a142dd804e00a4197833105ba10143af4115822a21240058009000e1c54440871d10b21bc6013800b0012001c014871b18020cbc198882706c20d8c1db881f105a213411180f1061e0d1220ac78b0fce0eba16ec02700520cbc20a8330822b002c0048007022a1c74446411585ba1bc44f980090016001c38a888106a20c1c1fa81850d8620ec41a805f0036018c08a88550b362b9c66285cd108206f438d882717d636cc41e81ac9b672fac0de8185107620d401380250016002400d80070342057c09d884d06da207c111864318660f746c741158e2a06143618b93022a1c6c434411597d604546d2c56510810456004800b000e22044308351060e20ec41a801b01e22cc46b283450a8a16941118d8f143202e43c78043022927ce16e86f100160024003871511020fd436185c30e36209c4f98dc9111127ce1a88beb037e14dc1838185107620d400580090036001c4f98569105a041407880c7035a35942a28147015a363a4f9c351060e20ec41a8027004a006c5738cc5108204f441ec0e91aca363c2a246f3907620d400d8d6506861e6c50c87ed1a8e0faa378c2dd0d860614386883b0016002400d80070e361c7441388590a3a146c31e863f08d628e216ec6c30de21bbc37982dd05ce20f400580070012209c4368601004a00a4583863f108a3694136483d8de20b8c37986ef10da20f46d9800b000e00245ce8826907b21940058007001227cc00c46f180c2002404684ff09f21bb414a883d0de137861de83949bbf009c0148ddd879a0cc2600c34b06a230044244db380160024003830f1bba0fc440e483d80c2017c0158063000e00a46d9816307e20e541de86bd0c5d1bc604686ed10da002c004800700322194378882700c20a5441e89f31bbd37760058009000e37726efc00b0012001c5ce8ddd861e0c1c40e88491bb70edc1ca49f380160024003871d10b2145444488150b062d7443c483d811a018c03084f909fe20f402f83f113e636ce0058009000e36ca6ecc2dd06011e261f287889baf0d745724dd584ba1c226e9c4bf167537460b88b149b9f1b4c6e6c5ab0e8d372e3b287409b93002c00480071b6d36960058009000e19543318da5104d371e1f387a10e913716147867c9b87001c004800b1029370628a8db49b7f2a843154dbd8c1e1cba308c6110a51183e389860f0a4936ee19386130a5536e60da85e09b6f15e440a4db59b5222226d9c5771029369e0058009000e369a6d8c5fd0bfe284a6d7c1f3153d36b636687049b5715f440a4da98b0620526d3c5cd10293696111881e9b47002c00480071b43172c40a4d9f998a07d40f680c91b3b11342258a0e9b37068c1fd4d9983ea2c9a6cbc6ad0d5601aa6cac2230c060d1407a87849b2703741964d91873e0cc26c7c46908d627fa6c6c3d307aa01aa529c74107a60f545294ac38e8218a40c18ac29b170c1c38b89dd0e3226a41a5898306e20dbc48f893b1b1303c45b04d87887a12026c2c5a51849360e1cb839d055e0f626c0c397055e0e726bfc39707360b845044d7d841a18a26bdc70f064535e625d844e9aef2394007800d110528360f68a0c9aeb0eac35187309ae717fc18587129adf17e43668d6f0c7935c601a8d709adf1b343a384e7006a1d246b781970bf21a5c639870314321e3440788030c2a139c21684bf08da169c2844d71943635a26b7c2cf155135b638983430682180c07580ed147135ae1b18a7e9ad3139c6b3c19713f935961a182cf0689358e33180450925285e3008a16974b003c008803891c307140a2485d8afa238442e8ba49ac3074414c827e8eab07943aa4d558d9a31ca646cb6300e6029c64689810afa25ca646cd55191a27a26adcd6113f9323638b8c8c9aab35542b387710196280c3638d5a9ac333643894d5b9ab615f44d84d5b9abe327a6aac77110e223d464f89df07c21c5c4eb8d4f8dae1d226a5c5151661334e304878499931d1c59b86cd13a92e6e3b885670196197c5cd8d5a80e701cc49c80a70afa24aa64fc5931ac932562228c87816e14a2123c1f3048d31ce04b8cc8951b0f8c6a446b38d662a325e7cccf03e6239a50aca15136221b456b4a159aaa1aa43c1c029005618ba065c0cb1ac10c862c6885480e7352c05380731302334c4bf8d4f12fa213c4698893190e1d2c3a38b370d861b34369897b12f2327c4bb8c95073e0e8c6398c5f1aae25ba039cd4b014e30243c1807313da15f44da4073814e) (ReplayFast.packedGroup 6 0xf3455f832a91c32afc1e6832b000e2afc52a876510660f34041880b11c20aec1968ae510420834359830102f6107a607cabf14aa1d94419876f110600641e68a7f065a001c040880b030232041ed8a9d181d32060038a97072a05941568a20957f29543b788830eca20cc00c83cd06c6102c640881d000e2a5c040880b157e05e40b283951442324e156833099030f845628c0f94f6223438f8826957f06046d480e294ab001c1e6808314aa2afc1b08301056e1d0255fc00714aa0f34041880b0e82238415b84d7060201ac35d8181041a0cca52ac007079a2afc4058a55156a1d0435984d70d76300615d832a957f001c1e6880b14aa2ad44188c0107b6006401688070fde0d2c1b08363103e20b43a086850d662afc410883307e2207418785fb0e26185c30a843118660d0c11f81e9043e03b405587050f0a1b245b24c01879a1084212836314aa001c0408dab03912e4e0be81c8970b05e40b24b5186a22d425b5c36117092bae26f8d6695cb006441886c70d0a00b440385fb166e1d240cb8703154618543368a47097e10bc1658cda957f001c47088310d0a202c016880714aa1acc41080190bf61b1c3818c0f148e19b459b8749154612fc165842f032e336a52ac58910292386003880b0d622382506c32d06620da410948e194422052436c00710d922560ea822a90fb169c2ed4875889a112c50648718a8a139c2a1486594a2225443240ef81de150c0c6811290db1dbc64f486983e221960f48a0e90c307b4185832690b303c408946eb8dd6371211acd6f003100ae11a82e7005521563b9842290a314542a2484d8c0618143c2484989fe19ea422c18b031a1d2a420c30d0e2520ee18985190e2520d62f084df0a151f9e1e18330800f001c4284783818202b2379c5550a69156e5508c4c80e7139c31e402b85be19f2014c2e90801009e14783f70739006e07b8342801736fc3a540098f0235a2003c073000e002400586f310f2006c43a802917b620bc01580270ab62afc416853500160024003885515da30022adc009000e002c2ad8009000e002c0148bdb105e23840058009000e2bb46da46f3803621d43798865005600a432f862c8de7002c0048007081b2d7400c414d8ee2018e2b3872a80c3031c52a401b80e6009c014801b10920edc19840258d8e291a00dc07300c621f40058009000e009440f801b10ca0534030887884a31b6c50c4061805600a4030414d860e002c0048007103e006c0a6886504a21a143c1425190ca0ef4128873b0f0509464328a690e8221b465f866f0e9209d4575414d90ca00ac014870d0c5e18b4354886d173a1954434401b86fa053400d87e303e60d441838327064605c41d9805505420aa41258cad192617f43f8878f0082031c227401b800e0024005887903e60d44183883500360c9c1918251195a17fc2fe8a13018236d2128c1711076006c15483b30fd217cc34c8870829b07cc1a8830706fa20ec00d8d75064e0c8c1d6860f15e61e643db85f50de2103406380b9029a094438686190862113a378c3e9068606543a5460f8d421cba206c1f306a235d400d830706460eb441d872f0d421e643d78327106a1034430860f019a028c6b28d08881b1034307cc810c1d10360058009000e36dc4444251860e20d400d87131ae617f450980eb04a10c861d58d3885ab0fa40768342804b0094015800b0012001c014801916ba2194030c72f0d0a18ba012c23d00e6018c43e800b0012001c43c802500c220b2046c16f0a161782030c0070012002c43c837d00c221846da8351060e031c572832715ce1e74152851f011a1e3c3f18115036a0eca08ac0430231023641d8835003631d450c81cf03a20f9c12e87a105a9018600380090016357c43c405f87661e2c3f3402580160024003836d0032018c43e811510c201cc1de8351060e20ec030805f004e009400d8029064204ec0a081bd0de2103417e841d072e0e5414a808d14d2059426c84ad10ca1bcc137865d104e17e43668aa90c7a15942ae885510b2169c2348a3d16791bce176802b004a0024129823b0dd219ec342870b0a0611e424846f1801201cc1de8025005209a4139821906820f6c1ca82df0cba08ea190c36d022a218403983bd06a20c1c0158025000e00a40748343068a0f6c10c8397072a09a40d082d70212023419081af024e17842818477091d0c8601380250aba051208ac073077a009c01280070ede07143788423027615641f7810880e7018c42681150de601cc420887d00160024003888110f2377c4178351064221146af8860908b0f8441d8835153a1e243a48aa11a210c8600480070016377c417835110fa0f841878027004a22241908861193a0db41a180e90282155454e885880e7002c004800710f236d40038009001621e46ef800b0012001c440882f10fa0f840158029003229ec422807310d22dac4324845818e0d5c1f0830f107620d400d832718121d2455083430682073c0ca87a101d627f466c8d188de7001c004800b022a21e46ef882f0eda1bcc1a7834d10822af442246f3800e0024005811510f220542c188550de60024003800b00c621f455f882d1726300638c888c972721345aac3e1061e28b255fc027004a001c1b88719028a05040de81088de71bcc470c56d10811bce00480070016377c4178ae70016))) (q (ReplayFast.packedGroup 6 0x21fc04e809b0132023c02d80591072088c1838345068203a41ed8193083e109c1cf8765064a0c8c47e83d7016e028c0f781e70e5e0df409d869d17de231458380c30c06283a3cac5e311d223d4120865511da032c11e87231202029c36688d116f6032c04e809b083e304421342418f2a23e4120880b04820d2c2f188e9013a02641068e2490170d5446447958bc623a432f871911ba235452e8e448483178c47488d50482297432f88fd0e3238f446e424191f223d43ca88d51016178c47488f5163e1954476807d00b6237459c86c30d8a23c471a867d173e1184317820705260edc1208aee973f237459c86c311aa202c06588e50bc623a447a8b1f0caa23b436288f11c6a19f436886cf0cc6232443f808f1072236428a8223173e0d8c4628b3101e216a42a2834516ca11a431a8d20973f178c474807d00b62ef41498207173e18bc2448de69673235440585e311d22c7c32a88ed0cc6232443f808f107232d41118b070c861c3c6ca846b068a0d040c980f116ca23141ee8363177a234258fc5e311d2195447688f512021b3447c80cb11ca2c7c58b88dc901723542f188e90196390c46e8e4712021f0459c846108ae2364716856f0a2a202c1b1820719292ce606588e51c8623742d385e311d2189c71a8b389c8f390c46a85e311d2032c04f809d0136026402d805d1bda125c3138e350d7a0f3458087650ade0d8c2144e459c7a23f26f6c5e311d2118422280cb00b201746f685a09c5b236446e88d50196239404d80990f8215bc1b180d11c5a04ea721c53716f139061878b9c9c7f0f846194e3d8e5e1a142f188e90c4e38f423088d8992b178c474862d192a0cba71ec5e311d22e46397868517212e7e0098207173d38ee05b852a9bdb2de45808dec9c730d441924e3781720c9a71ac5e311d21a14354872f11f938ce2ae84969a0301fc03e807b119a331439788fd167623d47198d01120138ce22285e311d2032c472887f00b620e468485a7166e294c47884510d521fc43178e33142607341084d018e5e23f403f807d00f6233468088d49c67178c4748e318cc6189a680c0cb11ca2c540648b3b15da231428a8cc50bc623a443f809d0136023c41c87651c5e23441848713086638c41cf83a114d210a421288f106da0f6c30488f5119230cc1a18781043e03dc68082cc9c630c2422285e311d20c8c0f2862d0c5e1aa447886010caa23b2717c765077a2bba716c0e9196138ae063834f064938a61a78a3e9c4f16ac5584e258cc609ca711c0dd06ce0cba710c20d1c3f0d841954e1d854a0a841224e1b83ba08ca70cc1df04252a96552848e9c2f15942474bbd87e22ef270ac2910cf9384e1b3856501ba2dd2708ca1908d63612707c7f90fc31f841794e0d81e2382e18383448f4f08ac3d387d905e5368e2ff81cf0c2d1b966d186e49c131b843a482cf1bfd1eb628286d30e05178e3d6860d0bc51fd63fa87de9c0f17e430a4e05860e2eca3d6c7ad11f9096e12d85249c070c1c51f4e01898217826ffc5f90c7d2d4e34d8af295ef09cc13881dd042d032e0658b5311b1032e57b856901952d663a581930a85032e06589010f822de2587c145028602bc07240cb96b22bdc2b480ca95ef2bdc47e8b790a2a231429280f10a8a10b429380c5011e20e4399872f09860aa402b8b0f0ff20c446de84509bfb14243854dfb8daa2dda6fcc69f0e6237de150870499c713ac6714df5840e0cc26f9c0e3066137c626f84eb0e0537be0d985dc9bdb2cec46c4deb82c20e6a6acc16d1ab2142a577c09d01362bba6f4cbf90465379e04d809900f62e3a689c30b1a252e661f386d50e9929ae19d874a8f8329ac3e04b8f82860514057810894d72e64476809f013219545358497171e23625cccde70b4e239403d807d00fe2e2c2bc88d90a2a15f447e85af0b6221fc04788390a4a11145cc85270e5e1ccc0b884c30552286c4fe86e10c860b3c3a44de78e8e1b3447a4cfb80ae286c40989fd108a33ea6f2c6190e1e0c9a6f1c4951b0e125a6efc481088219ea5dec09d01362ef26e4c6ab08b219ec27e84429b8b0f0c1ca4dc38d0e19b26e0c96d170225926dfc01501c536d614886809b4b0cbc195817f1b4936ce1958da9877e0f040354da7865e0cac314862d02fe13546d2c2bd00d5368e3c6882a9b430a3c1ca82e90cf935261628d489b3f0e5c1ce8183055e01aa6cbc36906d6011a6c6c0470921359e26b818300d5357e1e287409a73008c010861c9a4320ec18887849a33015c41286a49a2323140078011001a20b2684c50710f9090e4cf824312b5294e2168d20800f001c5294cdb800e36325d2c00717491ace00386b2997f001c6cb4ab5800e2ad262dc00718b52b0e0038ac295ab001c56a4c59800e3162569c00715a5328e0038ca2985b001c6164083800e020a456c0071159020600380808073001c01c4085800e021201dc007007500f6003803c974f001c5d34bbf800e2efa5cfc007173d1afe00386be95af001c56b4891800e2242540c007150128860038a2080d7001c0354a1f800e287a503c007140d327e0c18179073132766cf8b14990332645794c0f8aca04f2263c4c709612afe15a830294ab05dc0b148e1800e29543b28833003202040418c0f103a100c4708abf15ca320463c8830990320cc33e86c314052b961568292957f) (q (ReplayFast.packedGroup 6 0x3a962698e709d33157c74c4ea3862e1c4a750c20906653a7e0b687ea8de703743794e8388f63a0a74ec2e504653a6e57084909d3319546c542ef8fee0c841774e97874a05ca74ac1ed1425038629a8b2301c13a4e17e82689d23003400888329d1f1f243cc4e8d895e37b2745c00d00793a26008800d001e2232743c18101c50c0e138826f05660c0a742c2b306013a0e32e86509d03081c1974e7f88ee153a73ec2d9060139e626b876d1cf210940be806b1cf70ac41ca4e7989ae0adc0358e77993e0b5c1804e7586de108421182ff02fa01aa128c6dd04a139ce06c832c9ce30f2c1e4806a9cdf0f145264e6d86ae2422507c7410b2a336a1c4c38d07120c5418b83a9074e283a735c3cd06561d0415d84d70d7539a63b68c5a9ccf07fc1954d4594323512732c047091d398e146800e9cc30e6c0d181649cbf0eec1dc806a9acf0f1c1e2806a90531d24550882880b301646b34d9780b2365a6cfc0591b3d369602c8da49b6701646d94d8d80b236326d3c0591b4d21b602c886c800f01640034cdb80b2336a359c0590d65285602c8a14997f016465f4ab580b22ad262dc05918b52b0e02c8ac295ab016456a4c5980b23162569c05915a530b602c8c2c801f0164007400d80b20032008c05900212e9e02c8ba6977f01645df46bf80b21afa56bc05915ad224602c889095030164540404780b2011a522c059148901ae02c806a943f016450f4a0780b2281a72ec2a908292e161cd839503462e1272dc5170a3228e272cc1f514a20aa41914e5788f2194272ac05900ba0034008800f007a1942729c0590b0a16040354e51865e07fc01c4e4f8572085a726c05919b61d04725c2bb066133f602c801119f9392602c8ba70d79391e02c820d1afa18b426a8da49c8b088c4de4da980b236a2721c2bd05760cca71ec363065938d62d38515162e1cbc2928bab0e961ccc26182d3055233da717c059140e19f2510c059144138b602c83c5144133fe02c801119fd06960d581a49c4b0054009846500d2085a2c7c0590b16163c0354ded8d0219ec17182929bcf0164007800d002220726e4c7590cf5370e02c85870b12336c55a4d9983020cb26c7c0590eda31626bcc36f0e2a253c4aa871712961b3438c89430cca35e43954d8b80b21184313862d1646135c15d806a9af31dc458b89468957005c2558294817f286c3c080bf029202b2610c201184123f60d088fc9ad31a244a64d2182b20e6a680c2890cf92de60d58b78996701142484ca38446089c0fb419183220e3264ac1c50bed3236022856e98df0fd41f988cc98d3069c05a426380b2098c0234c4f86e62dd2623c3e1061e0d22609c0fb01013046053893c977b35bc4a74ba5845e09ba5cfc2b907292de62dc88cc967317ec6094b1f887a2b6258ec30f12792c0626484b295eb25f45ae897695df259c4b089231b5e258a575c96103e6248a572c1a707f52a9e2bb817902c5297603285a09203259c34b896091fb02cc0b148f980b200345d248f581fa03940a248f191d215dc0bc88ed899e1682474c4ed098a144a472cae10aee05e426985a091bb01640078011001a21e246cc48111ab124c24a84cd08c92346342867b17e9232616d8270918b0114139405d80b2017245ac697134521d63868c4e901708f443a46f78e86202a001c31900051bd63488d988b3b1bd404586f68b331664033859c859b3174166487f8e1e348243ac743191921a601088689073008443a481b806a363a405c3191919000e3a18002893f127c6e447eb8126206a3e0c86718dd1e562fd8dc28eaf10d462344f789fe13da2f1c601163913be04b8aea87af00d46b44241885e35e20f3c7151b15027e16f8cb2813b077c572409b892613bc24b409980b2003c0068011104d01fe02c800f001a0044442407d81a602d203dc059154d01760078ca280b726544f88cb1134d016602c875711f101662f188e900b6017402c88c90cc601ec46c83d71c6a2c0435e407b80fe01f403d8241119a0d4446a80591192178c474866300fe01f403d8241119a027404c809b03ca09cc316836d088a2e0c462409b80fe01f403d8241119a0c1c04e809b013e0c9c19188c5016e0e7c1b68a3115ea107a047c4450c61016604781e700b223f204fc07f00fa01ec1208e0311990166397868507ae236403f807d00f60904466823d0bc623a404f809b0132016c02c86290c4e0844222801301ca14ac71e80c711ba23142ae84950a9a04f21ebc5e3155e23a20f3c08f160201fc03e807b048223341ad81e70d0a23641208d0116f1079e2f188e91bda189a065c601160d023e03f807d047a178c4748655011e240437e8b790bc623a406588e511ea090458c87c111e2122471a88b4811f0f5c2f188e900fe01f403d8241119a0d6c32a88ed0196239411e872311aa21fc04e809b0132023c41c837904460c1c1a2834101d20f6c0c9879511fa1d94717842511a20e7c63483dd16a20c940f380b7014604f4607855d11b223740648cbb0a2a363c2d285408f2b178c47488f500fe01f403d8241119a0d6c32a88ed060e088c1a2834103261d0c43f808f10721cbc34f87950d3a2fbc65a8b070c86180c3fb80570f32286c4018d950fd611b403b83ea8f2b01fc03e807b04822d8c46643d791aa1e542f188e911ea01fc03e807b048223341ad865511da) (ReplayFast.packedGroup 6 0x11142d081791eee3d3476b4f778a9e069c2bb840301161ffa795c959132e1bdc4a048fd89a634947958a210afa16247c388fd1ef20fec791808b1eed3e1e3b28ad691fb3de41ed81cb07f6022c17082db0ffe0afc2bb839f19b6051c47e893f027a0c1c1c38f029edb14944b74f2b9a4a1c747b6857f1f0e3caa64ac76919293e1e7bc8f230aee1ffc04583fb0ed217dc0e28409080e0cac0734f2b89a61c747b6857f1e5601aa7a6c733073e3d32795cf7907b611147798f8707f61da42fb8409038a101c1998f2b134a2544702891a9e573cac3994f8785c20b6c5a182be9edb134c1ed84450b423b5c0c081831de61ccc7a6c3311e5730e41218b3b1e9a0e944ac4ecf89fe0042572cecf15ca15c47ac81ab1e56100c3ae88ac9e572b6400b84f700212b967678f6d0a6611545728e531e56022404381a703463e4c7c34f67939e27642fc8f669f2b2b144f84f939956191c37e4be3850e2f8c0074ae59d9e3db422a8e530b0614cc243848315ca0fd41f98f909eff003c7bf4f919f221bb47c7c00f1f1d3e465e18cab1f1f23740068f8d881a2082572ce530eb22b927c5c9570e663e261d2893e95cb32ac6e48f010aea0fec5728f87816a02027bfc8dd001a026400c8b97104130ee61d897e9e573c042014f099ce20cb2767cecf0b463dfc78485831e553e163978ec49d9f3c242bc84830b0a14b47bf8f830b0611141ed8c151d9e1d2c760cec10b4e3af27c1cf810a9e1ffc0d38f0a9f03153c47e85769eff3c242c1844514463df638d8b5e9ef71ccc4c04f798112068c7bbc7ff0aed3d9e4e789ed0bce279a784c4d3088a2b8456c80151eca3d9c78485769e17022c2014f098eb606ac201857d1442168c0d5808b0ba61c7c16d82e107b60ff454082bf03ca3c2c7844f759676262a7b3cad915c20f6c2228f671e223db27b9cf6f1d893dc65af8a229edf3c343974f6d95c22b6400a8f6b9eca15da7b4c9951676269a7b3c0151eca1d6c2bb4f6582f2068c0b14f638eb219f27b0cda906613d7e77089ea9ebb196437e4f1b939e27bc4f68f1b13b13d6e1ab89129eb30ba433d4f579062006440f8ef1104d3a5e4b489e113da279c74b89509eab39c459f4f519e9e3d427a9c9e313b62e0449c4f5192da27944cb895513ba26a41848f1c9e9f3d3c7a689429e9f0c1c37b89651dde2e744b14f4d927a25344a08f1f12953d163a5896d1e8a27c26e0c9631b82248a7a5c96d061e3bfa672cce512a93d264b186cd12cd3d1e4b489ef0dee25427a2c9e513d63a5c4aa4243848624a27a1c9c1137a26fc778892c9e8339c41984f3f92d627c437b89529e7b256c37b8942907f035405a47ab8f5620fa79dc9650d12259a79cc9e50d1227aa79bc45701053cd6777895b1662241a799c0a712d929be537884a9e6325ec6a789789e5f022c1fd4f2b87b63caa575caeb12793cb61a889549e5711147874f29801a0062793c9f512fd3c960f282689e4702c477e4f2192d6278c4ca89db134e3c7e1878f1d8a2a2e7276bc993134a145476b4a239b12288a78dcd6f13cd3c664e989e5161627aa786cbf51e1a274278bc73112c20e944a44f158516078a789c3f707f2003a788c5a31e1f1d2c60a4f0d93c61a1c4f44f0b96be1864775874c9e13274c76389e49e0f1d2c3a48edf0d9a3b8a782ca2b12053c0e4b489591bae241a780c2e905c219f277fc93b13de25541ad893b1456277277dcefb014e25b44b089631ade259a77ec17502c53bee053896a82f705040a1817b01c93be6300863e9def2d8c4a14ef5932214544d14ef393d2278c49c89db1de31b140654e459c8a24b2777c95b0a2a2562776c08b011210026c9c3631b25305660a89f099eb33d44f04eeb93961b5c4e44ee98c322742733c3691ccd3b9e1b4832a94e727444ed893914e6254a772c9f1134e169c4e24ecb9d962672771c9bd0b4e267a770c93b13a627746d789549dbf27ac4d185a713813b764f589d70aa2277a5afcb5f139618044e44a2393d2278c51189d09db708e40f14ed993522cec4cb4ed78a4a264a76ac1e30cc608e2767c9eb134627042d38ece9da726942d389c2995f277c49a89cd195e253a768cec50b460f6c3a58c149d9f1d2c4f54ecd93d2278c59a89d09d97169c4dd4ec986560cc41b380e29d8f17ec30c4ec593d2278c58589d09d87262c4c78b0b13213b064dd8b0b137d3afe64b89269d7b26744d18b0b13413aee1838a2a9d6b26046c4cbf50e5d35b64a7894d1616252263fcd6d0e260f9c63f44478302060c0068011088e3ad440e830f16c62214417832d06c60d84688881f1d760f84748871b0e3a02646c4888c9d7700340088a2b145a3aea223c17900ce367c2238e9107e201fa223c065030605e41cd829500ce367c1ed800d00221cbc3a486850d8619ec25884470afe220a223c06502d2019c008800d005a201c3f7837d02b228842c28d9f0302060c46e888907b61d2c2d585ad1d6a1d2439787330552111c2d38ebb904e3ae638f8e88888f1b844fe87e514360ebc2238307198a3ade51c83409d6b0d2c1a8832d105d3ace3508d2185522872514c4a7145108d611a8820834336a469040b3834202cc0844eb187ba0f7c4fe4eaf841a0d8419948918b262242748c00f1d213ab634b86169d57114c2488ea9898a110a739c06b1ce239ca753c1ff1749))))) (q (q (q (ReplayFast.packedGroup 6 0x3e4604386fc8c3b1d74649865d11ca117424384830916111438e85331ca63c5c7c881850c3a1b0c7e28fc113a221dc47d89a713b6254c2fc86191bfe07940f68219045218f440d80a101020a1c0f14fc584120cc47a08fc3873e3dea30ec185052e19f46558faf055e0ab4155823b010202d41988269014203a407d8b1d069618740108fc112d6274445d88fb13d2269c4ed89c512a624747038d6503da2bfc34c881b15e6361450c4fc19f7e23045ae89609f7f259c5b1894e9e2f1bbc141867c8c3b187477489d10bf2276a30ec61d12c223044e6461d8c3218742fc869713ad324e3ae84450cce2b642998e530e36199c78b86470cfa0abc6494f179e7e029c480896115d6187259ccf0d1d8a185478b475d888a2ce43ae4fbd84120caa60acd6f12f92ce632e8f708ebb11143ae83910cce1c7c59c8c149f7713e43ff4ec1855e0cc259ccb391d823b7a7dcc3e114553ede731867c9f6b0a1c3404faf82a605747d7806a9f67029c3a3896c9f6325c458b89749f5f32ac0404f0f9e460cc258ec30716392ce67878b391f5b0f844b54b3987c2258459c89649dd73bac5014f9d83e6254a79dc58315b130ee006816294e72f4c21243918af22b6209ec39108ae04f21fec3fd0d9a1b1c4ea43fd93ae1b5c4ef439386ca0cb209ec3fd07220e4c21f813d09a6111432c871514e630ec7b84f118b72140261dc3c50e4a1d02539c3db144201ac0ac8f110aed0e4609e83910c4634921c8c39109a604f41fe848308ca394c2438659161e0fdc1f883f918750e4609e865f09a604f41fe844508ca14cc2c186650cb20e446d4872906590e46786872f14e504f609e845707213b4617082db057d3b3e2bb81790b410e461fe813d072611541c84393887e1a0478089fb072615dc0d58ece8723121c09e843d087e0ff42228f3b07223e0c7ce859d1d863b441f680110b8a1402768ca21078a15f47684f9d8e3a3b0a7c1c71f1d873b0c59d8ebc9da31de43a0439187fa04f479d84d3090e10f421f84451da223942bf806b1ee23e0c2bb839107263e741f680110c8e14027cec3db1306100416d82bf03ca3c347ce861d19713e763a489829f070fdc00887590a013de64c58b3b13393dd67868ebd0c2a3dd2768ced107ee172c0084f0586a22522572c2890d0104f609e8461027a2b9478283fd088a19747298583161e3dc22f3c9d313d6179c4f84f638e5e2602782c13d08c23c1279dc1ab1ef13c161fe813d1ca6160c22286671ee60a24323867c9dff25541838efe95cb04f4230813d07fa394c2c1844515c930ee03f8bc38b961bb45e14ae587f20fc41fb875d0cba3dc4144867d0dda01fa3aec71b0ccd04f624483fd09a6111456c86230916120c24386550cc61d7409e857f00d62b94587cf01051219f434084ad0df92b962be857f07b62b947d48ef318723cec7c987330e5e3e0c79c874b0b46102461d81c5161d30ee295831b018e3c1448a4ae58afa36a46d98f9d066210243ba8c3b06f504f656c84d3088a2b9409e8f011f423d8c25686811f570e4c2bb4f639e021c842a781a711f104f61ed813d14420f1456a877908220fb41f7840b0e423d8c07481430a9e3d0c7c185a30b8a14ac2ee810d1a213d8e7d48c391ec504f61ed8fa9187216843b98ef300ca06040be81831e763d8c1f680e9060204f41bc84289f53278449b89d91de2279a7b1cf830a4a1c441a14f3b8e5e3cc479c4ae589a63ddc6d985a1000e102c3bc475d95b2198c32a862307fa134c222871d15ca1d742bf806b05123d8a3aec3f707e20c143ae8f3b144238b47b6c289057d3cee1fc83f107ee16840ac8577095a3c4c0068e89111214547b64ae595ca15f41f88ef318df25ec571897c987704bc2fb4ae595b20fc41ed844515ca30ec51083c50ea62b5261dcc3b1de63db43888ef515c625e4515893295cb134c7bb85a10ea6001a1fecae50cbe122463783fd15ca3c0424186551f423cea7d2cb3b1e7a26a27d0c5710cf613fc37e4f3b8806069c2a7872098df0ff457286230eba3494637475d8ae21d7433d4c6f87fa2b9431184d3088a1c747d085790912121c32a86631e020f6c7d28c6f07ea3cea6e4c96916c62542637cf0107b60fec64a8dc9095a31bc7448e051a213e967d283fb1ce210241954fa5833a1d4c2fb4fa195ca118438e83fd15ca188c26986550cc63e847d24fa7967622227d2cf0109a63e941fa8f870b4205e42bb84ad119a379c5b188dc9f4b0f6c2228f3b92de30ec79d4fa386aa28aa7d0c7531eee370c2d04f6b802a12bc7b54f9f8eda2b5a691c93b12aa348c48f4f458afe01aa79dcb3b04850ff6572846107f91d6e7cb84059e761cba1fec40503562b9431184d31a4a19543ad8f4514420ff42018ad71502103c17082be9e8b168c1ed8f451f3b3e643904f9b932a14544d34f998b6e3ddc2d04f83931e3e0c4cb4f9796c63e4e4a78ae312993e0e6a7898c9eef06040c18330880b2b9423084049e1702247854f4b92b603c448348fd9ce23aba202cae50c46134c1ed8445091234942458483090e195433188fd080a15f42c48f831e962b5c540840b0656029c7a7c9591e9b3bbc2924f4b9e0e260a202c4d307b60ff420281810b423e0c2048f4b1daf39c419544098812102c2fb440587fa0f6c76b857f1f0610147a5cf4f1e953b5e77984d307b6) (q (ReplayFast.packedGroup 6 0x2d7c2228a22856b108c15a84269e1f0f844c14a919e1e115c5484fa7888a3f8a787c13d20ae2884737813d20ae28846c085751e1e415c7b88487090628841e286fb09a604f451383950a020a047d350579e1e3dc4269813d088a1c74824905920ae168282cc57f209e01aa82ac2ab08413c3e32f8f0ea07f36a42f34f0f8c463dc437d84d3027a40fc51085890afa0f1456a87791e1e120c243904f0b3a41547d3c457088a2ccc7d3866308ae1224311904b1bd2409281fc4d3027a40fc035905782b2367a81fc6fb027a120c243904f0b3a40fc82ad04d0a0140fe09e8457209e01947b886230df6134c2228b3320aa3da46378f0f1f4f3e9c0af903f01013e9e0078fa71d11415633184570912412c779828516860e52828c223124d40c67b082ad20613dc62c1813d088a118422a812520a23dc2829c22d1f8d4146729904f95ca41362ba8d80a09700f401c854ea08b169c5fe50439cbe0e62820c76d15a51bee82290430b8e04f42b9904b1442410437d8a41088a115c2d19036a08f34b44f55043a0864114222904694830f14520504ba08a410422284571ee541267b4902d15c6402a823cec308ae4102822d0410ae227ec424875d0d861bec00885cd2086168c22287471db1410e22a90418ae6134c09e8d9f024940fe142839c8df717142e4801089ff13fc37d503d876e0d947fa503b92f240e64bb8c1513013fd61ca82d708413c3e72f8ff500d5295652a8f0ea06f3fec78c503585fa107c12b82eaa06725040f98926a06336a41ca502f87723fd2816c9911676268a7fac2811fe940ae008823705d5093e140824f057d40a61aa8924a04f08b41755025850a078a127c24f05d53e767ce8938a0471da44bf5017a02e3de2810c2910739407e1db8d92826b0cc409a832aa02f288c2fd900a9e93020c04280811efd3cee7048a1c9e2b370411682349be7262458b89849b833c540074c03876e35ac6f948a99b6a021432cc67b0eba1bf2092ca911e76049432c88a89787022c60148a9a02e2a447a481250cca3bec6e08bc308ba04943328a911e920d9473888a90a66394c1998203203b020c042808104693e663948f9905720cb280dcd6f12c1406637b8948a02f2a441c84aef9f7631dc5774fbb991e25aa63bc6f718ee253a7d2c6cd0c853e66394832e9e9f2c1c4904f498e2a0492577caef127937064c08a91088a25e44be8b9712ed2f0e56c8a918cbe04922f3c33106560dac07141258bce188c2448125090619543318a910afa160c2228bc31e66400479580a71246258c36685250e1a2c1a5e1c57d0b1228842c184d3088a001c1e9877917863d0419580b706c6038c057854f0b8a17242b8800d0eba3e946e04bc39f763d3a548c5e7024a111438e8a9096c31b4450c4a919f0e160c7f141258bce1954548812513b227bc4f386cd0eeb280c4b441259522179c24484d30c46111424184610cc62f0c0928b611f3239c43ba854f030202bc195811f01c52d8679f8b610b4616dc7a450159566259a5b0c54f01d22c7461c8fbf1fce248c5b089629fcf2d8c63b89548eeb134c7a04125890e120c24484d30eea3f9c7cc81250a9e060405785a101c6046c2fb4fe79f163cfa092c487090612242698f990a9e3ddc19785a106f604942fb4bc397863d3c7f18fbb9e8202dc7d2c52b132e263463d899097873e947954a918bce2a442308bc29f2f06f41bc4bc389a6188c22285a10e3a3d3c7b48b631eee3f9a548c4890bce188c09e871d0906121c269857f00d615e42dd844515223da480a85f71fc606fc7a78bc31f763e5c787857697873c5c5e18be31d1200347d350158af2404e3b48fe29ef731bc4c04a918af216ec2698445073e3dec7388c950e662a42808ccc70e8d403e4ab900d8dee24fa805c9a11676263a804c6c70d121c12209c32f08260cc2803ca0312ad40167388e1e9ff730247fd8964a00727ac4f289dd1de224ea800c9670dee253a7ffc9650dee25326b4cd69129d3ff676989ee994f329c4cb4ffb966e259a7fcc85504ca10927fbc2831feb0bec15f4fb9861e0d547dc4fb39faa1d1a7a4cf33014e3d247d94ff39cc6078a424c4ad10913fc64af85a712b5331e663897c9853267c5988914871730a44d042a38e120a8c381438787160e1c165827e9fdf00340ab8f1700d53fb653688469fd73bc44934fe9937e285c4de4fe792862cec4a04fe598ba238a7f1c96f167625c27f0c421084a0db45e94fbb8ffe3eec2e5875e9fbf1ccc7794f039e0624f27eec6190c2a1a6c747ce8f03ed3f6e5af865a8bcf3cec2f34fd981ea206a7ebc0af007134b61fe874699270d8419745e78722179a3aec67b05c61a0230eca0312c1179e2228c930cba18742d1875d1a5a179c7eacfcf0d9a3f4660489669f9f30244b14d2d8e8e179a11ac00d0469179e4e98d2d0bcd08d646e8099001e08d47484fc585063f3c041475d8eba324c30e8483090e2f0c56c845d0b9a3f1472985711fa23f4e7e088dc9fa31bbc6184fcf845a078a71cce3912913f367db80829f8b14cc7e28e52981f2e5c00c4a91934e26544a98a91123918763ae8c930cba18744728533181e394a7e5c9e9134e276c4e28bf113e1303e6078fc11f9327a44ed89f11f5a29ea7e3c1fd03c5303e1048331073e0abc33e86c30e6625ac50189f08397303c0a0836d0395) (ReplayFast.packedGroup 6 0x41ce261872e969b11145a681989c330ab470c5071967a0cec5954f758e5e2eac6838f74a0df119c074854ea0db16c44fe9003143541962d68ce0a00737443994cd1889a1a8430a44e589ca1d9a21bc4e70a7210dc2364b7f8bc6139c2a886f51636353c0cb82cf1ae227f4064886119aa2d1a56bc7f3089d2156239803c80572dfc42a887519a22b5c3b790030d5200ac31786fb201e3cca801cb7f0cc6400a668c98316ff215443a8b7f20ca1aa43178cd1201e25a44bf886d0df6029a668c87510aa4194354862f19a2403e1058a2099a321d442a90650d5218bc8308b7f201e1bec43681e50d52226461c8b1d0cfa1a0436184ad0dfa28842c182c1052e08148008f2b0106029c050884b111e233c4b1893d1246257c5f58b51064e088c5158171068a064c6e78cd0a01f41b480782b90d52081c66d84a71bd941b656a857d0ef141965bf866320c53516501896696ff215401585890d652d264998b0713a921565a489f110aa25b443a898316fe41346a28e73841a18bc3558cbf030223f26a2c9ef12aa3cb45194b7f90aa2d244b6830f13de260c4f889eb13ba22fc43d88ff1276400c1aa8a2b07be0f7469d8e7316fe1b3c6a24b7f93ba088c1aa896d061e0d145838beb0c0627ac4b688bf10f623fc6a38a1301d6247c1b18b7e9fcf16dc2ab854e9ce727ac4b68fe713e1323e2bb8179197d2d265a489d913ce1b3442a877496ff21d47398c8e9693419442a88750cc62dfc5a44e738c421aac6d24c8f8c5e323c1078207095a37b2647c62f0cb2083c2538e7296ff418c6478a031faa1d143618b5716fd318e49a8fa313ad2dfe18790610c5e19f433d8b7f041e081c13a809d094e0e7c1c6808300d6051c06a80b518c60cb2835c6030c792d264b18967124639dc3668b070e1e2d22831c3fd20c6419a834c355126a1a24499506792c6248c0658964a0cb21543319001163a30e463b8b49911e233c4b189230d9a2c1c1118dfb0de21d1c30183450c8614fc2738b4894671cdc52c86851465418e1fe8a02a09f0d444a04885910a39cc4164b7f870a1d2413a8b7e9ec706547b14d058c0a3652110c2211a093de651983269ec7063408b4eff896e01aa73bc355124521d630f819890ab00ac3108f79197e3ddc0158f79197e1ab430686630d0a060c2c28f450ee63d8c43a8eff07b639dc42a48758e5e21dc45d89db1272254c4f489950d9a088c583870310ea190a815c3fd0e913de60158f7b0cc6400c8168c9f19fb135c35e4c9f877239ea42ac421084a07041bc424f87f20fdc006824e85f30c1c78e424f87b60fdc1fc809919fa33fc17c88cc805700ac127881f94422c3c827424f8cc6400c331802b024a18bc12782051441093e31786fb11320ff42ce821105722b546f5857d0ef2207c44c8211057237ac500824f07de0fb400846fb841e2882127c21105662264127815f205500ae09286fb193e215401590611066418c7bc4855a0c6215264fcdb50522417c25384ad0cfa081403586fd02b23c048104855a0c23de4440402b8df6049442a862f041a083c103802b20c641847bc8c9f1152021404080831e8a394c25384470b41215637d885520c721242b88658993f41847bc88a910f2129c2568291193e078a42ac1250df618bc8308f791152215425384ad0522327e102867d00d61bf47808c9e9ef3058482c8577161e3c0425384ad00d63de40064855824a418404280831152209c00c86fd094e1b3433e8749051222641ed806b1e8a09840c1817d10aa2212830c4af088619ec27e8658a0bf36d414881e3095a19f417386fc8df71bec826c9f11fbf279457189ea8df741347ef81250c5e0ff45bd820d040e083c37d481f903e209c06588308df7416437d85750e423bcc399839f072a0a54041905d88e6110a7efc6631fbd416e4f18a3713d141660b08d81072e15dc7298f450306415e26485a0a09b168c6964fdf9fbe40b61fe8b7a9fbf404c44c8395073e3f7a500ca010109404e092862e9fc70ee45fc9024849f226412782109f4f0d8c7394f79834e3de27c1c00d19f93de60c080b49e8b15ec7a24b9f973e0842695c3ab1a553dd672e87329ee3004c0b080d70df616041078f609ed3360472942f594321f6417a4a918952004252ec06914b927ee4968b81137d1bee2bb84c91b52191e1cb839b05c20a52244c2b907b10be61aa8eba849f0ae41cc413d8022057c2bb4125833204f42c1824f05f2049438f84451d86191c4fd42f9827a160c5108199088a093c5708ae51f0504f60cc824f027a049438f8455088a3da48168b5d1ef104f609e82f91ca6413417c824f1ca611145728f7285f3093c26981990df61114570871f11ca3da42bf806b15ca3dba127c65503333dc41278719033241047d3424f9ee22a44269846503322884222824f0e3a3b0c50882af0e821d947f1424f9ee22a4457084d308ca1bec0cc85770b1200542448483088a093c7c0816301121964761424f9ee22a4457084d308ca1bec0cc85771442121c241813d078a2b940af86670b3a140400882f9049d06667b88a9109a6119400a8489090e2b8437d844511ca15dc2bf8f750e3a415c0b18199202617da7bac4d31ee22a4423286fb11ca15fc5708577002a1224241844520ae058c7c080890cb22d7c7ba505789a63dc45488ae10df623942bf806b15ca))) (q (ReplayFast.packedGroup 6 0x2345109077078a41e66639006a0ef02342be87790b122ad27f9c08d0056199c7f9903986c20f347de8a209ff315f40464ff3811a15f404687791b860ff42c38a2119b61d04158902b200e0f6c6e24fdd8a26123a7bac20900d53d8e67d89ea9b7322747294d2993a633ee5ae89f0811b02344f8802b0a17274c057cb5d13d5023601580af011a27344e486cd0a163b2c3a3450b815e00ac04689bb0cce142c4a489d1139a272436688a711ce218c11e83210fee1d1c6e785ad1bf6337e03c8c2b1a51142e015808d13a227344e486cd015e26ec3b990390cce1d1c3a485ad07b6142c30e83b7072e2f4c7fc450b9376373c18c86cd114e239c431819513161cbc3998dfb17d6280c34e8e5d02e2337c4fe408d815e02342858b5d13b633767728ab28a1723cc43788b313d2275c4e08edf134617e43078bab216242447048cfa811b00ac3339039015e02342858db919b93a9634b90709b732d7445d88fb13b627144a985f90d9a16ac2d683071bfe08a45b28a61155a311e21b87128a1727044a789d713d2142c4eb85f913d222cc43788f30c1e2d346ba87f70e8e34b43a58ab118be1b0c84783db188e259a285c8b310de23cc2d585ad0c1e35d484c408d811a142a66ecb5d0de72acc4ed450b8a162acc867450b93d22704459886f11e60c643078f74811b023428590cd06c20c6429b823d0d9a35bc43b88bb11f6271448e85ab0b5a32645568aa914061bcc4b589952156394a379c5f917d608a466e8b6500a229847ee844b08d9142e479886f116627a44eb89c1123217e42d585ad0c1e42c47048a19101e2bcc2858db8811b01140ca808d219d094e6b789c0811b17e42ae85a3011a2d3455688f1168102364eb89c11c1202320cac6f31d4a364a046c9d70bf227a4459886f11e6183c858808c815f00ac0ca89cd13921b343a381950056199c78d90391ec626741298949015e244c2bc8aed131502be1b68569008a07140a28143015e15e42bf80e484a7065401586671e3640e47b1899d1392273436682530af227244e6899d122616c44c585150d9a1d241ed88e710c618740788beb1bf60edc1cb88511036051c18980bb0159094e1b08579038a15a4022898b028a050c28a80b701d214a4428844508ce1d242478ff307b614441298e71083d3d8e4e489cd0d9a1d1c29b89d11392273436688a711ce218c2eb823d1ec6252483b891306ba0c8418380c320f215e44c550798d9a1d240cb835d060e2fac6fd8a3f0c5607e46f887cb0d3a17ca83bc9490aae14dc45388e70bae0db40e28045028a050c78280b701fe0c1c192839f0e9237ec37883db0c56107c26c82fd11f13d8e2bc89c9139a1b343a483db1ec618741b085b7076e43241cb905921960cca7b1c749032e0f6c1b085570a6e229c47385d7038a01140a1861d01fe37ec1db83970c563d8c26c88f8832b065483650718e5e276a836c9db16ba275a7b1c2fd038a01140a2841f07da3c8a0cac1951ec62acc4f44f638af23d8a749c22d1d253d8e863819513d223ec43b85f9207200ac78d8667155a2aa423384e71ec6254c83688fb1176175c29b8fe701d22c1411490a69ec727a43668f62a0db43142d8846920d93fce2b48ff2a0db20ec51c4ff386c207140228145091e036428185110e1201ac17690b69ec70d84501896b219229fa0cac57903293c5641b8268832b00ac0ca85f9169a1d1c696874b07b63c5486385f920e2431278ac6c3211e3f54623cc2d212640720cad0c71ade22cc43788f30bf2175c81c802b1e36199c588860f13be2d347048f150dbe1d14623894f1aea41dc0ca8b0586a22c1278ac5f90e9242c483c4c479ade22cc43788f30bf21b0c36f8745188e4314858906c988f22cc47985d70a6e423c3158185032a21147b18c471dfb0d5c48c4c478aae0d840e28045159e051407e8fd703fe3c544b38efd188e2a3c10c8ff29e2b29242568f149ec7065443788f3047a434c48c8f63022642c402180c51891434e2ab8361038a011456781451fae222c1a381ff12ce0864868c29103c5433e4eb89c9219b2d744ed503992f200ac81c50cb82b2038a864c2091e89431e4c88d6f132943164d18d6f134d430e1138a12a1832d8c4aa4ea398ea3a8c50950bf8426077c84b50bd85c20e5a140c281072935de0088d76a177397c1f684249907320c38950b98026038a85bc361041209a285ac31d0a5142ce5018958a1631a8c30b82a50e6142be72f907ca15b08a46ff4b218a5614940648b2091030a246f590a3110142ae1df8fbca1531a8c69950a7832e18aa130c1811eee09841964e8d802e3a32852c95f16c6251a851c1fd050e0afa850cdff12f1427e1b681c508514276257889ca13702040428037007609a41b0807ea1331fdc79d4c69a0b231a400650978342129c34050959b3201aa0d0c1a100d5424e0b09059151e0e742e4828f0019424636f846b0c79423e257905ca11b30244af508b886e421e19c87129ab314942ed84bf210e3562844c00d19fd421e36f908589ba18f26acca210a4e17742ed82971ab1420e2ee85db108a2864407850b089a130430a5081901e142a83fcda920fb0e5c1ca815920f902362d585ad143233dc399880f011941f6144806aa0f700d40198640a0f317e46688e0914ea1d140cb8dff0c7a00cc2739077a0da18aa83ac6e116ed) (q (ReplayFast.packedGroup 6 0x14ac4b0861b1b9e1d246508c5e8eeb370c81c8778859300ac333808d001227344e486cd0afa26ec4bb810b10c6160c2c38a2113162a0414b86b105fe428c09290a7133a423c410902d0c390026046802b0cce00244f382c91ff22764366897f14420ac415b873b0e7e1d241ed8fe107321dd256bc767110320043ef42c98012279c440808d0056199c164858714422a0417f89e10d0e27642fc861713c227643668bb6910302344138880954b17e452888390c292206004812513b2279c366808d0056199c16488810ee924264d287e18a2a3142164c00912fd036e3e984ee801300ac333808d1fe6036c00482c8874714243f0881280131a1411e8583144215f414b86b116be3b4c1fe8aa50746242400489891216225c46b8853131e040c1ae895916161eb453d8d0d0c362bfc50d4aa587fa253c4658947129a250412d8b1b0f2a1c145568d2d1a9e373c3b38d490fa60f5a1d1c3fd16fe2642164cdf307fa00ac5af80db1fe6023433385830b0e28842be82c913ae27545e4897885930ff416483a3105e00244c4889711ae263c4ac868706122c2c5ce8a7b0e061eb42188d0d097e2b5a164c3fd1ace2a94484810316fe002653a8c7320f62ab45548f03122e1a1c5858a4717fa353c6628da308960b240044b7f91e621bc459891913be0d745bf8746921325f453a907b155a24244b78f0386ba031c573886119aa33243fe8436954b253c4a68b350e8207943bc82ff154937ce06d8ff3011a00ac333823d1be63b4e4a5891506ba219c45588eb0b0628842be898d052e26f40638ae710c214ac66a8c75089a1e445798043036a04621d1c8f31166253c48c899112ce0d7406383090e26320c1928519074620e42954df38bf2036c7f9808d0056199c2c18587144215f414b8ed314ea41ec8328a8105fe3c0c3668aad18e637cc416874709ce20bc848899b121a256c2d680c706ba2a346508ccca1232bb42d38910905b0a24508882ca0cb15f42c18779028a25f448486cd105e25bc576897089e723a428984f30cf53b4e0468a21052e15f42c385830bf2049406d8ff30056199c29b908f1da62a0417f8f030d9a20b43a38aa90d9a31cc55685f920f629d4273882f212207b485986cd1406257c1149064a1232ab427386cd18e62aa42fc907b14ea294430c8699085a11b43fe88030fe6113c6628781044a1d240cb878c905f280c49e482d85fe428c1448103205a0afc416882f03ca0d747014f03929e26446628f02a0ef24f41ae8906a05b0a246f54f0391e622cc4a7891913220d740638ae70e22320c29581e510720afc57f828912cd3b4e7f9808d0b0615f43bc814512fa1b3406d8741163a0e7c5018f02828b161c6b3874081b70234015866720ee0db406d89d913ce1b340a289e11da6353c50183db12d20ef47fbca210e760bfc2104ed381b6279c0a289e113b200ac333808d20ee0db42c38a2115020bfc343804514a2079415f82691ab30b7c0f0823a828b023406d89d9028a15f47698ab313cd22061de8a2105fe41844404145811a209c01580db13b2199c0469077024a423c4f386cd0b0e288454082ff11021dd206dc02b0cce023483b8ff301b6252c0a289d507fa275c1b68bc914421cfc39d82ff205a10825e4c58714422a0417f8b35176f0794552c2bf04ea291a0a2c57d137a275c08581450aba2a920a2c57d137a275c0858145154b267c43385831442263414b90a6828b0514413c589140d05160228125211e0db42c185871442263454082ff2146209c07e8141028602dc05881bd0a4e2a3c386871101323fdc0f283511905036e0a280db0d9a17e40158667011a41dc2be836d008a2edc552856514ea31cc5548aad1be608645e48687137e2684658909117c311a451e4aa5828a036c0158667011a15f40228aa4976f15f4022855d154b2f8436685f9047a161c510829718e641ec5548aa50a06144c38485db09b20b0c5db4be1937e1a1c849414581b600ac333808d20ee15f40228ff31ab215942ae81450d9a2aa410c8a750bf22f825e4c6cd179229425f0c36d0216288414b86b105fe428c1348837142243345f090a7213143364468deb2197280c4ad50a78b4e32c458a85dd02da0b3284cc8831336251c6f5851518a2257a6acc0db0056199c04690770afa0db40228ff30b0e288435882ff15522a9410c88e90a2609a427988370cfd2fee0b0808481b700ac333808d1fe641dc06d89df129e2fec2c1899097f722cc43788f30bf22ff41a88b7e828b161c54040db8afa2fec06d855d1dbe1d1a06dcbfb0afa27042fc836d008a35643578a07038205140a180db02ea03a44c88b4d0c7a32c423389a3091e2a3c2894d59824a17e42c38a2105fe37fc31e821908ce09a4247883711d2144c279867e97f715f44e0886f11e617e45fd85650aba264476f8ef51ab12fee37086df0d8615f44e0836d008a22cc4798583144226443588cab024a2fec0748cb11346423c07e801897f705040a180b7035e14ac2ee85e1089a16b45fd507792f2426401586671fe641dc4be8045011a25ec34390a6a13325e483b897d21321a1c4bd50a78b06432c44988d3109e25bc4bd8b35214e424a865c947129a424c2ae90c99632250a855c7110a4d429e12d855d193a25c284cc02b0ad2199c02290938d9a1c0c2818aa58bf21b345a68aa4a0ef) (ReplayFast.packedGroup 6 0x337e3bd875f16ae419260bc0ad10ea095c3bb4bb58c02305a53cc9a313be424c49a47778332394a12bc5851ca632fc64d82ad0cf9066639786850c5e083c3ad40bd895a2272056c009015a15e47748009017a02b4333819904ae1c742bc8af514f23dbc37788b5037e3d1417f877694f30ba41fa88b59bce0264008800f1d1200344448821061e1dfe28a8c4084af1bb47b74199801202f43af819915ea0b241f98c8a833302b47b7857b1f8d02b6004819913b6274466f819912d627a4333823d0012095c361830f0a42276c4e885f9138a23ec45d8877169a32646ff863d0e3a269c2358469147a08a405683df16ce2c141ab895313f22472056c9d111f622ec0568a190d361fc42278e0684af06644ed80bd00121d7c2c082571e4a260212bc9d10bf227a47e38f0d13c61b143368a370e06126423385030a01066605e866700121c740cc8f6f1f1a095c3ac86ed0dde2bd412c8c8b030a1ccc3978b63073e0e9c1d48a790efe26744c58949162a415c05b825f0825095e0cc82571edd06667b7800921363f043778c8b030a1d6436180bd0cce2bd411e8733073e06640a48fbf11822ed20ccc361033210823bfc6c30bf237fc34b88b50d4241ec31e88f315e611ac3bf4bb592c2223c4b388cf12be24045528a9f0e0a1c0c15282f30a0a2ed27e0c009213602f43af8af507e63f0286acb571e01426e2c08f6f0dda3f1e25688b89f830fd46454be188d62f8205ecfc1001202f43b489809f83002405e876915e91fd65c78143833a069c0a140bd817a199c11e87f516be3c347e089e913b627444b589e3132a1b145528ec5163619b433787030e0a136c3b38277110322041794fc19ede1fd600487510fe93d5634d8617053e1c126ddc0c71b753c260b885268feb02f400487f51dd3276c4e88cdf8bf21c7486c4a4b81ee2c12511c3611e111fd605e825784ae199a130cef50cb509664b08b5d12cd095e399839f145216841308fc08293275c4608962817b15e405e8b5f029227a44ed89e30d8a27144f189d113d23c342908a230cda1c0c64c84db0482292c3b3419984be0caa0a4cf6f017b15e43fa866700121dec0cc89db13a217e438e8b4d12d627a4290823d1ca6160414b851304ae1b0c37788dd030a02b64d389c513a217e431e846908d632646ff88fb117621dc1878beb045228f451c8cdf143214740a487c50fe202b422780bd03ee3ba212bce5305fe0a5c2c08f25134e27144b589db117621dc44e84af090209640c28f550d0a0af415882bb154a40144a9835104ae107c0d781bd0bc2247457f8c2a84af0a5c47d88bb10ee0db412b891d1f8e426c05088789eab06140438e53113a15d425782970b0225ac47d88bb10ee32ac33e8879013a02847aa895306a2426c48e807d81f601f284dc30f01e22bfc1a28d651856089c2ed881b0b4a40d62a2851b1471096672982ff1e4a237478b828305d60af412c90349e4b0fcc1fa88dc8333002433387f50ef63c940cc4f8d93ae2d744e44e1785fe107a0ccc71d0ea20662645c011001a003c7c641998332394c2c0889d095e2d5c399839f05fe021c851867d010202747aa8fc08333394c44e84af0902322c5ab8198991716042898e5305fe1ccc1cf909b0d0a0ac415d9005191640d417582599726096470b509b913a12bc7db867d1e2e0274006909b21153c963bd83f307ea103c2058011001a026402e800f104200dc00c85f91e4a3ab25a0c04516811fd63fa90d51e1a2d7c86b872f21b325ac4ca8b2d134d435e38e80088feb43543338b5f219e1484786823d1ca6288c14b872f13d227444b589e30d8a19bc382879504f20bcc3fa8240a1ab002425686ed21aa135c45c50d5895a0024376867aa1a726544d38aed12a543367c3897ea1870fe482c808098330fc460c50b38572354a82bc42508420d8c5e9857702fa415a7cbc39f1f2e422a853c9db12d6278c85389389f2f10947cb8420a14f269c849c601117942468488f1d212542662648576a12725648288c32a1233f84499870f1455090e12183551251422e46683a51bcd41967808ff98cfa02743174db9895a36e27f9cb2b13253f864c789a1165a259245ec35504460c3c45e4b0996121d7a7b4c51b0a3a430a781c00f00222082769c5731ed137ce320833d0e25343658e8971165625ba61dcc3b00222ca2645c8dd1bce1cdc4664447801e111a62fc3f7185a020a60cc3f707f201fa5e4c0651ca50b261fa85cd0ebd023607e8038805715bc2474009801200ac4ee808d0cce08f41648c8b13d6279436289d30d0e22fc43d8b35154a3c643828a1708960a7c17981cf0fb21f6c50987c7198a07da164c08d104e0b22552c6d11bfe0b0c38242c9811a160c164482d95fe2bca164c82d059200ac00489ef011a199c4f589dd0b0e2884540829705fe428c5bf896d1e5a2a925dbc6d10dfe30644fe4aa592aa265c66289d3117e21ec47f8ca1154a1a645db81ed0c262c825dbc9550612265c4e985f919052dfe144902d142220ca416c2c90056023481c86668eeb030441c42c993060026046802b0012239c45389cd139215f44dd82c916be272c2f18a1717fa353c6e785ad059e1e34401908a859300240158667011a273c2be89bb1392273436682c90eea25dc489894906ba229c47388630b06161c510898b15020a5c35880c7105a)))) (q (q (ReplayFast.packedGroup 6 0x274a681c71500552ca66ca8c8f0056340c3b883650af63d1473880651f320cac159842108523c2c0e281bf01c63c8c00a8b289b2b323c0158d950e2a00ac67089769b9335bc4c14d9580561c540158c8f19c2340a61dcc3b12d9340e60a898299c31dc41b2857b1e8a39c41958203055a0aec1598a110cfa1a042108429203a0ba425681bf0019337e72089e2991f323c015871519bb27a466e89f0993b00347814c8f991e00ac64e871513a53276647802b0e2a02ba647cb4f1877406c4b34b4f969e2d9e7658c08969f1d0c6b78edf18112b5e0ee803a944f0f844ac487585660ae42124751991e0b22094c34d12a100ae5138663005604a47d443599de22762095c20b057d04a6513802b0012433456b802b13da289c43a8969001204a45a789370e3a04ac5eb8cdf0c5e25440f2834d14b104ae4b489ed0dda1bbc7c183f5126e04ac4788a5d1d1a37642408b09037a37241b18751084d04ae7298c9b03ca0ae4159820f12a229641a58359083e06f448d412995ae289c43a802b001228a412b8b4f21ae2d9c61d8f8315ba0fd4164876911e21684746818302fa05e4240841f035a2c24094812b091d30ee12b8a2907e61d7c3b488f10b423a340c1818109022c2471e8c179b9227b25b3c4ad14f23b3a5a7c663144f00ac4ec89cf0bf225a40048a27169e160c38e8993165a26925a7c9ed139e2c444f0477581921dd2513c009144e0dfc56bc02b12fd28ce1f983f51f05289e01589cf13ce2d744f640cb94421cec056c20f0c5d00ae00480ad005615f406586631f0e25f44bc89251de225ea133cb1d0e25032e333802b015a002406582670e3a1d942c1823d14423b0c1e79039052e1b0c5138b4f16be28cc5b3894c946728cc336866f0e0a1c0c25d84db04f22b5c1794b678046272c4ea88ef115e263c4d08c9d14a128ce77a8c51129d12664be8b3512ed032e333802b015a0024065849904cd1cf64ce89a30f2a148e4cf86c5134512663b283611cd5099e0568a21052e160c01580090e3a3b0c133802316be2584447896312ce233c4af895912ca256c777868708961b145f58aa5142e299c6708a3d0b52150a065c02b0cce02b400485831442161c2c480cb0d0a1cfc39d82bb056e1c743af8ec307b62c74513873d05920fcc61d84d90a460d2c2148b93008a09a411d801302c615dc24c8351129a252c5da894e8a47008c5af8a3318a210c45b38ca1198a2cac291899d11b6226c41c832696cf263444b88d716ce261239ecec316be28cc011873c819702b400480cb0eca2b4a39ec97d12ee224c469896f0e7a25ea519c9411656250a39ec73d12e1289e0118961111e259c467895912ca24f44ad873d993a2cd2254c089002a12a40b18576805702b4015866700121aa443a862f0df6226433e8a210572289a015c0ad005621d460b8a20805702b42be80ad00120dfc004802b015a032c3a88dc284cf0c3c133402b815a0024015837f8eca31620ccc9490bf2252a015c009015a160c01580cb801202b42c18b1d0e3a032c0cc426792de25dc4bc877f12e106664b0896312b21dfc4ad40cb92ee25e44b7893f12e217e43f0402b8e3a370c0048a210b0e162439d873d0412049465580cb0112144c6ef88a101020cc419580d104ce00aa065c2091e2e02f40068ec8815b28cc1bf8ef3019602b4519887503323d1267fc4fd09f2110c0424c8f8112021c37c4ad181123cba519c009019602b41bf8a7910ea2b443778a3311ba2f5c3178e850ea21d647a290b3130128ce0048ad10dde1b0c06580ad06fe29e42bc88750e3a1d443ac8bd71e8a18bc14b82b3041e30e458e8a330e663e5c7df8c730e5e1a743998c3912f23e246474cdf8c5e083c7a24ad1819602b443a8ad117af15fc65f4ad18c5e19f41568f4494f31bb405e8f448eef1bb45eb428d8dde01fa065cad1051a1b0c056837f0196435c779860d20921ccc397802309860aa466f8a79075231cc57187990bea27547f0860308a1032e1468ad106fe1b0c05688750eee276c49c80cb13c5323e55d888f1246256465a8b2b1ba2340a584c56f1cc92b460568663051a002437786ed0d862b4443b88bb11f6276c4b588dd1272061465a871d0ea21d644d38b09061e0d541118a2b1b2a190c1ee846b16c92b460568663051a002437786ed0d8621d438e87510eb233fc5ab862f013a3a145088681094e323c103820f010201ac0ae80d5016a060c07d8ad106f60cb2746ca5d18c533fe6f380990022003c744800d0fde33fc403802d003235043978d1f196a1a741878355160e340e6ca8798991f3e2c7cb87329467256c519894298c712bc6478e8c982f082c64d428d815a0a3460b86631de5305e056887504ae0a341bf893906aa276c111896b061e271447d88bb10ee265486b8a2b134e0f7c1ee8515068a03d438986030c0a1e0440d8d030a810dfe33180ac851b02b460b8663051a337c86b87331a8241243978c63074e008c261906906fe29e457189d511de22bc49989a11fc234143cc4a7994f2275a631c24319be1cbc834830f2122318c57189d499bf419c4b189670d8a2592146c009015a198c86b8f8d10ea337c39787330d0a0e7c33d867d1ff218bc25384af05060a3404388991dd201ac04180d5065a02d41b1810699bf02b4004887519bd3e362568b570cf53ba67db8fef0105) (q (ReplayFast.packedGroup 6 0x3fda17ac09505e939e61f68ff4846b004411a473f8e7e39e2726c0691c99202e18c880a844b181411240cb81963b3a7f0c3ed2079392603490308f0714643c14c5f8dde317a689c2ff216d340e3198d02942b135c724476786b6344a272c76f142912ee25d84e48957022c25544c789761d9a21fc43f098d016615e80589fbb286c57989fd044a284a462c36d11893f5628a8ae70bb617842d481b69f83186c2284f998d5218a2791c14d12fd089636882250c7d127636789fc887710ec2a085a509392ece3a3863516551b6636c82291df105360a6857d0e322eca77bcd8f20f12ece77b8715029a2ecc6c78f229e631f844b84f2392ae3c3c7834ef78e2a05345d98d8f13053bae5af87129a1b03c46584c8f9dea268c48c8edf16612ece647814d0eda1c545d94c8f829a15f40a682150b0e162464786b31585323e0a68715191e3c0c7914c8f8e2a053410a8d0d1dd6288482082b70576161c540836f1fee323c1354d0d96be1c6468649fb93f626f25e8cbd11309053638c814c9767255c4c183e11e6122166d3820d04e609bc17e823a829b08547cc8bb306ca053438a8fcb0e2a22144cf89a313521b348654885910a3bdc4428fc11f7626f27e0cfc111093e5e38a899715df2bbc4c24af18a3a2bc26d3c2071b4d30a66148ef792c6257c5f88966985314547e08ee318513a3631c834895df3e5c4ac4885842a2bbc7cc8bb306ca1c544ee896d194e265c4f58fdf1dee247c74687330e5e0e7c342832d0656189c068820f040e117c4424ef7861e23fc45f887b0e262c546a386030c0a02ec5094bb39f32085477b8c65176625ac4d38953123a0d3c0788715111627c25d9c21518ca2c747ea821518ca1dc438a8bb312c624f4483834f01e2159c395836f12463f1e1118e0a97672ecc39285671af12ece10a8c651f2a2c747ee8fc707c22ecc63d89149fbb31946704fc79f8e2462031c36f00c53e567ca89969fab26144ad8943121a0e947154fc787c22eca7cac941144e38144854ef79dee25ac4e289a70e2a3e5277bc7151dee257c4ad8fbb12d93bde77b87151f8e26f47dd89dc9f8f1c548608fc19f7631ec4e04fbb8b4e3f5458b4c4f8ada313a7cbcac5131115ae2b58f969f33255c38a8f989f6b15ac1b5872a9f53255c7ccc983198e280a7cbc3730e553e463ae8f5d813a1a02720ce4112f53c06571897a95df1c645778dc993b627442fc90d895df3c047ae8aef1b9131963b8856b18c92bbe3b882150ace1c5439589dd06ca0dbc5774f019eba37243b882150ace1cac1b2836f0e2a3c026e4cdc912ed3e2e2f78f8b092d37266e489789f1b3bd46b78ca69b9325f438a8dc89f17125421e83909ebb1c547ae4f8996c6255a129c9c5137626f412989c69ebb433c38c8f5d19b93d9671e87469ebb30ec5a7cb4f0a153d46863898a9e7f0f6c54e40e3816205d40714f298e2228d419649fb93f6271a6ccc3cb1b31085610a85830055091e4bb89250446091a608c9490d0e2532015c02b0e2a3042785c5871442336c15d8740982300ac32f8c109d9f2b542c38cda982308542be8c10991f10a4785819d00f53046647802b0cca3b3c10a802b1e523cfc6088d8f17b93ca679489d69e7f25844a48f2f8dee274a608cc1112aa24ec64b89e4982330440538fff192e248a794cecf12ce27344a78ef50bf23142767c02b042a3b3c781857d1e471c645ee4f038eda0d947354efb931e268465889be9d9f00ac10a8c8f1b86363c3b58bdd92ae25d44c18971198e0f845ee4c7793aa2b8c4ed42158056197c867802b0cbe0852392c93d18ee255210ac7250056199410a85790e2a3bea10ac02b0e2a08526a9c26112cd2f260068820842b00ac3328bc900561c9476787711e8a019410a8ad915c2049400a8577056e354a780cc3b15de274c49d895511630d344584ecf9e023cfc61d8ecf13053c0680089ea842b00ac10a86650e4a00ac775c7191ea13b3e6b79018842b00ac33282149ccb0b9411d4e3d93d21b344f84ddf939a1b344e94da581123e426a9c2bd1aa53656869891c8be3135c3604215842a0d2c39285f09aa73d946a981628be32bbc2f8895499c32bb448f45f195de27c44b689d3116224ea157c9d11f3a294210ac72500563bec7a285f10ee20abc10a883705760acc15c867d1f6a108427c82e91eb917c64c190011f7635bc4bb42af8afe3d1401587710e3233841578f6b20c20adc15e8420855f00ac3b8857b1e8a159c80e8d95095a12042f882af056e0af421442af8ee20abc17d8f01084d17c60e285f11cc90abe3b88f5d15ba08d433e81bf055e10a26cac577117205746ca82b7057a108417484029b2b19643408f0b055e4152670c28703c608e416c82e705ca287c2104bc99df61c96015865f0056199401587150e492ca601e80851fb91c96594802b19c21adc0928bc90af227e42c08e531b2a0d94738872506560acc2108429033a072230ec61d13a536564c1897707fa26046b78d449a070ff436289e499c300ac670812508ba1b0415d87291b493386647802b0ac615e44fc8535008e160472980d70e5233841958da5055e13cc8308681091e12b42404ce18576080c830901c99bf003c7944b298056197c5948c8f8e3200aa594c02b191e2ca44ca89a70e2a14544b58cdf005633844c04b299b2a340c61d8b291dd6) (ReplayFast.packedGroup 6 0xff43a64fa18c8e0e6c03480651c3240fa773c72300560f0c8668ee69ccf034407d80b486d71c541b547e1871e3fcc03f438f804e003c789901886d740f4391802b0ec20dac148838f20be078c3f0823905ca0b9c5df47e180b23b9a3aec7e113190e3e391802b0ec240f41b5838f03fe080c2f890be871f0a4400983c31b8a399c1cd8159140e179c58790be86d71c8c015876121a60e3c7d0832b06620dac071839b072e0a2414784010eba022404086fd01aa4186514806a9f4336a41df84a70eba40740b085f10aee212432c438f8e4600ac1c782131c320aec15c8b0f07290e3e391802b06d208243ae901d0be2425c1c788490ba619640d284a71b510e3e0b090590aee0e3c25390948ebb17c425790610eba3e8447250d38786370c86990d78e4e0caa869d0cd04260aec5878e6ea19b0824510503d8e2a40f2865c06700ca1af2863c20721a142ce6d4806b02b2191a81ed03d130642cc4ba50b79de2240a859c5a7198540f63b087230056424483f83db207a2f1c4e3509b86d641aa848c6ab094e1d7432c8fa1093e15dc0b088a8a0f319841b48e46a0d736a46d9832d041e036403541a18d5606827c6c62f024a18a23b0c76112e12b6e2ba83988ec31d844bc481f94a611ba3b0c72300563e34835876112de260438a860d13062b6c5c847618ec241e44f5881f07f941e63b0881f1a0541ae4ba8b170e2a260a40fc6a90ec2207a833cd8105294196234906a80831e3c579804103de092a82bc0f51c1541263428689137e009c3bb8c5f1aed38b60ac839c95ab077411d47618ec238b456a503d9306331c58b501b836a177258fc665008a15b458f4c5f87f240625e4cbc920323274013cc5f02c2009a80cc15f20423fca5e4c3f71e260fe40088bc89fe7021c2e690c31fb312bc09e4c5f8dde0a3c62f84af0d053f3e2fc863d193211a42274fbb94ba17c27cbc46709193e3649f897112de25dc7a889789ecb1d2c3a383db0d8630b27a8c515185317e45a34b4f8ace197c395414d829a16ec2d18f9518122d3a60ad0c51339301607b8fd8969f329c4e98add8bf2196a3f0cf51132d1c960cf8771029a16ec2b38f2f0e49067e0cf895689ef30544bb419f829a16ec3f0402b833e00ac4f789691ffa3022015c4f7033e26944b48add1f0e27645a789e713da264c60285a300562e42602c8b711ee21cc30286030a2a150c5eec0f51426351a5a7c993165a25a256ec9d9061e273c2fc8ff289ef067c4bf42d984e609bc16c823a833f13945ee8f8d20923f3c1b2819f131a267c4ed8b150e6602dc1cf832c833f2f747c69049029a168c38a8f6509ca2f747c68fcf0e2a18042fc84f712b6257c0cf896089ef1c540a68c05178618045a784f713421cbc342867d013a349227bcf97029a30141b2819f138e26fc32f8c29161a39c4195820f1f4d067e0a68c0517860d9432f8da71f7627947238add09ee2c342e98e710356067c20f4fcf9286251c38a895519ce2c5a7c6c14d0b463e3438a8f959f9e27727c6c7151f1a40f44ad4f8d8e2a05342d18f8d165a3e5a7c6cc0913513c0e7cf8d8f1e053cc64d18ef795c6269a133c51504cd2f7638a8bdc9a4728f450b47e18b4630244c144e589ca018c4ec89690fc216ec4f78c7b13cd24263ca8b1b09351f86031896913b2139448485f90c02273c4f087e11a462f0c80d86a91f41348e4e783191f0e305a484c06312111f864bf806389ca168c77b85bb00c61f8482b89628fc316ec3f08d231e622772691cd231e631dc42b386f71e5f0dbc332872a9a4717e43b889d30ace197c80c47e18b4616ec808898280c71f842728ef70b76168c82b8ef70afa018a1bac3750e55018e18484e51dee16ec18c8f311f2a018c59589a680c70c642dd8f311f2a1dc47c680631a462af432f8f2e9a47199469140638ee231940318d23874a0c2418c86f71a453e361848f8d0e2541560238de29f2b265c4c28f511e5619846328f94a033079c3954ef789ca406477b9055209225e282acef712c62d8c4ed4ef78b461c5477b904920aa415e80a896ca0ab1c542d18b631ecb3d944f84f898d523e6404e867c9def1c543008f8913063bdc4bd50499f3e363c5af4f899f12260280cd0190fc326344cf87e112c5406627285a30e2a40644d48ab31345406638a9019207b259c4af8bf112d940663f0871506323cac5f283191f29403e598891e9f5f00340088fae9e633cc44b74be58ada01143328c2f0ba606a40cf8be49f5f003c4444f23965a25c2268c4d10a2513960a6802b13b2403c791901913ce25a42fc89cf0c0213944f689e1207a31ec4f741539f5e054c65f503d92d240f40e287690afe3d1465f8777146621d4314503d874a0c244c98e2b123540e617f820b118940c622f806a963f125458f8496a01f05344b489d900560c6480c85f90c02273c4f08f2320363e1c7cc900f014d406e5b189ec9fab284c3de87f11faa12fc2285019829a24264c9890912d13ffe6218f0714363fe606485269e0f1a6c0fa8a508f2f1b743cb41cb808a072a5e3c7431e0d000e2eb80028e7f1cfc5e34783861a1e0a7fbc59115013ade1a180f701ea3ada683cc5d1a0d076627581d8817f335405f48659a7221927fac7171db53e2e0088f7e98d3058463441cb8aca072a5d7cd39175d2ca601b8b288bdb17b47c54fef80b2))) (q (ReplayFast.packedGroup 6 0x1dc42b38f2f020a2f6c1db83651fc23a145a78429065a38640e280e3073504161b580e70ee215f42b38f2f020a0fbc1f68369046a16e428785f71e8a07141578685161e3c32157c2af17790da61f683ef07b61dc42b38f2f169e0d2c1b485b916f2422475d809886d30fb41f784090a1e3f64008800f001a3d5a082c36b01ce1dc42b38f2f0e7e0da408285b90b7a08d42f486bd0e5239e42bd8e5e8d7b1dc42b38f2f18ca41522f4c5110bd2397c81e8c0d00d515ae16b8394820b039c1b587710ace3cbc39f83690ad61adc2ce90590af6397c6cf839502be056441b806b1fc640bc80e8105046917ae7f5891c8ad70dac24480e6855f1d741578f5f182a2bb47f542af855e276a244c57b215d0da61b580e70ace1dc4797857b1cbe367c1ca8159113201ac64f8d2481cf039c1b48489104e0dac7fa85eb0ad615ec6d486c100ca40b481f448986d2039c244904d07860dca244c36901ce0dac2b3865f0afa122454886bd0a22117c24b88a9008d1af66d48e7b0d792a463148627040e083c22f90b291530dac2bd909a89ef18043374489a12241fa1b4c0e706d60da44c1907909ed0da62b3866506d21cac3b5898081cf122407383db06d6260c81585eb97ae15ae5878f4489130dac2be8373a076260a139c72f13e10416287847115223c42073c10506d615f40738d9502f713dc4c1410581ce0dac2be8105130213dc7af410586d6199402285ed0ad5039e1b585670cbe05ec073804706ea041404585ef1bc50416073817b06d615f432f82730472041403f85b920b21222139c36b0afa09ca073c17b06d6197c1b98087020e17ac0b080b501ce2fc22f5c087011617ac041822d040237022f5c4571f3e3d121b9c36b02f615f432f8273020a01fc2dc905903760f6410090cb06e618b45fc845f204a01aa1eccb9503750dce86583d88377280422b8084820b15f42de815f20b204140d681bb1b0509ce13985eb00fd09ce2de8f5082f70dac2be865f02f622a41b9816104e50dce55f828b072a0e741b9815907b218a255fcf3718d522a632f857d060608e403f85b920b212242be909100fe41f42dc84ad1f96016482c88a88bd712b42bf90191e8912262448e2d157e115c22f86250bd6021255fcabf0c5938b63148abf91320e52244cabf0c5a189c8658488957f115c22f808506e618a42f5d0250d790dce44c8e2d09110c0e0af82739b023d120bdc65f06d6159c022856b06e61dac1398087171e17ac82c810902f509ce181823b04022fe455f8272a09b0e5c1ca815902c238642f3503f857640fa0f3c1e712a941064b0896312da259c6b7896aa07b0bec85d5019851232fc3404ff58ed605127f7cf9f0c4e132c0354c15982a267a715c3071c553fae48a89191ade244a7ecd0910afe3d1465f8289161e2b942ba90429f9712bc7a2805915c913de27b89789f3f18b415d86269ea33d440af9059204202027a8c08701123f62773c9eb0d2e274a5dec94b12aa254c5de89489ceb21ac45788ef1439393e43188a711ce28726f5c045118a09c441b81dd1c9e0e526c7ca9f13a533864a9830712a638a448e4c11847609c2606c15917e342f41cd4be5818e046240bc517102e14aa58fc23f0f9d2c0624a8493099a144a56dcb010aed05fe608894e81cf05fc0734827930625e44928b8112f5122e2c48a210d661e8a1b5c71906d50f6615e83d8828b209c0a2436f95b62b921b5c71509162c7c4ce89a9133e0dac391802b218a1db46c79041077a26842c38a21056e2e04494836f1cea2af421483ef17252c7e245836b0e4600ac7cf89a713462c7c57189a0963f42444d48ee7215d27ee4e489d51622276a245c7150915154658a875c891715441b5848b1e061d741b28723203200aa452c9d31bbe2c5a245c7150aa22c7c2458f0d0e5e3f2a245cb1f06d61c8c015876d20820ef42c48a21056e122c4fd836f1fde10a41f78abd0391122e1b5872300562c7c245903d1319122e1b587230056410451082b7163e1454452895509160dc4573891e89171db48208a21056e0ef41588deb0576108421483ef07da04245c98e910ada2af4395817b1fea122c50048a597ca0dbc452873e97cb1db41de88a508412c7e38a855106d6363c129875d1f962f944aa8f5f163e33825f2c51517ca252c4e483071b792f965f889cd1ea2253a58fcbe511e22c7a2a8c71506d630341b2872300560edc1968bdb041e2f647f5904d0aa22632826c36b0e4600ac606836520330edc5a2832c9fd742440c0806a981b1c546064fa1931a26447f5898e98ef31dc4eb4c0d981a0dac391802b20323e8481ec1030aa3263c4cb90510aa140664de89d713ba2c644ea4fa186d63e7c6068fa1128e0be44df4fa1a09a33761fe8b16981b1c54606836b0e4600ac8488e5f19ba27745e383db20f933761b587230056424472f907d19ba0f6c773895512760c1c1a68a2a9dcf0f6c5e34cdd99ba19845c84cdd86d63e7c66e436b86d625c275ac38f1fe63a225adcb5b06811d8678089808e4f0c4c3c2436b86d640f475a87270e4600ac3b083c30026162451082030bcd22961ed88a48e4f0dac81e87271d6922962d390188e4f1c8c015876107860dac39381611bd6191c6bf82ad21ae1d02393c72300561d841e1836b207a3b9c4b78fa102b2179c10982bb0e821c9c5a288a4a033) (q (ReplayFast.packedGroup 6 0x23263ec8fbf118224f44ad890720ee38323ecc9a7123a254c1ae8e0c881b003c206477b8e2a093c599871b045a394c14b8583169e0e3c62f82891a2223247c188dd1aee02640088e8906ba0c1c3f7802d0032201c07887f7145a382c6b283db13e6088c3bd8e1118561b0c3ec8d2684d72ccc116824f0e36160c2c08e530e2a159429a8257042a362c458871d04d522c604484ad154d09ae10a80b70a26378c246804508ce1204257889d0d8622c458e8fcb0c7a2aac0cc896113a20e9471c4257849e2d3c1c78c5f191108b6127871b0b02394c0458087004e1bbc289821504ae3b4c11680150e3a227408384810aea3034246422d849e022c04380271da6085414186ef0e2a2afc07080830aa63edc24082bb056e3634813822d07e60ddc1354ed3842a159429a848d01a62afc38e84809d2f42844bb4e95937625846c3c913133a38446a34c9b89021232599c24f0b9617346c38e530b0215c42898c9b1d2a27e474b8b79001e003401e871b16653a5e456824e9937394c2c28257197e326c3778f5c9d2b160c6c3824f115a37062e685cb1fa522b637788ac966717342e5824f0e2a36346ca805d001e2ccc689807e9b2b020c141905297730f7c7084b1f80ce019445c86c1095e3f323adc9db12961cdc4b1461f86a20d5c482435996ba2f22127c5790e2a093c4f089e70b061d6a127cb1f049e0d6430f871b042a3e7c729461f849e160c30f8f0d0e36160438e872f13c63b347f18f7b03ca4012594cb111399187e30f8b1f88c211142c18f728c3f0d6430f8e53049e280410a8f9e940319547cf461f849e1c542c1861f1d2d098e1b68bb882c7019c251808102c5093e1ac824f04c63dc4692830588c2394c2c0820f077e2c7c6b48ed51ec23704008852f16510996103862e84c7093c7be826308aa11742c18f0d1ca614cc65c8f6102c2079410186171041098e12789f90b061adc7298581163e098c50081611b29098e1df8d69050a080c0078395057e36cc7b083f1060a098c2978265013528061278e53077e35a458f858314021036008840c9ad30fdc140424f8e2a160c1278b41968227823adcae313d9093e3ad8461049e14d405b8e951da61a146b48351060e3de2644c0111651093e1ac875b1a4a11842c18e530e2a322476a8ed30d0a2abc317866311320ae412783949913154c2b2801319113b56045846114023e7c10282851da93b4e3ad872f1d2b34942c18e5308c2278c4f489db0c021b146c08d83960e24e26c0c6631f3d349623086551a491d6e38a875b1b052d064f68ae313cd2c7e1fc815f1b011d6e2c18b390c3f187c38d85831e1a14843978f0d13c627a443b88fb117627144e88953123a276c36283511bfe1c0c58582290a0a141c82d842d089e1fc43fd8e95143211b428e80b901dd187e38d85830aca1d6c30f477b8ebe0e541dc877a8eb7160c7b7461f93d2276c4f186c51e1a187c28187028c3f2d7c786861f13b62d0482d43598e2a2c7c230875b13c2279c7298f9f0cc619541ac89368eb72c7c23085c71ca6160c3ad8ed3041e3e7c31786630caa1a1439790a69da715cc2c08e53197236541df8bf10a5e3b4a3adce530b062c7c6c385c708c23e7c33186550eb6429a769c5cd0b962de40078b289b0f361c1f88ed29b0f17342e58d8700fd3f8e4d389db1272424c4b54f8f93d2253c1d289669f0b42dc48a4d83939e360c4f041b3836630aa6c1c5831b05138e27184c6963f17342e58583163e2de47c74b39888a3dca58fc5831e1a2c7c2228f84963f160c1608b391e1a394c14b85a313f21c6c39790711fca278c76689e910ee271448e8ec50d8a285c2ee8fe10e0a06d458f4b398b06172c2e685c71fc62ce40064fe38b0617342e58fe316f2003c206cc9d081a23727f1c5830b8e2ce66c385210e363c34397896b12a60c2459c4fe1897e176a7ecc9e30bf6274259ccb5f0e26278c4f489c5134e3ba428e850716713f2e0a489da9ebf11d42214b399672008c3898431089e1fc43ad8e959d9a22ec4e88e9512a536363338d8c9dd327a44ed89d10d8a367a651c6c5142e1c1414f8ca29d830fcc377875e94ab317c7c146259dd232fc312815714a912a6655808b095a12a4042867f01ae02747604f57841e326a708c0f106ae35947084f378b522862789ca191a8d3c463b28c5a9e071a14716408f841e023a75dc9d5162227223aac75514b139ee10286289c5b25e470389769b83003c1458f13072936e61b38e468c3f27444a98cad1271049630f81249163273c4f6893712d222c44a84d9f8d0e1c0a6cac0d71971361e1fb8ed29b072c444f64d258c4e3e7c50a4b7d837a2df265ccf61077e0ab41cd4c89802a05848618107181b14bc05a4b959b0e2c025bcc5cb0b9a0042464c8c9004e23345a7c6ed1b712cce0068011006d23260448ff287f72b441fd807b11912c3e0698534956f016415d8ab6957f12bc5534a919866259a254c57702f212a2454c4cf0a25209e4ca8b15134d1cfe4d18ef50a810e76833839c8e53267470289128e4b04dc02346bd9972274a2f4c16121322cca204cbf118d10dbe363879486d31c5c07342af92ee25ec343897c833f0c1c4a4414d9912271a082c5871ace28842c48a0705120dba073c7150e32018e1b5872301ce018c0cf87250ee20d947818b4f029a4102073c36b01ce) (ReplayFast.packedGroup 6 0x15ce135871b0a623e1c5af838f8cb6258c234838e8a630fcc0e444a980fa26244c78991131a14bc7c384a88a5f1b144c58687166a2c2c3828a171f9e0a7c11f8e0e8a5b3cc44d0451380fa138e4c7899109532b8c4ca445d83162c12206c189021a1faa0f5c46901ee03d47ee881b0d3607ac30b428d94ce0a321c7c96314ce348a146c4691a450a0e2fd865a84d725f44bd85c712e21c6c2d182571fca2a5468d8b3d03fb07f44bc425780fa25ba0fecbe1142d03ce59a81ed0d0e34e458d86f516160df428a8c451a362cf43ba8c6d10722bcc07987a9100a333413e86c903f9095628a8b0b08962c6c4de8a4314ce24246cf8a0b0a11093e68d8970845b26fc4dd8947192e24b20fec67109c6302a0e4ca210ae629020aec989162a266a097c425025e1082080c8cb179e231a070c3f1215d01f62bc824f01c2118422e807d03921c6c0fe80d70b0609ac10a822d04aa095c044815d1ca6399c05a852d02022e54206804684af003437684a91ca50956070846108ba01f40fe824f0b060e3c116c22d0d8107f607084610e3601f422e8455049e07f412a86c304ae020472982870406078c76d8219200a3a5a12bc0e100fa07f4230824f0b062d3c38d84451f150956070807d039207f412784550b062d3c38d8461088a3e2c62f80811ca61c7410a8065050e080c50f832b0662078c76d853104aa2e520fec24f08aa11742c18b4f08c2021c37780831f6e2adc36041c980fa093c2e585cd0392035c00686ef03f908b615e82bb167d07f6729857104ae30c20e4c5cd0b96038422a8461088a1c6c2c18f7f049e038422a828d010501f638e822d0e2a03840fe871b088a11842c1824f039209ac7b3821500fa1b0c376800d030a394c14b852d172a0a0c02288c900663202141c52f1f9501f6116858301c2072403e8283161e394a141c71501c21114230871b049e07241358f67030a057472982970a661dea03ec45d0b0a01ac22e8461049e02f445c800d0aea01f2116c71501c2111423085830e36093c0e4826b1ece2c741418fcb045a0e3c3428e0711ce1ca21c7cf171ca50a0e0708461049e1bbc22e858303fa022c289871b039209ac10a80130aca16146f1806b008a0a0c78b8237056e0bac305838e84d7009c135460b888a3f2c2fc8b4d0c1601146f1460b9c0e18643058f9d03e61a5c4a74729939a218c45389bb1292244c4e8899d0e522ee46a3460b92721a5c49a422d92ce25ac5cb896083fb093c2e581c90b9a22b400641c9849e2d3c38a80e108c21c6c22a8445049e160c0e48c5f01023d9c0fe871d045907f612780e108aa0724040858318be07f438d871d0c1508b67298297030a11842228fcb045a1b0c39b803310591cde58e8dff0fb2273443188e7114e3a521bbc26d04de0bfc1bb460b842a118422e84450aca16145ca806b008a3f2c11686c30a5f27cc2fc8f4f0c3207cc5758f9d118224d2116ccab0d0a14ba0e4c22d0b061c5407084610e36117422a8445049e3d240078e630dde2c7c33e8a1f00d6072434282b70576078c7168fc500f60de420f422d8e3a038422e858500d61594230858303fa1c6c22a8445049e08b410a8b95006e003c3058f16851b17342e588ad001d07f612780e1088a118422a871b03fa0a342e685cb1b821bbc0418fb70c171a147e5852f9c0e25244b0873713a10e3e1f98976851b17342e5822d804e0e3c5e48099181e23720fec24f01c21c6c2e685cb1e220a3422a8461088a01fc0418f031f6d038612787151666394c2c085830e3603844fc81fd002a035c29a8553045a08547cf8257081a14bc37684a88a5f144c2408d8c881b035c1048a231f862cfa12bc0591c9508b60138b4f18d107f638e80e113f2093c599871b0b061604729871503fa08544588f9f0a2608b4206818504ae1b0c305848d0a5e2282305c4670c16273c55589d891433e7c45084911b1a02041048287065e09540f1460b860a182c321863d00661cbc38785f91202273443188e71b0e26ea305c9c91d4a275a182c9d11556276a12bce530b0a4274040848104060a1c2468a1f15f908b60438abf090236546c641fd8b0616041278027169e0e3c62f8257060a02640088c9d11ba14bc2fc80191d5a07947b040e1966608b4127871b0b06394c070826b042a3e7c38e824f16661c6c070801503fa160c116826b042a182c6068c168c1714bc3058577095a23a464d4c0d8e2a093c599871b01c207f42c1822d04d6394c14b86c30dda30340068035030a322260bc715049e2ccc38d80e103fa160c116826b1ca60a5c587818502ba305c3bdc0a111921dec0198c811f9602d40748d271f7e23044678bee9a4f18ec4f4887711f6269c3679034961f093c05e800c8ef72c743bd8fbf118224f44ad8e05120d1dee4d3891d12a60d74516426b969e317c00641fd8aca2c3a070cb330e36394c13580e10aa61dec10a8f9f049e2ccc13580e10aa61dec45887150e3608b42c18e53052e10340c281fd0d86303401a8c89982e32067e5882d963a20b48528fbf0e662304639884b127a256c48389611c220eb4640482d963a27a443b88fb138a27444b589a7123a254c7088c9906ba20b2606cfcb0c7a17e44f9c9cd12c223044e841fd8e2a160c599822d0ef6093c458840d0e3616042898e53213a12040408d8d050e07f40f18219182e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf0c38d807d03ee18344fb8abb12de14540f582550a2a0f0c4de88e314863d0c7f4860120ca299c41d820d14721f9c19580b706ce03bc48841f78e3601f44b78a9512f225dc3628a17045207da079c71b01e6183412b8515152a07ac17c825592f2234c362860120ca285c5338229147a095217cc9bd05f2251a079c07d0e3625bc4bc80f312ee1b1485646258d160bc438245239432284c07a887085bb169468d428d93362cb44af41eb806a00c4428889a83130c1c595401b80fa06240c382dd0dde0a340f5801b010e022c38d82150e3a269c4ad89a316c6250c5ae8971133a1cbc58686851f6e3c5c313852318c63e9c0358625020e20fa16ec28d00360b72202cae3131d0e3e202896a851b1c741c7837f051918ee57088e90b8e32342464523810e2afc041438f8e3a07ac00d895b0e36267c4d0807d130a1804291889b10ae0c3c5f5883b0e26145c3c28809071e3e1c4b8438f9346148c4ce873d1b3e136c48441eb8036009c0f582dd8e3a14b20f5c71d03d60a364b8801b80fa061c00d871b051a0b741c782150a262e4428a860d0a6e0b044f488fb10ee22ec4e281fd0c1616944fe856f21b118d61aa835106ae24e44a98db912391736428863b068915be2d286030c0a1e0407a88510c6a1cda298c9e30c024362289cb9113b50b764c4899512b2263444b88d710a60b044c88d4705ba169479b438f871e145438d828d00fa006c1608a95219e311421d84f70a2627344b088e71a8e1b040fe85a51431144e29b85f916ba354a27bc95f15ba26ea21dc5371b910e3e03e898b00fa006c3d2433d96ba2642146c01b0e36009c1fb833d071e18341608c7707f60a344f189df0e5e1ccc206869d0d3e37442d485a51ce90a3663b8a950a2a0df414688f313d22e743998b150e5e374418d86931cb90a3628a860114ce1b1451b906505190fee4e289c1209226fc52183fb09ee0e7c13a8394851b14546228c730e6e0a342a143fb938a27048248730871f0b044fd838f13c6277c5ae89ca871f0e3c59489e8871f2a543628a1715c607dc4e8433d8036009c2894267867a19020fec5a91079006e38d85cd0a2a07f400d8f870ade25e4720895680371c6c29b81fd003625f44b3837f1059006e03e85370e36173428a81fd0056061c6228a95042a0b04043808b04ce19a4377837f12f2255c4ba88d312ee17e4621830f14ce006c09c83db1f4624941c785a90f1a203421d834306960fec736443b8b5217e428a853f01ea190421d8a38871f14546228a95049d006e18788d3152a145449f89f51ffe27f4758801a84cf061c5af8267071e25ec4ea83f30eca1d7c73586c3160e0d84499438f96be14546228a95058214c44028a670d8a28dc50b8c7320ca07dc39b838f0a8514c632d895e84cf2d7c13341fd8e36173428a82c1004e1dec0f5897912ea234c449884f12fe25f44bd80f30c021b143068a67146e41940fe82558e6e2cf20f5c3bd0a6103ce5af8515152a31140798a6704aa19c447789cb129a1ca4636854303d61502338c515188a2a543628a1720ca31cc0fb87370a86067c782833f1d6d07de6398b350d0e2c6c0e78705047e0a7c17987cf0fb631b43e381f684ab2d7c4dd8255137d03ce28a8c45152a23ac4ea89c9129619c407948a192ce20b64ef89d70c0201f4130456f8d523c5c51043fb808a0fea09cc07d0b9623a457084af094e120466d85c7091a15bc0998139065910ee225843a900b3f6c4b1477b878614c239bc5a90f1a1fe47e08b3a8e53145447789bf13be272c4a685a91ffe27f2338c8eb13aa272458d89d5137a27244a585a90b4a1bd46368a1c8b9b1c6c03e82c1131226344b7837f1f0e263c29789908b9734543af45c791d23a6a298cd691441061e2e685cb030e2de46bb85c71d12168c38d809900fa3ebc007800d100e1fbc0168019049f14542928a531fc22c5459e8d1b166233e42ee80f708d605b43f581eb044a31520f5c0f508d611a407b8a390a2a17e462181eb0da237fa0c4c71b01cd061e0c480270b8e093c1bf86ef0582168c298899b12b6269c4d1830f1136215c5d5872f1a76176c2ee8685185619f41ef818704ea0e32298c5310312009c38d824f06fe168c33886c18582182c206c51517562c5468d8b3d188a176c2ee84dd0819182e47d89db10ee182c4b546718a620624013871b0582168c4de885f11c6257c305c30f0ae7145438986051a36301459e45318312009c2e3807d0e36093c1bf82c10b46214c46b8897131226144c6899512b212a64c882dd861e2eac69d8d4705ba11ac50c80f707be150c7b4834885bb151c61282cc849f095c38d824e84d71aa48098f98849f168c0c480270b8e3f941608957049e25c442789790a2a2cf418780f501ee0b7440d424f8b46171c127418980fa171c0c489851342266c38d899f04d60b044d185231dee285c7c3899d1d7a1a1c59a8d9f08961c1427b823f05321414440890883131c6c13582c10b4612a42988189116627044ef89e913ae180428a8bab162a299c59e840d0bb906262b988af137e275458a8b3d1a361774086846b03123a7a2b9cb3d1a363f94146ca950a2a2b8c4ed8601051a276a298c26b00fa171c38d8f8716be14c46a9826b0e36168c16084a91f0e2cf47f28d1b0a2a311454a8b5f0ae626fc4ea89cb14ce310c0f58b4b1629) (q (ReplayFast.packedGroup 6 0x14c2130c247000a16ec1fb871b0ebe1c7412c8ef3047a278c002871b13b618044d389e900fa265436182c10bae18f423582611e1a27447668ee90e0a2c6c14f83a284c300142dd808b0bd230840418f4508ae360212cc57d0009091e00287630ed23dea121cf45057235a20f0c0050ed21d8c4c041878a2a0d4472c8c6d18860a340fe8a1c82c73ddc2f341398022003c077c00d15b62a9c00681630965001638a871d000900ae0f0899480371114295400580fa03bc002871b0055001609c8005030e006c07786ed02a5078619e898a82a712b405e86831162004c149413983c201f409c80ef0036061c38d821504b2054c42b88db1136269c4ad899f061e2d8c4a189a30e661cbc6a386850c4e35f431484451252090c0f2852504460e0438681db18e9054e03e800501de04e40f0824702a6061c00d871b04b21c6c10a8b9082a7061c00d871b042a01f412c85130c1a2374792863504c21b0c586815284c32714146896b061e21dc47d906504c23ada0a9c2150a2627144f4828d030a25ac18788bb10ee23ec30686d10b9a182c4fe80e901e214fc2b7891d0c8206f451e81ad0856054a130c9e920ca2714146896b117623ec1ee87370c15096642988d7112e26144ca89591f5e26340c289911a8e095c3678b6084af0c3c5f5906515e2148c509822907ba03d41a4424783c201f409c80ef030e25c44b7871b042a2e444c041e180fa03bc09c871b219e07844d3895b04ae26720f0c71b00fa04e400d80ef219e07840f58515152a13dc14681f7048e22d459d87331a820614168872f074e130c50d89fd04ae27345db8225061e3ac4114906517ba0d2212bc5f916ba0982123c07d01de04e421d42338da242b20fbc25912d5078600d807d10a6235c44b8989130a26544ac8faf131a262c18781850bf21c4c6a081e10c8214f429c834907ba12a20f0c51d0a3608a41138a3915e2206c2d28d850f7a18f40db84e10bbd05160f082328273061c00280ef02721bb41bf84ad15a2172a09cc139000a0dfc4b84139800a061c077807d02721b9c10a81451f0e1aa43138445167625ba0a2c00506fe001409c86e701de05140f586c3152a14544ba81fd12ae0c3c469897d12f225dc1468beb20ca37fc1148a3d0bf2310c4fe8f55017d04e607780050036061c09c8f6b0e3608542408f8900fa00140c380ef042a0dfc00d8d9b0aee0f6c4bc8957061e3e8c31d8924828b0dfc12b413980fa03bc002818706fe1c6c2e5801b095e08542408f8912f22b844748491027218ec01f89f5048e24fa077c0050036061c03e814501de0be452a4145800a006c0c3807d028a07dc75a82f98dda12b42bb8a5d02b241820fbc005030e07dc3ac82f9095a3eac34142f9983207de00281f70dda1ddc02c8a2920f907de0a2818720b200147a8807d00361c6c7d78011001e35dc04c84810fde00b41ac86c311e2006459d8445162a41945f580b703ee183403f82f9119a39cc1db832d06c62c221accf5111ba111c51485a083ef0d6446e4145800a03be0a28a210ea639ba002c0ef000a2d02077c0050a5a1c6c0c380ef042a001403e81f6849f2b5446241f789c60e3c28a8f2103ee03cc47989c113be22cc43783670ce21cbc2928685049e41a20fbcf2103ee2e4436041f783ee26fa077c0050a5a01f40c3800501de1c6c27183f120b2006c34583fb13820fc403e8367076e28141ca81590e723dba1b3c36713bd0fee03e800501de1c6c0c384e30d160fc482c801b07f61b0439483b7140a0e540ac87399806081c10782948e5314545428b1518ee3e4c3fb83210e5e07ac16880c1060e1a74389884d0f311b0628a8f0d1d862c545718ebb0e720a344e5817103fa2a9454f844d054a39d21fdc3fb13791a2e45d89c513c6276c12a89e88ce30c3c59586070c121ccc3978d4103fa0e9c34983168c630d444a1452f86a2253a1b3c5150a4e007c7c9872f03d60b441838cc501921a4c34a8b2b0f32181c669431586120c5459543178f322bcc3c2852301ea359218ac6070c120be66368cc51faa2cea16ec97b12de25e43008f2312ad093e222820d0c6103be4be8761000b01f438d80ef1f0e0be400280f396be354a002c71b00fa03bc17c802b1f0e2d7c3b2801b0ea20b7426c800511b6226c4c289a1133e267475e895b01e62cd41a88ca1107620e2002c07d00361c6c0c380ef1f0e2d7c3b2875105f200ac16e84d9000a41ec18a898f10d623bc4df89cb12ca145418781fd062e0f6c7d1893315a61a145108aa5049e2c5415d8729016e324a18bc4d90ebe1b0c27c8aa720ca18fc0508a38862b2d7c83d831504aa1b64297431583ee2622002c98d137a00144b142f98eca0fc41de8741193e288216ece8901323ebc6bb800f001a004483d82551061023e7678a210e76023c59d400593aa145445588eb10ce27247758b0b062e0c542258781000a1e143fe880d08de242468d86cb0b522d92133c2ad052903be4bf897b12e21c6c07789d704ae25d436c851503fa2a5430088f31e3a0c4c188881b04ce1512077c0ef12f50a3623582dc81df1c6c03e80ef12e225bc0f581f712f209563628c730a2a18045339065142e2a540fe8229147a27f459e87c70e6e1a1c59a8fff194507de4de8601051903be077897081e728dc4ce8ebd0d0e2cd42258ca308da1f543e540ef81e6) (ReplayFast.packedGroup 6 0x7241a44153811e160c4f4408f829602fc2d18005011e22440a9408f8b4600140a981ad029602fc0f083cd011e168c7fd8b3717b224cc1aa8d2d131e168c0dd871f14d63bea047c1e1000a22fc4f289c7132e090c047800913ba1804583863f04aa24ec10c89a914fa17242e282fd1d21023e002808f132d090e0028d0313ba023e32a871f011e26a20f0c1e10b463fec59b83bd131e25341a883071a5a06ee2d180050caa1c7c5e189a109fe14542a084670ca208640d283410ba60f6c5fc839702c206ea0f0c5a3000a21ec45f88ff13ca271c4cb8f2d12aa0c1c0f0824313ba180431f86d90bb61774282818b04ae396c5734243860e00144cb89c713ca22fc43d860d0b46195438f8bc3194e26a427f854108ce194410c834107b60c544b683bd034a0e541cb8de917f2174c0b08a090485096665381fd1351095e183818b0fd6091e064816f0649078618389e511fe22fc3618d030d921b2c4ee86550e3e329c4d481fd0a821e343cd846710061fb4328846f0432181c1a08c5107d5062e0c58a64835b168c002858302a727c459b89e28297168c002814b13e2278c59b89e88297168c002857d0296411c2d18005035a054c4e941ad8b06168c6648b5f000a277445f89e5138e265c6818b070d0e18f412a8b351b3e14145528f190e0a112c14f82f3176211b20a5c0bf0b06052c4e689c11322277c00289eb116623cc2d187470db61b742fd908283233bd44d1854306761c4a0a9cb371395052e002871f0b463f940a58b37131e26fc4e589a11df62e6428a8b3101ea03dc1c58153129a0d8c51a8acc82a71454684886b18da054c34d8a1b1cea1efc6774153915e21ac3d689fd1cea33640fa8616829722fc4f289d3132e329c4d48f19166a2cf480781e501ea052c4aa8d6b050625b20a5cc6d1071052628d846f184904e61f48a4a81c3195c6dc40bf92fa168c00280bf1986279205fc5a3166e00144c1407d9ff62792013cb3713dd001638a80050b7604e4070814b017e00142dd813902921c6c38e807d04b2009c27289510af628cc76081ad1f05052e05f897e829302fc0c84027817e04e40138a54817f04e400285bb017e038604586ed06b2054a05fc139048e02fc0a480050b760964760871b0e3a01f44c889a313ae0d2462f83f5037e259c1878f4501c221d47c6877f1399052605f897c81c30adc15e8424817f04e4123807d04b200142dd871b0e3a038410a866903c202fc2bd8ec1056a0b24361875906ce052c7a28297035a05240f58b1d030a1b0c3348c7304ae215c31889431a8e2fac1d283250fee1edc3d48ceb070d095e3618c73030a2a5412b8d468293252c1a88148835b00142dd8f45037e3b0438d807d1ce2109421182ff05660aac15b841306c63b6c5088fd701c606b20a4c75b12961d540a4414b8022003400780991d12201c3f7802d0a2a0c3c3898d3b1a8e350c30186050f52284c12b807507be052a1b3c139048e01f400285bb0e36038410a8f4503c20ad45b1872f16ba2504342898b067b083c31442c983c20ad400285bb00fa1c6c07082590e3a02fc760875f05920f6c7b58faf001a003c04c8e89100e1fbc0168515061e1c4c6a386030c0a284c07a8e8d10a10ad600285bb00fa1c6c07082590e3a02fc76081e112b2212c44788cf12b63bbc4b18de7030a0fd40df82c91e8a1b0c14b906517d6400c15a834b1cee0bfc21342b5867a2bcc18b83131425052e0a5827f0711078600285bb0e361c74070821504b201f44ca89db12d6269c4c08f250ebe1b0c377857b11ba06140df8f4503c20d2c15a41e1852e2fac832830f0a2a22ec43b88fb067a0c5c650852512a611147388f9f084a274417f85f91b05038612c800503c215ec07042478272091c53c800486b312b437680050b7629247a28577213a2fea1a4c01119bd0cf66e982f90e05091e002876902721c6c4be807d000a1da43b181e10e3a02fe4c0897112ae234c4b78893109e25e428a830f0e2634ec6a38d430c06181450980f510a202fc438824685f3130c59d42618cae35f20f0c0270fc10646811800482731c7413081390e3613640f0807d0322263c4d0896513aa0c3c28a88ef115e21ac4ef87131a8e34ec6a186030c0a284c07a8851017e091e31c8eb1069106460f082610e360644300807d15c6354a0c8cae313ad04e638e8247032204e4171897b05921c6c37c4139848e064438d81391d121d444b8413984c21c6c0c8824700fa04e43a882f8827300142dd813885f3255c4b78f1f12f1098638e824704c207843968191000a16ec03e82f905c625ec1f8875f20b20cf41dc839520160a142228cfe867b3d140024303876e300c133839485f30784571800512fa0fc4594857b1e8a397c64f8395055a3e32171c011001a003c41842dd9be22e8438142438cc60f620f0c71d04b201f438d8f210322078412c824284c300141fc830284871c6c03e8995134e145400285bb13020fc43a8875f20b223742bd8f450a4a397c2228395050a33fa0c8c71d04861c6c4508261048601f400285bb048e1c6c16082dd07e61d7c36182e3131e21ac45788ef12ca26844ea830f0a2a15cc3898d3b1a8e18143d4825704fe0f7c0c842e395c60982121c24704c200142dd83f70ebe0b8c1ca839f0e5a1cc43428f0d04863e32130c71b04c209644ed807d0e3a))) (q (ReplayFast.packedGroup 6 0xe413181af008a2b3c2d1807b185e198c2ee83a281fb26dc4d780fb935a35bc4d9407b8072098c0de804506da05040688acf00f603fc42a804506da00e413181bd01fe2b3c03d83f701f603f207fc1ff1d26003a07ec04506da00e40a080d101ba1c7c07e86650352205207ec88511a903ee03d80170e3e1c7438c85d100120b647558f7480f7173c00285d280b701141b680390282034406e83f7062a2384567805b08ea01ec002836b1442002410482d880f700e4022836d0282034406e83f7062a238413181bd08e2004417e847308ea0f3456780fb07e601ec20883ed186e2dac1348ab503ca078207dc03904c601141b6814101a203741fb831511c206f4238801105fa11cc23a83cd025e1d943b6872080b701141b680390282034406e83f7062a23841e683eb00d60824764403986da011402d80fb021219940d4813d032a03f41fb81f7079a0c5401c8473159a0cac08d820904be01ac20f845301fe0e3c247421589ae166a0fbc1f7042a03fe09e80ff01fa03ec08486650352016c1fb816506da011438e83f905fa0b941348d1303fe01ac01c8453094a41721fcc8f9080611dc1db839b05120a44035803908a62f7a10ac1f700b6042409e866301fe03f41b680450d6e0fe459c821487f3016c1fb813d01f6042433281a9008a005c239838f091e114c738806b0412344c768823a87ef0db406c81c116e90e3e2438443098a13b425a41f7827a03fc07e805b06da01140fb821508e6123c754838e874f279c4ec8a1713c10e3e02d836d071e2dd40e08254871f0db406c811b0715085601c81ff1d2623e423b848f0a1a3b5a0fbc13d01fe03f407d836d008a07dc08d81c1042a23e412a8453007207fc74942158116394400b84530476344c03541f7827a065408486630906111433280fb0352016c1b6804516ea02dc06c838b08a63f5c0e6871d0eba0e3c3b98423076e14a40fb870d0a2e26dc44f88df10b626cc7518d46827b016c09e80dd0a6a134c511413d81f6042433281a90cc6016c074836d008a04f45c781af038a046c566898707462664428846716762f2c2f041a9800a002209ec1090cc602cc07d805b01d20db40228089010e069c0de81a916ea02dc06c838b00d20e9c23384850902110409e885d192a1d7442881ca827b0fdc10a813d152e166210ac21507b10fde0818215130d0e9e0d3838b074e3f5c1f5c45307d50e9e0d3838b0cc60e9c1f5c4cf091d0f764c383d9874a149a1d3c01715b10e9628a8998874727044e28b5d13750e3e2888ad9091d0c560ff83cd1d91042607d805b06da0114084808901fe06f44428e13062a005c46c431580b60db408481bd16ea036407f80fb008a02246f182d90412133c03542b59ede26da084c12701f6016c1b6804501ba034406c811b062a3f5c15a849308e6042218ac01703fe369c563800f021211dc46a42b59fae114c738806b05fe0c5207dc05b06da011432e823101f623e423c82b501a21c7c08440fb8cba0db40228ea700b603ec0d381bd01022dd423a80d9092a124c266838b9ce2385c035423184620bf4138438988f20e1e2868490824323f422f8b6c80b7016c32e8121024d0e065ae89b286ff1ccc766405b86da0484196805b000a0e7c1e683598e6626da02dc04506da04841b3855d0aca15a4074835906660e7c1e6805a86cf198c442405b84a61ccc02d4359841a07942ae8565024215a4074836d159a072c3ae82530a2a150c02d8cb11dbe363c4ee431598220b26045808705fa09c403d841e856b0db40228b75092a124c0e084cd04ab39c4750806a83c301f44d680f3966a03ca0e5cc151351049e022836d065a049c1388417159a106455e8e1316ea072c2b4855d0e4200142cc41cb86da0cb4022812704e2105c5ba855d0276384c17e832f03fe288c5668e47039623e407d81e10071072e23c850d0ca212443748254824f0db419781ff065a0edc5118acd1c8e01141268127189e2dd42b481cb0e3608c43278eab056a090c2018773084d072e1b6832f03fe0b22093c36d065e07fc1968a23008a07140de840708362af409381410aba072c11d808b05ce1c8412bc0050b9e1d7a0e5c04506da288c19781ff038a06f4196841b024e05042ae83cb03962b347238abd076e1c6c118864b0c9e095c02e863b0a1a14042d1874b07c207da093c045024e0c54118864f00ba143424a43158476022c580854d0902005408442c986da0cb41e483b7013e0f2c56680451c2604ec5ba854904760b9c50f8f6f1e410ad61b6804500722b5c518841704e1095e1b680450cba3a9c12b883308ea3aac511425786da197472389d3008a090c5668a2304ae08c4748850d08f2125424885650aba111476c425793e2197413889eb05da0bf434b87051d221b0c72b4255888a405a121c0fb037a28c20f0c4751d55073e1ae830d1c6d072632f85631b1506ee3b587410b22336a0d6c369137106460e782c3053e1e9a0a9c0e712b9052e002895c81b7227c46f8f1312b902fe65f862f041e081c6f684c900d5023e4f186c713a23f6478688bb0f2a367c26d8ec50cde2cdc3a484c70596036a013c08f13ce168c4f08005004d023e0a580bf011e27a40a98891138200144f589df116623cc2d18ffb17fa1d1c3a5879d0db61b741ed878d100606b439f81910c0e11ba0d6c5c90b8a) (q (ReplayFast.packedGroup 6 0x1d0c2eb8011001e003440387ef0af2222413682ed05fe006437e86cd1a861c2458687050a1201ac34f881102d2286a209c00f0022003401e805d07f22054361874914060f6c244881c84db0044007800d006e0174138826d06960d841b681e5119a380c68841278e2e049c6bb800f001a00446db8412824f1064007800d00220064748871701321b3438c81271d11106e7488419800a2e2a209c0e71715103e7f38b8a880f19443904403801e00440068e890e3e412c04c85a30e3a3a441fdcab306910fe632a865087ef01941448e2e87e70d4409c85a7060e00340078011100e1fbc01687470f42197400c90890da607cc4fe83270fe633e466c8713190632b430c851b0d32113a1f5ca2117150f76008800d001e1d0c39187210d8600f402e86510caa32721d2c6ad1a01051e74481470b5e1d1a0a3ce8902720b8c18383d906a200340078011100e1fbc0168147068a0d0407a83e713fa1e0430487130a761d1a0a3ce8902720b8c18383d906a200340078011100e1fbc01683a50c122ddc4fe878101ea2c1444583db103a0e740a3878311121d1c2d388150af235da1d2c3d90e260e944fe83e71aca14ec3a743d98a3634c21d2c7d30e262c0c28e81d50f010e8e1ed8bbf051241841ed8067215e01fa1c7c71f01321b341a4438b9d122c5c2d3879d0e8600340078011100e1fbc01687230e4218cc71a88891b2634445988c250a36298a1c4c80308dd0e1e006800f0022201c3f7802d0e961e741f38bab0e5e1ccc28f8eb286ff1b3438f809886d70c3c4b54367818a149a18ac3611c8d0bf626983311eee14cc2cd42e99bc6022461781c78bee05f40e342e1816e0374293899684bf1dc42b38f2e84ab237c00288fe8487090c4c1424f86d225ca121c00512e508ee4cd85151311085e6538005027907de57d890e80530e6c1ca81a3005107861ed839503573c3c4ab416798663d2c1a3414397e6266209ec3a5130d04d64b38961155a258a098cfbd00d504be34c8b5282431ac442e40ff81ce26e2079cfc713b9038652887051b460a7c11f8e8e81b71d041e2885c80f740e4818403b808a0db4118807b0aca15742b4803a80f712540a184751d1500ee01d804506da08c401c807b019e01740de80db05fe231415c842881b700e403d804506da08c4067805d07de0a4c0d181ab07ea193c32585c709221a0c2bb8445186e40da067c27104de0bfc10b407b8e3640e4022836d0462033c72a83ef00f5033e81c804506da08c40678491088a01ec1f7810316763a22067c36d008a1934522827107de0bfc03dc045013e0db41188403037a069c09d8081019e01ac22f84d71a6900ee022836d046200e4207841104e2231402e8143034e0fd42b685690aca04ec3b9807b042e01f401d8ad7013f11d422b849080fb01ac3598bc080f7019410580e51c4a193c248403b86da033c12140398076159406d80e100fa01ac01c807b008a0db432e82310ad203cc0688243001a048451880ff08f20e242e381e509aa04bc1388131073e0edc04f81350cfe0dfa09ac131073e011403d865d06da08c407980d10486003407f81e50242036c374837e82630db407980d1065904be20b832c81e7038403e806b00f60db4022865d1d4e08c401d855d0ad204c41c480f308ea04ba098c65d08a6021409740f381c201f4035807b06da011432e8ea7046200ec2ae8569071203cc097c8830102223440a8e55000a1b0c093cb171d2103ce01d804500f619742b2856916da171c7af40db81c201f4035807b06da011432e8ea7099e049c06888e108ea114c248407d80f6197409e407b81c200ec2ae85650ad215b41b6804500f6036c331807d04aa01ac06881311a260c54732838a80fb0db456681a9079a0db409880f305fa107c17282e905c20fb41f98269186e0794717807c81e7034418a88e1026206a41e6836d025e0cac0d48167186e022437e81e504be107c1f7807d140e129433d407d80fa03cc4e48ddf0c3904be09883cd06da04d412f841f016e0f341b6825f08521d9420183d90205036e03d83cd01c200ec2ae85650ada0db402280db05fe0bf4035812701a204c418a88e1025e1c840b3c76507ea108a093c36d1599036e03d836d159a23140ff836d008a09c403d83cd007604c4164823a80f701141b6807b016e0d9c01d856d0ad200e42ae80e1003e28c40d781bd024e06a41d189b701b6059c1db832c81b717742f08c3709be26b44cc89af136616a41198a8701b504be229801108e20e1a084c72f136d03fe01c836d14620ccc20b88c481c300e41b680d9038228c203dc36d008a0d9c01d855d0aca0f7400285510395016e1b68045049e09c201dc03906da01140a08acf04c602dc06e80d1037a01ec01d80ff025e016c07083dd06d606a458040e180b600ec01c8263037a01141b6814101ba197407082310022235202dc03904c601141b6814101a22b3c1fb80dd00b601ec01d81bd01fe04bc01e847502120dac0d488ed1bc504be2a78473209500ee03d80391cfe0784022836d0072050406e83f7159e04bc1b581a900760bfc035850d09a6125a01dc1e100720114567836d028203741b581a901a20fdc13888c503ba00ec10484711d5601aa0f0c3f7008a197423c84950a1a01ac09ec20905fe2312097c039008a0db40a080dd021302dc1ee407b80b6) (ReplayFast.packedGroup 6 0xf0c3a084d700322e141588ba700d6058c0c081df141902661e1809880ff1db403f8972813339846e2407f8eda160c127402d985e2c0200cc3c30e8229a435986b502f23ddc10386468023277400289ae801b0f4c3a04009883600640068009014a02640938f830e3e051a007c6930e5d0036004874907b603bc03f80a501320044007800d0e3e3a2458b8d7709122052004c0a50132002484481271f0600641ad810511ba003c008800d100e1fbc016871f1d1204e418387a1024208843078d7503e61fdc1938a1b15e61e6467c89fd0f5e36c42748c83184a0332110c0a50132049c7c1871f07b904860938f83001242241ad83070f423a2409c8011001e003440387ef005a1d142758b0513fa03d429d871319b20f7200cc0ef00fe029404c800f0022003446680190e921d2c361871f1d12169c6bb881504420b8c1db8f45024222742ba839a844300645f483488033029404c800f001a23341ed83e700fe03bc1db81271f06041446e871f071628141ca8d77044200640ac8579060508865c5812185123d12077c011001e003440e83e100220034007881d024e3e0c08288dd014a02640049089100e1fbc016874915421d2c2d1871f1d1216c440a80ef0cd20d5418787a11432351c41441058022003c0068121020a280c40e410584420b8c090874907b604145c54269864e0c8c0b882a900bd0886090807f014a02643a38221193a22446bb85a71d7108860049089001a004400788e1119a325c1a4412184d21b0c004800d0022003c03f88e10e8621b4053881d07ee0faa052c07f0242003c008800d014a22240938f830012422420c8e910fde00b4110874b06aa088c7d1834700ba1c3c43f8df3085a1492110c4191d220fec090800f002200340528889024e3e0c004908908323a443f7802d0e8a32d41aa822300ba2c1c3878603068a332c3c2413b844608d2090c12108323a4400490890022003c0068807005a088c1f383e9046a2d92090c41902763a42052c1271f06002484484191d220044007800d100e1fbc0168355044608d4052870f060e0c3c1898311160e233440e86e1203e3444090878516ca0fa4076834682430294004908904461064748870f0c822c1c234838f1d1102960938f830012422420c8e91044608d41aa80a50022003c00688070fde00b43898fa30de2181430183e702422d941108784846b2ac436f84e70c85088674480092112049c7c1822306aa0d140758d110aaa100a090c6f11a0a32a45b240a5824e10647488633014a1d1c1c78720814b049c7c1800921121064748805d8e221c3458387451f4500f611183550c7e1c3c1a283410326180c3218cb501e203d440d8a131aba088201bc12101b50066007800d119a0e740b2806507822fda004c07f0022003c006826d1aee1064748800911c2237400c881d17b2208402e85a7007a3a2440a874916221c7c01b82e280bb0044007800d0012006440e8bd9104209b46bb84191d2223841c388dc807b0044007800d0012006440e8bd904da35dc20c8e9111c21b0c02e85a71d123a0c11a4019824e3e0c1368d7708323a440068011001e002447088dd003234441ab879d100e1fbc016830f14061e842138a191a8e0d2200cc0390013049c7c188cd06a223341368d7708323a44008800f001a205400c80a5103a00241dc839f1c56394c444400980220034007826d1aee106474888cd0032029440e8815007a002417182950e3e2c5c744429588323a443a4803788321bf41d14009919a006401e8011001a003c1368d7708323a4409380a5103a2054085803700ba19a43a4874707b6169c744871f072a002414a82ad06ed09a617186c7069100f61a486c308323a441368d77024e3e0c0078011001a00f402e86cd0132194438f86571d120fcc410413b94f60d22052c30705aa0044007800d100e00b4501888b07c22bfc5628c330f422a8474489fd0e3e1ee43e68099031e353c113838d175a0a6c13f4019919a0c1c006800f002200dc47c805d1a2200641b6839f06460c940f280b704d2105c09d4019801e004400680a510f234441b688cd102a1064748803700ba104c00c8a03103a0e5421d8a20803309b46bb84191d22003c0068011082600641bf8815088e1b1c1f082e3020a20721bfc1271f0616b41f481390e9a0dfc744441384da35dc20c8e910f3a10641ed8412888f1064209ce9104da35dc1838412884f106474886d30691104e1a083430022003c0068807005a1d2454e8aa11d12313438f80ab013218dc38940a59a2209b46bb84191d2223340078011001a00f4403802d11f202941ed8749153a1d2c5508e890b4616b42a7871f060e0d046268555013218dc41d8888814b1064748826d1aee2334008800f001a201c01683070de2104c40e908b084e280c1f08ac5064a02942ad44139a220db4008800f001a00dc02e839508260a5421dc2ff055a09a2213c011001e003440e908b1759104e0078011001a233440a84191d2209b483e84b7094e35dc008800f001a0c1c37887f7100e1fbc016872f0e661a141d5867b19ee1b0c5bb440f8a3e1fac2ee426d84da3a240078011001a00f447c840e84db106c008800f001a09b46d5887884db322c1368413084e32a404c426d8cc6003c008800d05c620542bc888904da0bb48048018884f104c5c580990cc6)))) (q (q (ReplayFast.packedGroup 6 0x159c395871509a6125c0238d97019a164426487170b9e26040f380691e0236d481d82111799193e617864d8ace1c5c38c8de28c8f191c31b864d0a42197c38b8c6501ce1c644d58c351a5919363238521049d192e806814a8c8f07241b489868c6f26e44f289eb15c618da31dcb63128918de002812113e1104e209893a8c171c5c31d86370c4200144d7863b0c6e1884002860a8c77143431bc71707f918d64d986c7136106765d38059056e0672310cd0313b9182e36289b08c0f38f44ed43eba08218741f58a0319f517ae6038a03026900de3b580368bd3271c0a68a028bcf035405a45d3875634dc6bd429f8e061c2c14f82c70f9d090e2d3824287a72e9c1e98ba7041e0cc45d3820f0b2e1acc299862e804b27a401289e28b9f052c8068982893b1b4424e45c98d2a2ff46a78d710bc517162e485c5001117361888c848b971a543468e4e88d316c45ac41bf88d21d7a0bac1bf02e901ce55886df00e5171e42281b88b870d4418386f08b83255c0a5896906a20d5c73b893d0072241a0a5c717029507760ee821082a716bc54c414b8296054a2dfca2b0e1e2c1a0a5c1c90296258c61d896b024225722ddc70f0c720d122d4c1ed0aae35ca2b9d073167515be3078f3a8adb16b46f7455b861a030419345578e1a1c4464143f3997e0fca2aac5531b15076665081d881c3015407045519766346a21dc70f1a0905962fc843a82c300145bf4063800a018a0aac00518a502060aa808082b7056c04040d381a60202068c0d1010103960b08080814302840404015802a0392009c01302c9150e23b853f8aba153a29ec623091d14e62878477091914c63548183136d14b6670899489f713ec4dc45238d52060c5ab89b689f726cc3a486cd135d0b6621482d9084513761038f76881b115c84744098072231a203c9f11c7a1d221fbd0c112d90e3e3978952830700145eb86a9071e060c5ab896b13e2302438f8ee4871f1aa40c186850e5e00147e44387956616ac54683fa82af055c04041a1934e346c4ca41838d5a060c729836883071ab47a28b5703421aa40c18cbf0d5a27a44e289ed070e394c4ca4387917600144f8895310ee168c0b4838706a22e6418385dd0bb6062c2828c2b054a100c3f543878b4622ec00289f102d20c1c1a88dd7173217742ed818b0a0a1faa0c1ccbf02b20e1c0c183f6870f32fc0ac8a830d5a1aa41c3808100b2060420441a1997e056435681a10cf215dc35681a10cee32fc0ac86ab1b522fc400281a500122a3c1c784fb17b236647bb8e1b06ca188420341a18342425a1c7c00510921aac776907e870f12b42bb817902c201ac24f808086ff145454d40d79aa22644183894f159a02dc855409983022e9c2c180d7055a02621b8c3cd0e82060478586b30576281c26b86bf142a166a181c3031dbd0d361e6838f0e810ca626b874085b70f9c3d0874c836f346c59d85dd0bb6294c0db84dd0f7a1fec23742d985b63a12126c2210819049e06e836306fe283a067c38704c103364be89b30e2e039c2c2837103922734291894f13ae17e4290856d021623cc459886f060e1c4c1a68935024e199438c876d134627a43fb851b0a3a35d429680cd0c1e1e62066c045129e042c459886f0f5e1e1406681cd0652033c16c8e651f1e09346f5452d83ca07b4462878505fe3bfc3cc434d860e17e41a685be8a470dc472980dd07920cb2289c1dd046d143618189ea8a0314041e28ba68a03165c55a44ff835625f427b8982833b10a4210819d172513de5f4897a89cb2e9c35a8d5e85cb0b9411c44e38bd6247a270c6ed0dde002226dc9bb137e1a1c4e044d5960e24aa266c6f712bd132e5138996816b02d404044c5827a1c4a1facce9129105d61fa842481630f0c3f3839b016205d404c44b584fa1f5c40084ba8827001449542fd89ae0164209426b99ae09ac17e41b38bba06cc2ed4215842a1d021ffc3d507fd120e3b683cd09062ad2259c9d3000a26b2254c943128a169c0028954817f1dac0dd814707aa1aca003c0190d5229a40038183017d051e0a3874081ab035404044898d6a0cf2234c5c108d1121e071832c890b108c21482db0601120e1b28d9888e3197c03e44698b860022227c43f09f219f2223c55f0aae085a21dc6cf210a1c0a213c67d09f21a0220dc67d0d06132c258441989a614d2200c46116450386783869b01c1068e1cd83950346100220bc8a91bc50ffe1ff874088270e5c64f817900d5100e1838e2887f716b478943f785220e6a1f1c6e107c61d221f9c6290c4e083c231806a84270aec10943eb9a8a27aa1eecd3910c50e8e1f78008871f00e41c7439d80d6166c17f909e871f0f341b0838f079a0d8419683871d0d0e3e566832b01aa0aec26b806a87171d2c1f08f34870f135c04241318d8e279a041c9ad13622cd44d940818102020a042c361184e39c40984083810a020c004437f9c862e9a149c0870526397c1f7842486ef07142b4826286931dbc5408422860700144d942e3800a26d2155c2ab06010b4e187895a852b302429d888a84db198c6dc42218e8e0b4c3a541638cc62aba0a3c5930d6504e6354862709a62b0a093c919157a24d2082c593156902963a686cd136501fe03f8105014a04862c18368820b0f0c3a084d70032004c0778ab500d635fc0588e4c81df01940c08a0c814b) (q (ReplayFast.packedGroup 6 0x274c0908cfa824b03941cd40cd800a032c0668147024a27c2066c00503520b1c0664147800a032c0a3816101ce18dc729818304163e320b0c0050e5a04347a2820b0369051e00289eb0e5a03340868f4515c62d5c4f28f8d1cf6079410782b902c2051a092ca21024a3e7a065c005130600140c680cb049e41e406640cb824a032a127c005021a00147a2857d041e27c40dacb571f190636002824f123e25540da818d0b060724086418d800a2554127891f036a0b34090818c859b00141b4810c836b15e40028997018e06d429342ad8dd60022127c005055a03344f5824f021a162409286b31a69093e0028f450afa27c41fb8ae3077227940c1824f1f190ab600287170cae122c81c82ac858f19840d442ad9e8a043214fccdb1c760cc2092c125144200142be8489024a122c7998a21078a1ad47c682ad0736049451086b51cf6115c0724273863642aa0f3c15f145d06360c68997018e255408681b50a4a111406541b58e3e085a0c6c997162a044638f89a8818b18340868983138e185c30a81e5088a04440c6850303ce25541e68273123e06d42ee80c5053e160c61b429f8aa60a7a062c983021a0f34139891f0c1a265c0628527042e0b1c19583610e3e3632163c46708f60cac1b08c06853f0cac1b08047091e125c23d866684e70d8c19541e7888a27bc4e388ff10f622fc0f981ed127606c42258c6d0eea33143c089a913721e4402181e7123e01140e641e7836a079a0d8cc67132d06364f587030e160b1c028861703ca23fc43d88bf0bc2176c0da81b11be2247c03c89fd0fbe0bcc65681e912aa0f341b1833301ba0b8466a8996822327ac4f786170c2a271c47f887b117e044402a8449097e32647f085e10e1637c40c682c70fd62d9403c87df05e607a41af823f0f0a0c4c10ec0eb0689044630a8617021a23fc43d88bf022207b40fa8af318ce265c41c8c751081079e1ae8118839b1574247849708f606a2088c61703ca1854306810d130625541e68111039a10c42168d930656247c1b08c070e3e2bec4d441cd8a4223fc43d8735052e2e9a088c10d12aa260c1e689eb0c2e079408881f11c3e24ea088c615132e112c4aa861703ca1cb44e388ff10f622fc57987990be6286c3f483b502221c4c28c8c7510d2074449d829f06c2141453f896d1d620e12088c87b117e21fa086cf6313a609cc0f389d313e209cc4f5869f0d3a27bc086811107260c644cb868511fe21ec45f86270c5235f4222845f08ae081c107893b0a4a3b64295835500d61c3438889b90a2e1ccc05b816902ae1c7c72e8af3016a277475180e9043a0d12088c9f113a61a144e389970d3e1a7447f887b117e25541fb83750fee247c3cc83650bea17844dc86ff04220f543138ed90a562c8422b80b7039a039404680b4821b271c4f589ef04e6265c4f8869f0d3a1a1447f887b117e176c2ee86ff035e0b344aa8391123e406c0d987990bea0f54292852b0e2204340888d6487ab274c2228fc11a6a10cc216863d13b90e464c1827313e23ce44e9868506c60e442228627072708444dc4391932e3b64295855d137202dc09f840d1d020232166c9c7132e177447f887b06ea1fdc166845d18950dd606385270fee205a1b2c78b031a33ca127c20502c1084632a81a883cf1a142da8aaf035226e20f0c5050d92367a0e3c7cb03f106ee331813880bf07cc1ad805f17120a846d88040835b05bc0b88118828f24ec066896d12aa3d1c1ad8a58817f005c05f41378d26172203fc3ff042900de1b48037136e01fc4d980ef95c626c203fc369049e01fc32f83651b4e148c3148627041e117c22b8e7101de01aa03fc65f0a4601fa07fccc70e9101fe07f8628806f1c64066865f00fe0da409b8037135626644d98b19136104de7cc86a901ff2264313844f0d0100de32f876b173600da03fc1210cbe12242388f770cbe122423883d5026e197c03f809d01fd04de1b2876d06e20cb207fc0cd035613dc4d9409d9f321aa47c88627087e117c22b808b013a02fa066c0cd130606b431b80ff1cd227c207fc0ff12aa27ac38b89dd127636bc4e940ff9306274c31b84831ec503be06a8392819b1c5c31b85230cbe2abc07f40bf8cfa1a0427c84b0806f159c38a872b006e02fc06d81bb0ced02fe38b871512e6039c0e48372806f02fc2b3872b1f6a033428887150e2e079c077903b0e2a192c01b8d670d760ac40f0902a81df1c542918646817f016402380cd0a1e159c38b83750e3202fc249848101de3e7c291814719f903be00b80590e2a03bc10983311b7e16341b940bf8e2e01642888715026e02fc2ce8523020a119455b85f0826f016400b845708aa03bc1098dbf066102fe38b81370b1a02fc56c41378a1e144409b81c90a46039c865859e826f1adc2f8839109622272066c567019a011c2e781c701121932066c717019a3ed41088715026e260427a852320763b8227ac6470d6d04de38a85670e561c64108805910ba15f42c68593156a051c158813d09ea068c04580870c9a175409b85f689eb2d7c32d814a85d3088c4d742118ace1cac108864f0bee1c9424b8495087a1c5c326871909ea13f417480cd0ce216345618ad88ce319c44c0464f8ace1cac2e78d970e2e193a33bc64b03cd193e38a85670c9d19c633d8f008c9f168c395901103cd173e2b3864e8423) (ReplayFast.packedGroup 6 0xc3c4458e3f07c2280c378818f81d22a84005813f0f3601e414a80d90f761f5c389806b03ae0a5c335816b870a0e340b5818e849f012401882c112d6256c4ac896717520dfc2b9878d10261424127874917d21b0c4b282b721aa107a15bc2ed05ae1ae2127c3db0e8a30f420f4249981209243a542118e46168c2dc85bd00120844013886d13e230244b583b707da0a3c1ca421186c616e42de80090ad207145c7803f0b4615e401980390e46033460487470e961b0c124839f1ce20edc39889011ff60844586424987b6084c20f895b124625641768b3d067e0922109c3ed072a0b5c20f41eb80922aec2b981e39ba239720c1cd3f143504ce1e6803906c60714099403386aa00ca0a8c36306560cb4107820701a23e9c22984730992110a099c741020310a415b8484806b0634242403380720d8c0198101006a24e41958203144204ca01ac035007224bc5ae8934820300cc1b18101065904ce01c892a8203034401c8035125e00cc1b1832b03ca3864109892b142224cc59a8934806b00e401983630e460cac1968207041e03640688fa7126a00d44988101035224aa080c4570c4e3fbc65f8933198228da01ac4570caa11d456f848d02661242019c039079a2d0c49c40318062060c0198150806300d401888a2806b00d40804151914e054445d86971165060e0a8872f117500ce080889b006622ac32a855482a304042c1889e8203225c01988ab0e3e07aa01ac579113d00c601880350a8e169c0804033916600cc08041198aa62b02080c24f117d039e678820b174d00ce01980351f49025e1888726812b012459e80f506fe1d2c110833b1ab5024e254894681230a44144815b02a212940354071837a304c131406f8d2e26ea036c0f1068a0d1c388819716610136024801d1892010a024c04911ee013446f80e70af20b42026c0490859012e002859307390126479804b009a01b40378071009202447278095012e1c2c34286870d2e23bc47d809311d6234c38f886d0572238a049cc730d86078c31981008123078c47983d50122024c4778c730d8604066ac867c812723cc036806f009601c4024804d01221f040f18219142d024608088c707aa098446581190122024c2da88d7062a040446383d504c2232c18381e30432046438f88db0306238c1a280e906ee234a1eac68508190c565f288c2858f154c20042b98306236a12ac20d0655078e12a806d00de012c0388049009a078c3e08d5511e5078e46981e3119e0404463865d0e3623fc1f0871f11b62b1447188f317d223bc43688fb0572239c5b183151195078e08088c703c60f6c46983ed07de0fc400488ff11e63554475865d08f22dc432841e383c60b1c036806f009601c4024804d0f82102446d871d07a91026391853708621c82163c1e30e3623fc4798be911a6237c47790af094e0b1c5b8867a87ef0ef417e874087ab23fc53d88f2878b198c6c54081810201aa0f1c1e304a90b1e033807100de01b40268049009632fc3578e4f11f60ae447941e38126025c0f188e30bbe1d1404a80970891078e469811900e201bc036804d0092012c06d88fb03c60e7c1db873111961a14183832303ca0b1c727869711e5078e46980db11f60e544798ae311de0a247a288de81b71dbc17e80da830731742d3825482330d441ab88cb1186234c204810191e601b4037804b00e2012402681010f82025404b87090d9a0952080c42d020207941aa8cce82030464465810111ee0d6c0c18655179d060e479835b087e2f3a080c101082e23ea080c04b00e20134037804900da040473a8183012a025c479860b0e0d060e038806f00da013402486850ca6172a08cc11911f6012c038804d00de012403681011cea025404b88f30d121c2a08cc1e3030602dc04880930232230c1ea832b06c6234a0f1c34b07aa0caa0c1c18311f6377446941838202012c038804d00de01240368e7506620e7c0b988f28203025404883f7020223ec0c188d30e2e23dc38d871f11fe236c1aa8ccf03ca113c12482190ca2119c46f847508ca0f1422e88d703c6346c2d388e288cb3d041988b0d094e0e7c468873088bb024404980b701a2046446141e383c60a1c7a2444f812a025c36184498e1223ca15cc095012e0ae221fc095012e333c0f28bbb0c5110c63a182548307040447d809500e201bc036804d0092025c02588f303060ae4727418388620fdc314818311bd10c646581e5086210b638b88f682030fdc08088e71f3204e40f288d30eda23dc21688cb08630d6c667442d8df6237a080c101082e23da080c8f30c1a08f404a8097085a0d5438581010d0a0f543a0442d91a61dbc168c2d111c5105e09088de881b025404b870b11e50fde025804d00da01bc03880490caa393c11e8095012e1c5c38f88f711b60d54479870b0202333c34b861303ca23ec1ea8331016e0f1429588d687ab0f3446943c5812602dc06e885911850ed63a48747032e0ed444f88df13f90ed62d78998872735241794391906a1772066c0cd0a150dd62578ae51e890da61b08a7e86cb060c1088aae86bf0bfc0354147828e26e218dc569027d0b36376800884af22dc43989fe811710941808dd90116021c12b42c79f1a237a15cc6970e15093e002889e836b10c43c3418d80d201942cf41618cca011402d808b082d051e00289eb019a))) (q (ReplayFast.packedGroup 6 0xfc01381330aba14dc019803902160404738811b0bca054401a876913724104055906f111500d609981c5032a00e41b18034823700fc01381c514be26cc4ae89b918f626ba080c033007e009c09981c50a22297c7e487230aba14dc01c810b09a61ccc1cf81510cce3e5c055402d9ede3bca013c02d004e00fc0ca8598805b00b401f8027032a29747d3408d800a00fc2ae8537006600e41b1810b0e46119c23d8473035202346d380ab03ce0402016c02d004e1c8c002803f0aba14dc019803906c6042c0348773023612141db812308ce11ec23980ab011a06a46d3408d81a2023409f412380ce13247c040ab809200c460380ab061e280c60483e101521bc42758001189902ae4b18961164a248a054c04900620c3c5018c0907c2222c6e386f109d6313403c80ab01521f5c3898bad071a0a6c3354101876e11cc23b800907da2fc41ca828b01c900b60de803f000a009c0ca83630e461dcc08d88f1024611dc01681010011048e2ae871f0a9e06a40918494805b0d8c01f8027037a1c8c002802d035e065423d8477035200241608125065a39c422f84d70c4d049602480310e4604347d9875d04a641041f585ad061e0f84303872f1c022a146a0829d19ed046e01f85c50b46001401387230ee60d8c0808723000a043406cc71f1f6500b600287230ee604340ca855d06c604b408d871f035203642d185c5005a119c23980d11b4e302409a8101876e39e206cc71f035215742a788f108e607340688da711c9009e01f855d00720d8c39183cd0202001401381bd159a04b408d871f035203642a1854f0656002423383710df6144c208841d1c320e540b740d98aba152c016402786c62b3401f872301b2009c1e683630aba0cac01c86fb1c320034002872314421cec1598203083e03441ed847314221c7c2a781a9023a124c222902b1e31009e1e6872d06c6009c2e28a07144215c417d8f59083d040608083cd007e157401c83630e462b34195812d023607ac23b8543185e13c42478623024907ae0808363159a046c1e6832b037a070401c803f032a03342ae85d10012153c10a846708f611cc208841d0a26034410381df1b8a05be17586c30bd50406080836300721cec0064101807200fc0ca80cd079a0d8c3918acd065603642cd84cf09a61324080871f03ca00fc01c87230cb205bc23980d1040e020a0b7c55d091a199c103844301a104062ae8477091a123c08e85430202049638f86668203081c60e80d0801b0f342428101001903361e6836302dd00fe01c8363007e00140668125079a04cc0b7c765042a1d040e08100824b00fc066812482bb014c0b78390824b00144d9812502b9078e16b82aa82bb00144db8999000a0c644c387330e5e350c0f14125809204f41878359136e1cbc69d83a90d3a05744c38a95024905760248857130a049602b87f90425033606e85651b261064738403f819a00fc72983c91b2500fe01f803300720d8c08581eb024a0572108c04900620c4c188870f007a1d5c33a415d84920e7c1db815d0e660dac108424984920572127c16d036d09267948211806201243788dc70422266c4e2885f06fe15cc399872f20063482108c0490062371c378851f14322d944fe87f10f66084442b8929134e1cbc109851919aa03e45ff42138a4a36f40da84c308a1084602480311b8e1bc428f8a190fe22cac43e8515152a2cec2d384331ba60254228415d930a26244ca8ba90b4e060a092c033007e03340f583cd02ba316439d8a21024a2bbc0248031079a0d8c79486f11b8e08441f08a0311162a84361879b0cfa1eec13a816a842301240188eef12b6257c54d85250b4e1e3452985410aa20e22092cd6b0512080c508812482bb00c4066803f03d605744d0898f10d63bec4df8ac50a2a03dc2d389651ad61bec04a89ca82bb00cc01f83cd03d6057402480310e1a1c4411d8ef50de2371c58c8dcf0d8e2fa463c89850f1a0f6c7778517101a0e5413a8b0282bb00fc0f5836302ba02dc566415d8a4e05744c88b19130907ae10b81eb06c60b8456641eb8e4604320c1c03104422eac20740cd807e03341e48d9307920d8c09e8183056607ac19940cd807e00e40668c3f03060edc18083ed0ad5060e61b8363027a060c56681eb816e063e293898683071c8c3b9810d18121d2c1ed8421076e2572066c56501ba10647d3403f8266060c01f80330632162c066837d031e26da0f1c049152a078a0c7c72f130e1ccc0f5899882671dbc09941839ce2364c01f85d7006600e41b180cd20d626e44cc803100922ea44c38a9506fe24ac4db89b3135a15cc8018dfb0d2e28644078af30a1234f2066c9991372261c54a837f12ba00c40248ba9061e371c4db8a191a8e26ca01fc569038a15ec2be85790bae00cc01c803f030603345d482d30de100fe0e282110ad200fc01c80330bae15e42bd8e710afa063c1b1906b049202dc109882684930ccc09f8e1901660e6a109cf4500121cbc3428bf5095a2f8c1ba80e50aed063e738818503ce060e0188049031e25ac4b6895b1096248c4ac89671bf60dfc2b9878d13fa204c28490030305063e024803106c60c3c066888b1b8e0f8471f818f140500fe2b481c50afa00cc1b18087171e00fc0e285690af615e42eb80390426033606689f08427012401883631ce2084c1608249049e) (q (ReplayFast.packedGroup 6 0x6e20bac2bb02ea03ba12ac36104a905d623b89ad059a05d44ae447796ba0aee4db886d079a1dbc4d88891135a0aec4d9858d14b6217415880b112ba30041b0892b050604f47788c70885f21b44d88891135a26cc34385fb0d8e367c585836f0cde2fa459b8aa3097e10bc24d82cb0fa60ae215dc9b711221dbc4368a5b05761afa224c95d006e26d4224830f1b8d11ce546812d05390cbe01b832f136911c62fc8073070911965b1895c883705c417d44138bf20f144d643df825a048c08087b50ae61cbc66284c3170603e205dc0bb0a510cbe1a88357128a243c013897285bb338c16e42cd800a00dc4da885b0e861c7438d899900220c3c0df84131f4603f61ef88bd007a1b3c07e41bf800a1d0c1b08e73041a103c1978445130e085c643417587e21da45ec83b71bb60a3c0f181bf02ea0b321b2c0f706860a4e0cb8b3c83bb2a6c2b983a882130c1c6e387130ba61fdc1a18ae7121a15cc2a2828b1679032e06589b8813f19545578d25197e1aa43428585021101667298c36802f11845008ba70caa362c2b28047013e158c74c855508c228043168aaf002e081c692871b07e61aac3b980df00b205f40bc832d016a07741b281e306f60a4c08341dd9d3a39f4212837a813f3a642308655155e027c7af84ed09a1005e32a8d8b0aca011c2308a010c5a2abc0ee8c6b1132005c50a83658caa362c2b18e9908c22abc1b284650ca211e420d44658dd2134432484908403080432b8ba483071e740c144638d0a32fc22ec73101be36420cacbab0bb61cbc399819509820b4a125cae7130d007600e80210495114e34f8e1d0e61113e096810106aa3872224c90f12ba0d5c5aa83e1061e0b540054441860e359221fc0790fbd10ee359874085cf082c67842e58a3a023211cc151101108de11b823905ca0b9c616425584aa2db422f8e70844308840d9415b82b60e5a10fc21f06810b7e551812d2101015e28480571025051616f814488671f3409a4431827e1f121eac0c101920f52143c6d90529026662d8583174e0a2473780b10816026456640bf8b2a2e9c2c18287017d0d6e1ad8b72885b1b4c09a4381870226da20ac4410829106631d89b6882f22645cf441588fa1962031c71100c5103e739846301090d4e1a98b54881b1fcc09a440994c204ca073c6630b2e039a163c663058e039e35980e685033b4414040ad81be02b403544019f2218ba1fdc9451b8a25721fbc6cd1be21d1a1f7c6cd1a921c12098c60b026107be0f783ab16a10fae4f08351129909a63478268826304c44f043d786a20c8a159c6950d26040212fc2e31ff904a661c8129126d095e3b283f107ed03f63878355007a0acc3d0813280c737cc2a240378e2a018c38c8037186e051c38b89af156626ca07dca4f131900de031871704ae00dc43688910c162d7c12f84d5135d00de1eb823d01f6018c38a81470e2e00dc07e43d784ae018c12f892a87ab04fc08043c998f226821d4c12d0201095e0318972839324c46b7892e81f716340318715028e072412b80fb136d095e38b8063135d025e1768e5f084100c60188096812b00c404a40498092095a1cec0491a310e460248c4a80bf0124018805e826f012409b400b8062012400543898062012424e4387806201241c34385809200c42b740e180920382097c049025d06ce01881b286eb00c402483fa807b00c4024803c86e3012401886e486d700c40248d9c84d3012413443178062012418b4187806201240c3435980622bc219dc0491ffd0c5602487ce808301240204301806201245db42fb8092105217ac03105e90bbe02480310c550bae024803110510b8602480311d610b66018804905dd0946018804904a10b5e018804918fd0b4e0248e5c85a3012472d42c18062012443442b9806213ba15bc04900622192159c03108750aae02483d6853b01246a342958092206a145c0491ae109260188cd4848700c463a4213806233620ecc049006207620f5c031009232ea0f3c049006233320e6c031009233da0e5c0310fd506a60188c2a832b00c4683416f80620124626416180621e020a8c0310f0904fe0188a12826b00c402489fc826700c40248b64825b01240188a18824b00c4024878c824700c4024879a80f300c40248078824301242f940578092015a08ec0490f31046e0248a1a8203012457940bd806201245f740ab809200c43cb408d809228e2031c7190e2e023409080ab0e321c5c03181c90e2a40ec0a340ab81561c6438b80630b02040438a811b014e052c72f81e720fa0fb400483db028e394c5b880bc8237040409087190e2e018c2b185810156072438a81471af2072c12985a71ca60bfc0b084e31812052c72f907d07b63812080c7190e2e018c2c080850e2a048438b871900c607240e5825301561c540a385a70e321c5c5e38fb3162e0f6c5ed86c31c322efa062c975048625c2055c715028e1c5c38c812100c607241298cdd039502362bc806280ff36d426480be807f0c3c4b4403593ba274c2fc80c4806700141e6876500fd00b6501895c804f00fc38f8363007e009c0e280390e4600b40d4857b1ce205440468fe7065a0cac08e85ed05b100b61b1803f004e04cc0e281950aba00e43918033076e00d43b4818d02a2199c4dc85f1005a3684180841f07b60fbc3a480090d8614e4570867a8067) (ReplayFast.packedGroup 6 0x1e740aa812512ba200c80f890f0e3e266461b8149166100b600689b1005a005c4d580331372020c04c824b12b9020e019802d0c6601fe38f89871372005c4d58999027a30dc58a8ba91662093c2ee402d806626e44d98037136a216c4d786cd005a24ac1aa82231bfe26b42df8b0717d6190c1f383d30e1a10e42dd89871566149c15580a302c100b64d98033137226bc366807f135a2f64016407f80fe02dc00689b1136600cc4dc89af0d9a005c4d58037136a216c2fc802d0132261c5548027121e063c2b6807305a101fe1b08acc8067005c1e6800d13623c443b28987042a001c52d8169030226b4342825b089a112c38d89af14a217e40f2883b06660adc1b0892a801b19a400682b5079a00344d68017017e266433489ab10b626cc0418b1903c207944dc876500661d045d38127033a0ac40a1834b06c202c4495895d00fe07a4187851b0a3a05d41a1400d802e02fc4cc89ab019e26dc077895d061e2b141e68017133226e43b283290e820f4c2cd86b5030205f4757800d011603341a583db145a243a077c0cf136e005c05f8999135600643b289b3163226e2067c60d002e02fc4cc83191356216c197800f028a08f45ec895d061e350407783d902421f2c0fd81770c12173413d813d03b6089c06789ae82ef35040778101061e0d640bb4145806e26d400b89ab065e003c05f899910b624ac013814303ee17340a2895d061e0f640bb41f78e2204f41a2809f05d1051605f8037136a009c0a1890f1256005c1978999135607f40fb8b3110e230dc1f88ddb04ea051410883d9173a3594204846e8423119c01b89b510b60c4c10886c307f20a1c4d7418d876e0d8c80f832d168a261a0bbc1fd1a8203bc18b417582c20b82077c6951a6502fe05f89b30cd20c64077863517d231e41ed895d07f609d452389ad17b21c7c4958ef1135d03be38e89b8817f26cc57189b680ff26c4141895c802701fc0c689b700fe004c05f89ad02ea03bc4ae4175865e00dc4da807f00260f6c0ba89af16c60c3c4a28fa30686081c495871d1c46050a05fc32f006e26d403f801307b605d44d785f9017e25745b189450e3a266418788bd068624ac0a181ff1c4502fe03f80ef002501fe0ba801307b613ea009c07f135a0e040c689b902ea26bc4d98c7b12ba30b45f690211b4a0f1c009407f852601fc4ae8177128a081c15d86a9017d0aee4db846308c218ba0bbc9731e220f7a03fc29117da40840bb8cbf00fd0a4e0ba829312ba30b45f6902102ee3694009429393720a4c4db8531017d0a4e0ba89af002e26ac42d87891c4e0f8c096829d13650636788897282eb1c6c15d8017135626e479f89b902ea26dc01b8017031a257400b89ab04972b1415d418d852214046f0877882eb18cc334815512ba2d0c5f64155861e0f8419780171356216c60485ad0b56371c1ba82ea81df0fc44b94017802e25ca046c1930525012e33182e6802f26cc0ba89af01de26e402586c3002e251442d818d135a05546ff8aab02ca26c438e84e113320614832846b060e02340e1c51d0e2505967838c970d0e2c2c336870502ca2a9444084c6831b012c07789b9006e26d40ba89af0e3a266442d86c3007a24ac5f5906501de26e400b89450e3a26640c684470abe15a4125890e831b22444db8017128a26cc190885b078a261c58a8d4307a905d6077871b137103be4d9804b0d86005c4a2885b085e26dc397869f0d3a1fdc08d8749009610bc4db89b30e5e1a7c34e817501de26ba0bac9b300961b0c00b894510b629ec3a38733032e0eb408d81010fb60f9c15c812d0e1208d4111839281df1b0c1f3871f0769036e03982ee81a7222c16a80eb011902461838dc6809726cc0258091136e036c0ba89b1012226dc00b894501a624ac4488c971359034e00b894512ba0c240ba8091136e034c4dc88910e3a1c6c4cc8b5f165616344c340d381a6175c07740d3812226dc025859101a505d6048886d136d03be1a5836d08910246077804b002e18ec4ae8c2d0e5e1a1433d867d0e660e7c1cb8081851e0a240488009094212ac040410585fe2172069c76f15020d2421081c306bd012e01b89b5002e25141a8804b020a26dc00b863b12ba143c1d1404b81a6012c08289b902ea26ca069c037136a012c4dc8105136e0f6c00b89450bae216c2058411136629ec31d895d06421d245f4874b154218d436a83070de22c141a08133026a002c074821917e603d429d871303ae084c3cf842b06361fdc05b81dd064e261c0f290d101a505d601b89b5136e0f6c00b89450bae1d243a58aa10daa168c18386f1160a002c5f981c502ea17dc2b0818c820b26cc02589b907b63fdc3b7810487470fb41d1404b87e2257420c886d0e3626c44d789b31de224ac3b4871d13320f6c00b89450b1a21742c88e05079e012c4874419802e10621efcb63136d04165f48105136105d61838037136a216c6fd858f130e0c843fb8b050de20f7a00bc9b302ea005a15dc71f133105d615d817513720cbc42d83e1061e2a843788472802f0aec23c89af12ba1c7c39782bb02ea26e423c89af1332054c6fd8ba9025a216c34b869f0d3a26b40808bd92006005c4c3447b9be20bba23cc037136a05d44dc82bb14f61b343a381971ade26b42eb885b1bf631ec4ae8bd9125600f423bc223059b08d417741b98316))))) (q (q (q (ReplayFast.packedGroup 6 0x1052126c5a70499055e0329018801b055c006432f8b020032194c58900190c6e2ba800c82b30564006415f82be0032188c4a300190c262c3800c860316dc00642eb8afe0032174c57d00190b9e2bd800c85c712b400640e1895e0032027c4a70019010602780e0803b0074020409186a2024210fc3e7043d00ee32e803a85b30df47d942c38fb2063a15dc01f07a901ee331807a856f008c1b542b580d232e2148c66320710206148808085631ab419e42958c620632149cf0502d90a368278186850f3cb405f42839592077a13ec4571ac509e62e2800c84ef15dc00642738de627a2133c357122900de01b8cf484bf00dc1f5425b806e3c9a094c0370251095e01b825e849f00dc171410d806e043201fc037007d012601b8048849700dc60f4035806e00d211fc037110d08a601b83a6842b00dc78d4211806e3d1a0fdc03706f507de01b893683eb00dc4e141df806e21ca0edc03712fd070e01b8778837f00dc4f041b7806e0de20cec03713cd064601b8772831f00dc4f6418d806e26920c3c037132505f601b895082ef00dc48d4175806e1c820b7c03713b105b601b89ce82cb41f4006415d806e39b44bf4155832602f20a5c125105503fe07f8982829315946c54147847e06420a2c5830019050e6e1800c827b077c1334127886609f207ec005017d03be2c2800c81cb15e40064005800a0032067c0e5001903360a58968817f051c4f740a99b42068a052c1f3195a0d6c1918171025d028e1b28134813b0a5418681c280fb3804397400195420c3c054800102dd00b63868610802f1c4c2dd854480270c340a8400d92e600344a28037136a004c4d7807d0e3626e40168999002e26ac42d89b3013a148405189ad06a20c1c16d8ba910fa17742838505026a04b43f980a5035204bc0fa8bae814b2e1c0b683248147004c04f89ae813b01f40068945002626bc38d89b9005a266400b89ab1752261c6a58c6d036d023644a816a80fb004c4d78017005a1c6c61b402d98e2004e01b89b5001a251400b89ab10b600b40518987011a14dc00983db07e20e8c4dc84d9060e0d445828341045201f42d682d102661ecc6628ae701f101f61ed80a48027004c4db808d0146261c01683bd001a251438e89b913661b343a389b90d9a005c4d58beb072a09d41cb885b0b5a16ac04e8e6f017e18fc583822905a224ac09a833b135a05e4331807c817f00dc4da8351060e216c3018dc7026a33140b0409d9362180404e40b185a21c4a04ec9b9002e26ac2d589b10dae1d2425e86750bc63be4167843509361f4c155408d9332004c4db802d002e26ac04689b1208a095c4dc408d802e26cc0168013136e023412b89b9186e0292046c0a3130e266400b89ab051a04f400989b7005a0ef41be800d128a216c04680bd013a26e43b28a69135a37fc19d82cf026902763a1809c8147004c4db802d1366095c4dc86cd001a251400b89ab013a14dc2a98a7b0e8e065c2d5830707ce04cc5308099044624ac2098c470c79026631f86430c0611b2041c233030d00b6006894512ba0c2401689ad0bf202642628017135600b44d685f912ba00344a2871d137231444d98ab307c61e2471380831559026604c89b112ba004c4db8f1118fa26e204ec9b9002e30dc5594099805a26b42fc800d128a26cc3628164805b0264016895d002626dc051809d1361028e3b286a914d22a04264845f080102764c38013136e1d944d9809d1de224aa04eca3708ce1b143008013136e00344a2830910b608f404e874108761a140b48bb50e0619bc38284b904f209dc18a409d8cc600344a28037136a0e7c5408dd708be133c659890e8133004c4db800d128a25741848017135626e40538663013a26c436b86010e2618f45fe83e30f12389c041c409086d00b64ae8013136e003400b8ba701ce0f3c35a8dcb014d004e006894508ca26cc00b89ab001a25140098987005a1fdc42d872f1a860c8408d81010066020c5f5824281071c4c29386050c060f52019c6cf060100b613987328027004c0068945002e0c843fb86cf1356216c397869d02360c02009c013047a00344a28017135600b403f83210fee00ca03fc5071a3900ce197885b062a0b0c1628b5a805b1c14342869702c626b2009c37d125600dc4da800d128a0cbc00b89ab10b60c1c77882231b5e07bc1a08345136226b40c98013017a2fac58386030fee0b64342869d023a054405080a308b63de2006c017135600dc4da885b065e00cc4d7808306fa26cc04c901f121e00344958223005a1c744dc879d1c4e1b345598b070c860174036c70f0b76018e07582d6805b088c4878017135600dc4da885b1332050c031803d00da02f2006c0991366020c01989af005a26dc00689b1081e01fc1b44063945a0d1c387871106220c4c031822903fa0a5204cc9b301060df401989af005a26dc01b89b5065e005c4d5885b130e2d744d68bd91256088c04c871d133204f40c6803d17e607f405e83468133088c4db8037136a005c4d5885b13721e747138dfb15661ccc6a1844f00ba3c22045c2a90fc6203c0ae83ae810726cc4ae830f005a00cc4d789b7006e26d4197800d1362216c5ae8c7b135a26e438e8999037e24ac07e8a2a80ff079454f89ac806726cc31980330e3601fa019c71b001a18cc01689b7002e26ac4dc8dfb1b9e) (q (ReplayFast.packedGroup 6 0x3c52164c55d008a23d41a741059fee041215fc28915ca0e8c18d904284fb0b8c1d142718c3614aa137cdfb0e8e0ae43a4412b85fe0ee4144812a838b071413783a3074e0ee470b426f85c6055c1d340758fb62064179807500ee16ca11cd06f0c85056e3758e150cf60b8c070804f0746002472f815a83fb1b5421641859bf61e742168746816737ec3ce87470da6072a050c6e9059101c6131867a802b0d440c2893d0252028411c839f00b2096c1a580450cba1c7c0fe8947038a15a41bb820116ea09f40598423073220dc13780710bde00520fec35101421c7c254800512aa07f44a98847032906161a8800512aa02841f0871f1286061454e8946830b0d4402c812901421c7c4a180450a5e09c4146800512aa07f44a9884704b60d2c0e28569171e06141bf847284fb011438f85690fe908060e28569040109c61a8827101ca251a138c35104f907f60a2812906a200144aa825b00b208e41cf8105128e0284146871f03fa250a082c76f020a427a050c23906a200144aa894b0a5e339c0508293177a35bc1a88aa9155a08cc63d833500820ec43a687e309ce04b417485ad128d02861a8827112a60afc050806b02d200144aa852f19ce252c11c88471a8631ec1698df705f509c615f83b501430d44002895519ce252c050827104bd02861a8800512aa14bc673894b04720e7c4238beb18f641d43a4893d07b60cd41f48bed0c7e190c11a81330c06119c0a880a108b2129422142bf82520d44002895519ce08e41cf805b04b60bfc10582bf071e097c144882e871f0d44002895519ce252c138c2711df10da60928825025a1cbc154808b0d4a350419bc1cb1c0109c619a874884c7013c035423984720d44399814512a508e61a8800512aa098c673871f0471098e13183510e66254c184832904e10a5659b825e84e301ac12d8351025200144aa8a03127a0ef41a58b7b1c2d098e12d805906a21ccc4a9800512aa280c49e81c104c608e41b4825b00b204a4148825b069604a402c805b06a20ef43a0841d008a1c7c138894b03322be2131c3510e66254c002895500b2096c1a582390a6e0a544a381c50ede098c3a48a0307b624f41de8422852b14bc1a8800512aa37ec6e7879d0266298414a894b19ce1d2419a8098852b197409441fd812632c40fe83370e9908e61a8873312a60164094825b06960a540e2876f04720f3c17f8428852b0d444a1800512aa251c04981fd0e8d08e61a8873310ba254a0f6c37f175204d2098c3e707d2073202dc059000a0a1c098819d02fa016c149838f052a097c11f8b470d0a07b40a2818683db077c28a85190a2e063438f816f07ee381c30b836f03da08e4263429582620a541c743f9958a0632098c05b05260d44297813116ba254a098c351025214bc12d829504be0fe44a3876f026221721fcc351000a255402d82930bae2fa459b833501261c7c554894a852b0ca4503427d800a25545018ac519ce1c7c14a426390da3392100c04516ea098c1008fd708ea09f21e8c21907f10d965b180cc869f157413142bd808a198c719405b800a016a098c2ff057a427a02dc12904b60d2c14381310bae016c0be834f02ee0e3c359873b03820f4421183db03020d942ae8b74871f1a14397818e80b70d44342805b0d520e3a02dc1310c3e096c20f81c10a5e0d442eb82870d0a097c86583d100b60bb46d6894b0e3e432220fc52f06a21acc65f895315c6097a098c25b02620d444a3889116ae254a20cc7311a861c146fd82a1062904c60fa841f050e32fc098825b02fa0d3c0bb81c502520d2c210806905fe10643a44421997e1acc67e441f85d607d220cc3db07c2107c72f80cc882b0ee42c744138b5a16ac3a2870905463524207c43f05ed1026366863d0e262acc28b85150a32139c2d683428803090c29442c985c619ea02dc34b0252096c30f80450cc60b2429782870852016c0c8871f0d520a5458c825e80e315a40e280450e3e08bc23a8071171d00562b48045092a123c0c085330cc6005456c41fd8a5e0a3428a86cd19c61b540fe8d1b0a2a04cc530881f0a49090629086c70e922cdc0cb871f1d9617ec343861506de291c6f8824105961032073c9d70d12276a025c0e700950fc60c6904503e9016630f817d069e05da025c0e5013e0f7c00283f10096043402c8d2c87e31a141f843fb833a095c59b43f1821a1cbc7728d2c87d7198c0a443df8cc615521eac62113d50f4e1d18396874f0b9c175806a86930f9c096403783b600dc1a483471122063a1afc32d066208340fd403781fa0d7c1d38187006e05b438f868507a6111469a43d3967606321e3c4d3076b0ca4035436584ae1d2a01bc1db0d0a0d7c0b68365006e0ca4184806b04162a4a01bc35f02da0d940df816f006e2f640be81f5031e1a4c34a81df0fee046c6a78e270f3a0f9c09a4037806e0ebe50180cc86cb07dc1b281be874f05141a3818e84eb09d46ed41278596049a1c9c16f033a06fc77881f6870306741bdcc7901990de632b87a286eb0ca41b4413d81c604f21b5c7410612359a1b4c30900d504f61cd8bf102790d965c0816e86bf18341a443599346268434489a6869306fc0ce868702d90d1e0df868903390d0e23682258ffa200c0b0822502490cf626f8dd305dd0cee38284c10e110bde1c982f680830144020433388fe) (ReplayFast.packedGroup 6 0x308c09c8070830b339c583894a8273308c3d58ab31b9e1c7c0cc8931139207cc201891480e32e643d5898b1282249c4859033060e073c3788dcf00e20612052c9bb131224444a38061125901c609682130149008e174813900463fec038830303b335140a7c71f07f901c6011813905d205147fd83cf0b4e0dc41a08ffb0b5616b41fe8a030081008e09c82e9028a053c01189cd132224644e0830312ce0f841ab85ab0e3e275c2fc80b0804704e401182e9028a01c41748139029e051411e871f02ce16b42d581d905e6010463d826685e7256463d898c83b3059c2d585ad084201045468133024629c43dd808d98f638fc445830f07c20232020cab912c2241c4b186cd046637fc02082d106ce0bca0b3c95f18f626f20a7c2e9028a008c09c80d900e3107450186c300e104e6001802306c20514208813c80470ba40a28283029e008c7fd83cf0b4e16b42d58167027207641a0c71f079210720ecc3fd140610a20b3c3711321008e0a7814505d20054141800306fa040c0b381d90b4e16b42d5813900460d044d081e71d9504e600a89cd13be253c48c85fb060e031c389809110c204e2011c2e9002a05140a7837d0006040c0b381d90b56008c6728949129a367c13d87d304dd008e1748145002a053c1be80030206059c141871f07fa2d7c01181e7033e0b2620489c883cf1a1c37a82c88047272c01189d483b30a0c00a81b3139a277c4a78919060e0b6c0638dd705aa28fc80d8747054a1b6c0f341b38506005459b8917129a0c1c16d8dd7147e406c15281b282cf26ec4e089bf09b6251c37a8398829f05141748015050608f42088b1d0672053c647841d151a280c3c48dcf0d9a04cc538838b01263b2c2d38745130a059c2d4822a829f0ba40a280150506104458e83390cd2107c2d685ab08421c7c214838d151a06640ec812319421eec662814e871b005414189cd129e275c04881ba83b30ba400a8283163a0ce421485ab0b5a2a340cc80790fae280c3a286cd03b20e344e483a10b5209fa214c96112ce258c3668022884326444ac8c7b17a9107e20880d8827b000c1e68a7f027a2b32038c00306c20f341948fbd00e110767f88f3485b3280c16c8745178d0ce64dd89c10672257a199c0e10666110a208c00306520c24503834f80d60a241a743ef8006165404243eb86063f421e7c5e912bd0f0e48a8913185224121c1c38313150ec61d8894e8777000c1dac3cd1c4108061b682008763253463c893c8333252c0cc8ce70c7e29ec55981970041075e40581d71c7d0c960cb84e70041030639680c10ab60c9415283b28707263c4a081031d7d0dc64c784cb17d10d2e4a0851512850ce654686f107c23024501888b001607f407a853b028d0c7e0a9830704be2cac6fd85a90bfa04cc53081511a2e03d4428431d90da000e0028002855f1ec409a80f90881070e3d08370837717e471385a90e2604e61248134800f001c37a85fb0b52090c389830d056e14a418e8ec6818b17ec34881f10c2d026e124871280430b44843400796360c7a001c09b05d2070c4c18021000e25d449f836b12ae06ec001402180420ba44c18145109e25bc4ba897d12ee331c4bc8023955217e43a483390811008604d82e90386008400381390cae029c1b5895680431c7c1748983028a25bc4bb884f018a25c428a8ba90129007e011801f0042379442342838506211a0f0ca9510ad026e04d82e913060d2c1fe81c306d6401a04dc34b16be0ba44c183fd028a25bc4bd897d12ee0abc4bc809b03c234b4523879509320fbc31f837d03aa0a6425a427b87622c2a0f0c84f12ea32dc4bd897d12ee255c0f08a470f122a343a4838304f604d41248b6e8763131c1b7434b8e3e0d2a0f5c13503d609247fc4399859226fa1c7c3c30e810dae1b5837786521aca1a5c2e9130632dc7d8434199ca024c3a340a9851202a218fc6f502010c6e4b186f712950c2e4c6894b1bae245202bcdd300ad02c64b3886f15220c3c37880b083af075c115428786760a1a179c135025a046c097844d1c0d0b262d48126852b06340c48186851b145404a428780ae1c2212fc5b101ee2cf2038ca0700e1052e0a586e283830c3c378800a828f084c3894127966e2fa43638df1032e049a089d0b901c635fa05cc0b901d6044a009c30b002501ee070807a824f049c523410586f22e9a04dc977055e185203dc4551ebd016e1818be9134101660a3834080770edc05086eb074600240af8396802b005407e801500b2097c01d818f15c6067202cc0150076063c0ce8287020a00ec00a805b00b204a412d834b00f61c7c100825680f7198c5578291031e06743a1804502fa0d2c0b786cd16c603343a483db038a064412b855d051a070403d806b01360a4e0278658851b108c1dd82c8820b00540ce81050e3e2acc0b74105802a00ec0c7819d00b204a408283eb050f2d741494105802a063401d818f02fa0a3428a8527063e1cca01dc145000a0a1c18d825b06122a0400a812900b2016c022819d06960ca403582ff00761c7c164816f05e61b343a084111bc20eba01dc25b02520c24194806b05fe1d0c18d8a8100b2016c0828045002a06741a58257052a428c01d824b05e60d3e21382be866b033c1cd403b808a197411880a109e6002401d8b7c8637096c184812900b20a441da42f39ab2))) (q (ReplayFast.packedGroup 6 0x177416d818b048e06a20a7c30718c2178412381ca80c3051c093801f05d226fc0308f4317d204e41ed83750caa39ec20b8628828f016c082801e82731cec1b54127802a016c085801f05d20364093896713820fac1f08537181216b40008d44824f007c06c8b1d0d5200540a2805b05d204140538f2b00c2248c49e884b198a049c18d86cd044600f45838a2b0c86180c1f48dcf0685049e69a84450e3e3d3206cc6a900060dd418480d8820b000c06dc29106e90186266894680b7007c174805b12320514647806101b6253c00c81d881b70ba44e089df0f3a2644437801f0c1a38ac201809101b6053c50140db854a031c3968ae7198a147c295870d0a2e04b409981250fc6208c0a8880d0766074426380530d4e19ca030c14500b60ba448c8c8f1322007c00d894f077624d404a871f12ce3ee44eb401b818e006c201405b803e0ba4030814501b6041409c80191ff6169c02d871f20c5016e7fd841d07c2016a00cc003079a006409e840b024d04e600183cd137e0f3c5f483db024f0e5c0718e4906e9041600180db079a0ba400f80fb86ea083c13540db85d205140308c230f56007c00180fb01b604142d685ab024e169c02d84a9194a2434494898507ce031c20187670e7604d40f282491979049e06d814500c203ec08285ab0b5a007c38f83fd1f42049c4a5894d0c020302093c60d024e3e1448b4127818e2b9c29582710a2e11446fd840c820b2cdc0d9898e81b703ec174814500c23d0c38f80da81f7051403082e9014e007c00186a906ea0c2406c841d00c2051417480a70006007c3548375061203644918907127a1c7c795831b0d9a088c31f870d15cd036615f82e302ad006e0f2801b19ad01c6194809a80c3007c00183b5047a007c30682e900e2018406c80db020a169c2d685ab09522684486898500b60f9c36380c71c56100c0968125054a1f1440681f90a5618240e884bb0ce9036e488894713362bb44c440d980c2012c00f406185d201c400f80d900c2104416c841c81b31aa40b14071803e01c404680d907610236046812681b3007c046807101b2036c08280fb002a0a0c1fe823d003e049c58e902b0826141c33186290d0a1acc3828169058a2ba418a412786d61cec549410580063fec0d9810281f7007c32b808d06ee18a206dc2c7003d0366038853705d226fc0a680d9137a1d1c3008a7b032e0f9c06d40d985d2251c1838911002a007c32b80d9131228ec51f81e5003618b206cc01f05d201c41e784e50e760412038c01f00e20236105837480e3007c3318f9880c31aa45b48379078d008e70c80d101c21a0200fc0030046009c00f80d912ce0c3c17489c107d605144c88c090e3e16b41c6401f803e03644b083e105d201c200fc0230006009c0a282e90046042c06c8015003e1cb403080a715d63cac491893d16a2155c2ad8c431ff2017a030c2e901b2005458e801f0672051411e801f1b9e37ec378812d026a04cc3f187b914e2023449e806112b103660118003004e03644e6841113be17ec17489c1129e0c1c0a289911656268c3ce871f071903660018023004e104406c89cb05d21af40cf80fb125e1d1c7658ef10e3e272207dc9cb05d226ec001814502062cdc76588630e3e2d7c16440d98822008c174800301b2009c1be8003002a08b40a280fb070503660118003004e104400a82e906fa03640018145020603ee00f8dcf1bf61e740968125026a1f8c406806104f6253206cc9bf029a136c4a386f5148e2c9c0e8812681af109c1d140c1830a248204dca070006028418482bf00d5018618385a904923fe438980c10425010601380028047018401182e9008224d44b3830f07c20fac7d1871f13ad010603082e9008225841f0807194f627240528c088083008c61182e900c205143d58071008210745018e3f11160c3c1f08ac50f1200040fe8bd101d624a4109821b0135010661180710f5614dc06c85ad0b561c7c2108041151a31ec71f888b061e0f845018001026a24c410d80eb0492051a038c91112be059c5aa871f1335018601182e900e201844ef89351702275c0a2871f191d0186038802305d201844e5892f1de22cdc4e480a58e3e3b2a030c06100e2000c01182e9028a035c4c789bf122e029438f8d0d1341035e5f486c707b609d452340a587fa2d7c5a4406180e20df40118c2300061cb40db806110de27344ef8935129e32bc06b81f304d1018601182e900e208b41be8c23000605141c18283036616b42d580610d7a272c4898949125e1d24063862507ce1d9c0f5406180c233940bf894d1ada24841fa8dfb0cda185c33780c503d212d2030c1e71266018448b4071828a02540118145027201c41748023028a02942d380fb01263b2c4c2892900c2243207dc071004603ec0cc8913129224bc38f89c900ba2b9a0ccc0fb0046308c0cc8905120607cc38f85570785066607d807105d2008c0a280a50b56308c3d58dfb0376018438f8198837701c41748023028a02942d68c230f56248418381bb0e3e24c207dc023028a249c38f8a25131a03ec58340718046051404a80710273273449a8991129e018448c409580060ef40a18329061201ac1448e6f0736102c243407185d205140118c230f5602940388139039e243448985150f3a02520e7cd4b1252250c030899c82730ba40118145014a) (q (ReplayFast.packedGroup 6 0xc4e689d10e5e218c08d80330ffa274c452879d14f6373c72782cf013100660168015003100b60158005009500ae001802b008200b44a4800313a226ec4e687f70642350c2598dcf0f3a37ec727402d802a00b400cc019006d00b6002871f008200b201bc003006d017e002875c808301044c5899100062f9a02dc00500a7000c1b94041800a000c020803f0bae0054029886313a227344e989c90fee0c846a18ddf14f6046c3a3805b05560ae40f686430e12088c03a405b80ee352414340538032012e0018ab90c0e27c44ed8dff0e920c143a385f90649012628a8dfb000d0106001803f002a01044e889cd13a61fdc00189d110c60c846a18dfb023607b438f899c808b14541bf805718c2001a020c03f0e3e18cc00c800303c227a44f8831f134d00fe0018949006f254c5ae894e806b37ec398825f06fe001c09682a1101e37f2017caed031900b600189c513e21e7443b8ee5051a269a00dc003130100666ba80191fda00b400d40198e1e1c4400c402d8e1a17fc2fe8c43057600b41934023875a324200cc5a90e2635d43fb8018803f17e403985c30709006e2d48d750fee334408082430e26006618682b7216a1862003c46903b9000e17481450006007c1e6801b01f6001c02580bf037e0e0400d801f005e006200dc007030e05b400d803f019a008c620816f0e3e095c003824f0036092a011c24f017e067428a818d0e3e012200dc035003e006c0018143012a1cec1ba83631ad6080c0118acc806b0014003823f037e00dc0b6801f017e06741bd8003079a185c0f28d6b06560cc40718a9708160ffc089838e803f001401a801f000e06fc05f8053000e1c7c00d8392806b0014003816d003607dc05f8041033a0844194809b00690106003817d003606fc0fb816d192e067200fc0070082006e00380fd003e006c0038003008a06fc4488053800e0fea00fc007003e03f2025c007049d007e003801f02de012c0df801b05d20fc2025c00701fa01163a1800700360c7412b84110495007e003801f008a06fc003801b031a03f40fa8b190339011600f871b000e02fc00d81f5031a104456280cc803f001c022817d00360c7411f858d0529006e00f83ef000e000c00f83610036093c0ce80bf007204f40668c79037d006e003824f033a1c7c00d404998f605ba022c0030ede0d3200fc2e9000a0114003801f037e001c05f819d011a0dea022c007033a05b405f801f037e07d40a28187047e00dc0be80150e3e05bc83a83f7168e146428b8b370b5216b4024404181b2084201ac16f0d9a1df200fc71f000e067400dc0bf02de1044004cc7b0199001e00282e9003e27ac004893b0036000c00383cd006a277477880fb13c900d600d80070caa12241ba401b803e27ac4e9800705d2002449d8355028a265c00d89dd006a17e41118b070e020c2412281e50c260a7a00dc2e9003e05144cb89d3001224ec1aa89eb000e271c0018027123e006c4f28f19166a2c6c062844b0e3e274c0f4899710f626a410b825906ce0c5c18982c08037007c0018007004e247c31982e9028a265c4e9800912760d544f589c710f601c438f896d1352085c12c830f1a9603c45168c4306ce16944288d6502660a2c53081f11a2e2e22004c00700060d841e68fbd06e9001e003801f05d227ac001800913ca006c49d8f33077a3bc44ee8655027234d4314845706ea226410283348037000c00d80db000d006e00f800913ca001c4f5801b12763bc406589dc80370ba400f89c712aa247c00480070c1a27ac43d823d0036265c71580c708060a9406589dd07aa2fac13881f90f8a1f2c1218ff90241006e004804b000d0026003801f05d2002406c8f328013002408280068013001c00f8955123e006c0d84007803e27ac4e9895505d221ec00a800913ca1a1c0a28997000e00d463681108013007c4f589d312aa0ba4183801510f61cb4020810b028a265c004893b014e07cc1ad8d570646156c064805e80130ba400f89d3008205144cb810b0cd227ac4aa8307002a271c43d800306da10444b68ca1008a016c4d4821704b2020c62189dd0cba08c403080930d0a1a6c09780a10722014c0048ba3016e06f40968a3101d23592049c2dd03861c12030c23d05da097457b82970629016e022896d19420db418389eb13a6271c43d855d0e3e277401a8e5904661a64097811b00a602dc5ba8141035e03a458285dd05721782029ca8910c2184c200404185d2007c4e3891f13a62554183801510f610444b68aff028a265c71580c7147e0e84430802d1b7600d430a871f089611344d4821704b20c5a00fc05b0082007a017c00306c60c24835401f828a016c085801f05d2005409380611382253c4c8879d0122024c1b583750e76331428f81330f66051c49a80530606169c07c871f005e382a029c51f0bb6177416f80530395051e437820b06f232f44eb82d11db9024e3ce89671a8a0f84562800080c301840a282e9028e049c02d8375052e00541418163166e2c640bf814f1242024c7788d0a829f1e746e78b190216059c662814f1b9e37ec15781a901923fe43b3824882ff3e8438f898482cf2c645f48b37124e24a42098dfb03521c7c7fc893105a2285a0b1c01505062534499898f198a058c2d385ad0b56268438f83fd169227543018223044a02620b1c3070bb6) (ReplayFast.packedGroup 6 0x43e08589d7129e02641a8893502ce00cc29b8559060e088c7d18e0b07b603a40c9810f1322001418089eb0a9e41d411a8467024619043da870d1a5e149a087c71d0b1e10545268edc8133005411e894f13ae00cc2eb8b6312ce02640768103129e21bc00289eb1232006430683070256100c2e19075060e1fdc063810f15621b7c2738ae70e1a146428b8645044e10c40fc410f824604cc3e1879303720452076c0e50065026628689d7006600644a78b6312ce21bc04b89df20ea1fdc09b872e812f0db40e240418b620f943a540338066010405b809b011a023c04a803706ba0c1c04b80710446382c07680eb01320306002808281332acc713805d05ad025e0208033012a08f4002808f006e026c1ae808d021a051c0a18ab307d20f9c71384130b4e04cc2ec879314c2010c0c18098808300cc30f80970082251c42f89bd138224b47228911060e2d8c0f78fa30fee0d1407680eb017a2c1c5f5860302a2350c08e4041812e00cc30f8041108e00144a58905129e25544908ab30182088c2d685ab0e1a1c3c10e82d68083025c0198005021e187c020810c821f187c4eb886f126a246418381ef021e0014086410f84460d1407580ed1f4608d41f382d705ea017408785dc812f001404b4185844e2fac1a280ed0711025e11e80330c3e043404b8ce7128e252c482894f162e1d1c53d83e907ce16ac09681330f1e29842098043013217640c1c33f022d025e086823d0066187c04b82830306315c4de89c11222266c5f5830701e237ec16a8345178a18e404e41838c3e0a0c3fb81850642060c48a8ee30441061614189d712320c0c4d18e27060e03c43ce8b3114ae0b941a24097821a08f429b809710be315c4de89c10e8e29ec0cb83e70fee0c84094c1b70d3a11ea04bc10d047a025c14187f702520c846e781831bf61e740d941838d9a29ec03f83e7036d04a63fb82830032275c83a8e27060e003c3ce89df026a04ac094811a82570eac39882a707ad04a625b8e5f0e5e1a14260812b0bb601ac2d181590309025e086823d05062d8c4b189670d9a41d43fb832100fe06da019c0970066001404d835100e2023c1838223068a03a408681470e8e190c2d180fb08ce14fa019c09702160014086803310be315c4de89c1125a39143a38a7b007a065c1f382cc806704a4673894b129e248458b874714f6088c2d685ab07ce00cc09941298252060c020c1bb0d9a2c5c02041bb92620c1c10f87f703de1e746e781b39a861f02020c6cd14f61d1c2d685ab0fee0c8403f8283008207320c1c9d710de24d418382231f4607bc3fb83e907ce08d40e5813500fa046a0b3cb6312cd05261818182812f001400c810d02ce025c05b814701360234047803714f60c1c1f483e70e8e198c2d58149026a2fac0818cc50812180c0b0409782ce0df40868019047a025c4238ce7128e252c4a78b170e8e29ec4a1807f0826140c15e872f0e6615741e2844505a605c42958940812f059c052810d06da08f40d9885f18ae26f44e08a7b07ce0f6c3fb8321036e12dc04b833a836f046c18a826f0e1106ce085810d05061fdc39781b30d3a1e741908dfb039906ce39983ab0a3e1e7439787f70506006430689d7001e41d419b839c82cf04340d78167036303140478a7b006d06be4a5894f18f624f20b3c167021a2d8c141896312ce04c63668a7b0fee01fc190813082ff2d8c0bf895e835335043c484708343170c048800a833f03143a44199849a25c20c8c98f049a26820c7c4690fee41d40c485d303b9062e22c8442830b09dc17183d282ff2564030824d12b5059e5b1895e801f1fdc00740ab81de01aa007cd2b001e02ac080402b803205b401580a081cf09445bb812c81571e7405587470e9216ac1a440038006039a0b1c0030341056e0018358829f000c139414b80064102086c003021900960018024828f000c30341458006138a0a1c003080d0506001852c827b000c7cd41398006416a097c00318ed049e00182c2824b000c7dd411380063b32088c0030eb90416001825281fb000c52e40fb80063b9207cc0030429036e0018f5281b3000c76240c980063c32062c0031f5902de0018876814f000c4f140a580060642050c003031d026e0018952812b000c48e409380062652047c00313b5023600189c48107000c4f8407b8006269a03bc0030b4101d600189d080e3000c49c4061800625aa00fc00302fa0d940c74019800a007c4a4803f003227244e689d31bbe018407289ba80c3000c53d89d10e8e065c19088631c4e2c5c3fb807f1c9e010608e82cf0067298404c401f800a000c01f906d000600cc086803f1c1217e40398bbd04a6007c71e8747060a16b40928803060e311a00fc003021a2ae46ba87f7003d00fe0028003008234a4020803f00320184019807100ea2d8c03b407196ba01c203bc96100f602943a58f6507b6033c5a1839680eb01045ae806080e309044e540618082017c0198003138a1c7c4d38ee5153a1d1c1ed86c313023eb417e815a80bf000c047404193d601044be404b81420ab2020c9cd007e00cc01b872f138221bc3428bf50d461a843fb8b630202259c3ce809102b604b43618dcc806f000c4f4403381ca0062016c4e9029500ae5ae819c8033000c015805f000600ac020801913a226ec4a489cd13920c843fb8d43000a)))) (q (q (ReplayFast.packedGroup 6 0x170c6fd813314c204d43f2812d016e18cc018801d00aa0be419e83b30e061c2c5a8874500b101366e88c90803b0074178811a808b000c01f8023010600dc04d80b7001e18cc11e8307003201ec02280931656097c1bf8dfb026a01e43e881d700c2013405380970282049c0e9822a809b0c1c1ec860902c208ac82b4045813e000a011c015000600fc065804d000600fc00c800f0bae008c423894f1286248404f834b128215cc801804501331a7c01a40919bf60262040c003013e00fa011c023001e013400180190bae0c8454585c31bf60204048815301da04d2048cdfb0b86003c08781fd04de04d438184d90d0a056c1d38069057d02060408f3c8047000c01f8019013e0c1c4d1886f1dea2644011818904be174c6e381dc8103400437b89230642212c01f809f1e561fdc022404d80320274026895512862414001803f047a003c2eb894f1bf6054c5d4812d0f7a1e3c078809f0086250408b90030b8d0136001803f0196027400c8003001e00fc048823d0bae027c14183210172040c0878d430fee1efc02685c717ca020448640b996c625647a58eef02110246001803f0cae003c43789a312320c1c07885c31c0a0244061812b1c1608645c687470b5e04d408d857301ca264204ec003007e0804007407da006001a007c005001d00ce3d08dd4801f000c01f800f006e023404d810d003201ec07d8ba91b9e37ec0998a61006301ec319809f0126058c68b8188801f0014007402d950a214a007c01500320434001803f001e251c4a1824d013e2502007c0190006043401887ab013a1eac086863300661eac48c830313460c1c6e385c3001e3094016874680630064086810b00fa2a2c018809d9382266c6fd85c302a60266087813480632a2c019803080fb042c00c8003007e043404f817f02062a2c03e89c11336043c040cdfb03d901f600c8003007e2a2c086809f02fe040c0a4824d021e373c3ce8cc5055d00ce6fd85c3002500c64e089350fee0c1c0f7879d1b8e073403e851f0395006638f800280270c843fb80119b9e04d46a1811a80070014001801100e2023c04d8013012a02dc0a380830e8e1d240cb835d060e088c02e823500c6382a008c0050006004c04a801100f6023c04d835d016e051c04181430e8e065c078809117d62f142dd809c802308f4001808f0136004c01985d70a6e1c740a3808301222fac0728749013602543a381970032183401b8093028238ac15282ef03f22a8c3e487dd0021005e0a3819f0105004e00280030136004c1a88071011e02dc019814701061d1c2d18017007a01ea00bc559044608e47054013800a00640098003006e023c04d80b70066051c041801700f629ec3a38307032e0f9c2d78133012e41945f58151014e14745ce40178006020c0a38019002600dc04780330a6e29ec3a3819707ce175c04b82ef09ce04e2009c0030182000c0d8401185460bdc3844003802a000c4a58099006600144aa8a7b19ce1d1c0cb8847018e00442d7906520ea2fac09a813302c200c428e80f5002d004653d8747032e175c008892120ea11da008ca7b15c625343a380e51282350c0cb88470032175c11e8097120a41d41778aa300e60a8c3868367036d000e0018013133e02640198011060e1fdc040893103de087c0a98ba901721f02040c0330132006400987f70022000c4cf80c701021d1c2d885af1bf602e419087c0817315cc072898c81030c1c008899f07fa025c48a8a2d07b61b0c1fe8bbf05120e9a009c0990006031c1be8005026e004c49d89a910f603cc183803d01ee02f47d14013826e026400180190c1a00cc2eb86cd060e29b40728013007a0452009c321124e210c49487f71a864194090811d0f96004c5958605057607e4193400b864204a2001c537018e026401985d7000a02e443389dd060e03a449881ef043e1fdc2e1800b07b6000c6a1810f0f8207f413784d90e061a1432c804f1cbe0e540408396800700144ee89d51992000c23d40e981720c1c00289dd10ce14dc04c80330bae08f407480e506160eb41d581a107d20f9c6a1810f03fa06da074c23d017200144ee8867018e006404c8033012e0ff44ea80030fee106205cc0330602031c002837d0132175c190813702aa21ec49d80f304460c1c7d187f701d2064c05e8b07196a190c30184671a86043c2a781010f7e156409f81b90172247a0aac5370bae045653d86cd0e8e065c1908d430fee0c1c1f38a6d05de04ec08a413781320c8401980c7000a0064306823d026e21ec18387f702aa025c072891f132e100c6a1810f024206140e34155800a3f7a09bc23d0642350c3fb8129860e29b408a410f864203b66a187f70235031e0638005035e2552063c099021e031c5b18a6f12c6248c4ad8b1d04463e8c01e81551c15031e11e80990066175c0638b1d000a03b43fb8b63064229bc4b68ca90de204543668dfb081e0cea087c0990066043c5b18963124614dc2eb800512da1b3453d8747032e2c74111821f059904563668dfb036d043e11e8537013200cc2eb80c701db00143fb8b63064229bc4b68dfb1f66170c3668128818f2d8c4b14099821e24644eb894f01320d4449a886f01da26440638767000a27ac183822305aa41d47058235026a03ac12482d6821f275c4a7835110de043c4d180ed13223bd4002818f13d5) (q (ReplayFast.packedGroup 6 0x25c032806a807b1a1402580c880770104028402d807a000200ec03b008a00144c1801d20221ccc39782a900a225d4022873300020df40168cc7124a25e44be807f00ba3c24051403b817a00ea00ec01d00770114002817a800700ec00140ad815a000a060c35f000502f613680028017002c0ca40bb9bb6000a05ccdf5000502d6835800281670ac400140b181a2000a057c261000502ae86380028147002c17d409d9c92000a04dcf770005025e7b0800281233e9c001408b80160b4a044cda90005021e6d98002810b2f64001408181be000a03eca05000501e6196800280e70efc001406f8782000a033c3b700050196107800280c708240014061841a000a02cc1ff0005015e1b0800280ab0d8c0014051808a25ba020c19912e900f600180dd0aca14d4077832f08aa01ac7b08203019e0ad201ac04500350036005851f00020df401e89d6800300140008035205200d4000815d000609b40288001006a006c4c181ab12fa25dc3a58697001a37c42e0804112e1014638f80351f510106020847280731ba4171889c806b00d40008051007200fc77e803116ba3d6a028c001007201340018e211ce2117c26b8e30809b0d5c0a240478bce000a01cc039000500fe1ab8094806b00040228c228003001400080370106018454680c5061e31e471f888b0de22a8409180790f761f5c187816b03aa09fc14d80511a1d00ce0018657041a11741f9403184aa000a003c515000d009e0018f570155008e0058733083614aa006ca7707b900060028001004613fa000c003000200c432a82b1004606ac5ab8003000200c432a8d350c52117c22b820700d6035400680b51626009a018c02315e9009e4ab8023800a2d5c0018023008a00046c486551a6a18a422f8457041e081c03580d5001a02d438f8c1b020e02243ff82768047000c00080450046195412a8d350c520ac422f8457040e01ac738871f001a035405a8107034e066c04382eb1d0a02942124023808a000401887ab004e175c38f8035004626a44e989eb042e265c48f8697188634ec16e836700ae0c3c08d80330145008e0118041007e054c239403f96aa2462013c0010e3e009a01ac96d12ce2564480895b1dde15cc80180348063000404f871f01ca009e08683eb0e5e240434b8b6680030014000401d9596000a00bc06f138100067d48017003a25b44ee89eb000200c44cb8d4110f634ec6a1811d02360a74187860d000617d443d8027123e061412187130c06114405d815080630394086401d803a05d2017c1e110a5007629b802f003a000c018802f000201143d5804d007e0f2c02c872f0d0a3884023805480b3137400140558006019c27980651bda038417180d5001a3d0405a85490a9a14f4580404d879e0ff409783871a8900fe0018cbf00ee117c132803e808b009c001403f80d232fc0278dec805f00fc4ad80451dde256423490031096258c4b3802f1bf60772022c0e512c63fc480a403f800200c401f896312ce1b3453d8747032e000c2eb853705ce39c483a8e2105de04ec491403f80162564425896312be1cbc39982a912ce350c17d81710a4e42ac3868408807b022c83a812c806300ac000402f8d9a37e2015c00308c204641978b570159000600081748027266c4c4823b00f90006009853700c2020c000801d8bae008a009c537003a175c00989d312c2008e1f0830f00463022009c0af003a175c29b801312c60f841878f950047371c5508022802700742eb80130a6e17e46b78e0900e6052c01583e1016100ae26581c0803b002c009801d1392274c4dd896110c618744c583e30f3a0e1c713830f1c7e222c36b873306d20b44031401d821a00ac4b189bd215235043ce860f0a3e0c3c00e402b8a6e17e453a8e09216201cc0a581a9211a0c3c011c6f105dd004e07285370002004c55c814b00462774259893b180e17e4187860f1a8233b45838a2b023613a417040239572008c4e48fb9125d008e8548023137a3e543078d410f120c3c6e385ab0751008e85481a91f7224b2000c0b7011e01840418075011a03142fc830f20ea1d245508d4f0f1238fc44580790246000406987d70f7606d40b58d610c31004e0098003065e021200ecdc70f81004e4bc884f12ee255c4c18975215206a2005c3190007002c00181da8017008c017800312fa213c009896f021e002c00289831bf607b46a64013800625f44278005130637ec2e1801301ca25d2005c0050006076c00189830006096c01585d7004600bc018801d12f2213c663896f007e00f42b987f7001500fe001825b022a25e2018c0e5005700ac017c003003500ae086800304b6008c4be8321151640444ba87f70b5a37ec0084023800624fa00ec97d00070014001400f87722932001c003003a02fc00781bf033a05f40c68b370b6216bc0ef80910141007638f8022801f00ac007801f0039008e00180f9001e007400180a10032007e1d3806902ae1ab417182be803b000c00f4019868e1cba007c00303ea028400c8187017e06740be800f04ae00bc3fb80b30bb9003e38f800e8033003c04f802a802b2c5c0c6400f800602840ef817d033a02fc0fa813102dd000e00280150046020c01b809b001e175c001803f008a01c437b80190102024c09e807b0312054c2e18dfb026629843198d1715f601ec183804d02a6) (ReplayFast.packedGroup 5 0xdfc80180e705661cba009c011003a1eac6478dfb004605346fc801280472b8c0c84017801a027c0054011801a004400b89828023002c00680230e3e00740008029005607ec00883a7008225ba015c061015e026c65f40298002007401481fb002200ac0378081018100ae197806a805300cc34280ae8047005c006c023001a3f7a011c00d001640ac1ed8c6f000200740338085017601f40f1802301ca038c04e83a680470294539400d801a04340058001003f007c1d38073051200a41d2400d82ea002c000800d2022168c007802507b603fa007c04f0d560a4c6da8277093e033a006c00f0a42002c000801d06fa0214016801f046e09e405580fd0f561cbc3998685055200346a1808b004605a4222833300d6033c0278276801b27043ce800c801f00ac007896e80570004005801d010a007c3d5800f132228944c48dfb1b9e1e74099898d124e00744859051160e2fac321860302a203ac2dd402581120592008c06900ca021a007c02b00170014005801b0016020c03a800106fa003c053803702260364012836f166e2fa4165829903a212d2007c0110002003c010c00305fa0e9c01c83a2801f003c0008011024a000a008c00b00ea023c2fc8083001e024c05b8037029e051c0a1863d032e139c0108aa8801f002c00d80e50016003c0028083000200dc046805f00061c7c03d8f3f05f9003e04780e5000a0004033801d014a050c1ed80bb00fa2f4c212842300ae078a005c0051b121cbc0078011003a07ec00580010d0a00f4375815f0e660e7c0d181a5051201e413b818104c5004600080110015003e6c4872f0002002c01a802f001e1a1401e86eb02be1ccc1cf81a3034a0e5c1448277034e0e9c02780e1008e01da01ac059045e4342017c00b1b12005e000801196ae000a007cd890002002c397868500060cbc0778089015201aa005c0051b12014c00b802f02222ae400087330e5e1a14005800f074d002e00e872f1dce0aa40a281050ada002c0068b5d1bf6072400889c900ba0d9a017c05300021cbc197868501de0d3a007c00f0512035a00bc00500a6362400b872e805b0fb414780ba802f0004342802f047a00741be8ee7028a013455c83a7002e00b42b68dcf0e661a746fd813301161e4c02181ac805f019c03182ff1ed900b600b856d001a1cca00ec0350e5e01140028983008a00b400e80e500a225bc34f802f0076400c024403b805a01144b8402d8e5e0004022801d005a1a142ac800506020b9c1d38089016a019414080970346047c142854f0c5e10f4058402d8e3e011402d401d803a1c7c0228005130600b401d4051808a25f2025c32f01de))) (q (ReplayFast.packedGroup 4 0x2bc0b640098002076c002800102de03e4004800b0022001c00080bf0d9a0d1c00f80168013000400881f502de02fc366800d00120052006c00700020062004c011000203e4009816f017e1b340048017005a09e4007807702f2003413e8276802f00041d74009800203e405f816f00aa002401680b504f2003a004c00100120042009c011000207d40b780bf0d9a005400080f908c205bc1ef832f0aa604640fb80ad1646088c65f8228802300040ce400d81120e5c0ac80e3013a01aa005c72f000f0284000c005000e006c0008067000e00dc00e8095001a024c005801101061c7c03d80f11a96214407d84670042029c5f483db00fa038c0ac80b9013a01ac06783110315004600e8007012a020c05b800b0002023c01f8147029e050c00d83e9010a01c4111805d160e08d40368642801b002c04f80070036001c0058001010a020c06d8001065e012c2998026800f001c005800d003a0572006c001003a02146114007801a001c4c1400d801a002c000871f002200743d5837d0062001c48f89e5135224ec0788017132e400c428846713d605cc6a180a31a3e114c36183d0800f003438f8011002e004c2eb8023080a00a480185151a8600743d58dfb0132001a014c15b13422cdc5f48dfb032e11ea011c01d0f56277c4d189911752) (q (ReplayFast.packedGroup 2 0x1400080bf03b600240008011001a003c00180210d56095c597802480231c7c004400d800a00040ed80090002004405f80cd0e3e06340008009001e00340fb865505ce02cc048835302ed004600081f5017e033400480010e3e0fe2007c011000e00045ae816c801b001c3978011000e002400086850d2e) (ReplayFast.packedGroup 0 0xb0006001c00083468007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472733 : (runProg 6 (evenMask 217) (s2472733,get4 s2472733 0) p2472733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  intro h27 h32 h44 h45 h52 h58 h59 h61 h64 h91 h100 h105 h110 h120 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2472733 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3649,(R u1 Z15 1),(R u1 Z15 1)⟩,Z875,(R Z1585 u91 91),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z308 71),Z3941,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1032,Z1798,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z513,Z4014,Z513,Z513⟩,(R Z1212 u120 120),Z2005,Z2863⟩,⟨⟨(R u110 (R u70 Z677 70) 110),(R Z4100 u32 32),(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1430,(R u110 Z2360 110),Z3319⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3769,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z905,Z1635,Z2580⟩,⟨⟨Z368,(R Z3962 u45 45),Z368,Z368⟩,(R u6 Z1071 6),Z1881,Z2770⟩,⟨⟨Z557,Z4032,Z557,Z557⟩,Z1286,Z2117,(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨(R u71 Z723 71),Z4127,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,(R u110 Z2381 110),Z3382⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3904,(R Z163 u36 36),(R Z163 u36 36)⟩,Z954,(R u65 Z1679 65),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z431,Z3978,Z431,Z431⟩,Z1110,(R u6 Z1921 6),(R Z2805 u120 120)⟩,⟨⟨Z577,Z4052,Z577,Z577⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z777,(R Z4143 u120 120),Z777,Z777⟩,Z1513,Z2416,Z3471⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3924,(R u70 Z275 70),(R u70 Z275 70)⟩,Z992,(R u100 Z1733 100),Z2688⟩,⟨⟨Z468,(R Z3998 u45 45),Z468,Z468⟩,(R u71 Z1150 71),(R u7 Z1968 7),Z2824⟩,⟨⟨Z625,Z4083,Z625,Z625⟩,Z1412,Z2262,Z3291⟩,⟨⟨(R u65 Z830 65),Z4159,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1547 27),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,Z882,Z1619,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z312 71),Z3946,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1039,(R u100 Z1839 100),Z2755⟩,⟨⟨(R Z526 u91 91),(R Z4019 u32 32),(R Z526 u91 91),(R Z526 u91 91)⟩,(R u57 Z1223 57),(R Z2033 u36 36),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z691 7),Z4115,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1452 u61 61) u157 157),(R u110 Z2365 110),Z3324⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3824,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u27 Z916 27),Z1639,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u1 Z379 1),Z3966,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1077 6),Z1889,Z2784⟩,⟨⟨Z561,Z4038,Z561,Z561⟩,(R (R Z1294 u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u123 Z3087 123)⟩,⟨⟨(R u71 Z730 71),Z4131,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1491,Z2389,Z3388⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3908,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z976 u52 52) u148 148),Z1699,(R u123 Z2637 123)⟩,⟨⟨Z440,Z3982,Z440,Z440⟩,(R u7 Z1122 7),(R u110 (R u70 Z1940 70) 110),Z2809⟩,⟨⟨Z586,Z4056,Z586,Z586⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u123 Z2206 123),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨Z787,Z4147,Z787,Z787⟩,Z1518,Z2421,Z3491⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3928,(R u70 Z279 70),(R u70 Z279 70)⟩,Z998,Z1760,Z2700⟩,⟨⟨Z474,Z4002,Z474,Z474⟩,(R u71 Z1156 71),(R u7 Z1977 7),Z2844⟩,⟨⟨Z633,Z4087,Z633,Z633⟩,Z1416,(R u100 Z2267 100),Z3300⟩,⟨⟨Z849,(R Z4163 u120 120),Z849,Z849⟩,(R u27 Z1553 27),Z2470,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,Z892,Z1623,Z2551⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3952,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1048,(R u100 Z1848 100),Z2760⟩,⟨⟨Z539,Z4024,Z539,Z539⟩,(R u57 (R u27 Z1231 27) 57),(R u100 Z2048 100),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z701 7),(R Z4119 u120 120),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1457,(R u110 Z2369 110),Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z931,(R u1 Z1649 1),(R Z2593 u122 122)⟩,⟨⟨(R u65 Z399 65),Z3970,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1093 70),(R Z1900 u69 69),Z2788⟩,⟨⟨Z566,Z4042,Z566,Z566⟩,(R (R Z1320 u89 89) u122 122),Z2158,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z743,(R Z4135 u45 45),Z743,Z743⟩,(R Z1503 u32 32),Z2401,Z3424⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3914 u32 32),(R u6 Z261 6),(R u6 Z261 6)⟩,Z983,(R Z1716 u36 36),(R Z2643 u113 113)⟩,⟨⟨Z450,Z3988,Z450,Z450⟩,(R u7 Z1129 7),(R u70 Z1947 70),Z2813⟩,⟨⟨Z609,Z4060,Z609,Z609⟩,(R u27 Z1379 27),Z2250,(R u123 Z3242 123)⟩,⟨⟨(R u1 Z798 1),Z4151,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1523,Z2432,Z3505⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3932 u120 120),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1002,(R u100 Z1773 100),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u27 Z484 27),Z4006,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1176,(R u71 Z1993 71),Z2849⟩,⟨⟨(R u6 Z650 6),(R Z4092 u32 32),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1420,(R u110 Z2304 110),Z3309⟩,⟨⟨Z858,Z4167,Z858,Z858⟩,Z1564,(R u110 Z2476 110),Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3752,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z898,Z1628,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3958,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1063 6),Z1852,Z2765⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R Z4028 u120 120),(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1269,(R u57 Z2074 57),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u71 Z714 71),(R Z4123 u45 45),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),(R u110 Z2376 110),Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3900,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z949 u91 91),(R u1 Z1656 1),Z2610⟩,⟨⟨Z424,Z3974,Z424,Z424⟩,(R u70 Z1100 70),(R u6 Z1909 6),(R Z2801 u120 120)⟩,⟨⟨Z573,Z4046,Z573,Z573⟩,(R u27 Z1333 27),Z2181,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨⟨(R Z763 u32 32),(R Z4139 u45 45),(R Z763 u32 32),(R Z763 u32 32)⟩,Z1509,Z2410,Z3443⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3920,(R u70 Z271 70),(R u70 Z271 70)⟩,Z987,Z1725,(R u100 Z2681 100)⟩,⟨⟨Z459,Z3994,Z459,Z459⟩,(R u71 Z1142 71),Z1958,Z2819⟩,⟨⟨Z616,Z4079,Z616,Z616⟩,Z1389,Z2256,(R u123 Z3255 123)⟩,⟨⟨(R u1 Z811 1),Z4155,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1533,Z2444,Z3545⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3936,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1019,(R u100 Z1778 100),Z2736⟩,⟨⟨Z496,Z4010,Z496,Z496⟩,Z1190,(R u71 Z2000 71),(R Z2855 u120 120)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),(R Z4096 u32 32),(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R Z1425 u91 91),(R u110 Z2356 110),(R Z3315 u120 120)⟩,⟨Z868,Z1576,(R u57 Z2490 57),Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R u1 Z16 1),(R u1 Z16 1)⟩,Z876,(R Z1586 u91 91),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z309 71),Z3942,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1034,(R u100 Z1828 100),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z521 u91 91),Z4015,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1213 u120 120),Z2011,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),(R Z4101 u32 32),(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1439,(R u110 Z2361 110),Z3320⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3810,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u27 Z907 27),Z1636,Z2583⟩,⟨⟨(R u1 Z370 1),Z3963,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1073 6),Z1883,Z2771⟩,⟨⟨Z558,Z4034,Z558,Z558⟩,(R (R Z1291 u58 58) u154 154),Z2126,Z3052⟩,⟨⟨(R u71 Z726 71),(R Z4128 u120 120),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,Z2382,Z3384⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3905,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z972 u148 148),(R (R Z1687 u105 105) u113 113),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z433,Z3979,Z433,Z433⟩,(R u7 Z1116 7),(R u6 Z1924 6),Z2806⟩,⟨⟨Z578,Z4053,Z578,Z578⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3211⟩,⟨⟨Z781,Z4144,Z781,Z781⟩,Z1514,Z2418,Z3472⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3925,(R u70 Z276 70),(R u70 Z276 70)⟩,Z994,Z1736,(R u100 Z2689 100)⟩,⟨⟨Z469,Z3999,Z469,Z469⟩,(R u71 Z1152 71),(R u7 Z1971 7),Z2829⟩,⟨⟨(R Z627 u69 69),Z4084,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1413,(R u100 Z2263 100),Z3293⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4160,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1549,(R u110 Z2462 110),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,(R u65 Z23 65),(R u65 Z23 65)⟩,Z884,Z1620,Z2511⟩,⟨⟨(R u71 Z313 71),Z3947,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1041,(R u100 Z1841 100),Z2757⟩,⟨⟨Z527,Z4021,Z527,Z527⟩,(R u57 Z1225 57),(R Z2034 u36 36),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z694 7),Z4116,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1453 u61 61) u157 157),(R u110 Z2366 110),Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3825,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z921,Z1640,(R Z2590 u113 113)⟩,⟨⟨(R u1 Z383 1),Z3967,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1086 70),Z1890,Z2785⟩,⟨⟨Z563,(R Z4039 u45 45),Z563,Z563⟩,(R (R Z1317 u89 89) u122 122),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R Z3104 u122 122)⟩,⟨⟨(R u71 Z732 71),(R Z4132 u45 45),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1499,Z2390,Z3390⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3911,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z977 u52 52) u148 148),Z1701,(R u123 Z2638 123)⟩,⟨⟨Z442,Z3983,Z442,Z442⟩,(R u7 Z1124 7),(R u70 Z1941 70),Z2810⟩,⟨⟨Z592,Z4057,Z592,Z592⟩,Z1375,(R u123 Z2213 123),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨Z789,Z4148,Z789,Z789⟩,Z1519,Z2422,Z3495⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3929,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z999,Z1763,Z2713⟩,⟨⟨(R u27 Z477 27),Z4003,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1158,(R u7 Z1978 7),Z2845⟩,⟨⟨(R u6 Z641 6),Z4088,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1417,Z2268,Z3302⟩,⟨⟨Z852,(R Z4164 u120 120),Z852,Z852⟩,(R Z1558 u32 32),Z2471,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,Z894,Z1624,Z2560⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3953 u32 32),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1051 u69 69),(R u100 Z1849 100),Z2761⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4025,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 (R u27 Z1232 27) 57),(R Z2061 u120 120),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨(R u7 Z703 7),Z4120,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1468,(R u110 Z2371 110),Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3896,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z945 u91 91),(R u1 Z1650 1),Z2594⟩,⟨⟨(R u65 Z405 65),(R Z3971 u120 120),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1095 70),(R Z1901 u69 69),Z2796⟩,⟨⟨Z568,Z4043,Z568,Z568⟩,(R Z1321 u122 122),(R u110 Z2161 110),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z746,(R (R Z4136 u45 45) u120 120),Z746,Z746⟩,(R Z1505 u32 32),(R Z2404 u45 45),Z3425⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3917,(R u6 Z262 6),(R u6 Z262 6)⟩,Z984,(R u100 Z1720 100),Z2675⟩,⟨⟨Z451,(R Z3989 u32 32),Z451,Z451⟩,(R u7 Z1130 7),(R u110 (R u70 Z1949 70) 110),Z2814⟩,⟨⟨Z610,Z4061,Z610,Z610⟩,(R u27 Z1383 27),(R u100 Z2251 100),(R u123 Z3244 123)⟩,⟨⟨(R u1 Z802 1),Z4152,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1525,Z2433,Z3517⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3933,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1003,(R u100 Z1774 100),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z487,(R Z4007 u120 120),Z487,Z487⟩,(R Z1184 u32 32),(R u71 Z1994 71),Z2850⟩,⟨⟨(R u70 Z661 70),(R (R Z4093 u32 32) u45 45),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1421,(R u110 Z2306 110),(R Z3311 u120 120)⟩,⟨Z860,Z1569,Z2480,Z3633⟩⟩⟩,⟨⟨⟨⟨Z35,Z3754,Z35,Z35⟩,(R u27 Z900 27),Z1629,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3959,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1065 6),(R (R Z1874 u5 5) u45 45),Z2766⟩,⟨⟨Z554,Z4029,Z554,Z554⟩,Z1275,(R u57 Z2078 57),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u71 Z717 71),Z4124,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1479 u89 89) u125 125),(R u110 Z2377 110),Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3901,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z950 u91 91),(R Z1661 u161 161),Z2613⟩,⟨⟨Z425,Z3975,Z425,Z425⟩,(R u70 Z1102 70),(R u6 Z1912 6),(R Z2802 u120 120)⟩,⟨⟨Z574,Z4047,Z574,Z574⟩,(R u27 Z1334 27),Z2183,(R u110 Z3198 110)⟩,⟨⟨Z769,Z4140,Z769,Z769⟩,Z1510,Z2411,Z3446⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3921 u45 45),(R u70 Z272 70),(R u70 Z272 70)⟩,Z988,Z1727,Z2682⟩,⟨⟨Z460,Z3995,Z460,Z460⟩,(R u71 Z1144 71),(R u7 Z1962 7),Z2820⟩,⟨⟨Z618,Z4080,Z618,Z618⟩,Z1390,(R u100 Z2257 100),(R u123 Z3256 123)⟩,⟨⟨(R Z814 u145 145),Z4156,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1534,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3546⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3937,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1022,(R u100 Z1780 100),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z501,Z4011,Z501,Z501⟩,Z1191,(R u71 Z2002 71),(R Z2856 u120 120)⟩,⟨⟨(R u70 Z670 70),(R Z4097 u32 32),(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1426 u91 91),(R u110 Z2357 110),(R Z3316 u120 120)⟩,⟨Z871,(R Z1581 u91 91),(R u57 Z2493 57),Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3661,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z878,Z1614,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z310 71),Z3944,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1035,(R u100 Z1831 100),Z2753⟩,⟨⟨(R Z524 u91 91),Z4016,(R Z524 u91 91),(R Z524 u91 91)⟩,(R Z1214 u120 120),Z2019,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z686,Z4113,Z686,Z686⟩,(R (R Z1450 u61 61) u157 157),(R u110 Z2362 110),Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3817,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z911,Z1637,Z2586⟩,⟨⟨(R u1 Z373 1),Z3964,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1074 6),Z1884,Z2776⟩,⟨⟨Z559,(R Z4035 u32 32),Z559,Z559⟩,(R (R Z1292 u58 58) u154 154),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u123 Z3083 123)⟩,⟨⟨(R u71 Z727 71),Z4129,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1488,Z2387,Z3385⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3906,(R u100 Z187 100),(R u100 Z187 100)⟩,(R (R Z973 u52 52) u148 148),Z1693,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z434,Z3980,Z434,Z434⟩,(R u7 Z1118 7),(R u70 Z1935 70),Z2807⟩,⟨⟨Z579,(R Z4054 u45 45),Z579,Z579⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3231⟩,⟨⟨Z784,Z4145,Z784,Z784⟩,Z1516,Z2419,Z3488⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3926,(R u70 Z277 70),(R u70 Z277 70)⟩,Z995,Z1744,(R u100 Z2693 100)⟩,⟨⟨Z472,Z4000,Z472,Z472⟩,(R u71 Z1153 71),(R u7 Z1973 7),Z2832⟩,⟨⟨(R Z628 u69 69),Z4085,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1414,(R u100 Z2264 100),Z3294⟩,⟨⟨Z845,Z4161,Z845,Z845⟩,Z1550,(R u110 Z2463 110),Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,Z886,Z1621,Z2541⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3948,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1043,(R u100 Z1846 100),Z2758⟩,⟨⟨Z528,Z4022,Z528,Z528⟩,(R u57 Z1226 57),(R u100 Z2038 100),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z695 7),Z4117,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1454 u61 61) u157 157),(R u110 Z2367 110),Z3328⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,Z925,(R u1 Z1644 1),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z391 u137 137),Z3968,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1089 70),Z1892,Z2786⟩,⟨⟨Z564,Z4040,Z564,Z564⟩,(R (R Z1318 u89 89) u122 122),(R u110 Z2154 110),Z3158⟩,⟨⟨Z735,(R Z4133 u45 45),Z735,Z735⟩,Z1500,Z2392,Z3412⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3912,(R u6 Z257 6),(R u6 Z257 6)⟩,Z978,Z1710,Z2639⟩,⟨⟨Z443,Z3984,Z443,Z443⟩,(R u7 Z1126 7),(R u70 Z1944 70),Z2811⟩,⟨⟨(R Z601 u5 5),Z4058,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1377 27),(R u123 Z2216 123),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨Z792,(R Z4149 u120 120),Z792,Z792⟩,Z1520,Z2424,Z3498⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3930,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1000,(R Z1768 u36 36),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u27 Z480 27),Z4004,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1163,(R u71 Z1988 71),Z2846⟩,⟨⟨(R u6 Z644 6),Z4089,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1418,(R u100 Z2269 100),Z3303⟩,⟨⟨Z854,Z4165,Z854,Z854⟩,Z1562,(R u110 Z2473 110),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3697,(R u65 Z32 65),(R u65 Z32 65)⟩,Z895,Z1626,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3954 u32 32),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1053 u69 69),(R u100 Z1850 100),Z2762⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4026,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1234 57),(R u57 Z2067 57),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u7 Z704 7),Z4121,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1476 u89 89) u125 125),(R u110 Z2372 110),Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3897,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z947,(R u1 Z1653 1),Z2606⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z3972 u120 120),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1097 70),(R Z1902 u69 69),Z2797⟩,⟨⟨Z569,(R Z4044 u120 120),Z569,Z569⟩,(R u27 Z1327 27),(R (R Z2167 u105 105) u122 122),(R (R (R (R Z3182 u46 46) u61 61) u64 64) u190 190)⟩,⟨⟨Z752,(R Z4137 u45 45),Z752,Z752⟩,(R Z1507 u32 32),(R Z2408 u45 45),Z3427⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3918,(R u6 Z263 6),(R u6 Z263 6)⟩,Z985,(R u100 Z1721 100),(R u100 Z2676 100)⟩,⟨⟨Z453,(R Z3990 u32 32),Z453,Z453⟩,(R Z1132 u151 151),(R u70 Z1950 70),Z2815⟩,⟨⟨Z612,Z4062,Z612,Z612⟩,(R u27 Z1384 27),Z2253,Z3245⟩,⟨⟨(R u1 Z804 1),Z4153,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1526,Z2434,Z3519⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3934,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1004,(R u100 Z1775 100),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u27 Z490 27),(R Z4008 u120 120),(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1187 u32 32),(R u71 Z1997 71),(R Z2853 u120 120)⟩,⟨⟨(R u70 Z664 70),(R Z4094 u32 32),(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1422 u91 91),(R u110 Z2311 110),(R Z3312 u120 120)⟩,⟨Z863,Z1570,Z2481,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3756,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z902,Z1633,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3960,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1067 6),(R (R Z1876 u5 5) u45 45),Z2767⟩,⟨⟨Z555,Z4030,Z555,Z555⟩,Z1277,(R u57 Z2080 57),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u71 Z720 71),Z4125,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1480 u89 89) u125 125),(R u110 Z2378 110),Z3378⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3902,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z951,(R u65 Z1670 65),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z427,Z3976,Z427,Z427⟩,(R u70 Z1103 70),(R u6 Z1915 6),(R Z2803 u120 120)⟩,⟨⟨Z575,Z4049,Z575,Z575⟩,(R u27 Z1336 27),Z2185,(R u110 Z3200 110)⟩,⟨⟨Z771,Z4141,Z771,Z771⟩,Z1511,Z2412,Z3469⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3922 u45 45),(R u70 Z273 70),(R u70 Z273 70)⟩,Z989,(R u100 Z1730 100),(R u100 Z2683 100)⟩,⟨⟨Z463,Z3996,Z463,Z463⟩,(R u71 Z1146 71),(R u7 Z1965 7),Z2821⟩,⟨⟨Z619,(R Z4081 u45 45),Z619,Z619⟩,Z1391,(R u100 Z2258 100),Z3257⟩,⟨⟨(R u65 Z821 65),Z4157,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1545 27),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3547⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3938,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1025 u5 5),Z1783,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z504,Z4012,Z504,Z504⟩,Z1194,(R u71 Z2003 71),(R Z2857 u120 120)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),(R (R Z4098 u32 32) u120 120),(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1428,(R u110 Z2358 110),Z3317⟩,⟨Z872,(R Z1582 u91 91),(R u57 Z2496 57),Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,Z880,Z1616,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z311 71),Z3945,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1037,(R u100 Z1837 100),Z2754⟩,⟨⟨(R Z525 u91 91),Z4018,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u57 (R u27 Z1220 27) 57),Z2025,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u7 Z688 7),(R Z4114 u45 45),(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1451 u61 61) u157 157),(R u110 Z2363 110),Z3323⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3823,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u27 Z913 27),Z1638,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u1 Z377 1),Z3965,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1076 6),Z1886,Z2779⟩,⟨⟨Z560,Z4037,Z560,Z560⟩,(R (R Z1293 u58 58) u154 154),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u123 Z3085 123)⟩,⟨⟨(R u71 Z729 71),Z4130,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1490,Z2388,Z3386⟩⟩,⟨⟨⟨Z188,Z3907,Z188,Z188⟩,(R (R Z975 u52 52) u148 148),Z1698,(R u123 Z2625 123)⟩,⟨⟨Z437,Z3981,Z437,Z437⟩,(R u7 Z1120 7),(R u70 Z1938 70),Z2808⟩,⟨⟨Z580,Z4055,Z580,Z580⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨Z786,Z4146,Z786,Z786⟩,Z1517,Z2420,Z3489⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3927,(R u70 Z278 70),(R u70 Z278 70)⟩,Z997,Z1746,(R Z2695 u120 120)⟩,⟨⟨Z473,Z4001,Z473,Z473⟩,(R u71 Z1155 71),(R u7 Z1976 7),Z2843⟩,⟨⟨(R Z630 u69 69),(R Z4086 u120 120),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1415,(R u100 Z2266 100),Z3297⟩,⟨⟨Z847,(R Z4162 u120 120),Z847,Z847⟩,(R u27 Z1552 27),(R u110 Z2464 110),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,Z889,Z1622,Z2547⟩,⟨⟨Z315,Z3951,Z315,Z315⟩,Z1045,(R u100 Z1847 100),Z2759⟩,⟨⟨Z532,(R Z4023 u45 45),Z532,Z532⟩,(R u57 (R u27 Z1229 27) 57),(R u100 Z2042 100),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z697 7),Z4118,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1456,(R u110 Z2368 110),Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z928,(R u1 Z1647 1),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u65 Z396 65),Z3969,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1091 70),Z1895,Z2787⟩,⟨⟨Z565,Z4041,Z565,Z565⟩,(R (R Z1319 u89 89) u122 122),(R u110 Z2156 110),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z739,(R Z4134 u45 45),Z739,Z739⟩,(R Z1502 u32 32),Z2399,Z3415⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3913 u32 32),(R u6 Z259 6),(R u6 Z259 6)⟩,Z981,(R Z1715 u36 36),(R u123 Z2640 123)⟩,⟨⟨Z448,Z3987,Z448,Z448⟩,(R u7 Z1127 7),(R u110 (R u70 Z1946 70) 110),Z2812⟩,⟨⟨(R (R Z602 u5 5) u45 45),(R Z4059 u120 120),(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u27 Z1378 27),(R Z2218 u105 105),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨⟨(R u1 Z795 1),Z4150,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1522,Z2430,Z3501⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3931 u120 120),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1001,(R Z1769 u36 36),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z481,Z4005,Z481,Z481⟩,Z1170,(R u71 Z1991 71),Z2847⟩,⟨⟨(R u6 Z647 6),(R Z4091 u32 32),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1419,Z2272,Z3306⟩,⟨⟨Z856,Z4166,Z856,Z856⟩,Z1563,(R u110 Z2475 110),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3750,(R u65 Z33 65),(R u65 Z33 65)⟩,Z896,Z1627,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3957,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1057,(R u100 Z1851 100),Z2764⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4027,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1235 57),(R u57 Z2072 57),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u7 Z706 7),Z4122,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1477 u89 89) u125 125),(R u110 Z2374 110),Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3898,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z948 u91 91),(R u1 Z1655 1),Z2607⟩,⟨⟨Z421,Z3973,Z421,Z421⟩,(R u70 Z1099 70),Z1905,(R Z2800 u120 120)⟩,⟨⟨Z570,Z4045,Z570,Z570⟩,(R u27 Z1328 27),Z2170,(R (R (R (R Z3183 u46 46) u58 58) u61 61) u190 190)⟩,⟨⟨(R Z760 u32 32),(R Z4138 u45 45),(R Z760 u32 32),(R Z760 u32 32)⟩,Z1508,Z2409,Z3441⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3919,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z986,(R u100 Z1722 100),Z2677⟩,⟨⟨Z457,Z3993,Z457,Z457⟩,(R u71 Z1139 71),(R u110 (R u70 Z1951 70) 110),Z2817⟩,⟨⟨Z613,(R Z4077 u32 32),Z613,Z613⟩,(R u27 Z1385 27),(R u100 Z2254 100),Z3247⟩,⟨⟨(R u1 Z808 1),(R Z4154 u120 120),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1532,Z2435,Z3524⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3935,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1013,(R u100 Z1777 100),Z2730⟩,⟨⟨(R u27 Z493 27),Z4009,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1189 u32 32),(R u71 Z1999 71),(R Z2854 u120 120)⟩,⟨⟨(R u70 Z667 70),(R Z4095 u32 32),(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1424 u91 91),(R (R Z2328 u105 105) u125 125),Z3313⟩,⟨Z866,Z1575,Z2486,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3767,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u27 Z903 27),Z1634,Z2579⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3961 u45 45),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1069 6),Z1879,Z2768⟩,⟨⟨Z556,Z4031,Z556,Z556⟩,Z1281,(R Z2086 u45 45),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u71 Z721 71),Z4126,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,(R u110 Z2380 110),Z3380⟩⟩,⟨⟨⟨Z141,Z3903,Z141,Z141⟩,Z952,(R u65 Z1673 65),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z428,Z3977,Z428,Z428⟩,Z1105,(R u6 Z1918 6),Z2804⟩,⟨⟨Z576,(R Z4050 u32 32),Z576,Z576⟩,(R u27 Z1339 27),Z2188,(R u110 Z3204 110)⟩,⟨⟨Z775,Z4142,Z775,Z775⟩,Z1512,Z2414,Z3470⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3923,(R u70 Z274 70),(R u70 Z274 70)⟩,Z990,(R u100 Z1731 100),(R u100 Z2687 100)⟩,⟨⟨Z466,(R Z3997 u45 45),Z466,Z466⟩,(R u71 Z1148 71),(R u7 Z1967 7),Z2823⟩,⟨⟨Z622,Z4082,Z622,Z622⟩,Z1395,(R u100 Z2260 100),(R Z3261 u125 125)⟩,⟨⟨(R u65 Z824 65),(R Z4158 u120 120),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1546 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3550⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3940,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1027 u5 5),Z1786,(R Z2750 u125 125)⟩,⟨⟨Z507,Z4013,Z507,Z507⟩,Z1200,(R u71 Z2004 71),Z2862⟩,⟨⟨(R u70 Z676 70),(R Z4099 u32 32),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1429,(R u110 Z2359 110),Z3318⟩,⟨Z873,(R Z1583 u91 91),(R u57 Z2497 57),Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472733 ok2472733)
