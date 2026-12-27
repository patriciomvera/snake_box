import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304359002353) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 13422362629) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5570601027) (lf 8265145767599913156766)) (node (node (lf 1433759) (lf 3244315) (lf 1433759) (lf 1433759)) (node (lf 10994736874783114616866) (lf 12482723857) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1477220814650114056) (lf 132506789404901)) (node (node (lf 118208171532435) (lf 3547567) (lf 118208171532435) (lf 118208171532435)) (node (lf 3288703017) (lf 131953475846196) (lf 3288703017) (lf 3288703017)) (lf 13893198023) (lf 132507057823949)) (node (node (lf 1548445) (lf 3408231) (lf 1548445) (lf 1548445)) (node (lf 105016045559963) (lf 136354743648356) (lf 105016045559963) (lf 105016045559963)) (lf 136904298930391) (lf 141303419347177))) (node (node (node (lf 172037) (lf 3227907) (lf 172037) (lf 172037)) (node (lf 2751782947) (lf 16107044869) (lf 2751782947) (lf 2751782947)) (lf 46734412161093) (lf 141302345490593)) (node (node (lf 3422724115) (lf 3326245) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 15704342545) (lf 1417261) (lf 1417261)) (lf 8560262138234951729288) (lf 136905372803273)) (node (node (lf 119307817394325) (lf 3408201) (lf 119307817394325) (lf 119307817394325)) (node (lf 417827) (lf 116561655005256) (lf 417827) (lf 417827)) (lf 101553901283135817486237712) (lf 62129856929839)) (node (node (lf 14966595743) (lf 3285391) (lf 14966595743) (lf 14966595743)) (node (lf 11658617006051033448476) (lf 139654620758136) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 9150593986187843240088) (lf 679987))) (node (node (node (lf 1122313) (lf 3227913) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 12482723847) (lf 1384489) (lf 1384489)) (lf 8412634141899923931268) (lf 7181459491)) (node (node (lf 29139004497941) (lf 3457325) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 14630977560) (lf 11879686309) (lf 11879686309)) (lf 1053955576194228418) (lf 13355938164705535279146)) (node (node (lf 1270031589472165906) (lf 3277139) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 103915996881045) (lf 128657088397396) (lf 103915996881045) (lf 103915996881045)) (lf 5839151123) (lf 132507192090855)) (node (node (lf 87046200935750735069642768) (lf 3375481) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4228341791) (lf 16980386005) (lf 17249018041))) (node (node (node (lf 1679505) (lf 3522835) (lf 1679505) (lf 1679505)) (node (lf 128105521225897) (lf 15704342535) (lf 128105521225897) (lf 128105521225897)) (lf 113812943986883) (lf 127558718357668)) (node (node (lf 7822230220957683957892) (lf 3473719) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468967) (lf 125355600674856) (lf 7449468967) (lf 7449468967)) (lf 15906480325) (lf 59930565189677)) (node (node (lf 2214830107) (lf 3318163) (lf 2214830107) (lf 2214830107)) (node (lf 136901614280873) (lf 15436824678) (lf 136901614280873) (lf 136901614280873)) (lf 47834326425623) (lf 9372026984762366017710)) (node (node (lf 6644129827) (lf 3539327) (lf 6644129827) (lf 6644129827)) (lf 105015844126878) (lf 69825498701855) (lf 210015244632158)))) (node (node (node (node (lf 1204357) (lf 141304224751841) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 14362001413) (lf 125905424130211) (lf 125905424130211)) (lf 6644359235) (lf 1843297)) (node (node (lf 1187857) (lf 3490077) (lf 1187857) (lf 1187857)) (node (lf 129204361732267) (lf 14227767313) (lf 129204361732267) (lf 129204361732267)) (lf 110514274869385) (lf 136905372803303)) (node (node (lf 963857191810515078) (lf 3490115) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97318524526761) (lf 109963645616186) (lf 97318524526761) (lf 97318524526761)) (lf 16040714439) (lf 139104127590605)) (node (node (lf 4228128799) (lf 3539303) (lf 4228128799) (lf 4228128799)) (node (lf 104466222637210) (lf 131956831289446) (lf 104466222637210) (lf 104466222637210)) (lf 136903762043033) (lf 141303419314385))) (node (node (node (lf 1220741) (lf 3293443) (lf 1220741) (lf 1220741)) (node (lf 6912548903) (lf 2064389) (lf 6912548903) (lf 6912548903)) (lf 97926090784102505085681668) (lf 15101206689)) (node (node (lf 5570224147) (lf 3309863) (lf 5570224147) (lf 5570224147)) (node (lf 7315234859) (lf 16643981329) (lf 7315234859) (lf 7315234859)) (lf 43435877294147) (lf 9150666052579048063176)) (node (node (lf 101715631349897) (lf 3162443) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 125357748158536) (lf 1482805) (lf 1482805)) (lf 132506252353743) (lf 69826572574799)) (node (node (lf 12819095703) (lf 3408241) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 14698504347) (lf 2040023))) (node (node (node (lf 79791760605864921497911300) (lf 3195149) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1333091880732508196) (lf 14227767303) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 47833655337027) (lf 59930162274341)) (node (node (lf 83417800140907063963435012) (lf 3244337) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218149) (lf 128653061865496) (lf 15906218149) (lf 15906218149)) (lf 5436448837) (lf 130307900137643)) (node (node (lf 120407194837147) (lf 3424597) (lf 120407194837147) (lf 120407194837147)) (node (lf 103366241058964) (lf 139652204838996) (lf 103366241058964) (lf 103366241058964)) (lf 186922681647172) (lf 140203907735783)) (node (node (lf 725166411895472272) (lf 3473785) (lf 725166411895472272) (lf 725166411895472272)) (lf 1040447) (lf 16980287693) (lf 141303956185305))) (node (node (node (lf 1679517) (lf 3277077) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 16643981319) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127007486189767) (lf 61029808365639)) (node (node (lf 47830433718291) (lf 3391803) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702695) (lf 136350717116456) (lf 11879702695) (lf 11879702695)) (lf 5436465223) (lf 13429720636300764741676)) (node (node (lf 4093911069) (lf 3440993) (lf 4093911069) (lf 4093911069)) (node (lf 136351858458792) (lf 2064602) (lf 136351858458792) (lf 136351858458792)) (lf 1540278906820018198) (lf 1974385)) (node (node (lf 11476983971) (lf 139269) (lf 11476983971) (lf 11476983971)) (lf 4228358193) (lf 12913288357932668928030) (lf 1720444884026638398)))) (node (node (node (node (lf 1335431) (lf 1157564759124410592) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 15033171973) (lf 99517413531813) (lf 99517413531813)) (lf 13624729795) (lf 1585320401457250336)) (node (node (lf 663569) (lf 3211553) (lf 663569) (lf 663569)) (node (lf 102816082649251) (lf 1785873) (lf 102816082649251) (lf 102816082649251)) (lf 128107132035269) (lf 136904835915945)) (node (node (lf 18143619751945) (lf 3342661) (lf 18143619751945) (lf 18143619751945)) (node (lf 797232803100295312) (lf 123157785346106) (lf 797232803100295312) (lf 797232803100295312)) (lf 62127843434573) (lf 8855504637150434525356)) (node (node (lf 6375596059) (lf 3457387) (lf 6375596059) (lf 6375596059)) (node (lf 1548349) (lf 131957099724906) (lf 1548349) (lf 1548349)) (lf 136903762026697) (lf 9445818464107210014928))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 6912598055) (lf 1187847) (lf 6912598055) (lf 6912598055)) (lf 117111747289283) (lf 6913040483)) (node (node (lf 10403094675) (lf 3457321) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 17046683665) (lf 4094009381) (lf 4094009381)) (lf 129206509478091) (lf 9150666052579047833768)) (node (node (lf 7969822190145161576596) (lf 3342667) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661720085) (lf 136352864600136) (lf 33538661720085) (lf 33538661720085)) (lf 8265082710607389065360) (lf 61030076833839)) (node (node (lf 1318945) (lf 3506545) (lf 1318945) (lf 1318945)) (lf 851282596235411612) (lf 16980386011) (lf 139654621610198))) (node (node (node (lf 7379454313395251101828) (lf 3326221) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 1785863) (lf 128104447402149) (lf 128104447402149)) (lf 56630687899719) (lf 13134568224772871192612)) (node (node (lf 117108257235091) (lf 3391797) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 139648178307096) (lf 3288719403) (lf 3288719403)) (lf 14027432139) (lf 1071986469458493610)) (node (node (lf 102815008776339) (lf 3359063) (lf 102815008776339) (lf 102815008776339)) (node (lf 3422871575) (lf 126458199326806) (lf 3422871575) (lf 3422871575)) (lf 14564368581) (lf 140203907735727)) (node (node (lf 1335331) (lf 3219847) (lf 1335331) (lf 1335331)) (lf 4228341791) (lf 1135030266031145116) (lf 1153058409375531192))) (node (node (node (lf 647215) (lf 3277079) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 17046683655) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8486466154191170060422) (lf 1612349146651181126)) (node (node (lf 2080563219) (lf 3178813) (lf 2080563219) (lf 2080563219)) (node (lf 16040452267) (lf 109963242962996) (lf 16040452267) (lf 16040452267)) (lf 6375989323) (lf 132507057873101)) (node (node (lf 10537361557) (lf 3539297) (lf 10537361557) (lf 10537361557)) (node (lf 34638576050203) (lf 128657893703776) (lf 34638576050203) (lf 34638576050203)) (lf 14967038103) (lf 62129722499121)) (node (node (lf 55528088969251) (lf 10200743941) (lf 55528088969251) (lf 55528088969251)) (lf 175926021685296) (lf 140202833862875) (lf 17249067199)))) (node (node (node (node (lf 1597603) (lf 3162371) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 15435874309) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55530236715075) (lf 15101321425)) (node (node (lf 1712273) (lf 3178789) (lf 1712273) (lf 1712273)) (node (lf 837765199746654370) (lf 15301640209) (lf 837765199746654370) (lf 837765199746654370)) (lf 119311039013001) (lf 132506789388457)) (node (node (lf 1261025489527668744) (lf 3260743) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 3959857203) (lf 131953878499386) (lf 3959857203) (lf 3959857203)) (lf 62127843418185) (lf 1957999)) (node (node (lf 86441664369572614550798358) (lf 3244397) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 33539064504365) (lf 136355548954736) (lf 33539064504365) (lf 33539064504365)) (lf 123709622395033) (lf 9445818464106941382832))) (node (node (node (lf 1122439) (lf 3547567) (lf 1122439) (lf 1122439)) (node (lf 783718705347707014) (lf 11274616839) (lf 783718705347707014) (lf 783718705347707014)) (lf 125907840344261) (lf 7181492323)) (node (node (lf 29138736029715) (lf 3244331) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686315) (lf 102264782405656) (lf 11879686315) (lf 11879686315)) (lf 129206509461699) (lf 61030076801067)) (node (node (lf 1269787) (lf 3244369) (lf 1269787) (lf 1269787)) (node (lf 1387141674136010772) (lf 14631469140) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 5839167571) (lf 69826438291503)) (node (node (lf 2214830105) (lf 3473779) (lf 2214830105) (lf 2214830105)) (lf 1135011022027194524) (lf 14698586269) (lf 3080313))) (node (node (node (lf 630829) (lf 3260687) (lf 630829) (lf 630829)) (node (lf 128104984289445) (lf 15301640199) (lf 128104984289445) (lf 128104984289445)) (lf 56630687948871) (lf 128108474179749)) (node (node (lf 117110136316053) (lf 3522869) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154468903) (lf 116559507521576) (lf 3154468903) (lf 3154468903)) (lf 14027432133) (lf 62129722712165)) (node (node (lf 837756402579759250) (lf 3490135) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 170427658059798) (lf 16913186902) (lf 170427658059798) (lf 170427658059798)) (lf 118761551593620) (lf 140203773485263)) (node (node (lf 6644080675) (lf 3408255) (lf 6644080675) (lf 6644080675)) (lf 8523341871) (lf 53332690001999) (lf 16980484285))) (node (node (node (lf 1695889) (lf 3490073) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 11274616849) (lf 58827831877675) (lf 58827831877675)) (lf 44535120453701) (lf 1612349146650951718)) (node (node (lf 84023517438318590189256710) (lf 3408193) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8781505959783715651750) (lf 123157382692916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027448523) (lf 130307900350637)) (node (node (lf 12684894365) (lf 3457381) (lf 12684894365) (lf 12684894365)) (node (lf 11584834534455803985946) (lf 139653010145376) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 119311441764553) (lf 1657386792527724592)) (node (node (lf 29140078370853) (lf 12080021509) (lf 29140078370853) (lf 29140078370853)) (lf 175925887369248) (lf 140202699612375) (lf 17114587327))))) (node (node (node (node (node (lf 548883) (lf 141304359002337) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 13422862408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6644342851) (lf 9371954918371161129118)) (node (node (lf 1695903) (lf 3277083) (lf 1695903) (lf 1695903)) (node (lf 10994736881380318609451) (lf 12483436602) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1477224663142154248) (lf 136904835916005)) (node (node (lf 711652314142883974) (lf 3391811) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 7583703085) (lf 136351522422836) (lf 7583703085) (lf 7583703085)) (lf 14966972619) (lf 132507057823917)) (node (node (lf 1302559) (lf 3424615) (lf 1302559) (lf 1302559)) (node (lf 103916399583387) (lf 16913301604) (lf 103916399583387) (lf 103916399583387)) (lf 123709622509721) (lf 132507057856721))) (node (node (node (lf 303109) (lf 3252619) (lf 303109) (lf 303109)) (node (lf 56627600613411) (lf 16107217008) (lf 56627600613411) (lf 56627600613411)) (lf 55530505183301) (lf 15101272273)) (node (node (lf 5570207763) (lf 3162407) (lf 5570207763) (lf 5570207763)) (node (lf 3288703019) (lf 15704662122) (lf 3288703019) (lf 3288703019)) (lf 8560262142083443769480) (lf 136905372803241)) (node (node (lf 101715094446217) (lf 3424585) (lf 101715094446217) (lf 101715094446217)) (node (lf 417811) (lf 117661166649416) (lf 417811) (lf 417811)) (lf 132505178595533) (lf 69826572574823)) (node (node (lf 10671579287) (lf 3309935) (lf 10671579287) (lf 10671579287)) (node (lf 103916399665325) (lf 17047715966) (lf 103916399665325) (lf 103916399665325)) (lf 9150593986187708924056) (lf 203416228479026))) (node (node (node (lf 40134926082057) (lf 3260681) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 12483354682) (lf 26940786663461) (lf 26940786663461)) (lf 8412670172895966150788) (lf 1876069)) (node (node (lf 46731190542357) (lf 3440943) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 123155503644696) (lf 12685025453) (lf 12685025453)) (lf 1679437) (lf 13355929156955920744490)) (node (node (lf 1270046982769180699) (lf 3342675) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 103366442524836) (lf 131955623329876) (lf 103366442524836) (lf 103366442524836)) (lf 12470386349580669698066) (lf 140203907735787)) (node (node (lf 123705863954589) (lf 3408249) (lf 123705863954589) (lf 123705863954589)) (lf 8523341883) (lf 15101239453) (lf 16712016089))) (node (node (node (lf 1286277) (lf 3178773) (lf 1286277) (lf 1286277)) (node (lf 128104984289417) (lf 15704580202) (lf 128104984289417) (lf 128104984289417)) (lf 118210990497987) (lf 129757741613220)) (node (node (lf 7822230220957885309060) (lf 3506487) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449600047) (lf 126455112319016) (lf 7449600047) (lf 7449600047)) (lf 1941709) (lf 62129722662989)) (node (node (lf 1946378261) (lf 3342687) (lf 1946378261) (lf 1946378261)) (node (lf 136901614280857) (lf 15705260138) (lf 136901614280857) (lf 136901614280857)) (lf 52232641372183) (lf 8855513644349823500462)) (node (node (lf 87650737709102135901454371) (lf 57349) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139650796044462) (lf 69825364418639) (lf 210015244632126)))) (node (node (node (node (lf 1335429) (lf 141304224686305) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 14362386518) (lf 99517413499043) (lf 99517413499043)) (lf 97322144410151951708749891) (lf 53332689952801)) (node (node (lf 139273) (lf 3359007) (lf 139273) (lf 139273)) (node (lf 102815948431523) (lf 14228267092) (lf 102815948431523) (lf 102815948431523)) (lf 119311039013063) (lf 132506789404873)) (node (node (lf 1253401) (lf 3178821) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 116560715481146) (lf 132503030849709) (lf 132503030849709)) (lf 16040845519) (lf 139104127590573)) (node (node (lf 6375612447) (lf 3359083) (lf 6375612447) (lf 6375612447)) (node (lf 855787295844155546) (lf 136354877866086) (lf 855787295844155546) (lf 855787295844155546)) (lf 123709622493385) (lf 141303419314353))) (node (node (node (lf 1351813) (lf 3318163) (lf 1351813) (lf 1351813)) (node (lf 3154436131) (lf 2064517) (lf 3154436131) (lf 3154436131)) (lf 97926681079912863791333380) (lf 141302345441441)) (node (node (lf 5570256915) (lf 3375401) (lf 5570256915) (lf 5570256915)) (node (lf 3288703013) (lf 16644186232) (lf 3288703013) (lf 3288703013)) (lf 1486230763086635074) (lf 9150666052579048063144)) (node (node (lf 119309428007049) (lf 3195211) (lf 119309428007049) (lf 119309428007049)) (node (lf 33538661834789) (lf 126457259802696) (lf 33538661834789) (lf 33538661834789)) (lf 132505178579145) (lf 69826572574767)) (node (node (lf 14966579351) (lf 3441009) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 122060489179290) (lf 2089191))) (node (node (node (lf 110512261243017) (lf 3244301) (lf 110512261243017) (lf 110512261243017)) (node (lf 1333088032240467976) (lf 14228185172) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 56629748359235) (lf 1603340847750594628)) (node (node (lf 83418980732527781374738436) (lf 3260721) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906349229) (lf 131951596797976) (lf 15906349229) (lf 15906349229)) (lf 7315529805) (lf 130857723322570)) (node (node (lf 102814874558611) (lf 3473749) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163456660) (lf 14631485526) (lf 846777897163456660) (lf 846777897163456660)) (lf 186922681647124) (lf 132507192058063)) (node (node (lf 1008894837821505680) (lf 3506553) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8523341871) (lf 16980287645) (lf 141303956185273))) (node (node (node (lf 1679533) (lf 3162391) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 16644104312) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023060679) (lf 61029808365607)) (node (node (lf 2080579607) (lf 3440955) (lf 2080579607) (lf 2080579607)) (node (lf 12819243183) (lf 16912810024) (lf 12819243183) (lf 12819243183)) (lf 6376005711) (lf 13429734148748914294828)) (node (node (lf 4093878293) (lf 3473761) (lf 4093878293) (lf 4093878293)) (node (lf 136351858458776) (lf 17047437438) (lf 136351858458776) (lf 136351858458776)) (lf 1540282755446259734) (lf 62129856946257)) (node (node (lf 93469629776035) (lf 1187845) (lf 93469629776035) (lf 93469629776035)) (lf 4228358177) (lf 12913288357382309134366) (lf 1720444884026638398)))) (node (node (node (node (lf 1597575) (lf 1157564759124345056) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 15033475168) (lf 125905692598437) (lf 125905692598437)) (lf 111063963566275) (lf 1585320401457250336)) (node (node (lf 1187977) (lf 3277089) (lf 1187977) (lf 1187977)) (node (lf 129204361715875) (lf 1786001) (lf 129204361715875) (lf 129204361715875)) (lf 114912455598217) (lf 128108608430249)) (node (node (lf 1261025489527685140) (lf 3162439) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1080961229026328720) (lf 125356808634426) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 53331750412361) (lf 9298240007368015970476)) (node (node (lf 4228112407) (lf 3506539) (lf 4228112407) (lf 4228112407)) (node (lf 4094124085) (lf 136355146301546) (lf 4094124085) (lf 4094124085)) (lf 119311307448473) (lf 9445818464107210014896))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 1105937) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 125907840311491) (lf 7181475939)) (node (node (lf 10403111059) (lf 3522857) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 17046839422) (lf 7315234853) (lf 7315234853)) (lf 129206375243971) (lf 1925227)) (node (node (lf 7969822186296669536392) (lf 3391821) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1387141674136125476) (lf 16913072200) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 8855378520966094717072) (lf 69826438324303)) (node (node (lf 53328528793629) (lf 3359091) (lf 53328528793629) (lf 53328528793629)) (lf 1135011022429913260) (lf 15101288605) (lf 2039929))) (node (node (node (lf 630801) (lf 3162383) (lf 630801) (lf 630801)) (node (lf 101716168335497) (lf 1785991) (lf 101716168335497) (lf 101716168335497)) (lf 47834057990211) (lf 1603340847750348836)) (node (node (lf 99516339626131) (lf 3424565) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 98967321215016) (lf 3288719399) (lf 3288719399)) (lf 13758980293) (lf 129758144315562)) (node (node (lf 120407194820755) (lf 3408215) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228177943) (lf 128657222615126) (lf 4228177943) (lf 4228177943)) (lf 14564368533) (lf 140203773485287)) (node (node (lf 2617548835) (lf 3416479) (lf 2617548835) (lf 2617548835)) (lf 8523341883) (lf 1135026967093543068) (lf 17249050861))) (node (node (node (lf 9961593105864873607174) (lf 3375385) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 17046757502) (lf 1400875) (lf 1400875)) (lf 8486466157489772093574) (lf 1612349146651181094)) (node (node (lf 47830836371475) (lf 3277117) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819226791) (lf 116560312827956) (lf 12819226791) (lf 12819226791)) (lf 6375989319) (lf 132507057873069)) (node (node (lf 12684861595) (lf 3375461) (lf 12684861595) (lf 12684861595)) (node (lf 94902964506261946789871642) (lf 131956428636256) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 14430036119) (lf 1657386792662171728)) (node (node (lf 29140078338083) (lf 10201636888) (lf 29140078338083) (lf 29140078338083)) (lf 175926021685280) (lf 123710025195679) (lf 141304358887647)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 15436128358) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 46734412128323) (lf 17248821471)) (node (node (lf 1204243) (lf 3195173) (lf 1204243) (lf 1204243)) (node (lf 1053937981860438178) (lf 15302008932) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560262142083443769540) (lf 136904835899593)) (node (node (lf 88520954929301) (lf 3293511) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187619) (lf 136351925076026) (lf 3557187619) (lf 3557187619)) (lf 62128917192781) (lf 62129856929895)) (node (node (lf 10805829787) (lf 3309933) (lf 10805829787) (lf 10805829787)) (node (lf 33539064504349) (lf 16913399920) (lf 33539064504349) (lf 33539064504349)) (lf 136904298930329) (lf 9445818463007429755056))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 1035920284480454790) (lf 11275395112) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 125908377215173) (lf 6913024067)) (node (node (lf 46730922074131) (lf 3260715) (lf 46730922074131) (lf 46730922074131)) (node (lf 11611234469) (lf 109961363914776) (lf 11611234469) (lf 11611234469)) (lf 129207314800843) (lf 13355938164705535475786)) (node (node (lf 17044376608787) (lf 3293521) (lf 17044376608787) (lf 17044376608787)) (node (lf 103916265447589) (lf 123159530176596) (lf 103916265447589) (lf 103916265447589)) (lf 5704933443) (lf 110620845065368920025317422)) (node (node (lf 53328528777241) (lf 3506547) (lf 53328528777241) (lf 53328528777241)) (lf 1564735) (lf 16980336845) (lf 3080313))) (node (node (node (lf 9887797121271134814212) (lf 3293455) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160357) (lf 15301927012) (lf 128105521160357) (lf 128105521160357)) (lf 98530627489893313900199942) (lf 130307497435301)) (node (node (lf 117110136348821) (lf 3359031) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243499) (lf 117659019165736) (lf 4228243499) (lf 4228243499)) (lf 1712333) (lf 62129722712141)) (node (node (lf 981871590655615122) (lf 3539287) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 170428463366166) (lf 139652339056726) (lf 170428463366166) (lf 170428463366166)) (lf 1761367) (lf 140203773485231)) (node (node (lf 2886000675) (lf 3441023) (lf 2886000675) (lf 2886000675)) (lf 8523341855) (lf 69825498701911) (lf 140754468831420))) (node (node (node (lf 1302663) (lf 3522841) (lf 1302663) (lf 1302663)) (node (lf 58827831894059) (lf 11275477032) (lf 58827831894059) (lf 58827831894059)) (lf 40136939708425) (lf 16040927463)) (node (node (lf 87421443301523) (lf 3440961) (lf 87421443301523) (lf 87421443301523)) (node (lf 1450033) (lf 125356405981236) (lf 1450033) (lf 1450033)) (lf 14027448519) (lf 139104127639757)) (node (node (lf 1319069) (lf 3506533) (lf 1319069) (lf 1319069)) (node (lf 11584825526706189451290) (lf 126459138850916) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 136903762043093) (lf 132507192107241)) (node (node (lf 55528357437477) (lf 12080685108) (lf 55528357437477) (lf 55528357437477)) (lf 1597507) (lf 122610245099679) (lf 140203773386943))))) (node (node (node (node (node (lf 548899) (lf 141304358904033) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 14227767301) (lf 95119098552483) (lf 95119098552483)) (lf 5033746499) (lf 9371954918370892693662)) (node (node (lf 1695919) (lf 3391773) (lf 1695919) (lf 1695919)) (node (lf 96218878664867) (lf 13422362641) (lf 96218878664867) (lf 96218878664867)) (lf 1477224663142137864) (lf 128108608659657)) (node (node (lf 963853893275631750) (lf 3424579) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 7583703081) (lf 16912908340) (lf 7583703081) (lf 7583703081)) (lf 16040714443) (lf 139104396091597)) (node (node (lf 2214846491) (lf 3457383) (lf 2214846491) (lf 2214846491)) (node (lf 105015911211163) (lf 139653278580836) (lf 105015911211163) (lf 105015911211163)) (lf 136903762043081) (lf 141303419347121))) (node (node (node (lf 565253) (lf 3260675) (lf 565253) (lf 565253)) (node (lf 3154452519) (lf 16643981317) (lf 3154452519) (lf 3154452519)) (lf 55531042054213) (lf 17248821465)) (node (node (lf 1812127763) (lf 3211559) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 16107044881) (lf 3020251173) (lf 3020251173)) (lf 8560262142083443753096) (lf 132506789159081)) (node (node (lf 119307280490633) (lf 3457353) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959840803) (lf 14631370824) (lf 3959840803) (lf 3959840803)) (lf 123709085573321) (lf 62129856897103)) (node (node (lf 12819095707) (lf 3342703) (lf 12819095707) (lf 12819095707)) (lf 103916399665309) (lf 14967070923) (lf 2089209))) (node (node (node (lf 79790579942186610048679940) (lf 3293449) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 13422362631) (lf 26940786663433) (lf 26940786663433)) (lf 8412670172896167501956) (lf 59930162520133)) (node (node (lf 46732801155093) (lf 3178801) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250925) (lf 125354526933016) (lf 15906250925) (lf 15906250925)) (lf 5167996997) (lf 13355938164155175485482)) (node (node (lf 1270046982769172498) (lf 3375445) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 103366442524820) (lf 136353669906516) (lf 103366442524820) (lf 103366442524820)) (lf 1744981) (lf 132507192090831)) (node (node (lf 123705863954585) (lf 3424633) (lf 123705863954585) (lf 123705863954585)) (lf 516143) (lf 16980385997) (lf 16712016057))) (node (node (node (lf 1417349) (lf 3195157) (lf 1417349) (lf 1417349)) (node (lf 128105521160329) (lf 16107044871) (lf 128105521160329) (lf 128105521160329)) (lf 127007083520195) (lf 1062977070777794724)) (node (node (lf 1237015) (lf 3522871) (lf 1237015) (lf 1237015)) (node (lf 91277957943850287122169894) (lf 128654135607336) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1695823) (lf 62129722662957)) (node (node (lf 4093878299) (lf 3375457) (lf 4093878299) (lf 4093878299)) (node (lf 136901614182553) (lf 16107913328) (lf 136901614182553) (lf 136901614182553)) (lf 1540282755446358086) (lf 9372026984762097385646)) (node (node (lf 11208532131) (lf 1105925) (lf 11208532131) (lf 11208532131)) (lf 139650796044446) (lf 69825364418591) (lf 210015244501054)))) (node (node (node (node (lf 1597573) (lf 141303956250849) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 1785861) (lf 125905692565667) (lf 125905692565667)) (lf 13356277955) (lf 193520556818512)) (node (node (lf 270353) (lf 3490079) (lf 270353) (lf 270353)) (node (lf 129204227498147) (lf 14362001425) (lf 129204227498147) (lf 129204227498147)) (lf 119310502125705) (lf 132506789404841)) (node (node (lf 18143619768341) (lf 3195205) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849705) (lf 117660227125306) (lf 132503030849705) (lf 132503030849705)) (lf 8781650092566125297862) (lf 9298240007368016167116)) (node (node (lf 2080595991) (lf 3391851) (lf 2080595991) (lf 2080595991)) (node (lf 103366643761306) (lf 16913317990) (lf 103366643761306) (lf 103366643761306)) (lf 136904298930389) (lf 132506789224625))) (node (node (node (lf 1613957) (lf 3326211) (lf 1613957) (lf 1613957)) (node (lf 56628003266595) (lf 17046683653) (lf 56628003266595) (lf 56628003266595)) (lf 117111478853827) (lf 141302345375905)) (node (node (lf 82814444134824463330082835) (lf 3408169) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094042157) (lf 2064401) (lf 4094042157) (lf 4094042157)) (lf 1486246156383649867) (lf 8855486620552901755048)) (node (node (lf 6789122479188201341064) (lf 3244363) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661834773) (lf 128656283091016) (lf 33538661834773) (lf 33538661834773)) (lf 132506252353741) (lf 69826438324327)) (node (node (lf 14966841503) (lf 3457393) (lf 14966841503) (lf 14966841503)) (lf 139100905971885) (lf 15101288661) (lf 2089175))) (node (node (node (lf 6198790635083801870468) (lf 3260685) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1333091880732508168) (lf 14362001415) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 47834058006599) (lf 1603340847750594596)) (node (node (lf 83418980840616371454885892) (lf 3309873) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8707709976289488486564) (lf 136349643374616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315497029) (lf 130857723322538)) (node (node (lf 120407060603027) (lf 3490133) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228276263) (lf 123159664394326) (lf 4228276263) (lf 4228276263)) (lf 1531270608053633044) (lf 132507192058031)) (node (node (lf 1008894837821472912) (lf 3539321) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8523341855) (lf 1135030266031145164) (lf 141303956054201))) (node (node (node (lf 918828892453732484) (lf 3211543) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 2064391) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393151171) (lf 56631493189671)) (node (node (lf 47830836387863) (lf 3506491) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 139649252048936) (lf 16040468655) (lf 16040468655)) (lf 7449747535) (lf 132507057873125)) (node (node (lf 10478020867438799962132) (lf 3490145) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 136351858360472) (lf 125359358771296) (lf 136351858360472) (lf 136351858360472)) (lf 12617996332616565440534) (lf 62129856946225)) (node (node (lf 1351717) (lf 1089553) (lf 1351717) (lf 1351717)) (lf 4228259873) (lf 123710025195735) (lf 17249067247)))) (node (node (node (node (lf 1335443) (lf 1157564758855909600) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 15301640197) (lf 125906229469349) (lf 125906229469349)) (lf 1613893) (lf 193520556703776)) (node (node (lf 1319057) (lf 3391779) (lf 1319057) (lf 1319057)) (node (lf 129205167055019) (lf 15033171985) (lf 129205167055019) (lf 129205167055019)) (lf 128107668906181) (lf 136905372803301)) (node (node (lf 1261021641035644936) (lf 3211591) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1080961229026295952) (lf 126456320278586) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 62128917192783) (lf 9298226494919463764140)) (node (node (lf 6375596055) (lf 3178861) (lf 6375596055) (lf 6375596055)) (node (lf 4094124077) (lf 16913350762) (lf 4094124077) (lf 4094124077)) (lf 136903762026649) (lf 8892402629997261095088))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 1187975) (lf 96218610196643) (lf 96218610196643)) (lf 125908377182403) (lf 6778806339)) (node (node (lf 84672462880915) (lf 3162411) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315365933) (lf 92369177608216) (lf 7315365933) (lf 7315365933)) (lf 129207314784459) (lf 61030211084387)) (node (node (lf 7969822190145161576584) (lf 3178833) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1387141674136125460) (lf 139651399532616) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 8855446076609906966672) (lf 69826438324271)) (node (node (lf 2214846489) (lf 3391859) (lf 2214846489) (lf 2214846489)) (lf 1135011022429913244) (lf 14698586317) (lf 3080313))) (node (node (node (lf 368669) (lf 3211535) (lf 368669) (lf 368669)) (node (lf 101716705222821) (lf 15033171975) (lf 101716705222821) (lf 101716705222821)) (lf 56630151012419) (lf 130307766132933)) (node (node (lf 117110136283283) (lf 3473717) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 102265856147496) (lf 4228259887) (lf 4228259887)) (lf 1679563) (lf 130857655943338)) (node (node (lf 120409073901723) (lf 3424599) (lf 120409073901723) (lf 120409073901723)) (node (lf 170428463464486) (lf 131955757547606) (lf 170428463464486) (lf 170428463464486)) (lf 119311307415701) (lf 131407411994831)) (node (node (lf 2885984291) (lf 3359103) (lf 2885984291) (lf 2885984291)) (lf 69823216705583) (lf 1135030265628426396) (lf 141304224653501))) (node (node (node (lf 1302673) (lf 3408153) (lf 1302673) (lf 1302673)) (node (lf 25841543503907) (lf 10200743953) (lf 25841543503907) (lf 25841543503907)) (lf 8486466157489704943750) (lf 13208364209366475784230)) (node (node (lf 5838659603) (lf 3350935) (lf 5838659603) (lf 5838659603)) (node (lf 16040452263) (lf 117659824472116) (lf 16040452263) (lf 16040452263)) (lf 7449731143) (lf 139104127639781)) (node (node (lf 1286299) (lf 3391845) (lf 1286299) (lf 1286299)) (node (lf 11584834534455804051498) (lf 136354475212896) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 999917878962077846) (lf 1657386792662171696)) (node (node (lf 55528357404707) (lf 11274616837) (lf 55528357404707) (lf 55528357404707)) (lf 1441185969645944864) (lf 140202833862871) (lf 141304358887615)))) (node (node (node (node (lf 1089541) (lf 3195139) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 15704342533) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55530505150531) (lf 15101321377)) (node (node (lf 1543675923) (lf 3227941) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064430763) (lf 15435874321) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7969930299079227113608) (lf 136904835899561)) (node (node (lf 101715094462613) (lf 3342663) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187603) (lf 16912957498) (lf 3557187603) (lf 3557187603)) (lf 62128917192777) (lf 69826572574827)) (node (node (lf 10805829783) (lf 3342701) (lf 10805829783) (lf 10805829783)) (node (lf 4094074925) (lf 139654083887216) (lf 4094074925) (lf 4094074925)) (lf 136903761928345) (lf 811091))) (node (node (node (lf 1368199) (lf 3178761) (lf 1368199) (lf 1368199)) (node (lf 1035923583082487942) (lf 12080021511) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 125908377247941) (lf 6913024035)) (node (node (lf 46731190509587) (lf 3309867) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992683) (lf 116558433779736) (lf 12684992683) (lf 12684992683)) (lf 129207314768067) (lf 13355938164705535475754)) (node (node (lf 32437673631771) (lf 3342673) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916265447573) (lf 125358553464916) (lf 103916265447573) (lf 103916265447573)) (lf 5704933395) (lf 110621361578709332567638062)) (node (node (lf 6509830173) (lf 3539315) (lf 6509830173) (lf 6509830173)) (lf 516155) (lf 16980336797) (lf 3080313))) (node (node (node (lf 1286289) (lf 3326223) (lf 1286289) (lf 1286289)) (node (lf 128104447385737) (lf 15435874311) (lf 128104447385737) (lf 128104447385737)) (lf 98531217785703672605851654) (lf 129757943210180)) (node (node (lf 6641530511650192507012) (lf 3408183) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468971) (lf 14631108648) (lf 7449468971) (lf 7449468971)) (lf 15906513101) (lf 62129722712109)) (node (node (lf 981886983952629915) (lf 3211615) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1396149972701069334) (lf 15034171488) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 52232641470535) (lf 140203773452495)) (node (node (lf 3422871587) (lf 3473791) (lf 3422871587) (lf 3422871587)) (lf 140200551866543) (lf 53332690001951) (lf 2089087))) (node (node (node (lf 1433735) (lf 3162395) (lf 1433735) (lf 1433735)) (node (lf 58827831861283) (lf 12080021521) (lf 58827831861283) (lf 58827831861283)) (lf 1477224663142154308) (lf 15638257831)) (node (node (lf 118207768879251) (lf 3506497) (lf 118207768879251) (lf 118207768879251)) (node (lf 3288719401) (lf 126455917625396) (lf 3288719401) (lf 3288719401)) (lf 14966989007) (lf 139104127639725)) (node (node (lf 12684861589) (lf 3539301) (lf 12684861589) (lf 12684861589)) (node (lf 11584834533905444192282) (lf 128658162139236) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 119311441764505) (lf 141303419363561)) (node (node (lf 55528894308389) (lf 12482723845) (lf 55528894308389) (lf 55528894308389)) (lf 4765294659) (lf 140202699612367) (lf 1153061708313116862))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141304224751857) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517145063587) (lf 14228168788) (lf 99517145063587) (lf 99517145063587)) (lf 5570617411) (lf 9371950412022486253726)) (node (node (lf 927837191354318982) (lf 3440925) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082665643) (lf 13422960712) (lf 102816082665643) (lf 102816082665643)) (lf 128106595147973) (lf 128108608659625)) (node (node (lf 963857191877664902) (lf 3457347) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 91882494582086001678942224) (lf 139650057355316) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14966972615) (lf 139104396091565)) (node (node (lf 2214846487) (lf 3506535) (lf 2214846487) (lf 2214846487)) (node (lf 104466222637226) (lf 128658296356966) (lf 104466222637226) (lf 104466222637226)) (lf 119311441666201) (lf 132507057660081))) (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 16644087928) (lf 56628003282983) (lf 56628003282983)) (lf 55531042086981) (lf 17248821457)) (node (node (lf 3422740499) (lf 3227943) (lf 3422740499) (lf 3422740499)) (node (lf 4094009387) (lf 16107315312) (lf 4094009387) (lf 4094009387)) (lf 1663051) (lf 136904835670185)) (node (node (lf 119309428007061) (lf 3490121) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959840787) (lf 123158724870216) (lf 3959840787) (lf 3959840787)) (lf 132505178595529) (lf 62129856897071)) (node (node (lf 14966579355) (lf 3375473) (lf 14966579355) (lf 14966579355)) (lf 139100906021045) (lf 14967070875) (lf 2040039))) (node (node (node (lf 79791760533807327459983364) (lf 3178765) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 13422878792) (lf 26940786647049) (lf 26940786647049)) (lf 1630279) (lf 59930162520101)) (node (node (lf 46732801187861) (lf 3211569) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 126454038577176) (lf 12684992677) (lf 12684992677)) (lf 7315497035) (lf 131407546245291)) (node (node (lf 102815008792731) (lf 3391829) (lf 102815008792731) (lf 102815008792731)) (node (lf 101167217803412) (lf 16913170516) (lf 101167217803412) (lf 101167217803412)) (lf 46734814781461) (lf 132507192090799)) (node (node (lf 123705863938201) (lf 3449251) (lf 123705863938201) (lf 123705863938201)) (lf 516127) (lf 16980385949) (lf 16711884985))) (node (node (node (lf 1417373) (lf 3227925) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 16107233392) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118211393167559) (lf 1892455)) (node (node (lf 1677910035) (lf 3359035) (lf 1677910035) (lf 1677910035)) (node (lf 11879702699) (lf 131952670539816) (lf 11879702699) (lf 11879702699)) (lf 5436465227) (lf 13429734148749316948012)) (node (node (lf 2214830101) (lf 3408225) (lf 2214830101) (lf 2214830101)) (node (lf 101716906541208) (lf 16644784248) (lf 101716906541208) (lf 101716906541208)) (lf 1540282755446358038) (lf 9372022478413690945710)) (node (node (lf 11476967587) (lf 1089543) (lf 11476967587) (lf 11476967587)) (lf 139650795946142) (lf 12913153249393488019486) (lf 1720444884026638398)))) (node (node (node (node (lf 1204359) (lf 1157564759124410608) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 1785989) (lf 125906229436579) (lf 125906229436579)) (lf 13624713411) (lf 193520556818464)) (node (node (lf 401425) (lf 3178785) (lf 401425) (lf 401425)) (node (lf 129205167038635) (lf 14362484822) (lf 129205167038635) (lf 129205167038635)) (lf 119311039013061) (lf 136904835915977)) (node (node (lf 18143619768329) (lf 3293509) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030833321) (lf 14631256122) (lf 132503030833321) (lf 132503030833321)) (lf 1712209) (lf 9298240007368016167084)) (node (node (lf 4228112411) (lf 3441003) (lf 4228112411) (lf 4228112411)) (node (lf 104466155389082) (lf 139653412798566) (lf 104466155389082) (lf 104466155389082)) (lf 123709622493337) (lf 141303419117745))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 6912532515) (lf 17046741118) (lf 6912532515) (lf 6912532515)) (lf 125907571876035) (lf 9445746397715736690848)) (node (node (lf 10134659219) (lf 3424553) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 2064529) (lf 7315267629) (lf 7315267629)) (lf 113813212455107) (lf 9150634525732254580904)) (node (node (lf 7969714099905612644488) (lf 3293515) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 29140480991253) (lf 131954818023496) (lf 29140480991253) (lf 29140480991253)) (lf 132506252353737) (lf 61030076833871)) (node (node (lf 8191210140627843104918) (lf 3482023) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971869) (lf 15101288653) (lf 1892567))) (node (node (node (lf 7379382255801213173892) (lf 3293453) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1333091880732491784) (lf 14362402902) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 56630151028807) (lf 1603336999258325028)) (node (node (lf 99516071190675) (lf 3375413) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 16912678936) (lf 1433647) (lf 1433647)) (lf 12249124497688531386436) (lf 1071986469458493610)) (node (node (lf 120409073885339) (lf 3539285) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228276247) (lf 125358687682646) (lf 4228276247) (lf 4228276247)) (lf 186922681532436) (lf 140203907735759)) (node (node (lf 1008894837687255184) (lf 3187075) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4228341807) (lf 1008926177527169180) (lf 136904835801273))) (node (node (node (lf 385055) (lf 3227927) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 2064519) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8486430125394151096454) (lf 61029808136231)) (node (node (lf 5838675991) (lf 3522875) (lf 5838675991) (lf 5838675991)) (node (lf 12819226795) (lf 102266661453876) (lf 12819226795) (lf 12819226795)) (lf 5302214727) (lf 139104396091627)) (node (node (lf 10805813403) (lf 3514795) (lf 10805813403) (lf 10805813403)) (node (lf 1531963) (lf 126458870415456) (lf 1531963) (lf 1531963)) (lf 14564384967) (lf 62129856716849)) (node (node (lf 29139809902627) (lf 1187973) (lf 29139809902627) (lf 29139809902627)) (lf 4094042145) (lf 123710025195727) (lf 17249067231)))) (node (node (node (node (lf 1597587) (lf 1157563659344281824) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 15301910628) (lf 125906229502117) (lf 125906229502117)) (lf 46734143692867) (lf 15101321433)) (node (node (lf 1450129) (lf 3522851) (lf 1450129) (lf 1450129)) (node (lf 129205167022243) (lf 15033573472) (lf 129205167022243) (lf 129205167022243)) (lf 128106595131529) (lf 132506789388489)) (node (node (lf 1261025489527685128) (lf 3227975) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 434227) (lf 128655343566906) (lf 434227) (lf 434227)) (lf 53331750395977) (lf 9298240007367613317292)) (node (node (lf 6375858207) (lf 3195245) (lf 6375858207) (lf 6375858207)) (node (lf 4094124061) (lf 139653681234026) (lf 4094124061) (lf 4094124061)) (lf 136904298930377) (lf 9445818464107209818288))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 10201653272) (lf 127004935774371) (lf 127004935774371)) (lf 117111747322053) (lf 6778806307)) (node (node (lf 1220629) (lf 3195179) (lf 1220629) (lf 1220629)) (node (lf 90673421238059478307651620) (lf 98966247473176) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 120410416439491) (lf 61030211084331)) (node (node (lf 7969822190145161560200) (lf 3211601) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1387137825643986964) (lf 117661971955796) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 8855446076609772716176) (lf 69826438291535)) (node (node (lf 6509830175) (lf 3424627) (lf 6509830175) (lf 6509830175)) (lf 1135011022429847708) (lf 16980336853) (lf 3080313))) (node (node (node (lf 630813) (lf 3244303) (lf 630813) (lf 630813)) (node (lf 97318121808009) (lf 15033491552) (lf 97318121808009) (lf 97318121808009)) (lf 56630687883331) (lf 130307766132901)) (node (node (lf 99516339658901) (lf 3506485) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 109962437656616) (lf 7449485359) (lf 7449485359)) (lf 15906480331) (lf 1941613)) (node (node (lf 120409073868947) (lf 3473751) (lf 120409073868947) (lf 120409073868947)) (node (lf 170428463464470) (lf 136353804124246) (lf 170428463464470) (lf 170428463464470)) (lf 14295802005) (lf 131407411994799)) (node (node (lf 3422855203) (lf 3383707) (lf 3422855203) (lf 3422855203)) (lf 69823216705567) (lf 1826911) (lf 17249050813))) (node (node (node (lf 1433745) (lf 3424537) (lf 1433745) (lf 1433745)) (node (lf 58826892337187) (lf 10201735192) (lf 58826892337187) (lf 58826892337187)) (lf 1646665) (lf 1612345298024710182)) (node (node (lf 5838725143) (lf 3375425) (lf 5838725143) (lf 5838725143)) (node (lf 16040583343) (lf 14631206964) (lf 16040583343) (lf 16040583343)) (lf 7449862223) (lf 130307900350669)) (node (node (lf 10805813397) (lf 3424613) (lf 10805813397) (lf 10805813397)) (node (lf 11584834534455804051482) (lf 16913268832) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 123709622509781) (lf 1657386792661942320)) (node (node (lf 55528894275619) (lf 11275378728) (lf 55528894275619) (lf 55528894275619)) (lf 175926021586976) (lf 122610245099727) (lf 17114718399)))) (node (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 15704563818) (lf 1368103) (lf 1368103)) (lf 55531042021443) (lf 123710025179345)) (node (node (lf 1812111379) (lf 3309861) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064422562) (lf 15436226662) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8560226109437932765320) (lf 128108474212521)) (node (node (lf 101715094462601) (lf 3375433) (lf 101715094462601) (lf 101715094462601)) (node (lf 483379) (lf 139650460008506) (lf 483379) (lf 483379)) (lf 101553310987325458780586000) (lf 62129856929871)) (node (node (lf 12819112095) (lf 3244399) (lf 12819112095) (lf 12819112095)) (node (lf 4094074909) (lf 16913465464) (lf 4094074909) (lf 4094074909)) (lf 9150593986187843240136) (lf 811059))) (node (node (node (lf 1630343) (lf 3211529) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 12080701492) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 7822338331541218279556) (lf 7181459523)) (node (node (lf 46732801122323) (lf 3391789) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 117657945423896) (lf 15906218155) (lf 15906218155)) (lf 981897982156300482) (lf 109411845445267746617638954)) (node (node (lf 32437539397651) (lf 3195219) (lf 32437539397651) (lf 32437539397651)) (node (lf 101716973625493) (lf 126458065109076) (lf 101716973625493) (lf 101716973625493)) (lf 5839151171) (lf 110621361574202983892762670)) (node (node (lf 6509830169) (lf 3252619) (lf 6509830169) (lf 6509830169)) (lf 4228341807) (lf 15101239501) (lf 17249018089))) (node (node (node (lf 1417361) (lf 3391763) (lf 1417361) (lf 1417361)) (node (lf 101716705222793) (lf 15436144742) (lf 101716705222793) (lf 101716705222793)) (lf 98531217821735768159698950) (lf 129757943210148)) (node (node (lf 7822122132367603810436) (lf 3424567) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 123156577386536) (lf 4228243495) (lf 4228243495)) (lf 1679557) (lf 59930565189709)) (node (node (lf 1286173) (lf 3277151) (lf 1286173) (lf 1286173)) (node (lf 101716973658265) (lf 15302606948) (lf 101716973658265) (lf 101716973658265)) (lf 52232641470487) (lf 9372026984762366017742)) (node (node (lf 6644097059) (lf 3506559) (lf 6644097059) (lf 6644097059)) (lf 140200551866527) (lf 69825498701903) (lf 69826438225983))) (node (node (node (lf 1695879) (lf 3195163) (lf 1695879) (lf 1695879)) (node (lf 10994520702001000833058) (lf 12080783412) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12101424440460528091144) (lf 1071984270166769830)) (node (node (lf 118208171548823) (lf 3522881) (lf 118208171548823) (lf 118208171548823)) (node (lf 7583703087) (lf 128654940913716) (lf 7583703087) (lf 7583703087)) (lf 16040730831) (lf 139104396091621)) (node (node (lf 1286293) (lf 3359079) (lf 1286293) (lf 1286293)) (node (lf 105016045559979) (lf 131956697071716) (lf 105016045559979) (lf 105016045559979)) (lf 123709622509769) (lf 132507192074417)) (node (node (lf 55528894341157) (lf 12483338298) (lf 55528894341157) (lf 55528894341157)) (lf 5033730115) (lf 140202699612319) (lf 141304359002361))))))
set_option maxRecDepth 524288 in
private def p2438096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x351622885649a8335044e54d438f362a9a6a0cc6b0a9534fe06283349a7b10943258c670a9134ee039873b10b625844d147e787861f9a494c9cf12510ed620784d308850ece1da8067076534e63ed85cb197134de318863317161d045c94d35907627545d84cdf8a5a337a699c4dd09b21972698c4d5097d34be271806d0b8e1c52696c4df087d34ae26f84429a53010c08c4bdb8b7a2f6a693c5990c5d34961de83f29a471e6c690c2ed0f21345e68b8a049a3f31d42a64925935e249268ec6d70cb9346e1e98cd29a330b5c1fb4d178f723254677cc5f138533b6163806c99af0f243f14c89906e25ea642c83b12a21592639c72318e52f7634d868f19e525e65128ced17ba27e441389f1004600843d48a09190a1e9c50c8317066e234446a88d7106220d441b88ad12f2253466b87d119c6285434e8c8913e932161b289f50f4e1e9450c8a2d04520f246424cd78b2a335a676ca2519de33b45088809145133b65ee89f90046008418b8337119e20ec4ea8ced1a2b176c6884cef99de2892689c9d712e534461e487e49913008c00f8c889a1f176c6698d0d985a159267bc9c712a93226114824a990f2f9c2b24c1f93ae25425eeccef19122f743d28a2c97bb209c4f883631a1a0f245ee8a110b361e9c60f8a19140a32544a2894b107620d44ea89791a0e321a5eec36319a62f744ea883b183e33da686c7d10f4a28b41e48bdc991333bc676882713e20d8c1e48bdd0f4e307c50c8a05192a251441d89d519112f762ca859b140a284464a8bdd19a5307e4f5801d01b2307c1a28d0b858e0d1a684cc2112e5341e344869519e5209e07788269a0b0854681c6990cbd21761d783ad10b9340631c8cff88a219c2636c02300420c5c6364cfd842a1a6467cc6ed0cbd330e2758cc293c7155c1a4482799f22894075882690bb1c14036482794121ebc3d68a19145a0f24010801f0f72278c4e089cb10b220ec41b882713aa21e44af87e30fca046439b81bf0bcd20be039882f10b933ee42c882712be179a67cc0ef19dd33de4a28cd699eb25fc4eb891e99e728646718a1499e3251c4e9896699df1ea45044ced945a1ffc5144ceb8e0201b2459c839116533a639b87e0915f271c4574ce798a625ca672c5df0fd1338e01280231889338621d865c99bf1c043cd4cb98e0a32e266ec72319b718c43384cd98c6219da644c7e51912176c5084cd7992a281266ac6310e4619ca669c5db0fc933463078ccf8fc233366298964999720cc4b44bdd97ba2752664c4470ce1331e66088f8998b177c3098cc389da1f82660c9d311a132fe2eb8cbd98861f8265dc9d312e932e6383806c996f25bc43c4c2b98561f8a65ac7230fc532ce46d8cb193ae23da657c833138921f64e7887c995b0e441f94cab938a271c47d4ca991f6329e41989c50f6d32963f284f70fc521fe4e8887e994732644674ca18bb6327e3dc8c5598aa1f9264ec56509ea1f8264dc7290fc1326641d89d50fc9325e1d38388992b00940108c9099271d3c2948796992314e42a648b1906a22c2647c7a3119e275c4d94c8d8bee12ec2d54c8b8e1601b2644c80d190f1f8c3918a2093d3236c41d89e8990b008c0108317066e0d54641cbbf119d32064ba867318ef20c44c04c37986e092a4f4c8ab0495278e4f489e30f72270441d89d50fca1f8c27b8c7698ff2ee446d4c7d984e0cca63dc39306e931e625e85aa98ef1ce403948d99072236263acc71128d31ce41d89d50fc531c64188c6f93861ee2636c7bb1386274c468833698d720dc4a64c698a9a319e4bc89af129531964a68c6392de235a630c92118bf274c4a34c5d97de235262dc72318b31ef462bc7e318ab2704629c9d713a931463de8671189f30844e04c4d8c9e312e60287ba989327144e389aa988f113c3384c458c62193a621cbb913a931064df88a691cf20ec4734c37986e22c261fc319187b008c0108336987710ec2524c3980e630bc42a4927906e249a61bc83513921ef261ac81b10fa0502619c6f50fb530c622c856509ee19c2617c81f10fe0502616c9551857271c4ed4917937e245a614c7490f31309e3dd8c0398062342612c8831177268445d4c23862e08a419b8677119e30864eb897e983f15641a28181183b137c0364c1b884a193a60cc6310c99305e49489cf12153056330865f09c21c0c0364c0f8a12303a609c2970da9304631986d90d79262e4eb898a981f0bdc0434c0d8c661b12605c71b16dd3026143838a980f15242238415082530164ba8c0393a6270a600c7b716e92ffe07b80f517f12ff64708bfb935e26125fcc22f04622eb65d6800697ef214c0394bf5816e152a5f9c1ed0cc52fc61e2807297df20d44bc4bed81de0d5a5f5c22906a92fa62b3854b17cf2f744a84be589c61b2a5f1c7ed0fb52f8641888d106692f7e40e800697bb20ec4a24bc7800e07fc5e34bdb8b7601b25ecc3ab0df52f5e36686d50596135c0364bd590aa2f4e02d881f10912f4638d8672979f20640034bcd897a1b4a5e5c0c71793001c5e3c05b10322f164e7884697871eec1aa8bc193822efe4eb88da977b15945ddc951177320ec5dbc9c10f692ed649489cf12692ece4bf86708df71bf437d806c97630f4c3f14baf88c212dc2094bad80e620744e88854975721540394ba99366275c4e04ba7881e1b2a5d2c0d90ab1) (q (ReplayFast.packedGroup 6 0x6fc3de89c510660ef447d83f2921f07f453f81ed15160d0c1c88d43121d2ece31986df084e192a487c90f152e15fc54384250a9d243e0df87bd138a272c419883711f621e41fc824702311f363198d788af7030453d81fd14fe07c40fd8975128e07b4551863317661f344878a8f0b1215ec53b8a8b1af3192c36f854f0a9214ec6bd490f9af2243a439c8db13ae21ca6bcc5390a9a350e05b83468f9b2a8c31987cd0f9e192c04c80970dae1b646a14bb3818229ec0f881fb128e2ecc5478d79150e16442ce8a8b14ee109c20f85390a9635ee51889eb011202ec0618bc89af31094487ca8b11172a4c2db8aae8b1b0e9c54180cd863e1e8a060c9b503da2a8c3198a3113d6025c04980890b1a2a7c0668aab0d2209ac138821f0f9a0d841b28a7f14ee07dc0ff831711162a9c36c890f17662a3c07787a306b2100429c854111b62a2c003883b0b2220644398a87103603042118d56976716142bd8a87084a2a2a487c9750c95222e3218099012e243c3cc8ab30e320f243eac3551856237a066c58d153e25d40f68aa3012e024c03b805f019a222c135821f046e0a6c551864312ea222c4518aa7121e2acc04c809700ee01d4030805f0f72270441d88db13aa0f9c1e483550fc60c7c38c8a830f2a1e6438a87d5070d229e1e4835a914718cc36c864a911718cc346864b0db22a9a066c58d15462ecc0668aa6818306e40608112819b2a7c3d780cc9057001c452882393a220720ebc1bf07f103360668a970f6a271441989ab138220ec4458649153e09040f68a3113d6025c0498089151e075c10f81d304d61a4c5438423083214743bc877305560b5c38f823311462294453881b103e208c423881d10ae016c0038073037a03d409d85dd078e06620ebc6490f6a270441d88db12a220ac4e2883311f6263431981d706aa0f245e24bdf903e107c5ef4bd597aa01ca0ebc241146227ac18b834f03ae35de1588d5d85560fc2415ca8f152e20ac2b38d4d8bb62f163d58ab290571e841ac40cd8f6a272c41b8879138a20cc4d589c11076254446d8649153e09044c689750c6628c44f580cd0d262a1c6a7842308322a2c2c7857714ee2a3c077882b06b21e8418b856903ae11e41558778905703bc51889eb0112074c415856908f211ec3bc8773022a045c15582d702ce08cc02d8bc5114520ae51889eb0f4215041ab800705be20a4119882b1151033620a81ed0132025c049826b043e03325d9c1ed0b1a2a7c20a8099012e024c346826b043e1ef44e089cb107620dc46d895113aa21e45d98a97019b03342128a870b3215fc24f8a77151e111c29c8c2981de15a25d9c643121e2acc68a87af151d243e04c809700c2017c3a48c290e2a1e520ebc1d7063e0c8c10088991036206445a800707fe1aec6a686c28ceb0ac415583f8819b2a2c51889eb0b16163c2bb8a8714ee2a3c20c80ef06b21e840eb8323062e15a4003847b1032045408b881b0372218c066458d954618cc33a8aa70db21c6c2c6483599ea11f22c6c24112ea07b451889eb012e024c044864b0b1a2aac3da89c1138a272c41d8833106e25fc4d588790ce619c43b98775043e074c1fe84c908f213a415582671aee29fc100835f1132226c44f8a771036207c4158835103220fc4878007009210a405d81148b1b10543338d5d150e1094545857b0b1a2a3c54b84510a3a1dcc4d389d71765357604c8097012601e403b8a350b0a1a9c1358d5d093d35de4a38a3113d602243da89c1138a20ec41988db12fe26ac33986710ee61dd41fe84c908f213a46bb881f103a2124486800700b610a405e853d0a9535de1698a310112215448a807308b635d61e380f71adb0c5c1ab467583da35b433a4d6f8d8a1af426384aa9adb2a8c6b787cd15561ed44e0883b13aa35b46b9c72d19ad35c60db83c707ed35be31980970126099c138821f0f922aac3da89c1107625fc339872d1adb2acc6b0c801155d19d63338aa30132025c03c80770cea1b5c3cb879b0e321d9c35186a5155618cc3dd89c1107625fc6b086709ad316dc5494d6381820cd26b0cd6b150d32460628c908ceb25d455186330cea192a6afc67317732ee44bf4675954618cc0f684151abe2a1c2128a8b0cea2aac04b80930f76270441d897f1ac2099c10f86730cee1cb42288d6915653586551863303da10546af8a87084a2a2c33a8aab0f76272c41b8879138220ec4bf895111b610643218099012e018402f8d610e321cb43cb8ab30e2a358c33b8d6b88a235a63d68a8e9acf0e4c1f94d638e5e07b46b1866f0e5a2acc3978719146227ac04487fd0f5a175c5478bff0ad5358e03b807507760f846b18a7f074e35962a983489ac728c44f5808906520c5c1b583570afa2ffc5474d618ce219cc228847b089e2a3c2bb857d152e29dc41a81bf022d20d651889eb0112039c0758bf88ceb026404b80930af616543518a8f14ee1e64135827108a21c6410f83610cea29fc4c2831701de20d447083589abf199c04c8097012601e403b8a350d4a1e64135849f0e32087c223867512fe20ec4e087bb155616146aec23f003211d26adc31907260cca614c099012e20046144d598bf22a4a6abc84700b535562c2859d151e29dc6a9c5391aa303142a54d4f884a192a6a6c2dd04fd352e18e8bce9a9331a43254bcf90362f3a6a3c5ed1525) (ReplayFast.packedGroup 6 0x10542ac45f583fa30622e9cd1311b51616030805d0c0e16142fa85f90b9d16162e986071516175c030805d1566351c54b85cf0b4a161455388331bce025c04c86ef0f2e1c646f04de79bce1bbc3be86ca9bcf1bbc04c80971bd21c643cd8807197a2aaa6efc3c90fd120ce5518ab3146227ac0448ddf0fc21f9438c82e30e661cb454f8de715561ed44e189c5106220cc4a3897512d2183c0c4807310a6206c4238de90d021a2c54d8a870c662ecc2128c1b1a9e153c159816700b537a604c80970f321f4c3ca4de78132025c40386890f3116166a38607152e2acc2eb85849baf0264049806113de127425184151bae1a6c4bf8a9b088620ec5d389731bcb1b5c3254de3984225122c2c58517e22aaa665cdd3103f332c3da45859bc62a7c2c28a871ba6207c4b245858132024c235868f0b0a128a6f1c7231bc31f846efc9d5107627043da8ddd8f522aaa6edc36317d229da6ecc0c5066d375e34d86a7153629ec6eac63110f1374e28e860c9a8f351c3034c7798ee26d26e8c3c91a220d546e7c9db11bf271c46f4dcd93b6372e4e389829a8307f41998c5d1835301e37787668c2f35043dd45d38c0e018402e85d50bda174a303c07900ea181c30b860497e31ee44e0881f90762754688460795162a3c29c85d700f201d451a89ef0c2e2a5c30086070b4a169c3d287ab1556168454f881f0f7227044e18c07107620c44a889470ace366c07280b717e202d40e8801a97e30ca40858539146227ac4e089c3138a20ec418883312a2251c4b485670aca15246cd809d07fa001c40c881b10c603240b3860e903f2aac29c85d7146227ac0448a3513de29fc18b87b91382270c603883b1062236c4a889470ace15942a48d9b01ca027407b83fd08b202dc5fc80b506aa006c0e88007103a207c42a8bf0980f14e44e089c3107620c44a88947180e15926e4c39306ed371e228851d0aca254441d89650c1937164ac896f11c52ea65d480cc936720ec4d987a29b43254c4e989b497cf251c41889670c1d20de29c8451084a15945f385488c2f185c303ca8b151e181c55588370a72175c6e28a770f7236844e04dc5812a024c09780b719df1ee46778d9a9b8706fc3dc860f1997332c4e2460780f201d43d286050c0e37062d88aae990f321c6cd4dbf888e02640498451150e1a6c24e8a9b082a36f60fe8c449b73111c24e4db781de06fc2b38951107625943074be9837e183a41bc0e515162a3c29c85d7106e36e455548379516175c6db8a7f01ca2a3c29c883714ee03145f4483794fe03945458a8f0a7202540498075146a042418b80af026e0d9453d8dbd11c620dc4ac85669b7b0d6411487a7153d36de04a809300ea28d46db8dbd1556041c1b181369b7b03945478dbb8a7236e65dd85669b6f039454780b70a722fa26dacc1f138136a66d483349b67026404b87430dde1e5a6d8c3050ee936be29c85489b5b1ffc5574dab8e3219c26d4cc1f119d369e38e87e09b4b1c643f04da3888e127a6d0c83b12a2367e07785669b3b312c60d4d9b8a72152a6ccc5391b2f1e8c5d4cba90f753656319864c9b2713042d54d9190021f6a6c7c6331b17312c3264d898f522a3a47fc3f3107320e447f4d8793aa20ec4b9864c9b0b1cb433846918e3a16062ed87e081832a8c31981ed018220c443a89810b062aac6c4869114f607f453f85811b0a0d0a2c0c63303da1a4453d81fd14fe2a0c6c580b70b022a3c6c38a770b2a16745458a870a7210942a689451b1b20ec4d980cc9b0f29ec6c580b70b022a3c0778d868b0316042c28589152e2a1c53b81bf1a51362e0f683469b13160c3e38aaa9b0f04540898043037e2a1c2cb8a969b0b0e9c5574d8381de29da6c0c79718e31c6443cc2290ce51a4604b809304ce09c410f86a30d222a9c5e88a9e8f9b14743b9458d8a3a1de22c1cc71018115ee22886768aef1cb433940c1954626d40608a7b0af62aac3e6857706da1eec4e2883311f6270441d88db03fa29fc3198aaf072207b42c183a70f422a0c1de858b86aa090c1f84577818229ec2c681fd14fe07b42bb8a7701b20d222bbc0c114f607f453f81ed069215ec5558577018229ec3dd89cb106e21e42c680b701de162a6bec419089212024aec53f179d162e08a811300862a1c2c581bf152d1f360608a7b03fa29fc0f683430b1a15dc2bd8aab018229ec55781ed03fa29fc3e68a770f76272c41b8879138a20cc47d895d152e162c5438043068e02dc07781149af703bc692c3bd06ad25761d38a83072206fc69247cd81b20d1a2c6c577018229ec0fe8a7f128e07b454585390b1a2fd41a3458d9546251c4da80c114f607ec0f881fd14fe15dc4ba8a8b0c6614e40f68aaf0b0629dc5d987cd0a96107c6bd4583824e16341a44577818229ec2bd8aab03e207ec4ba8947154618cc54785770b0e15f42c18d7d150e2a2c54b86df0c921eec4e2883311f625a451889eb0112153c2a480a30a76001c40c881d1036207c423895d00b606f40b586150c1e0fcc28983c9078e17aa2bbc57b01822a3c1b685769aff08a433b45778aee2aba6bec5870afa2a1c6a78a8a8aef030453d81fd14fe251c0f6857714ee161c2be8a87151610941a380b70a9d35e629d853d1791243e5e083568aef030453d857b155607f453f894703da243c2bb8a9706860e441d38a831a87))) (q (q (ReplayFast.packedGroup 6 0x18042d88a9715561ed470a89c3138a270420a8427084a107c4e989c713ae251c468896912a2152c6a68a8702162a7c5188099012602244f585650ace18343078447013a13a40b3849f08ba1a4c48a8a7b13a22124432881d00b60324003827583f20e7418d833281832a0c54985b7151614e43008aab153628c404489eb0c6203043da8e151392270420f89af13ae2522060c60115562eec5418447152616dc300855b0b622aac54b894d0b3e168454d8631151614e404c809701261ed470a89c31392105421389d3135e127c4ba8947130a152c13a8ab30b0620046d986a5018229ec32686d71b01160e5418601152616c454b85b70ab62a2c29c8aab129a16842cf84471536385421380930132105424f87b51386274c4a3854b04ea2acc4e089d711b627144e38969139226bc4c2897508ae11643188667154e1aac2c185670bba21543398c07103628c404489eb06be29fc05f8bf89037087c3188a31012e024c04489eb04ce07b432686e500b6206c4234c07946202244f580bd17f121563da89c5138e25a447d89c9135e26b44e189d312ea28c404489eb0e4e01cc42a89d11092301c30a876b0ede306433a805b02d60fe2603c08913d6182c0de805b0dca0c0c3bc4583816e2a4c2d88a971506115c22c858514620254049808913d603942b1809d025a183c1af81b714fe0c5c5fc867306aa1c641dd83bd0b061ff213acaab15361ed44e289c712d227244d789851386274c44a845708b2042c3188a31011227ac2ed85670c1a183c04e81b7037a09d4553872317fe19ca13ac4770c6228c404489eb0ed21a942908a7b126a24dc4e789d11032214c4248865000e01cc02d80c9044607dc18d827503c528d618c833292ab1524633864e929b2a6c54586310a7228c404489eb0f6a38544e489c1082a107c4d789d7106225264c28951186237ea300cc07154e1e9c54f8601153618c44a48a8315262abc2db8a8b0a7216c454b807700f2253453f87a515661d942ed8723106e38a44aa8a87088e369c6eb8aa2929b2a6c5458e4f0c6214e404c80930bb61c8c41b8a871c52111c41884a3082a1a9c2a48a7b129a32246df46019292301c5418a93155e16dc54585390b622a5c3d38a9f0ab602640498a3500f2392454384510f4a2acc72285db0c01376e5fe835498c3109423e8c610a9125263d289489aab07b460c49d5837e0fca4a4ca83155e2a4c2db8a8b0b622a5c6038ddb14fe395c4ed89d5138e275c4a489651aaa39145434e5795061e9c54f8aaf152616c454b8c071566176c72acdf3154d376e54187a7153e2abc54985b715162acc60385b1152e176c55387231bbe255629c80950126276c4ea89c713ae25244aa89650a96159c3078ddb016e0434072812d14ed301e3d28a93155e16dc5458e191536201c54185b1152e1e9c54f8ab3180e176c3508837150d394e4eb89d51a293946182877890630264049844708a220c2727c7a5156539364d38e4b860a1dda724c69b094a128c21784749c8f271c4a44e45954e2acc2ed8dd29bbb319c3254977938e25da541ca8f1506377243bc9c710ed38fe71f89dc9247271c4914a8395062aba721c71919ad390631c872d10f138be63f835a9bd3237c1ab4a83951e1eb45598e2f154e2a4c03b80750b6e2a2c3d78a9f0f72270c4e289c113a6271c4eb88e9136a276c46d83e7079235cc55186ef1bd21f5c72083570fc60c5c18f871914fe2a0c36585a9192d39065498a31011227ac3f187190e6e1b2c36685a904e60e24541831f06fa1f941aa8191014a19ac5fc853b0f4537a655983c9153e2acc6f48c58921f0c5c48748e59202239271fcbfb0ce138f600b80b31b2538ee38d86709c731c643664e378e4638d63da8e33938a271c718c9db19ad38be3d68ab30f6a27144e389db0f5e2a7c3918cd68b07160c5414e2d8e362a8a715c51d037e1852714c5650ce2389e5fd89569c4b02640498a3500f2128c252842d08e937a604c80970e321cb43cb86ef1545301e04c809700ee01e46f48c070f35388e6e687e0987702640498c3a9c4326bc4d64e1f88a2387628e847c8c0318042b24e1b897e1b4a70cc6ff0132025c40386950f35318e4a68c630669385e2128e1598ea1522709c45119b5384636c8d949c1f1c8c2288e0d9a1a1f82705c0ef1b3e0f246e283569bc337841f84e0987221f6a703c3530cf138161ab8bff06a9215e42b80729c0711442b44e018d0219726ffc6ff1b2137f634c8a7a9bef1c643cb4dad999a183a6b0c61512db25bc4b6483b802e055c6c94831893a2a1a2c1cdad1ac22aac6fb8099012601e403b8a3500be2a9c3d687ab070e2a3c54f8a931bfa2a8c14d871b0c7200640f38475155e1f4c2db8a8b0a721ed44e089c3107620c44bf894712ea34042a48a87082a198c24e8a9b0b061b643264dfd9bee0e243f68a930b521b2c3e98aae9bf719dc5ff85689bf308541b64df78fae2aba2c2c585155d180e07280b48c03307c4b245858c06161403c80750b6e17043004df58bae2fc26f9c7230fc137c63188d7e9ab31e7c33946039ab2180c5574def8ee637b64ea8deb93ae269a301c58500f201d42db85c10c052fde38d86390ce1206e40d823117ed379e18b83329bc30e4436b87da9b57111c6d54607816e181a6a3c0d50691344e1b6834690670da406c836c8c0f) (ReplayFast.packedGroup 6 0x24be507892e925727b44954039804e00e2017c9e7005d23d600e88f4843b00ac10e408785ce3ae2028c02700a10136013804c809f009c02740478116011a022c08b008901260458048808f00c4023404580620112024c0310091004e009808680230044043400f801e021a00dca67003526e6527801a936f292c00d49b594de006a4d7ca5700352686535801a932f29cc00d496f94c6006a4b0ca470035256651f801a928728dc00d494194be006a49fca5b003524ee51d801a9267290c00d492f94a6006a495ca33003501f603e801a80f701ec00d403f807e006a01ec03d003500e601c801a805f00bc00d48f593ca006a03fc07f003500ee01d801a80b723d402d400791ea001a450c8f5114101ce4b0807290532584414491b92c224ea48cc961125d24264b0891a908b2584422484d93422132416c9a1105920964d08824920f268448c48cb9342232a421c9a1108520864df8820913b26fc44e486f937e21ba433c9bf10cd21064df8840912b274444a490593a2265a481c9d1125522de4e888b69137274444d486593a2219245ac9cf116921ae4e7886a917f271c45f4887938e221a480c9d31369133e4e984ce9113274c444486193a621820f1c9d303c505b64e9816c815b274c05648e993a623a242fc90110bd2146480885091df2404477487b920221ea442c96f110906664b7819890b725bc42d48c392de2562205c9af08150ade4d782b68f4726f43d148c193761e8a45fc9b70f45225e4dc87a28a8725042a14895927e150a446c9430a85133e49984ce8817241c20548899206102a443c90508152216484840a85cb230c17242b791820ada430c8bf056d078e44a81e290bf225c0f14199911a06620b6c88502d9216e444816c90b3221c0b640ad90be02b2428c861015901ce42d8072909b2164039405b90a2016a425c84b00b520b6426805a800f20b400348299052001a412c825000d20864108006908f18c44234bff80662ffa5fcc03517f1206601188189a7b18c469e481b8dfe206a75fc71b1a0139fe1b28e7e9ce70d9473940f9806603e2183c08f060d070604681c081970084065420180460802101c023040508ce01a823288b700dc22d445f806e117a22ec03708b910ae012842a88530094214451f8122147a023c01f008d011600f80448a4302442904049803e0122064c0210191087615d821c9d73025c75c4c77813231da696c02d1a5934ae0168d2a88eb00fc23a4471807e11c2239c03f08e511be01f846e80a300e40284537813214da298c0990a6114d604c85348a67026429940dd8052037206fc02901bd038601480e08623025c1884315812e0c520e4c0950391073604a81cc809b00e402641cf812a073a027c039009d303e01f8c0e820700ec08141078076041a082c03b020908f601e823c847300f411c41098076042221fc02d087d038e01480e28627025c18941cb812a072a11dc03d047508fe01e823e888700b42214441805a1102222c02d0889086e015821a843300ac10c4e79805239e2424c4d310910ed601683b49d7b081c108829a903318c431d863d000e080c40c89cf11313aee3cf83210402193275cc2b906253ade0c085d500d60ee275acded0fc53ace25d86ca9d631e4c27f879a9d5f087c5e14ead8096128a755c4bb0a1926464d789909d530f643f14ea7809604da469c9c711a53a96109865e931b274c4c64ea3850e0be2750c6f70d96134c32e41a7834e0e2274fc6f10de601b274ec6fb0fb53a6e147838690a7214c0394e99857e0a6a74bc4511cc13a5617182e106a93a4e1ed8e918bc21f9267dccfb00e5213e02d8961109d3a3e3ce864a935b329c4d544dd8f2613743cc496b935a26bc4b54e8d862e03bc1ac8dc50ad53a2e41f88239046001a744c2d505a60d52743c391070d3a1639185809d071e846cf4e81926e24364e8890c9cff1a9c73ec59d0fa139ee36c8b409cf302c40b880e0843b079c10e4e77809604b20f4c1e9070d39d66f687749ce7012c2ce81349ce330b46cf4e6f85760e1a736c22f0c7a19ca735c72d0fc139a614b83869ccf10bc32e4e65888e37aa731c1b10c25398673086709bd7143c24e497f8ee637ac4bf4e618f3a15a272fc6f10d9539764ed87e099d710e432e4173871e0e1c0b98bd6996301cc429883c8e1f1c0c675470d8e1a01ac3874913939e244a388c31f07a60dda1f2c06900ce1c421f1c3e501020f8a4a8c1bf1b3e0fcc65889509cb7114472cc7b51b6a15aa72bc3db0bca1f92724c79f1c7e1f8a615c679130730ac4c14e4595be2dcc5bc8b111bf70c141e183f09baf0bc414d4dbf8b9617240364db38b8a171c0364da18bb2184c6c0c4e90ac93536034806b076134f63db8c4f0ced32261a3834302fa037a63bc4dd0a61301e3188d3c93af0c7c4e2c3bd06a926d64da87a2930b082432f4975805200b42ac494d94a6021a4a4c79b03020b0c1d8485583fa21542fa494794d6021a46dc7a50f5a2d5a468c6310c662e1a066c0cd1b42367a42ec4510f4631dc3384853939e214a42acc5d0665212620784c0908f19c4684864a903b1e8c6d085649037285c42e8afa8b072abc060ca9b018218045558a930b622a0c2db8a8b0a72156c04c80930f6a38542c189c1082a109453b85a113ae2a1c24e8951088e30a22c1ca9f15062a4c2db8a8b0a72)) (q (ReplayFast.packedGroup 6 0xfc404683051db2296437f8a649f3b276c4698f8913b223a446f83190fb60e4419a8377017e03140a0888110de03e41ab4f9b89521f847ccc9db13c220e446988df07860e4c1f88a3504863b527cbc53b0c7e22fa254c4a91f2b176c3d48ada998f03144ea8cc706693e4e14686cc89530f0c3f2839993c220e44ec88e913b6234c1c983c3147227d453c8a3514e60e642544f918a72159a539c393099f06dc1f9439987320c641528a728953276c4698f8913c220e44ec88e906320f0c1c98ed907e20ddc1ba8a35066a01c404f81d502822204441889d1042232c4168203083e0c1c25486e30a36133a7c7c539117d3e2e0de860e9f130c641cd8f67818e0cd276cc9e11072276447489db11a60c641e1839306ee0dd419a83f1013e05041688ed89e1f07647b38f0f1f122e8a01ec013001e00f27c4cf891a6b2e7c2ed87b713822efc18c8d350fbe2d64575835504523e2a69acd35173d3e3635e84c70d893e2e3d78b8c9f133bec5cf4f878df2198a787cf750b6e3c3c5a24f858dc6146c3b94f0f95b229245448f0f0bc2177c7c1c7b71ee3270c4e68cc111d220e418c83c307263dc27c0c86501953dfe0fe8c2714693df60fe86529ecf07647b38ba31e1e176c7bdc7a916b13de65cd872317193dde0778ace9e1b278441c89d911d2276c469831907860e4c7864f679ece3dd62db8b489ecf16dc7b34f73813e058c61cc2dd18713dc619a837707e227541f9809f02c20bf4065886710ad3d9e78785db0f522cda787c31907860e4c78787e483b3076457b4f5b845237420ecc1d916b93cb639a87e29e571c745d848ef91de278276fc6830d2a34c65b7872316e507665b583191a623cac56e8f5b1e5a17842ef8b39141a29445488b691dbe2d7c3dc89c31382317c6608c531ece215c7b889010a92152c20180bf104207646ad4f3b86323cea7b8cb3914a2283429d853d104207bc6ad4f2d95ba2ce43dc89c118a61f8476f8b5f16d21c647968b630e5a3dbe3d78b609dbf1ee44e18cc119761ecc18c81fd1dbe3db619b8f6b8f3a151c3274f698e462ec27b3c3d50fc61c6439a8f2d16c53d960f781f91af1320e64189e49ec714747254f61882a1a0c3304f5f8a7614f45e74d3195ee34c47958add1eb63be45af4f5d8dce016c4ce4f5b8f522d9a7accbbf06ad3d5e54e8a5d17a93cde0fe8607997633043278607066d34c679b8f2b16d6283c5498b6916ce34c45b187af16c21cb469ac7b71a6a27027aac72d17613d4e113822317593d461c983349e9f143c3cb4f4d83da356a7a5c72d19793d263da8b669e8f145c3064f458cc2197416482189e871c745b24f418dfe1e4279fcd330a613cf65748f1317313cee1cc8f3983f20cca79bc7a91e553cd618281d69a6334c46df4f3395be3c6c5b74f31972214745964d318e161f6c16382bd0cc61b3436984350a0a34c2774c53913b6277c7238cf71dd222fa642cc8513813cbe4b6860c9e5b1bd436587db09aa3c8a795cb6b15ee3b5c7938adc9e5307b43304f27863234441e9839313b6278446988df1072162c51a4f258dea1f6c32e84df1e4706042e74f218a72383a78fc83913c13c6e6f883d304523c6a78ec51317a93c6e6e78ed49e3318e478bc4511c513c5637f86950cbd3c4e18283f09e231a0c34d8b2a9e1f276c4ec89e111a623a441c8f0d866a0ddc4ea83f302c2027c0c281410196219c4404f0b87a60d5a784c45116493c1e31c872d12023c164ec87e09e071bd432e4f018dba355a77fc43508253bf636e8bd29df71ee44e08c531be13be661389e49def0c7c77242b783f60e541808279056d3bd628e84829de702440468612929b2a4c4a64ee992da1594774860c9dbf28345288a9115ba2d9c0fe87b91dbe270a4dfc305137d3bc6215800712213ba620484e90a96152405f847909923ba2777c6310c662cfc3a98b409ddb0c644804eeb9042220215bc6e1056d3ba6215890b12262f3c31e845c9dcf21bc42b4ee592022762771c4d509be104a770c03709de1174003891c9dbf0c6462f8cc112020cdc51a86350c6e031c05f8399179e355c76ec4270a913b6e3188b6099470f0c65189e49db321fc5d549e58726279276bcb6b16ba176c5a54ed5863e0d52769c2890da1141e27e850709453b4614b81729d9f146c28a8bd49d9b159c0778ac89d9703bc2b54ec985e20bd40f54ec7852e3a7c3664ec59d3e1b2a281c5070a06104a761c1ab020d15de31c85769d832e5c5ce8b8f1d771c6c35d4eb98c66192a6f8c3d30fc9302e58a831f14e70f4c1ba4a6f970a2bb46f88b8e94d7142c3b28a6781021812531c77d0f021b2a52fc42d0939296e0d5810894af302c5b8405181260142529c0ef158128de0bf85588b0b16142da8a36949f0ae43664a33802a28ca525c6310452291e48086770ac315841ac4a438d96273c38b4a3f8d9a28ee33189c783ce271a51bc5a50b72273c0364a3381aa28ae1a38345058e086a4f2c31903fa0cca4e9c3bd07e1274625e8412939f1b2c15f86d4938f0aec10c49bf863e0ef4114835519660fc24dec1fb183126ee18b8eba8037288c00d49b9941626e24dbca07136d26d651589b4935f284c4d749a1944e26824cbca2f132d25be50f896e92c3280c4b0495993f625624a1c9f31285250650d8940927f285c49f493b93ee24ea499c9ff1265) (ReplayFast.packedGroup 6 0x178c6868ce883b3177c661416183b205845838b05129216dc5794949960a2be45698a1f16060f4c7f08afb1f4a14e47ee87e513b625dc4ee8e2113c220e44ef896d13b226347238a7d147a27e41b78de10e3225240f881fb1e9e2c04182872b07e20fdc1cb81b71d9e18327a7ca7f13f63fa43ed8bdb0c1a0b0c7a74fe992ee29f451e8a7f13f227ec36b86ef19722bfc0af86331766192c45f8d57083e3faa4a4c9491fd1378667b85390aca391c4bb8a7d147a27e41b78de1160225240f881fb1fda1f6c1c883f307e218346d781b7037a0bf4274842717a93fb64bb8a7d147a29fc4fc89fb0dae1bbc65c8aff02be18cc5d986bb1aae192c45f83ff1fd70c9c5e74de1860a37846d8494994fe27ec2de860d1f7a32e42878af10fb61a844a44fe98f4e3f9e580872315f93f9657f871d16013f8e06181189fc30dbc53f89fb17be0e4457c8fdd0fca277c4f0896d10720fc41828b010dfe1a544a48fdf8a1e18327eec5db1f4b1ea457a4bdf9f4a1f6a50fcb0514fa28f44fc8af915a60dbc1e18a1f0f6a270c4e489c1139a317c4588bbf18a620e43f187e519a613dc2f08af517be07c40fd8fc105c23b527e0c85317563f6430b8549084e107c6ab80bd10452f7e62f8cbb14fa28f44fc8fbb10a62eac41e8fc11fba2adc0df83f3072e0e547d980bb1ed62f7a7eec10b008e1ebc125822915f93e8e2128fd91c29353604e8356943f29fc4fd8ad315f61ee44e089cd18a620e43f18719143e1f6c1c88d4d17b60fc415e82c3060a2c043c987970d2e1a042988afd09f21cb43688afe9e2b214c5d58f151fb2185a78ac0c30176355c20d88229dbf240c5d54bdf91fe26cc327832517bd23fe31b863510450e662ed8f9082c307641cc8b7702c216dc59d416196f22b7c54a8a5506de0f0c1c988ff02c2279451a8b6d03da3b7c3f189e110723c547224edf9dbe197c37a86ff0f4e295c5b945e78e5a2dc20b0c39307860c6446788d71982239c6298c6b11f20ddc1ba87e30fca0fcc0c882dd09ee0584429882f111e258c0e08d530bcd23fe5ba8c4315be2de45ba83c307263dfc5b68a9514aa0dbc3f187e5180223fc4e686ff1072391247fc4f707261ee47d189cd031623fa7e8c19506ad3c3e5b9871d16e10e6678783991fa22e8a7edcd511fb314ec29e88229faf214c42b88210836355a7e8caeb1fa22e7c7ccc3c30f522d647cc8cd29fab334c7bd4fd381ea2f3a7e8caad14da1ee44e18cc107863ede7db8d5a87333c3c1cc81d89f9b031c05f8d5710962f3c7e3c8410446011c1254fc398661bd434d865f058e2f6a1ccc3991f85331e1c98cc69f870ef45768fc717422ac45388a2d06320e4c3d48b5b0a723f347c48f3b146a0cd40f681ef017e3f0c7e889e517093f467e7865f0dea2e5c31c87a7171d3f3e34a8683173a26fc5c74fc387260c6445f89b311d623ec4a2837714e63f0a7e6c3930632233c46b8cc1177e239c63588f906ae0d541bb8a7307e60fc407a822102c20c047e1cfc302813f2e29c8b5a9f93318c6cd4fc7956229c451683190f72270c4e68c5f198223a441c8f891e760e4c6ad833503de02fc7e183bd14e63f160a083769f8722044418821083620b27e0ccbb18be3ef27dfc08b011e093a7dec4250a921e7460d4fbb85ae0b841244fb18f72270c62f8fb09f6f1ee44e08c530fca177c2f087e3138633047c488e918be07bc01183191db23edc29d85491f73100c4804fb7904a2084441885702820b741be4fb5872204e41bb4fb390a6355c213854e9f63214c42b8d5708363b644104fa38f72270c6608f8911d20c643ed839106ee0dd461c8ed98a7a02fc30b441b8a76106c2a4439986320f0c1c98cc71db20e647d087e31f46176c2ef85e11f6628d446c89cd1f613ece76c83991f4617842ef85db07863e843f183190726331c2c58fb18f723ebe18c8a6915523ebc4678bbf11ce0d5c77380a506ed3ebe18c8f89066a02fc7d7458b938227345df88390b153ebe5348aa91dce3ebc46e4ee786ae3a5477380f89f5f23a41bb8c3906e93eae20a86629f53145c23e4fa39f4237c2661ccc30c193e864ed88d31e763e2418c8c3d13c220e44ec88e9195e0f0c1c98a7307e20ddc1ba8a35066a0bf40ea80bf0f6a050453488bb9102220c41088bb1f2e0a021ccc31914f228e457483c307260e643dc87e30fca270c2f085df198223a47c4833506ee0dd405f8c389f3702fc2a64ed989523b647d086011f46175c2ed87df1f523e6c47d8a1f0dae0c642de839310aa3eac65c8fad8f4e286a7d4c36f0e320c643ed83911a9a16f451a83b1119e330416188e711f20ddc09c8fa91f570fc41828fa69f531e4c3cb86a10a6213e42d54fa389523e847cd89db1be13e867cc81fd1be218042f08fa3143f287c7d08fa58e162f6a7d0ca1f0b7a32e47d04fa386de1f6c2de83b10fb60b0c1c887df0bb607f438c8fa9198223e41f88fa3060a3e947d34fa98fb60b0c1c881f903de07f438c83191f120cd405f8fa31f4a3e9c182871d0e560fc447c88e906ee0dd4612c141184a0a027d3c7a916a93e9634a87929f471ea45a74a1f942e1bd437f8a1f0e3a288a7d0c6fb1f3b2dfc38e8b7c9db33b647ce8bb09f3f18cc5a94f9d93b63e6e4698d5a9db32ec42548f9b0bb6177c2f083c313b6234c7c481fd1f3a278441c839307e6)))) (q (q (q (ReplayFast.packedGroup 6 0x41366738da69e773cec814504b97de225a824ce210ee53e560488f9499170f5439587e28e131c246455047884a228a7dfcfbf03fa2a62822c42108f9410e01b80330ad1410638e87e2a07f214c41e8046a05718e44804f8380b624f27b9c4270dc63df279ec3191f063dcc8158a6915520f0c79e502b8f6e273441c902a9ee70c645cc8a65154a0f0c1c987b71386270466088e918a60cd41bb8375194a1f8c0c88f729f073e0c1e19029203b3c7c3f24f839df62e6279ecf3d07263cee47d88f911ee234c4748c531e7628d41bb8f8306e93f764f28b5e9e7b0e4c79e4f1188a23b3e338879d0ac9133e2678baa8b1710546d741618b162c1c57c8161160a40744038b011fba2be41e187e513c220e44ee8e2115a60c1453e8a3d13f20fc41fb8397072a06dc767851d0b1a1ddc36b87190e561c74391872915fe2bf45d586cd17a6271c3718afb0d06197a767c3c30fca278441c8ad3060a0fdc0db83f1072a0e5c81d89dd1c42276c4578a7d147a27e45788f110eee146c7678bd3107e011c112824c9e2329f451e89f90e561ca47888bab1e1a2bec5e986e30ef140ee0df83f6a0670c7c1ab8ee70a7a027430b501d8b162c0c57c8ad3160e1ee44e08bbf18a60f4c6698af50f5e2bf47e7c2291da93d9637287749ec318f411186729e231c6438e872315fe2bf437a8685203a1b32731c40f09a6110247ec3c313a9162e2548aed02c22e8c2c58807173a0e4c1828e6315da201c5ce8305072640ec5768393146a07b45bc88fd100e2e745588a71145a3d845a48f6511f623dc8198f11172e1bd47e7865e9e23391c18c8335017e3e2451a81ed1f2e26cc7f585490c7210542108f110cc140ce29c87a916b53d9657689d3860a274a7b0c5b7204523f65768807173a0c141c988fd1cc72e1481d89e492e3210442548fd95da201c5ce8305072640ec5768393146a07b418c8335016e39145a48d3f15a2201c5ce830512e22e5c37a865f0f921f2c34d89d300a22cd447e81370a3a25b4731497195da3e241c98319066a28d44b881ef03da02fc79d83051eca2ac45388a2d206626cc4b486391c8e2e3c7b085489ecb23dc4e9497195da0c141c98ab114e228b47b2851b0c1a25c44e9503d837e032a81dccc111f2274a4b8c83912e122ee45d847ca07318340c58614a06f146c2668772a06b2e9c21f50338c1a146c6ab8f5f179e40c631f89b28b1712a45768ba106320e4c3db89c31982356c1de858aa05f11247cc4e458b6e2daa40fc09d01f112a60b0881f095239145bb4f719ee20702722cadf152a295418c836f100e2dcc1e183931c8a23ec47c88f711a623a46298f3b146a0ddc1ba87e51f0732943f181ef03220b745d5871d1f053f5632f86630d3610fa71fc737089e38fc6744f998a7e15927cac08f0eed3c360488ece9177307c48f44a9903e22ec78684a915b13c3640f88bb1f2a0f0c3f285451e1922ee40f81611faa22ec7cc4fa78a72159245dc8071f4e276c4ec89e111d220e481588ba9bc3245422d48bb91a60c645a18a6514420f0c1c98a7307e20cd451a837706ea3cec17e809f03de22ec6f04fa786323e9c6f885e107860e4c18287e307e21cac38e88fb11f2234c4748f3b066a28d41bb8375013e058c0f78c249f4f0f0c6698fa6a05b14743bb50258fa61b2a7eacfd516d2207c0b08807204a278441c8b6520570f0c814c3931e25409e31888bea04b207c1e187e520471ea476b4fd5903e15141e985b71e1a3f5269ac6ed0cb9300615e86cc903f207c4ed8caf1a6a3002810c663203f271c369501d938e197a7d0c0c71b3534d640f8d3518862ba47d08b44a037061c1ab50198d021bfc32f5017972618cc5c05015878640461c989d49a6b1514786881f903e34d456f8b751be2405476b83d30f5e404280ac5b716ed404e28c86db0ee540465e08b6e9a6b34d46f8500f808612027b8c84d11253bd60b880b101b934d640f8d35173e16dc5b34d359a6a207c77a85b715b93bd63dc85df0bc2207c2a285b714a22a447b84031806e00c477a8a44a0170f4c5e0c2290f6e2f0476a481f903e2dd46f88b3b152a295480587b71386330447483d30fc632941c98c3986320cd41bb8375017e064461c500d994e23aa7dbcbab1f0722dc140481f9be20c642f085df0bb6207c53c89f514722ba456c87b907a62ec476c89c31382317c6608bbf1dce3b5474a80c51aa22eac19b81d31fb1207e2ef85e1103e3e0c7d7c3d3198d207e2ef85e1103e3e0e5448a491f062d1240fc81f0bb6177c2f08fb707a62ec41c98fae9f6f0c643db89c1177e0f4c7db8033006a0d727dbc7b7138633047db4d638dea198a1cdc3190736358a663c319198d207e048808d1552207c30a500b8f72300c7c450099ffe1c42803c3d707aa2eaa785c31f1e1540161ba8379064e05025e1c2291785400e268853094ff29fc007801300222562800cb3f0e462d0a7ffc18d014a0502289c513089a120a7fec1970bb22eaa7fdc9cd0f713fe646988ea984f309c19a4ff7802224ea7fac01113413fce04e85410acd209e3968b8a803f008400f882702293fc625a85309fdf10ec3324fed890a2a127f5ca351e7607bc5e44fe98a8202942b34fe1910605027a7c6b90501378618c8f89066a02fc0a04d0d8a7a02fc2a54cc397f6225a64ec5e31939287e27a85649293) (ReplayFast.packedGroup 6 0xe7483e50eda0ae43b2631c0c518c6354a746c4511d1944965df8964a2473f645d551218e3a304288fc73310a5447606290b887b70f6c1ab81950fc9446e1ed80eb06ad44663dc8db50ad1445e016802b0d32199285cd0b9136d23ce41688f2a22b2ffc7c8444988922eb2889c3d313da279c3dc89c118a62efc66983d70fc63294819511188a2443e318881ca21b0ffc255510b91ca0d62884ce450c7a2402883c0f70acd44163dd89c1177e0d62881c63b17fd44060aa892e9d2326cc4e04d5f8452357a539c3c114e50f5e1eb8e9099cb1ca467250ff8e52178c3f450fd87ee05a41f850fb899236ba87cd0f707e6059c6cd50f782d6366a87ac9cb12da2724710877707da1852879c7290bbe1f82878c1f71fb143be17f8e950ee943b6004800d001626d2706c5e31c1943ae28e8614a1d326dc873c57d12e9439605f8334a1c707fc1ce8332a1c30f6474a87e2a1bf0a5436650dd9a22329467d50db87920d52322cc5f120219142a450d9801a002c00490cf1369435e0fe8d8ea1ab1ed44d050d383fa362a868c0e5036204b2867c00d0016002485c50cd837e432e65483f2a1933d7c44c82009bef18c41148ed511ba238465d88b1124a2fec325824d090a19cc36b82fb0a1e37da863c6350c6e2f3a829c1fd084a306c19b879d20a54316631854ea18708a4124446f810611ba860c6350c6e2f226d4c539018a36a46cf4dc78a72371a85fc6ef0d9542f66668dd2a17706fc5f38d52a17316dc49750b79a1a07fc0fb80c7216b109c20f8bc8a16706941f050b18342072a6cac1ff1b2942be37c86f700d942b6114863b06b203d441050ab86c642a606c8344a14b01a40338714a0d70e441a4503f8ad2389c33b503599ea120a7e1c22901de11440218c2912ae256c458887b11ca093408b83ed06b53c9635084a49c8b115c22c8bac983b0eb41d7806c90ab1f6c1d683af183904563d38b8f0f522d6c3e287c1156628bc18b8115082a2e8c81f8ad106ca2bb41148e45169214e442a8b85206a2cd421c8f25172e18e467686ff173a330c8354ced8fb6197c0c08cec9e4b3f0c37a8c331e4a197c1638db2a06b2d2420a847708a2427c33b86790c721c645cb8ea10dea40d284fc9812133317c6d7503f974604543d48b5b01de105418b8e45169214e4062903f0a9a25144a78bbf10f60d5c1f58112a09723943d1503f8a720314631854c9f9b14bc2514ef5881a11d2640c5d91d9521565c786310c860c5c5588a7115da08a40fe8c4512e625f46108bbf116629bc33983590496114422c8e9501ee03bc81f411597460c5c3d38b8f0f522d6c3e287c10f8e0454576909919022c7c77a86d71f9a412c5c2839310a9412e5598a2f17be2daa7e6c229062e0e4419988cf177e271277acaed21322e3c11483170fb619741c8833311aa22c45fd824b213e29ba640c7c5022a2bb484c87a7171e08a418b83290f522d6c3e08ab3156229c45178a2d19021f6c32e839107520eac1b38b8506662f6c6d98dbf00da042c46a88d71dae2d2426188b118d636bc41b82491b36107c1808fcc9903045457683170f4e2e3c5598a2f0dae32041c883ab10aa1c245c24c81822a1f1c3e283290f4e2e3c3d48b5b0f822acc517904b214a2d245c28a371a723bd474e8b9d19022e5a08ac7a7171e1ea45ad87c50f821f1c1b28114a0971b5c29c831706522e3c5598a2f15da42945c28631209617d2852c6610e12271c84ec175071942660f681fd2149045618b8329156628bc56880ef213242a458f90ab10ea23741ab83bb213a2d2408a811307d60cd2855cad121320ca45598a2f18be330419a83910fb63bd46a98b489deb15646df8ef5057e0e32854c317077a0e4c853c35717c32f8446e50a58cc22e12851c3bd163d42861c4838f057a0ee208ac539119e235c60f8cb70ad2045484fc44708a201042508b34a13b156477a8dbf21370e2415e838ea13302dc06285591691425e4d6877299031c6c319836306ca2c1c5768e110452320284ac2d903b609fa74cc389071a0bbc74c5093842a197a848c6330e3a192c847cdb1211b32ec4d4508b86ae41d41e38852a11319346f6c79f06651f9e3f38ded1b61421e2628428a10b412c3255083952e004400789aea10318dc18d88be978f07dc5e3507f8c6e0c6c480507d806e2f4c83c507b977e26cc1ab83550c76039c0758bf88207068c081507989e641de0cb8baaa0eb0d5c16f8358a0e714fc2248568a0e302e418e8334a0df1a7c836c04b094141ae5cb8b8f17a318e45e850698022004c01d50678a7e208a832c43d1c01283e2d88a93141d3fb6048808b1fd9283e5078db2a0c714fc48050618b8216b45b4505f818a309a82ec1d5054a0a02706c729089a383279ec87b12b53c9e43e8ffe990b1edc29c8c8491ef058447b8f2715d53cee63588c09e4f16c456e4c738a722b6247bcf3d0632058479388f714da2ab45cd83c307263cea47bd05d0b620f0c81487a711ee31cc5b0505d8b622d9282dc487081a110282ccbab11fe26ca82bc5b1141d415629c8d9e9c2307f4708505398ca15327dbc7e11b4e1c8c5c34f3d86323cf45758a7914722ba457383c30726310c3f28c8b0fc6329438c871d15ca3edc57086f50d9a09cc828d00d06e93ede1c983190f6e270c66088e91ab60dd41bb81f703fe06447db504f9146)) (q (ReplayFast.packedGroup 6 0x2486c80810352067c0968065043e08e41aa836511ca3fec4d04065a1b2067c85c89f3004e00a40d4812d010243b422f8a0b084228bc5098065001a002c004858906220d94880c9a10f72394c4e04589a1b2067c85c89f3004e00a40d4812f0b1204b286cd0ed08be108485c89f300c600a40138009039604241f3812f025a0bac1798589a1b21f1c22f90ed0b11436622f8a0b21da284c2108a2f0bb60f2485c89f3062e0ca4013800d00160024015859d0b2626841b48a070f7209ac29c89c10d26314c5df8c1f12821fa41aa866f0ac9162686c859e88431e948848009001a002c4ba8009001a002c2c490ed1426268422f8a0b0f7227045df89cd10724424656912b183e270c6608c5f062e27b44f3801d0a723d9c88983591f2215a48808ffd1b3602fc6d7911d0842449c199511388be282c004800d001643b450989a10f7227045df89cd10724424656912b139625b485c89f30052009c07280f506a604bc88981b10c1d32b687690b913e60c5c0318029004e0d5c0728cad025d44ae85c89f3062e00a401383c51d1241d41fb80e5225d442622f8a0b21da284c006800b001226843dc89cb12da270460f8bbf217227cc18b832921b2281c884824106d244ac89683c5044a0d52896c31708be282c8768a130f72270c6608f391ece27045df8d75139625b462f89ed13ce00745d58fb117a6000411090fb06aa0d64889860ca25714e401480270bb236848688f909e730e7479c5109801a002c00489a10f7227045df831722120f141aa82312255442618b845f141643b4509800d001600244d087b91386330486c8a071ece27045df8d75139a20e4884835706aa03d46ae912d045e44aa896c5390f72270460f89ed13ce00747d885d90aca3914415c453105608ca6aec39d1aba0cca884c45f21da43642cf8477062e282c509800d001600244d087b91386281c29c89c1177e35d460f858913da279c00e910101ea0d4c88985650f5644244a0428390be0e7414151138f7227245fd89c318be27b44f385631ffa36bc889912b8f56286a889c9e7003a19dc31e84031045440618b845f141643b450987b9138633047b3853913822efc6ba89cd183e317c4f689e7003a0d647c885691ffa176443f88570286245c8758daf07fa2fe422e50eb817e21427d1c055073e0fe48758306995b06c40e5819f120f066c8744843873e06f4865458988be282c8768a13217227cc18b89ed13ce00340058009077a0e4c2c489b7120e16542c989a114061ee486589c3139227044e681bd036e33044928bbf107228d419a8ed506ae0fc404e82431d12032c431886910a6210c022851292eb25d44db45898b12241e483832900ca018c1b783b107260ef422f8a0b217227cc01480270f72432c4e081b1177e44b409745898b121ee4483c7a5144d16263d283931386330451a845f14160ef44e08bbf1daa074c10f8d75062e3d9c4e68839183e43b450985390a8a27b44f38027001a002c00e8009005626842cf83f105f60aac74482431f6227dc2ec826b0aca1a4c22c894088bf42e44f9800d00160024656858913421ee44e6883908be27fc1de83931ace06c489d445f801a002c004890722020c5c85c89f321da241c07f90e7140e00340058009195a16244d08a130f72270c6608f67139a20e44e5896d13822efc4e4892518be161c50181830ab60ca4014802722260eec0cf835706aa04b41b482411db23e8c1ce845ea2270e241c8911307921eb45175113a17227cc18b800d00160024656858913421ee44e6883913822efc874835703623e8a874c00d001600241f98d67072244aa656d0b913e6241c07f90ed004e00a4097819b033e06c48738a071426003400580090f5a1ea451789a10792444c3dc8933139a0e2441c8cac8afb15f42ac4907a17227cc006800b001243a43d68a2f079243b450990b9120e0024005800d0f5a28bc1e490ed00c6072c85c89f3062e00a4013812f01ca44e41ab49078ab627cc18b89ed13ce003400580090b1226843dc8ed91382314c5df8e930fc63294773447f92e2011222fc9ed13ce007407c886d10e22f4c42189070a2e3d1c210841b008a208c23f822f09e6117a89ec4f30ce144ee85c89f3062e00a4013800d0016002489d835701ca04bc2c489a10f72273441c8fa2a27700340058009227323944e687a921a93e8e8768a1307e606dc1f8855b217227cc18b832913ce00a4013800d0016007400480e5025e04b42c485870afa0da44d08a03140e09043dc8ed91386270407c8cc1177e21b4199835511360aac0e98fa30405077e0ef8c41046544de17b83e6a26b0a541ee838ea26716c44974fad84523eb27b3c39f1ecd44764f3801d06a6074c88e51318bc611342b2512f836204ba6b3c3bd1acd44b62ad8317001a002c00480e50212068c1ab81a9077a44ae1c48932833b0674084511da0e6208a867c9ed13ce437285cc00d0016002449790b914260024005800d0b6226d285cc00d0016002485c89a10652042c1b58317004e00ac0df87b91382272c4e68bbf196e20e44da90cf06aa0fdc10f82fb04ce24ec122911d0231433e004800b001a26d41e48a2f219e281c89587ad137142e6006800b001226d4006800b001242e43d489b8a17343b4509800d0016002485c912b81de06fc0628113225321d462f8d52a24f) (ReplayFast.packedGroup 6 0xc0618081fb0491206e67b83988b1f07f4829879f1835122e39687e28893087c1364421837e044a0eecbcf008a112c240410f836e2f52032c2ff1e19018e29c8900805b14e42b4402b8a161b2a014c18903161f92013c3050f6e32ac1f8401d863a2402005c2df001500360ee81d30665002e16983f0801327bc014800d00160024015806313f6289c511801d142e0d2401389f7222e206c4da4027801a00240058027128208a42104027803a285c5138a23005a00ac3408660803b003400580091ff626845138a230892018c4fd802700561ee44e089cd177e20e483583f107e60bec08789611a26282c00e86a50b1e09c410f835f120d0076224800d001600247fd89a100ca1ee44e6883920d60fcc08789611a26282c4e08bbf14360fc424582af139625b460f89c318be27b44f3801d1276232417e8a0714063dac4f98599142606dc86c885710961764265860ca1b3003400580091ff626843dc89c318be27045df8c1f0892273441c906b07e6122c1f882af021e258450d8d13141624ec17e88c9140e280c7b58539139222c403189e7003a2104433804701921534324841f049608844104f6b8a7211244f689e7003a03bc0da8d9f06b615a427982211fad344e032800d001600242c3857f128606fc5094a1b88920034005800900ca0c8c1ab80e701ea27cc2c389b89407003400580091ff6268403287b9139a20e44e18c5f089206f487c8a130afe26e24ffc3230a7a2402245c00d0012002c087896108923fec4d080650f72273441c906b07e20bec4e18cbb144e288c210821f0b1e24ec12182290c9a286c319868b12de1d0433f89b509161bbc3ca48c99ff6019403189fb005200ac2c98d128b1f009c01586a504d5043e224800d001600247fd89a10f72273441c906b07e2270c65d8a27021e108416989ff0b1e108c329864b03a6090c3188233060e310446449ff801a002c0048ffb134241ac0878421043e11243dc89cd10720fc417d89c31976289c511802700560aac1808c1913ee286c346826a821f1124006800b00123fec4d087b9139a20e483583f1055e0fcc4e08bbf1392249403189fb005200ac210858f0846132c24289b5048a280c4fb834713fe0d7c18f8943021e0d5a2c7c00d001600247fd89a120d6108422487b9139a20e41f983f1139224947b5858f136d1086006800b00123fec4d087b913822efc224806313f63b54210458f93da00748738bd3118e00a4015806313f60d1c5138ffb00ca0b4c183824106da163c86c81b71425439e03281bd0372284c2c789f2a1b300a4015806313f60d1c5138ffb13da279c00e8d5717a6214c44888c7060e0904122836d0216439c0e0851314153dae006800b00123fec4d084490f72273441c906b07e627045df89c318be32ec4f689e7003a10942a7854902ce1e8429e853b1ed6212c1aa81d3104141ae03189fb005200ac83550578c2a13ac2904a27801a002c00489b5144e415c5094a27801a002c0048ffb1342112403189fb0052009c01587b9138227345df8839144e0e441f883f305f60c140d881bf13ee27cc1af812d04ce039486ac21f06b51126004800b001a1122867c61521731dc41fc4ffb80ca00a4015806313f61f1c1a34fad8a723f0a656c39113a90196004800b001a018c4fd8065063e10862108932945f276c07788df06b5289e03189fb005200ac1a44a03805200ac4bac3a70691241e4a180ef06b5117e20f854880cb0034005800900ca11261de893300c627ec210c02900560d241d389b480cb018c4fd8029001a002c004802b0842237447088df11ca32ec62f8bfb11f627343db8a27068e0d241b08363072224ec4a183f307e20bf41828301036a06e451180650f4e25042248a170c6225d44f689e7003a19dc33984f517562f4c2138c4503e23f642a44449805a00ac34a8660884300340058009084223ec65790d500ca0d52210c35706aa1084072806313f600a4013800d00160024015834907220fcc1f881b1030e3a24097894301de06fc004800d001626e43d690cf145d1086006800b0012276c65790d500cb018c4fd8029001a002c004802b068e0d847d6893a80c7108451783c90892018c03289e1107232b2032c45f1416108451790ed1a2a284a031c44900ca117c50590ed1426108451785db079242e44f980630052009c006800b0012238c46f88c311f626d449785b7140e3e440728907025d112622f8a0b21da284c2108a2f0bb60f2485c89f3062e27b44f38029004e00747fd90d90f72289c2ca859d140e280c29c844911ba238c46f8c5f1982230c4b688fb13b643e47c891311e8e35743f480e501ee2f4c0968bab03623462224c31721da42e44f98ffb084228bc03283c900c600a4013835701ca04b40d881cb033611244f0883921d1112687680631ff600a485c89f3004e0c5c22f8a0b084228bc1e4835701ca04b40e5819b036203d41aa8d75142643643dc8a270b2a281c29c859d140601942ed89ed13ce0034005801d0012346c3f489331d2a0e24874839111f6234c67b8333226215940e98448a1b301942108a2f079243b485c89f3062e018c0148027138227345df883906ae039409689078362241c0e54ffb88be282c8768a13084228bc006800b00121f1c880458993b63452032c421145e0f2485c89f3062e00a4013800d0016))) (q (q (ReplayFast.packedGroup 6 0x2f3c0e882189b472abc03c807700ea29fc4e18c5f1aa629dc4188aa71b5e10542ad85450f6626ac0608a9b238e38ec6d186f5154618e442a51c7955e030454d915f152e29ec182858d0eea2a1c8e386f515461c6c42a51c78e32030454d865d0cc61a144e38a9f0d9a38b2418c9c318be457c6d784150a72156c2a287b301822a6c37f865d0d021a5c54f859f1061368e4e18c5f1b5e105403c807700ea29fc6a98a770ab615143d980c1153638ec37a86ff1546368c5534e3b81822a6c8af865d0cc61a7c12d859f2309368e4e48bfb238e21544e18c5f22be36bc20a85390ab627245fd85450f66026404988311c76368c2cf51c781822a6c34f8687150e3afc54f51c5a2be2a5c3d287a915663454547518f84de463c11f51c38bbe33a28e0c0d9237f0d7c1a351bd8792449a885d10b131146ee0f3821a91e723cc1d04cc99992127222ac4550ce146e66588044a36f0a5c3664e8f98be32ec74751b586be164c06c8ea6a36732ec66090889d17011405f8e8aa363214c22c8c80a35f0fcc1fc82d5060d46b618b8358a29318dc0e9864c8e7f452439f51ab8db21dd28bac63322e946a639c87e305be46528d3c9c30c6232ec32549e993d20d628d2c31717d9468e6e687e89d1f3a3c2a451a19e4a3bd4251519f884e38528cec2af056a0fe28cdc4cb0c2946661568306a32f20fc02351958c6219ca8c9c6e51aad260e1e486310452260c339519193b633dc7c840c1955e190c0604eb58e3a3ad46d8518f812e024c13881e504dd463667b8588a3171cac3bb4d299a520c1a8c4c2e11755461e3f281930acd461604a809300ba04dc09a80af01c143b617f90ec831703240e0818b1fe520c64e08c1f1386317c04a80931062366c2b480b701ca04ba8c1c3c31ce21f92754c72b1d51460689c83f28bd320bc4b185e8943f13dc50f4c9d983e314c64e517f841e0d228bec3cb0e721f8a68ec4151a3945ee27584f70ee545e61e48beca2ef031453b51758db2362a8b9c31f1a4945c615783f09417212c6ab88211252282a8b7c317066945b60ab838ca2d708fc133516182ce3e0e7c18520a11b24dc2904f178a723c5a6d6c1bf1b5937f611f826a9b8314742128773211a192a6c1c31f198508e60f48238978b2f142c1cd831bfa2a7c2c187bd1386317c6e080e5012602540778a77025e02dc3408aa722c22a1c8b28d9b151545a61ec872b0fd1459e190822121b5360e2c18aaf0f722704629807700ea01e46c186f50dfe2a8c5538da70bb625342d88a969b0737043dc89c318be197420a80e5012a024c6b48a8b0a72153405b812f1b0537064458a8b00ee01d403c87b51382307c1cc894d1b822a5a8b2ca930b5a2a5c2ed8ccaa2c345842c15163826a04dc0578108a2c337f454f809901261a1461d84a51516395620a8e258a7238526fec099012645843da89c913822fec6298c1f0b0602245438e25151614e42b2844709461a5c72a4089983e314c5188099012e02244f584511a8a15ac767879d0a8214fc38c87230e5a1cdc3f28677154e2a8c0c986ed1ea637f43ca4e258cce156c712869708762a9c41887231d9d45862ed8a9722bf01d403b80791b8225328aec4a31dea12928adc47508221b2a219c6f708661b2c2848412a2b30e9c1c351578db21aea2b0c7a10ac1455658f8e41162d454e14b86d2a2970d1c1a1817d229545461a1914f87460e94036514d868e0d0c32f866102fa13848a5c2cb00d9452641789a4a28f0a543ad86cca28b0a541c382f70d99450e1c4838f03020af40364ecf9842307c767514186c20d8c026513f89c606040364db38b8e36cc65c913b87521f6a6f6c97711a637b432751398fc6329401482d7175544c64e28b1ca25f00940118652a25b27fc19088208c8f191c6f64cf1818e3e2c6788d9aa25729dc0088013001e250a887c317221d449e18b8354a23b146c51151178e362bfa889cad315fa2c044df8aeea2132d447e78b0ca203125469650ed86062f527ccc3fd1f3121563d58a9e8013002442a4c1d80123072834c00920d11c260048708a15f00248574e9d80123a72676c00919d92f7e0048bde807b002401e4ec780123b1a768c0091da101f6004807c9d8b002476245858012161203dc00900f500ee004803a80ff002403f403f801200fa6dfc0091b7d1c3e004870e9b6700246d94173801205ca74fc0091d3d32260048c889a73002469c4d2f801234ba65cc00919712f6e0048bda982b002460a406d801201b25ebc00917ad1bee00486fa97b300245ec4fdb818a06fc4f781191fb620fc02450e9830205d41c550b7a16e366a873cbb91d7d412682489c8a1b3312c45148358c72114441a8e3aa0ef164c097506b89a612fa829c2c306253fee15d82989ed70aec1a44d1382ea056a63ec31718f932ae275907698d3310c6b94bc9868a0d241b0821a978f1c7466b4a278bca0f343f44a238bb6183250dc427083e2f1a50bc7410cfd282e6188457095a22124fbc63113f627dc5038a0a942715a4279856693ef30644de89f694173d4c5d58249055e2f4a503c2271f7619ca501c0ed0ace062c08949fb83f627de0f88bc893e714e42a681fd13de107c19b83390f3e0c7487b864d10420ad442549ef83ee0c6c19b49ed81de044a4f3c539018a241a3abc75721bd241e2128c690b1d23261ce81ff0671) (ReplayFast.packedGroup 6 0x12d42d9806c827f2f4c41180bd027e21428e5c2091d914726072810115ea0e646168bb09b53068c6d451c5829e0e328d0c28f0d99463e3968afe95171a9454551858096458a8bbcc311c091466114822f0401108e28c842308f943be6ab884b10a622744dd90eea2cb012c2d0515f84e60b328abc30b0f2d3a4629c831f1d2144b60d480b4a22f1b5c2878790a21f468412fc05d04be0132848c3651d4d421e27c9002a0f30f4c18f835ca0d303ec03d50658f26412615c83109ff706dc7864237846e09b27abc90113b21faa7a9c72d13053b862068d2a9c9f1094423c451108d393618f8aee9c8b13542604e2d962607f456a4e1d83520f8270cc5ab02ea05626fec0670ba936a605981589b47109470e4d9580ba003c8344d898c62192a6c2cb01222e2bf25e5c53b03ee2f2a6b5c4f909a214d26b4c3b50b5605d426f85d49957107c7024c3b836239ca5f3ccc317ed2f860df8be71aa12f160628420839b072c0e68177009604ca141c3170a7218c488787a3112e2404559845908ae23645fd8953077a0f141e38f9110ae01cc07a8bff104222f48ca81f70e360a0c1994ab38a7220743d1845908ae239470248bb8a721144212851d11763512439c31701de03140df8bed10e6044a555cbe117d92a9e64789e4953f01740088013001e26d254dc4a1094613642214a97882a1282547c04b04e12a2e025826e950f0bd401ec05d007923de12088f695071b6484848558fba2152254c329095129ee18b8da88ec31b846ca475f80ba05c403645d18ebe02143b045cd8b9a01a42e84a778f3e44b247bc7dd11ed27ee01189fa9437008c50d488b806e391242ac32911ed12a63ee84a8895f00d47a94433895e10ca300ca191ead11ae3199156822b1c048324103880a3b82060c6391b0902660488caa812f00dc83c409587fe421a049c7a5022902260f38ffa80f302cc0814077894213ec252407580ba004400780131281018606880b4807b004401e405f968e2e8c1cc8b5880bb018454380c11536017434d869f0d2e1a145558a7b154e2a7c18287b7139238844588089045209240f68663082a10ec24a8ab280bb01845438601155601743dc89c318be222c54580750b0e2a3c2c588550c022aac02e87b900c22a1c4458a8b00ea161c5478caf01822a6c32e86d700bd01d642a860114ee01e403b807514fe2aac3dc89c319820c5c0608a9b018a37640f68661082a2a0a02ec6011556018454380990126128c02e846b178a2a3a02ec60101822a6c0308a871876026404984a5082a2acc03c807700ea215453f8aab0f72270c66084a3062e025c04a805d1dea2a5c1b58573025e02dc0708337002a07b46fe4ab380f201dc03a885514fe2aac54587b913860da4541918522ed2abe089887b129d2a8e20a8664952f030454d8061150e1a7c04b809300ee463a549c6391abd2a0e62f854e93d72704629869092ff0f4c76a48559ad6310c5418aaf238a2aac4bf8d6915161ee44e189c918be38842c5915f152e030454d865d0cc2368c4f58215154e2a8c53d8691060a2acc044885492ff471455580c115360184543869f0d2e1a143de8a7b154e2a7c4e189c9060a08a462f8e211162092404481ed0cc6105421d8daf1515022636b89eb1c5a1dd2030caaf00c2022420a80c1153638645558a831ad238945454061911601822c1c5db08a211f4767891e80c311dc5498ab300c22a8c2c18a9f154e457c54b851d0112105441a8a8280c301dc03c808915262acc4bf806108ee10fc5d387650b07457c3d387af15562a3c2cf858295272a4c6b5c60115552a4e8af8a97154e1eac54f851d011210543da89c9124a35ac23e497f954e27ac5518a93155625fc3d68a8f21ce21524bfca93155625fc5594a938f4a27ac55186d722be2a5c553851d0f522a4c547497fa2be2a5c36b8da313d62a9c551851d0f6a1c74824408992fe2a3c04487af153d02260608a9b011219746d18aa71b122aac8af8a970a3a27ac55186d71c771c6c84b4d8992fe3622549caa722be2a4c54b497fa2be2a5c0608a9b011219746d18aa70a3a27ac55186d712fe2a7c3d58a9395661c746f786909463271c1c3497f8112030454d915f152e197436b8da313d62a9c55188318a3a1c6c4bf8ebe8113030454d8831151e022455586950d3a1a0c5538a7b153e393c228915f152e14742ed87231d9e3932044d15f10622a3c23b80c115361ecc0448681154e1eac559858322ca167a4cfc67b0d9902264188a8f01822a6c54f8089154e267c5db8c211d7e2a8c33189eb81822a6c37a8aae933f457c54b8831151e2a7c2288089154e14740608a9b0f6611dc35882150f6a272449284830cae07b403c807700ea29fc3da89cb12da270c66087b3062e0cdc557915f152e2a4c2db86151c76044453b408990622a3c54f845101822a6c3b486991b4629ec044866303da1ef41148a3113d627244e088b117f62efc60f86770cf21e743cf86390c7a287c7dd873d215a267a044d15f152e030454d85db0f7a27244e08bfb0111471e3cf90da9b47030454d86ff155d20c62ad8a8280bf01e403b807514fe270c62f8d0d1382307c3d98aaf1aa636bc53b8831154e017c6d18ab280bf10542ad854513b625a40608a9b22be2a5c518805f13d6288c88e85db0a3a369c7cc8aa308561bd448586631c76)) (q (ReplayFast.packedGroup 6 0x2d0c59f8ad90e3a260a97dc7e50fc64af439192bea5f32c6c585905f15714bde17b82ef0d994bd65768b8f17862e82979c17102b14ad634a869d02c22c2458f8b0d162a2c5c58892b516314bb657e8af515f22c1c5808e8525d94bc60b08b1c8af72d6c5c7857b16694bbe5c18b9b11462e5241ac51d10694bb657e8af515fe3afc57852eb810a020c1f052e9826604d40bb80e0a5cf18e433952e596de2c5457e9011158d4b8e58c8b0116e6331c56552e1968614e45aa52df968218e459f52dd973e2e6c5ca8aeb171a4b6e38d8a92a3f347e456f52d9961a14e458552d796fa2d3c5bd8b2908a2030296ac5d725a72e8c64f8b9ea5a31ed45cf522b91a248ac9678c4d104f209c5c952cf96fa1cb45bd52c9a5922c1a915c7e313b625dc657864f24554b366268b82a59731345c252c997422bb45c281fd18994b1e4088796a43b0d8490e52b796664adc5cd52c586c20d0a961cb83171a2bac58285c3862e170a960cba316b2176c5bb52a5a54a2d3a95fcb6f0bb62d4295ecb9d16aa176c5b952bb88a22d4a95ccb8f16de2d445718b87158e1a4478f921ea56f2e8c5ac8b9516ee2e3495ace851d7d4ace5c48451165d2a0e5418b8699cf2e6c5d18b59172a2e0c5bb86d90c96339c34848d191a22df431c8b7aa56308f40f549eb93d61ed2957c1eb0d3e08f2954cb9d16aa2dcc2ed92a8a55b2d5c2ed8b74a1af2e445738b7f1732435c58052ab810a020c1f352a9973a2e445bf86330fca339c32552a7972a45d45c152a58bb62db2951c34306920d7c06f52a18c66313294fcb9b17462e548278b82a53b2db45b890d916e94a6e5a78b5511462d4a94ccb9b173e2d645998b8d21ce2e5294bc31717854a5646e89c30f6a2b348d28b56a5272e7c948cb9b172a43645c1528f875601b2946cc2901914a2e5fc8354a5130f9c1c4528782aa2a7a942c06d096a3b12941c6cd0de23a7c8e2d14f2389068e0d481a3071d4a0617983e6a4ff068c0598108a4fb1b643199084a4f7114429c847d124e230293cc1fd049549de5dc9194a4eb1a5c6705273879e0f445d55271844e49be3988672a49700449254be78c722f9a936c4251976317c5d98bcb983634342a78bcb0a9149ae1d687070fb549a63cb879105ce0ae434c8310a4cf36bc5a54237840e08da693c52f1a4d499634c91fea4c70c9c4d95261860a26b268ece21124a1dcc68e847ca4bf15f406c84df1b7e30741a5c211069549760de81bf08fd15f606c857c9ff73fec1fb49ad935a163292dc3b5093d4966400921a9c23384436c908ea4af055403a5255919a46ba929c1f7179d03762ac8a3701b949466638ac6a49f245c425524d85d61e5a925c00f0026265a7f1c1b91fc549263cc8791058a0c42923c89d10954916009800f002226e2921c3971e194906429883d009148fe654921e862709bc13682c1062548f60218c36a477085c8a586628c570144099812d0c56167a91cc747246f0c343ca4ccf999e184291ac0ef178948ce29c881ca23f1cd488f5045a1f6411278cc72d1e3148be29c91188fb31f64917523181ae0d12917c34501ae32e2916c78b0f020b32915c7b9170148a646f88bf0c76381274dc3a91d35486e69c921b244f1f6c912c5c91839488e15e829ca44335c47864e238e5a388c2bb521f860a40ea90ec2070685486e3828c1ca4330ef41ba42938526004290bc6391b2d485631c8ba8a0a30f0c8285213871a06940ad521187560ea4036520f875236fa419c34310660d226d9c80b1b6534ee3f18ca51a7545c615a9170a41b2ec44ec88e90e2144fe3a28747001d017602e913ea28301748a0514380ba450a8a5c05d2295454602e91509b6701746d9514d80ba4532004c05d0011307602e8c1c8e13017438450af80ba42ba74ec05d1d3933b602e8cec97bf01745ef4ec780ba3b1a768c05d1da13b1602e8ec480230174008400f80ba003a009c05d002536fe02e8dbe8e1f0174387417380ba05ca74fc05d1d3d34e602e8d389a5f01746974cb980ba32e260ac05d1829013602e804c809f01740274c0f80ba303a036c05d00d92f5e02e8bd68df7017437d4bd980ba2f62689c38d070e0694689520b8a7614f45fc520983fe306415a83328d9f29845328a590dda1b3a903c05d0b7216d4036413d909604f442b520580ba30743ed920385920d227fac05d00263fd24a3c05d0bfa17fc4a34275904609d45e9520180ba36fc38951ff80ba0854849866109c2452a8fec3c9173947ee6108bbf1afe1e7c1ac51f984522dba8fbc3c906ad14ce31784db0a6547d65fb8bfd06ad453e02e914ea3e742a41a391f1858e06041db51ef85960b241a551ed926a24dc49c885317a608b405e88209f0718347c58f82a3d7017437d86cc97b701745ed51e980ba0ea45ed4ff780ba004c7fb51e782ea36a20d3c1ad034d170e114863103fa193c4b9897d177e22cc46c835504920fa419945bf80ba16fc2e1806ca3cb29dc42551e38fd247866e69194a3471c8c8d18cd4a3bf176c70551dd8da61b2c17882989ecb0c0c7b251db80ba00440078013126547663fb86caa3af0ef470251d580ba16ec2de8c1d1d39474e0bf8344a3a3017437f8ceb19d9473e02e843b0cba198451b84e3059201b2742cbfb13ba3a128e6c5db1c1d389e2288ebf0ad7389c2b544b9803212e414d485180ba) (ReplayFast.packedGroup 6 0x4e4e5cf83bb0f6e27045df8b59160a4694567536b8ff616b486685b907be072c1ee92070b6e155c26f841520b6110424b84910f5a4e6416382bb26d64ec49c9536b8d4a4dac1a2838d06da49fc83b5399a6da4e629d8c693263e4e9654f8eab8bfa1d64755539987be0f749b593930d264c7c14793990d994e4e3d586aaa6d71a2c9b547fba202433426f8d2b1a5a121c342869f0d2e1fec9d285b300da4e4c9d7d2f7051e1b3436993ad89761d929d2d3a51a554ea603f8764a74b4e9497b850b275212ec36993ab870a16aa9d4d2f70f6215d40d48d94a74b4b745ed939587524dee40a8bdea6c72e845c98ae917164d8c5cc536f902a00229b2cbdb07522f7a3fdcd2b1a5a1a5c34f8685092e196488090cd09be10543d693650ff616cc9b7806c8ff70f7418a87fb272a4e941b4937aa72b2f6c8f4828f05994dee1ef83dd077617540a7817b0b56458c25d930b001e3fd492289b70a724dea9c9c5b125b94d9669592dd17b60ea43f88bdea6a72f0c5724e8d96222b5458f8aef16122c545868ab90452176c74652f9a6a62d6a285c5a50d96142c3b251018aa24402866d0cd07c5444e2c08b0ca19b444c3fd87a521991fee2d287fb0d954336889936526ee4be42d685b11a5a1a1434f93929c3b0eec1f08e1d219a067c097826502614be68899377272a4be29d3c2bd06914be63d6911326ca196426f8d2d2202125c342869f0d2e4e9497c53859c4a26da97cd2f7077610541b483e11c3a067c09a8fcf11f64be45858ad9168640a457952f99f9e23ec97193850f6e2c6c97c8ae8a74b1fc48fa91d50ba94dde00b84bd26ed186e2f7861b0c32493400950bda74a2e845988b9916ea42f43f253a58f6a270462987e5166a2de46658b9ca74716cc03653859386270462f8bbf1b5e4422889d38522254e865a3938d8a722d62889d38d22254ce65a0933916914e7e5a28b1b17262d5c5c58b030a7236bc31c83191e7543165a28b1b159a2c0c062831921894e765a38e2516b14ce62458b3ea3eb05fc0c08348a2270f8c88993390f5a1e943d592070b6e155c9b2843b0b5a19648fa86b0a7132e545998b59171a3afc5cd51f5a70e0eec1f082ef05d60b341c883b3068e0d7c9c48b1b17262d5c5988b8b17322b34228831f01de47d299cd113270e16b49ce933926554e769c383e105ee0bac3f88796a2274d9432c8d2d2202125c342869f0d2e444c1f1539ba6b64de60b0933b96164b6470a52f9a0522c0a94acb0b16922154579511389be3f543d6937917b616c42de933b270e0eec0e583e1010a0bbc1758849059a16ac1c88c1d027236a4889812f062e4be41bb88e925294dee70a8b4316762b6491f8abca6f3137c7ea92dca6774e1c979933b0b554dc62858012a6cb4dc49bc85a526ca06b41f0537987c64dc49bc937b085a4e562ab9394a72f4e5c9ccc759153d4e5e7558a9ea71f2c745828393271d4e5690387f72729433658e8b77173e2c14567839321994e567c991d925ee16a41f08e1d016a01ea9c9c3bb17832c745c68b9f17822baa7e7c8df195e1edc58d8ae91f9e2e2a9bcc4df26f1493617b924ca6f3398c9bc8440a6e34dc41f153918aea36a42d553718ff24dc29c7cb1d171a2e6c4df8aeaa6e34dc49c6c017081e4dda9b8d38709be11049b883e0a7172e7c9c4cb77219a2b3a9c3c083034a21242d55371a6e212442db841505ee0bac3f887a50f2e4a4a9b8c3b51a56005c9b885ab270b1fe41f15383967a4e067128b80a6ff25ec5f78c6b13924df63da8b451b5e2d5a541cae315062dea9bdc3b51a564de600b9377a6e216aa9bac31f1b314dce5a38b591c4a2e7a9b8c175034a05629b7c28f0fee1b329b6d14f06914dae35292c2a6d3003c4da5367a59a2e04581864f19764a529b2c2f70d954d7e4cb85d726bd4d8e99293619b9a122a9afc7e518862682807cb2d15ca2e1c5a9900f15914d765ca8b8d1c822baa78cc5391e31455658a915515a93f967f28b0689a7134c207843ea6b72c6c5d08855160544268848adaa6b32dcc5b78b71264a2b7a9abcb1b16060c641bb5355963a2e8c42a8b04a6a72c3442a8af4a6a32e5c59a8b9d16b62e3c22885390c721c6c714534f998e2b3a807c451201d4d365d08b9316622d5c5c5934b891611446e680c0a693007c4f85347a5b22c346cf8ab8a68b2c746e4c3191b914d0e5a48b1f172e2d6c5c78b0717420c649a0c6391b314cfe0b08b1ea67b0e4c82f46cf806e1b3c0608a5ca677212499cc08507c14cde10892c4a66b1cb43f553339092103c03f4e2d9c5a2bba8c7d18f15f94cc65ca8b0516b22e34567872d234a373c3f5532f972a1cb45c6532d86be0d12995c49109b214c2964cb85172e18cc9645329801e006a993c3110f2d4c961148bd0a647237c6b65321970a2e5c4518b9ca5e702c4979531f91a24c765cf87b513864c1e65d9306a6371054949531993b625dc983d30717054c5e58e8b0513ca2baa98ac49109b21112989cc4d26014c3e32c930e9c4f2ccc5ca8b8d16b22e6c56780ef1c4d4c465998b95171a2d648738b9aa60b4c145c1530f85e64c3614881eaa6170f741ef8010a613175c4688ba326021f944ed8977260f192c982cb950db22e6a981cba1170a2e5c86c8b9ca5ab0eec96a530195c22dec5be848b25ff37347204a8395062e2297ecb41167a))))) (q (q (q (ReplayFast.packedGroup 6 0x39343db93c5138627040118cbb19822efc60f8b1d170629b45568b9b16b22e345bb8b05159e362483a81f707361b8c4458d571902214a9e4c75b05121b329e3c15300f54f169668b830c622e329aac1eb043e2e7c5c1927717193dae34984fc8cf723bc96986ab1a56155c90387ab0d564d5433d86cd057a3daa9e1c21106854c6e282884891df4b4c98d437987a637c44778378a7830af48f54fcf87a63f3c4ed53bf91de0dd29dec2930d994ee610592b0a7630a3436953878292054c9c3806c980b301462253999cc61abc3a086caa70f3e4c03d5381877a2f0a9b8cb59171a35145994e4d862e3932981cb5316e242f466952d39c4e4c0a939cab1145a29c45c28b1f17422e3c5768b49063e08a43dd89c31392270465d890117f62efc327853b14de46541aa81f1104613d4939419d8bae06745d14a33973e1edc4e08c531ea9067686692d2826f04dc519819d02653d5658e8b8d1eaa2e52984c3c316254c0e27e868b253b1a943fa51019a2a2d62866c3c3163942f61e18b169f3b07f45824e278b6e34aa65ac5fd0bfe2a7a5e0c00f02b1267e2d68d2a8feb2c741de8bc089fb137c220446f8fde1e5a1c0cb8316662e345cf8b5908a234f212ec4df219a09742378017081e06b49c384fd0cb210bc21a86950d061a743d287f507020f9a30ec61d0e461c745c3461d97121cb45c8438180a231541c0914f075216ac75b87c30f521f142eb861d021204d471347f587762f6c036814f0b562e8c2eb87e50c37276c6e5935c89fb433423781ad04ba13f42d685b7085a186c3d287a70eff1ea495b461ba19a097423784fd0b5a06b49c387a507ce1efc9d844fda19a11bc0d6840f04ba137c20a84450d421a9c34787a509fa15c430d475d8bde143230dcba311a24c1c4c0935c8ae30ea43df87da89fb0eec5ed806d029e4c242d5446f84ba433426f838509fa11bc32c86831faa481c3d293ae89fb09749c387a507ce433412e84df08de19647ea87a50aae16b42b893b888df137c12e90cd082a110c22085570b6e1a9c34792c3229e1f141a243858d2a1a84220425da19a137c237840f081a06b49c3825d0cb210bc1c28bdb0b620ea45ef8c55002613f429b8815133e1fd428644fd88de43340d6938704ba19641c28bdb075231546c883e6870b11bc12e8435085e196486681ad270e103c26f841509fa186c2d9806d0eba0e145cf85b300da1dfc1f38c5585de0bac166477f87760e042d587b70bae315498743858bda16ac1c28381059a0bac1f3475d8f561eb494c461b877617540a785ab0bae267c85e44fd84ba1964866846f035a4e1c206840f09be13f42d9806d0c3616ac1c28381059a1e343bf44fd84ba137c866846f081e10340d69387086a44041ee87fb002613f429485ab02ea175212ed0cd08de06b49c3840d081e137c1dd841504ba32d42d685b7085a4c1429b86a90eba1ebc94f929d174506b620786d325ee2e9c1c285ab035a4dc265ac25d219a105465a930317b60ea42d88f9ca6071eb496ad37f25aa2cf45a188a316814b569bf929b270638945c988a317313e7640a87da8ebb0f7400985fd0eba143265ad0cd08de4e1c26f931504ba103420783bb082a4b546b485b300da4e047ce88d1260e2e345cd8ba313b232d27ced3810b560e041c287af173e0eec98183e705d60b340f6930527323e749bf8652a73331645d1538187ba004c3fb850ca6d72cf49c08b4ea6cf192c65d89a90eea2e6a96ad2d5133f0f742fe801284bb11bc20790cd133e481c989899f0b6e1054866846f081e10342d685b90aae1544903842d270e0974880c81127620f9a12ec01707760f743d687fb0026072c084878d09fa1eac2d586af11a20e141c082cd03da0974108812f26cd267e237840f219a267c5ed910126270a3c3695101933e43345ed84df088a1a94345931508de10342078415270e0ea43fd83e707760bbc17582cd03da4404965cb8117422e4c5748f531715440646893132595267e26f84450d164334237840f081a4c543fd86a5092a10544cf8d690b5616cc1c2806d179a4402987cb491c4a2d6a3bfd22d059a49343bf92938a1a004a880c381070a2e7c3d88ba311a20eec9cc930105d60b340f68c4c933f4334237840f081a4c5496a87fb87ba0f7c00985fd0e9e1432237d0cd09be0eec88087fb0b5a155c2db920726d6267c9d2929308761a1c9d793bd08de15c686684df010a4c3c03e8157016a15c441d52938ff64dac26f899f274a433420a84410d2616dc90393af25254ef696889c118a64bec5d153a58d321a9422052a996a6176c5b8499fa74a4dac3fd92070b5a433426f92a908761ac43d7899f27724eee1f39387835a4e1a9dcc08501024c3c302883b00f94aa686687fb240e4dac2d685b7274a0eec20a86ab0f5e4aa44cfc28f133d4aa65d19305253e4a7698e92a9253a176c7cfcf9f169d4ede5c3929715c94ed6583831725e94e963fd85b7274a1a0421d85ad26d6440440893b108de1ec29d9c48b257d11be9cc846f07cd4ec6042932b24994e9626f84410d16124482d936b0ff616dc2d69101102249343d8939987ce06a40d68574a6d71fec2db85ad219a137c1ee83df26d610ec9cc86870d3214dc3d68471274a4a629ccd0cd22021fec1ef936b087601442d685b90396155c26f865926da0da409b87ad0b6e) (q (ReplayFast.packedGroup 6 0x51be07791aca8db1ed429c89c1183e4dc2237c75108dd41365c98b811732413475c546ba8aa2e52a34c01304760be25ddcb2d1776519e5a08b8716a6519629c8d4484a30a1c12882cca5af2d3c5bf8b8525ae3a145b65319970e2e5c5968b5316e22e4430e8e8519fd339e4688ba30c3a4c643f0437b91a2339a099c61d02661f841bd92b89b4b50fc9428da5249530164d08959127e250449d87b703fa3012a31d3d3136951860de91aea88f1edc4e18cbb11a2511ca2fcf9d0c9d517629c8f06a8b718743f0446f861611ba764d32b1d91516630e8cd6a8931874a2453998d161a349cc54579756419e2a09066a8ab3e74950545197262df457f945115c939d66d3871d1ce94f4e14581eaa5734ae45c7437b86f6276a95ccb8907924ae26f1d3891bc64f4a8e6cb2d172247345b84cf59c3e33d49c4425184a20be27cecf9d15d5514e18b8900a8a307f463e544f97361c745d14aaf81de2abaa26c1bf158d512e14b838ea5b719ec12e92db09be155c9038e6fa29e39bc9b6530187924c02a24ccbd173d4b6e33d825d09be34ac696914f0d0a1a6c34b838902ae4b6a093c349024e0d0a627cb9f17462e345ac8b9516661ed431c8c4ea88f2e049678cbc9d9300449868ec905d21e5aa22cb5115b63d4c5a95443967e2b647a98b40a61b4c3400854419ae62e52a1fc743250950f68a9807f285150ee30e87e113b6372c9c454298d9632043b252db8cb21a7c21c914f26da0e1c1c4875f051e0a2c4d0893b12de250496d801a8cf719eca128e268cf719ec3d394289c230584a05940d16262b54577871d1c2150a633d942909be0e12533c08514cd50e696788eea853509427e94290cf61a9ca129437974650ce5c68b8317362baca15c72313055096a1985b728554d6630e8bb113b6278441c837b1712274c571437b9246372c9ac837b018215dca1292b316a950966e594250452114456d5435963e2e3c5ce89bf15d94d469a88b48a86719ec32c94292856155ca199434a5f34cfc97c816116122b545888b151632114474282290e4619e2a1ac6950b5a1a74582933f10aa2c72a19c7c5068d50c643c8ad2a85f3d545d1542d95fa5074569542b8cf61a6c69654298f4a19eaa13cb7b15c6279457e5425965a4c9456b539d919e4e065df941ca52b14e44aa509986920d0c1b180de8cf719ec9ce85b71a5a1a1434f869721324a549c0935aa52b16c42db841527024cfca06929502c22b5458a87231c2a1e746af53818b624dba84cc67b273a16dc696869f0d0a196420a87ad27022c6c5c58ae9168a2d5ca0e909911b94e065ed85b726761ed44e08bbf284a39349f78e25167e4e0456c5425875a0d2405b89c31382317c5df854f167e507456c539da73a2e7aa10c83920514e76a10867b273a1a1469685ad28471ebca0f54218f564e7633d93e72739507e58e8ba316b22ddc9e7c5db1df54e765cf939d279d4f1638c93c4a73b4e745cf541d8452275a9cec67b27ce4e729fccb8d16b22ccc6808b94a73b19ec9ce941908761eb420a93f89c3f2e345ac8b9b16ee387c599541b963a2d645678d7b863e35eaa0cc415280f1eb49b9539d8f5a2e7c2d68415273937eea0687b7139a20e46fd940715a937ee42a8dfb15a5501e1e48f129eab4d746e68f54a7b70584a0387b69f9f506458a8fcf27b550667a58b1720162b92a0bcb1b17262ba45c58b4516ae0c7c72086390a72330aa02cb1f172e2e3c5768fcb063e08a431c9405112d50569a68ba0989f1cb46278cfea17b1f9485e872d2805504e5d19411a5a2187471953cb9be24f2c58b536396360f4c9b1540f8c3a32f2a06cb1910aa2c02a05cb1710aa2bfaa04d0cd0fc5501e6279154a80b2fec2bd540387862c52798cb1716122c547988b18a8034ab45d0534d96360f4c9a64fcb9f962d229efd3df0fc14f2e6d38b18a2272ec48898b10a6474c8c4ed402b897600aa880c7bd1382314c5bb910117454aee3da93cb13813cc675f8b0c86f72e1c5968f31257611f20c7c37b06ea063c0a053ff809e0dac13353fd96a2367c5634ecd9d9a2d4a9fdc777055e1dca9fcc7b513922e6c5bb8b8d16b22ccc4928e1ea7ef4f240364c3d987a27e29facbfb1afd4fce1b4812ca7e311446bf53ef961a0ef488453ed967e2cdc6a28b20a7d73bcc54a53e98d3e4b729f3c6990fe9491e9238200a7cb0c1457053e391a24f8618f89008cf7389c33d53d984624b4e07a888aa30714e48c140af815e00ea7b5c36d145519ee4cf867a99031b2c17886d291df2ec4589467ba5a619ec7b58c810bae23bc5cf87b513824f646298ba327bf4f6c39193dd9be22c629edcdf116294f664e08c530fc22e8a9eac28927aa01f2477d2d311de19ec7b586a91902121c2488eab1a5617fc90385a5153e4f5e3ad8ed2a7ab08d40f553d396b22d1c5828c91159d3206969867b1ed632049e8cb9f279f2e6c5c68ba3219a316a9e6c20503d54f2e62993c5963a2ec45d15397839641da6a1c0810ec9320696988ef0cf63dac3548d69086e124424384150f5a155c9038b9f27924e5c0c18c810e32350c5c18a29155a2d645c68b050c621ee462689c924ee07b40fb8bfb043e08c4338888b013601ec14681ea9a8708441a4834707220d7c58e8b771a862b3a640c183173e0a843668f93270e0af415d807b016a0d2404d80e501f6) (ReplayFast.packedGroup 6 0x4c4a4a1c5b7086a10ec2d6825d189e15443d6867b0cb2481c2ab85b909be105434c914300a249fc0ab85a902aa4c4c0e5812f12860a2c0f5821f25a227244928bfb201e2d645998b8d08a218e433b4943927626e44b089a11282250c11487b708a203bc8fd89c0989f16dc12e8415189e3d2c354842d0cf6384498f52cb846a4f3295dc15713693d2e62785b7240e097421a867b28263b266fb9312989f16dc90385b90aa2043c26f8c4f1d92416c7a5840f27224c4c939cba3173e1ed44e08c5322af51045c65155850e4a4a7a5c4df1d9216dc20a92db274a4b0a764cc4f0b5a16dc9038551021e137c12e86590d3210d433d8ccd0b56055c0aa8e3f051607ac11e8811010a3b2271fc03f007615d2666c5a92285313e2db85ad240e33342168c4f081e2e9c989871929164aeca004ccd8b6e33342d684df04ba105433d92db274a38444688ba3173e511c3db92a5138632eca2f4e11a40e0a3c7084ccd8b6e097421d84350cf633346278e11a40e1b4c6fbc5a92135333621a85ad240e137c145828f2286055c4d08941137225bc4d789970bb63d2a347c6950d421112099c2bd0da5043e08787a90265186e5c78aed172e2c7c9928bfd283904ce08787a5026515ae68084510ad504ce666810f0b4e137c12e861b17b616c42db8a6702661114353868f0a16426c673c7c90f7e00223e4ce11267d04ce30d85b117b638fc00c8a670b6e333408785d7082a1964341869d0d36142c9a8861d02660a7c3f089db1b960c54166839126b24552099c61b0b6e333408786830bae1a6c2d88bdb1c7e299c28593510d3a014400b85bd0b4e097420a83a9192e2f7c0708a5b0f921f2c099461b999a043c2eb84df1bee339c5339157088a1a9c347850b0c35455e08787a719ce481c71f842d199a29ac8ab92b69c7f169c12e8e3ea2af16945d386d1051e19ea673cdf7199a043c2d285d709be10544cf85ad28fe1114640868f19cd37de666810f0b4a175c341869d1bee29ac365861a9c7f426c33d4df7821e1a6c3418ccd0b4a175c2d685ef285250ea666c10f0f4a1ea4087869509be1a8422285b7240e1a8c34485a704ba333484d942e999b043c34a84df0d4211142d685b7240e155c2a886a300a20e1434485a50bae10545d38bcd0056298c38c828f0c0a06ac0d0812f033a2e1459a8b8f15da2c7c8518ad1008637da0ced11313b6277c46f8cf71b9625b49f7846f033a2dda237cb0915ae5074595419d9e225134307410fa6fa06742fc825d0b4e11bc5ed94892902302408785b10bae10546668e3f0bae1ed44e189c11976314c9e593209c7f41345d04ccd885e3334343936f26b64cfc0b0940d1612332c5884ccd9c7e2dd45cc8b311742374c666945a9c7f38fc3da89c118a6516c5bc8ccb166938fea078b9c833b0674087937d082a4b54087846f0b6206749be94890bae10542178e3f0f56455c5ba8b4516ae2e2c5cc8dc71661455e41a8e2516aa2d346658b22906b2d0c5a08b2116762cdc41a8b3e9c7f5224217846f0b620674087937d0bae137c12e841514662054004939b0d0e4d44a3c8bb7269928ce2d39142821f4df48ab825d0b4e11bc5ed948914665204604819d09be043c222868b0d4a38fc9654fcf97023d4c5744e3f91a2175c20a94731692385429e9272821f4df48ab825d0b4e11bc5ed94891466520460482cf054216c42eb842f0d023f3c5128a6915522dd45c98ba117162cc485e86391c7e277c4b68f471f16043c307532b836e2eaa7e7c68108de1a64a44937d04ba169c5ed8a33290230242eb8fcf22ae1a04237869904ba169c5ed9489146652046048aed171e4c3e58f92c78f6a4e044e04c0987523022519d15708de2f6c0ce937d2912169c26f825d1465455e23785b117b652242fe85ff10024cac009875122ad28ce2eb8415258e111434586a514664c3ca0b8ba0a61f1ed44e08c53217a4c3a963c5d7085e1a04519947913821ed4a0a4a3387520e22237c19d26fa175c20a846f26e617e420a937317461ebca24446f89be067423785d503024df42d3825d293217e4963844517461a2c1c48a32a58f11bca4c85f726564df42fc94892902137c0ce85d50302169c2eb825d0d321a04a3a85f907160b9c17892c6a933067420a9372a91b04bc1b6446f833a10542f69372833b4df4a448415086a10b42db819d0d52175c3d5929e833b16dca4685ad240e06742fe8cb5265611baa4bcb9f29232ddc6e18acea91b169c26f825d22854df6a4480190b4a137c20a8ba7179a00ac640871928fe520400985ff291a4df48ee8067057a1754a479429292211143499495882a524e9b7939aa9232054619548f94c61f6a9bec5ff0bae0a3c5ed8ba30fc2276c7238caf26f95236a4485a5190200ac00985ff0b6e2e9c38c85d729172e7c65e8ba2a913169c26f825d228619eaa43c28b071d52166d88aeaa907037c51554818bee17ec009547f8bde17cc009461b8f4e2e8c30d945aa8fb51f475c8afea87750ec9a8547d9d723df457249e7965a2b945a98aff1682279c564541fa83e2e7aa3dcb2d15ca48f4564547998a6307c85e8b3516b62e3c7e58d4487030be410f8380a8ef0ef4589547597463f3c5cf5473988642f685e87e0a8e32bcc0fe8ad8a09b2e4c5c08b990db24132a33d467165951563da89c1177e51545a78ac515f6))) (q (q (ReplayFast.packedGroup 6 0x20ca148ce684a3046c03c857117b5046e0ce823909be110c087807917b6097420a811b0f5a09443b192d484a311142218415180a200435287fd00121c64131411b833a08e41da84df0886043c03c85ab0b7a005c222849520b6105408d939102b2020c128942925a909460ce8239076a137c221810f00f216ac00b85bd0236056404085b120b6111424a939117b609445e682bd291d094622286a50886006420a88d1053e4dfc1288009183a48b40f6864f26d509469bc939e8237067411c83b509be110c08780790b562f6c98a905b04ba0ea4989815502361aac2e8850d00260c24128411b833a08e41da84df0886043c03c85ab02aa2f6c1d4931520b6097408d87da87032e2c57485c31701098e468937f04c61ed44e48bfb092e4e0c71294710c9d098e5c58ae9170236f4581411b8efa38fa03cc0790f4a046c0ce84df0472111403c86a70d1e110c00b83b5021e35a42d585b302b2020ca14942e8237067426f8239088a01e4353868f08864c541da905b021e097420a8d690b5616cc0aa806d262617442868013050e174498288d117464c1c30e8a83130226a4339821f05f20bec9b3877516fd01e60ce8415280e137c0ce8239021e35a42d983b5088a125482d841500f24e449b9407989be067411c810f1ad216cc03683b5082a4c4c468931d033a137c11c84450d4a01e41da810f1ad216cc0369313082a2e8c5cf930128863894a22407989be067411c83b50886043c6b485b300da4c4c4688445092a416c12e84150aea4c742d5807900321a9411d83810efa349c08d83848473098c3d285a30b62067411c9425085e043c13185bd081e16ac6d487a909be1a3c34e801702b2020418a80190336020c5ed8659082a50a414f82cd07223074070933f00a21f0c09793591d19168e13187a509be043c0ce86590472509420782630d1e1a7400c80170b5605d40ac806d01060204a14829f062a0b341c88f55286914ce3e187bf0a65121e2ec8bfe84c7168c2438bdb047250941318763974e2f3415e8be284c7168c11c9425085e0974087819d090e16f42d8840f0b5636a400b815903361eb44a186b10b3e0204041813917b6006432c8415053e1d8c3fe87d725460b340708263025e20d45a288db16362b345818b75077a21ca41ac7b5106a4cec1de89c31c4a23a46e48af4928710bc2cf8017082a1a6460288011b2201443fe800907221c64070812f218a1edc4e48bfb092e38944a18b3e8b471ec426f865904725094207842f090e005c2de810f0b560564041819b1b5204e42d8840d033a4e442d1812701c239346668699285220543ed83911e962e2c5d08b9916361c8c9064f4b8f6a270c4e088e918a633d41bb8ea387a6428a67acb17163e35cc58a4ccd80a24fca093cc1d024d315e3968c56890f0674a0c8486892f2b6c5a88b53092308a49734487989e4f9c11ccccd0f4a097467a8bdb1d36097467a8bdb213616a4666849719ea0674248848717b60ea408784df04ba2f8c1c3850d050e08e224bccf517b633342d88497033a043c26f825d09a610fc29b840d0b5605541d48be31c7f45541c34cf5999a0674a0c4ccd892e19640ce810f09be097420a8ccd0d3a1a6c7ea84d3002e10342d5817502aa01b49898e1119ea0ea43df8bde99eb05d403685d50f5249fc67a4e11a29e426267ac5d1003208ec00b80e119ea1434009828705f2378e161838699eb01443118629025e378a666c497199a2f6c2d89394847310bc20a883b19ea1a7c21784950cb238fc11c93d299eb33d40aa948700f533d67fa8011270a4912666c497189f2e7c5d189b9973638dc5c64497833a043c26f825d0d321a5c4dc84d3087e00642069143092e08ec0ba8155002601b43a8830b1d4526e632c819d021e137c34b84d3087e10342d5817502aa01b44dc83a917be1e243be9155245926e60ce84df0d2e134c08785ab02ea01b4989869917464d746e69156888308a456c43818b5605541c084411d46004a4a1c94313022fec62f89c90f6e36bc5a24943928634045988e251641250e5c98e2516811e36973867908a22cb2220c5290eb90e063c6830b252506761c087a503390dee1088346833b0e0408787a90b5a06742db85b906f619ec00b840f085a16ac0ac808328524ada1bdc38108821ea42d6819d0b6e097420a8e1106f511061c085ad033a16dc903825d0d3610d433d8ec90efd06761c084df0d2a1a8c2db92070aae097420a819d285e0e1673792c2833b0e0434a86a11cc6043c2d584df0f521a8c02883850b5a16dc90385570b7215445d38c8126261c643a280131b52066c0978b7716b22e8c2ed819c870316dc26f825d082a250c1c086a9085a19ec4dc931e8703313c4a185b70b5a481c2ab85b9021e110400b8019081e10b42d586af070205640408c05053e333410891bf06920e449c583bd1639333646886af061e10541d98b9f059a07b49664c058e862e9a1c0c25d021e313c26f894320b611042078497240e10b4357830f0f5a16ac2db815500261d441438380892f1d3c3fe87890a191106627825d0aa2137c4a187ad0b6e16b490385570b72105433d92db08824e948a1849702ae16a40aa927f2626072c0978c0505160e1c1c882c7173e51440f5821f28a9250e62785ad0b6e137c12e8415087610d43d6867b128633d44dcd207199a) (ReplayFast.packedGroup 6 0x19645c3467d93922fec5c68aeb0c7235fa1c1c3830fde19f2291c67b02ae16a43d687f1070e0a6c042807d08e6104a248c8050d32271c24892071d6e1fc41c344918d320b1c3f88a30853f2e7c08786630d32038414f8217041e148c8a784db09aa1a3c3da89c917f61e341ee83df06221e5c38c8c0f0e9e1fec03a800f12de124449d478d8d2e1a641c781570b4e05543fe87ad0e321d443a784971fee01d4114878c8a4719ec0a785a700da136c29183dd0fee4c9a291c3870ffa1d4414d429f8d3203844e38959053e08649038eb7071a0e1c0a783dd261601b4188874f0a461e5a14fc699138e038416082c7041a1a4c8b68a3107760f741ef829f00261d3c25b879709f63bfa4acc699138e301416082c722da0e1c1dd83dd07be324c7fb807501ff4a5c53f40e1821e03fc07086630ade4d94367878997b64ebc76446cf8d321df44e386cc81c303fc087866301c2140e1098bda81c303fc087866301c21b3c331856f04320b1c236cbdf04c716c440a40e181fe043c33180e1171e2e5c31c86cf01fe36cc5d08699021e198c2b78b070f6e270460f89c917f61a5c59a8b7915da2e3c4e38219058e2f7c8b685b70f121df44cb8b491db2098c281846c84c7271c10c82c722da265c51d826288db0fec5168ab109ca12dc286844708da19dc5ad8fcb095e17746a240e181fe043c331856f0d3203845c58b9315d22c0c407c2291c820c5c5fe90da81c3043c07f866301c21b3e1068bda8b47314c64c92bf09164aa2070c69901fe043c331856f138e0864163916d1bea03822b7c21717b5038608780ff0cc636cc34b86990ed2190c10c8067058e2f7c2db87890efa03843db89c3139227044e58c5f17f6314c4b6856f12de25844a0892b11ea24ec4d78959136e03042bb848b079a0764407456f8f6e27046298219058e019c15089c70b46098c1dd93390ade15ce2d4838c8adf1edc4e08c530776272c65b8bbf13922fec4e18c5f0b56104c367819d02aa11cc16781cb0ae615bc1b4813126921f8c652918f276e1cb454e8ae3158e0c5c1ed912704423c52131c2190582271c131815528d1168e25b850d08da168c95f8bf08b470f242d140ff821e03fc701900f1e96390c28489971d1a339a7a5ce8d1e95403e8a982971c7e12d425d86cd041a01b43b2814f25ee512a7a5c50919ce2682721ce0301fe390c746c02b0b4a50a2721c7b51c0603fc08789c118a6198c2848ce7136a50f45c68b9b052e083425a872300da1f8c1dd90e899cf055c6de85ab275e4bdc25a84bb00da339c0074509897a104c3658509285138fe8a9829703d612ec36682f50ec9380e7018ba288c7118c2094e0381fe50426fecb9517ee2e6a6fbc61d1c6936f60ab909b071216ac9038c05030213542ea4da5829e0e125d7cbaf00fd32fe087866281ff043c34c869724e62a0c62b80ff24962e3c5d08b35197e175c2fd8b5b0f6a11444e08c1f1d9e351438c85851f9532fe5418c572496055465f8663042e083c2d584b5097a01b48a18ce7132d32fe5418c572496055451d944b197d28ee1dd93b481ff49cc62b8a8301fe28ec6d28942997f198c131c9c704c6086251dc0ff24e61a640878a3b0cc6085c1078cbf1b4b17ec3d84cbf8bae315c5418013001e4d7c1dd87b51382314c6d2814f074a0e2251dca3b0d9a1c6465f40ffa4e6315c5418699021e03fc4a181551b7a198c10b820f0b56214490384b5097a450c2ea89a119cf06a46734dbd9506315c4a1866302aa271c36984b5138e36f40368dd783020e326dec2c70719250e0078ff481ff49cc34b8699021e250c33181ed042e083c3d88c5715062e345758b33153e055411485ab247a12d425e8acf00da01ec07f8ce782fe02d2666c5391c05250e4a1927298af1d1c86f4c058b5e4e8a4a1c699021e1ed44e08c5312852a0e25d87450d95250e33189c71c861b32439c01502ae035433e85b5042e4db241ad09b240d203e686844b095d1d8e25b80128d2701ac6fe468f9bae49a233ec5ab09aa453c33dc389071a0bbc14d465995ca08a4a3d45a384ba2cb45a98ae508a21eec5e189c90f3e4fd22b8c387077612565c68aeb173e4a5c5824385858e0ee214fc9591282268494b893a84c70b1c1c5425d98ae1eda128cb8b01822e4a087c0790f4e01e43d5810e84734a1c2d5419d802605542d5410f80f2043c2db84df04721114349868b0b6206743d794948473043c2db85b100f206743d784150d021a1ca49419d821e16dc5ed807909be10540ce83b5088a4c4c34587af25a906760878bdb075216c403c868126f5046e59a8b79205a2e72087c079021e137c0ce811b0cf6005c20785ab02ea05640cd87af04722e9c9cc871904a216b42168ba32226276c4ef8caf12da1ed45988b9916ea50046e94251a62a11146b48495101e18ba11cc4df0f5e08e42d6941e84731054222868b25a9046e12e811b240e37dc08d8079033a1ebc2d69207082a08e4989931d0f3e1e745d1929f257a4a9493e8b948473046c03c84df033a1ebc2d6825d240e155c737841527321a345d18b9f0f6a2704629946b254a34420cec25d0236481c21a867b1bee046c03c84350cf6481c32c810f0b56055c33e9462823701e420a87af26e501e608d87a500f2046c087819d09be08e422284430d4e1a3c1da85ab0b6216f400b825102b2)) (q (ReplayFast.packedGroup 6 0x1d7c4e08c53194a0aba3afc3bb07862c4474d8bda855f27245fd82270c62390c4e18cbb19c627045df88b118be300a00ecb8d15d61ed400e8e0700861abc4e489c3197622c423b8aad168e2ddc2bf89bd03f60abc861457f93922fec11386311c86270c65d8ce318be176c2ef85e1197a379442b401d8f6a010c3578e0708da27244588bfb003a16bc76482270ebe15fa113c2270e7246523afc3bb219a453c1c38e6907120a3c10d875f069115fe31889c917f6390c4e18cbb19c6273441c8c5f0bae376c2bf8b590bc62d1c5ac8eff0bca43e45ea4ddb939a20e44e18cbb1bb53bfe5a3842726e53b26047808b1d1b08a41264e39851e01b200ec63113922fec72189c31976338c45886b30ed238e4582801d168d390e01b80350ced38e67df8a7c9c0f010c2368b7b15c21ed44e08bbf170637ec701d41d162537ee3778bdb051e0ea45e6916d127e39a45418c57071a0694008457f8afe33d26f2c917194d11b62368bf080f310546f28078899f2f4c47984ce9beb0aec8dd446d88da2b945c3804316fa28745308aa111a21abc23b87b5139227044e589cd11622fec6298b9517de31ac41c85b116e216dc5a085e10bbe176c0eb87e30e72215c48b8ca71f82376e8b889bc980708a41808c0283af17842ef87df07963d8465e8857137a07ec15782b51082093c0eb804699eb27045df89c917f608a433b835b088e03942ba4cbd8bc23f02601cbc304520c846014ca7800a088c22d867698070d6c0ca8fc088db010c6348ae317e22e342db846c975306f430a446d91a22dec3da89c31382314c5df83c9167e459c3f1873518be32ec4ff8ba9194a286452e8a9d1d72107c410846d10ad2ea63f18735194a286452e8a9d0dc211b47e04ba589e24432367c4f30aba101c22d401d83fa1edc4e18cbb0c9e107c86984cd13922fec4588a07139a20e44e08c531982007439b8ba5079a1b3a5d2c853132a1b9c02a9209063a27da367d1710dce26544cd8853109e00a4257c39f07e500760fe87b7138632ec327841f13922fec4588a070f6e27245fd8f610ce219cc4e08c53138632f43f184f3032e025c2578fd900390ce6063839f067111b62f085b116dd0386035923a80871b3c5d08043135e11b437a80e10cc62c7c0f6856f160e2a4e3dc8c031ab511b65d2804308da1b3c653869f166a2e3c5cb8639174a2e745d08a71145a2ac458387b9138627244e089cd198223a45fd8bbf10722fdc5e8844b089e2a4c58f8d5b17520c641c981d3184e002c051882317560f446494ca7994e2e94021846d88da339e2dd8c1c994f1b3c5d28b9d15da0c145d086b108ee2e3c5cb86390e3629c45168ab100862c1c3dc89c9139a38845fd88391c961dd45fb8bd1099613a436b86dd01c211b458f933f07222ea418c90290c1216b42038c270782147c8f68b48974b1b3c5d080430dfe03845c78699261e2bb2367c043135e1b3c5498ba50dea198c6738b8b17321c8c2818ae916362e642368bb10786329c4f094211605339e4d78043174a1bd43318503135e010c5d286f50cc61b3c549846d072237ec653c2c70dea083c60e84b523b932665d88b0a974b1b3c30e8a93008626bc5d28b8b16364d8c5c983d30d3e18e45d88b3113b6276446f8dcb11d20944339844b089e326451f82150cc5326658d8aa9144a2c0c649c31f1b9234940c680a517f1313e5d88b18974b1b3c5498ba4981f2ec467a4ba58f6a2704629878d07a633d2549c04301c228fe2de870892b326444ee46cf808626bc37f86cf0ade198a367c0430b621bfc0708699135e256437f86630d9e2f7c1638bda92b34f6c4ac404380862e8a51dcca7131d27a625e85090b5605d4857404380862e7a4a0c593174924ce32b86f7229519f631d86708c0745ec27989ab1b96030207ecb1515aa2a4c58b4043808603f43da83d31382314c7bc87e2849711447038e9681fb19f458a80431c6e2c62021cba314761bb434b86990cfa26bc51f866303da085c10791dd096a12f4036824b15d22cc458d89a1029a034c05a80e517161ec418f822901fa2b3402189e8849726bc51f8a3b0dda198c10b867d041e1a5c34c81ed23ba12f425a806d0496180c49d831f07a6053406987b5016a27040728f588c07477425a806d097a07b412587b713822efc49989411e16053406986029267477425a806d097a07b4805824b96122c5456a8933029a034c11487b7016a27243d888b101fa092c0218ab8947f28fc5cf4bf391d6276c1ba87e304e638e251fc67d14761bb434c89af147d2eee31e90ac947f1edc4e08c53147e2eec58a4a3f947e2ec25ddce4d0f6e270c6608c3d13822efc4e48bfb14822a0456a8aef04522f0c1ac83d9177628fe38c8a3e977732f43398f610cf2025c31d8823013a2fcc19b4a3b8cfa1a6451d8b1f171e2bb49638ba0947719f434c8f54935f195403c49599c9a2e2c5c98ae91636390411483d31bb51fee364838c8f1b18743f1467d989e038437692728cb3035c1b6462b87922e82291c3df07ba003c07f44918f6a19f45dd4383862e4d0219dcda5071d03fe1dd83dd07be01d47fa80ff1fed0a7e34b869901c2043c33181ed053e124410b820f240e148c1a0833b07061fc41c787ad24fe18ac32c8b8b15d22cc45a288db1f5a2b3232cc7b50cb219f633e8b8d0d1f2ccc2288b588cb3) (ReplayFast.packedGroup 6 0x1b9a601c7390fbe0a8454282410ed20ca4601446d8dde403c5ed83a9061e0a3c8aa846d22da26da12cc259173d474e6f88aee84b309645f8408b8122022c546845109053b2e2288ecaa38b0cbc2a6425984b22e7a8dfc231232945863798c04a2af109465d8c5f179543a62a78549018e35e21c0c6f30701437e147916d22aa268212cc0431706096402188d1003a1a945568b8d172a2ccc99787b5054b270c4e489c1197626345fd8c530aee030424582df09e6025c22588b7120635bc1e990950dc20a943264fcf87464f0a656c211254509660218b8304b21bcc36b801d0d4a481c3da89c319763f3a12cc25900862e0a12cccad04b21acc00e86a504821da49038b8d16662d1c3188d9d0f6a270c65d8fcf0566437c1948f52a1bf2d1c5998b8d0c6236743da89c319763f3c15989c917f623a42128b1d155a29b451490df16ee177c2f08e151fc31e8429e90c903a607548ca87df0e720df41ba884d02ca3f8286fcb4716662e343188d9d0566182486f4fa995063ea4008425b82fe47d412d83449f531d1c9de4cad80862e0c03382a1021e096400e86a521d216b45c68b3316ee4b0431885db0bbe17843da89c3139227044e68cc1124a2fec6298bbf107236ac6568b0522ae26d404d8b1d06322ab45368a29219a2ec41aa8ee70e720e6c3378bf9175610647d48bd2a2af3e4c38c9408995b08442be8acf22ae26d406a8349219a32b26d5c4bd082636ac7625157a78a3e4a874d0e90d254556102828d059943a615086b3003a1a94120876921d23d4e5148a6d171a2ccc5a38b050c6210946ce87b51c2a07dc4e189c90a7a14ec4108f5f18be3a3c4928999107a153c37380c51ea544b60228484a22712f44e750e9803a090435282590542182419490df945229b45568b8d16662d1c58e8631084a36743da8e251c2a270c4e487a111d22fec86481d303aa46543ef84f70e720df40c88cfa84b3010c00e86a504b21b5c3799207218b1ed44e18cbb20b72e0c7e7cb8d16662d1c2128d8884b3010c12c8b829baf12d48a94259803a1a9412c85ad171a481c1478fcf0bae481c1c0830f051e01ac80789b502ae36f48b685ab058e12ec4088531249a3fdc068823f27fd096612c85d7201e375c14b829520b6175425a92bb0b55416e0bf814f0b5612ec4da8ff79b7a44b40074dd78bae375c7fb85d49baf053c6eb503b9eb212d4369500f897a2a0c62b819ca017474c0364ff7896a1b443a2874704713d668e2806c84b32e3400e86a504b23014318830f1eb13f3e1028f9303d61c6410f92769f07315c0084f59851e2f341508241145229b45568b33168e2c146ce842508da1ed40fb8e150722270c4e487a11ebe330474789251ece417c41e8d571ea70114265848488db0b348b681ed040a36744b042598b5e11b412c826122a10e061d1830f070111b68a78c0507030a3c10882cc803b3fdc1c086ef003a010c5748b811ea62e2a231cf8b0c1a2f4c27489371ea90e06021801d17160e047e78b9287033fdc2db801d00861abc5c58ff708c62ba47ac801d1fee010c35785bb08da2c0c5c5846308ee1da42d88b7515d22e045a28b8b15522894315838104520c5c4c19127084e1cdc46e88e3198225b479c8f8288db30743ed8bdb0efa0a3c7c98bcd08d9118e2db8b81168a16c4a00810f08c62dd42f085df0bb62ba45548a6908ee402c58d8631045250744c1831f11ba238439c890117f6215c29d8cd9122e116a805cbdb07520a3c8b689a11cd23e4c1c68155226d3fde00e8b9e9ea73d4c5c94ff58186044a7ddc317117d3de639b84590ce13d6678d8b1a9eab2eac2908f4b836e1842236d16d1341089e46e941c803b00742db8043044e2e0a231c4bd08c5089e00e85b717e200742da8b8d08da00741138ec98de6481a113caeb1886089c3da4ddb864e222a113c10f00861abc236801d0b5a1da476483c9139a20e46ed8f1525e2151435984771282089a78ac08d011e0fda113cb77159e0abc1134ec9879211b400e87e30e3212548a79207051e15cc368401d803a2fc2703c161162537960078ff699eb13a43384a3997b6152c307860d054245824fac1d71d364a3a126d14f03af0e241c3814f1c710076021846d0d5e11dc3b48e07003a16c40eb8ae3167e2dbc3da89c9138227344588c5310721d7c58a85e11432297454e86b307922ec41268d3b03f63eea3afc6ef17b60a3c1d48a83228a495c1c6424d8bc234ec3f182fd1f760b8487e903b03e20934023883d107e3d7c8cf8bd283af16c43b481d713ea28e453c8ad915be1ed44e08c530ebe2b5425483c917621ce43da89cd1072270c65d8631180635dc8b8864c980717842ef8bab10ca273441c89c118a6270c62f857f197a015c00082af01923eca3afc6ef17b60a3c1d4916d150645141c681551fed15fe3f187391756214c5e988c5060e43f20ebc7b70b62075c59d8a890d6611dc3b483c91bb6089c59d85db166e18c42eb82af157a161c67a42af939625b44e18cbb037e466c30a84c91b11089e2f089c917f6089c3188e430bbe2eac482890d138632ec67189cd10721b9c5e98d89183206f421483fd0ce219dc3ef824307ed075e4e5896d0b62075c048808d0c2a2a520ebc5b108ee0abc4e18cbb137a18c44e48bfb1c86338c4e688391162317c8b881d70ebd0abe2d884770afe)))) (q (q (q (ReplayFast.packedGroup 6 0x1df4231c01d172e010c5c28b8f0c622e845388a2d15621da42db85bb17b616f42d88b4905422de43da89c31392272c65d8cc111622fec4b68bb310b62c1c76c926d166a1a9457692c903fa49c420f8463067218c46ab8bd313ee244c5e789371eaa1774653485b803a2d240218b8517421ed44e18c5f10b60e241c683bb05764db405b854b0a9e1e842128b350d4a4bd242dc01d171e010c5c2836f16920a845d087b51386317c4e48bfb139625b465d8bb306523fb4318813902ae216c65686ae90b70ca43da89cd1072272c4b689c917f60a841b78a71145a2ac43b484770d4a2bb49388463210606f442d83f3016e0eec73750839aae2f4c2678853126e065c7aa44638e5e19c427984629fdb18c45388a2d15621da44798f8b21ee05ac0de854b0a9e185421284eb0a422cd449a86a512263d7c6538aec8efb1bbc5ed8fed0efa1f6a819c01d1745401e35292c715d93fb6147900f1f2645b44cb4fe1862e18c40fe8e41054a26027e2c2ef07113db618c89b29bf70af45eb4b2d91ca0d6a23ec287070d11b60fe82a518dd0cc60099082854b32ec6608f6d1201096600a80de803b09642db8331054a0074352804304b22d145c98b3117022e2c5548a69144a09045ed82a10c561094468848b2456276c4ec89771c8e372c5d985490aee455c0e990c8854b0cc412c801d0d4a010c46882410b762f6c2d885b705421ed44e08c531f8a50e44e5896d13822efc62989c917f6270c120876908fa390c15293eb1cd61f946748b2d16e22d0458b846d200d11f665d8241153a297450c8b2b170e2cfc5d984251b3a455c70a90c90f42074c86d42a59382314c4e48bfb1c8611f481989c917f624944e184251b3a3fb470a82a50f42390c65d8ce311d22dc458b8dfb0bbe17841948fe09f8b1ed44e08c5313922fec4e1898d11a20dbc7e28a9916f64b3c5948b7d16da1f8c97386711cd6177c16f844b012e22dc481907ba12a35ba7e2c9cb12da270462989c917f6270c62f8cbb21be338c7218fc527d639ac5968b7116823d1c2128d9d22ae153c0f6907b15fd437e62f8cbb153a297450c8b2b170e2cfc5d984251b3a455c2a781ed15fa41ee05b936c9f8b27245fd89c118a6390c23e8fc520672d0454482a49f8b27245fd8e43138632ec671892518be10946ce8fed0a9e38540f680b70f4225d46fd82a58e5a0a926fdcc5f084a153c5b88aff22ae031460188ed8a2e20fc896447d950a2cb45938b21091603042bb85db0bbe178416f882f123a116c367841f1c290cc612c801d0d4a010c19888ed17022cc423e8fc5163616dc6fd8b449f8b1bbc477447d803a1a944768b3100862e0419882590b6e2d1423e8b1b1bf710945548a250d661da45ed85b105422dd46f889db13b2277c7238e8f12da153c7a3860f02ce3d7223ec47d17b523be5ed85a5262523b61988bf088db219448291fa8663096423683310b624ab2198c04308da2e045c58259003a1a9459885d70b6e2d142128aa914d228941208bdb0b620a845ba85df0bc211f458d88ed07a618c43f189db13b225dc7238dcb11d2193c2a78549232a028c3d0853b1fc2074c4128331018e220c7e248ed8bae2f6c2db8b450d4a2cc42d88b750bc2177c15085bb0c6210945548a69144a1bbc35982410ed21c643ef87391f26213441780731756220c434899d117a233418388ef11d623b44bb8e4712da193c325854f0a921b9c0518fd900ae466c0fb8c8d837e0322477c47d16360a843528b310b6e2d142128a69144a1acc4778b0306320e4c601837511f20a0400083931b920fd40de8140980732ec48090f10c9d23be23e8b1b183a49ac108922d04e60a2418f837d06ea04e41cb8c8d0b5605044a184bd013601ea23ec30f0dde403c1d490de88db010c12c85b7003a11b459e847d0b624a9223ecb7b0b6237ec589855b0f6a270462988ef16da17842ef87df08f91d7e1c983f088fb2efc52c8a99142a0c7c86d920b20f640ca236c5b70d4a1bbc087847d08da16c495f45439646176c593446d8b621bbc08786a50f6a11b460185db16761094712447d8b6e11f45958b3f084a16c45b785430aff1e7470a45438bc210943af8b150f6a270462989c311d2317c3b48d9d19ae297454e86b30fbe34ec16e81ed1c2a153c3d080b706ea0e44198834915f911f62ad85b108db1ed460185d70c6211b44e48bfb1c86270c65d8ce31382314c49285bd1b5611f43f18671232a065c16f84f3193210946ce8fed1c2a074c891447d97b60c3c31887b513922fec72189cb12da1bbc35987190fbe13dc39c8f9323da178423e80918122023430a447d97b60a8431887b513922fec72189c31976338c49289c10ed221344178bab10d226748fd8b0b136e026c2bf8af3063226cc2a184190896192c23e85170dcd15fe5ed82a10b76273441c89c118a609043b48c1d04220d0c1af857f055e2af28fdc6310f6a27245fd8e43138632ec67189cb12da249462f84251b3a353c70a854f0dce14f47ec80570a2e466c0fb8485022203228f6c7b5138623a45888a95167633ec2128d9d032238540f687a106ee0df41c8915e9807175c318846d0d662c9c5908b091382314c5ed8bb1054217842ef8a850c6227245fd8e43138632ec67189c10ed21ce44178bab123a26746018af1063226cc3678fd919b2074c8a4864f099a) (ReplayFast.packedGroup 6 0x2f6c3fa899717b6096c4cb801d180a3adc3a18a830d96148c26a81d6932f00744cb8d5580ce1d0c8f582bd1b2132f60099368932f1fd41cdc01d0e86468212dc25b1d92096c4cb839b1803019c903439b803a0e6c51dc06b287d0e6e0368743073637ec1088f930d960d2425e80d51369265e12d9207003a096c3a18c010d9a0aec4194659801e004c4cb425b803a0e6c12d87b5138632ec36b86590d4a416a4cbd24500ea26dca3289608cb300741cd825b0fea1bc43798e9f074a3d648dd914b0cb20d2212dc01d04b60e6e40091d484b70e6c00e89970d5e118c0c0825a893b168424e49978d4a0e6c00e86930e86118c0bf81810d9a46ec1a444638d2650fa1cdc01d22c21d0c3d685b10d9a2d1c2d88c05057a0aec1a480b7271a185a169cbfb1c421c9c8ca82d30ee906661cd8d5682771c9c3b59039175502ae147908300872f344cb401d8156375c5bc8043170a2e3c318801d173a2e8423186a908ee1aac120881514762e5c36c871b02762c1c3dc90d91b16425c4e189c91382272c20a81f703fe143c28a8c5f198238845fd8bbf196e1dd45fb82ff088e06647ba41b39aea214a0ccca71145a2ac423b82411f823f6c568804b093a161c6ba8b5a82772e745cb871b170a1b645d08a71145a2ac419485b716921ed44e189c9139645d465d8e2117f64c845d987750ee62fdc5e8841f05fe0c0c28a81d30402226444f8913179e214c427845b027606cc1e385dd01ee066251dd007147532c605f8a1a94773dd45c28b9d171e475458387b91386330462f8cbb14e228b45588bdb1aaa3b641508b1f1f12356c50d912303ee0d3637190e884a328ec2354187830e0702055c46300860074354847701562a6452c8b7f16f62e042d88b6d04a223445be87b5138627244e08bfb18a603045e88e6b091643cc2f082df105e247436782d9869a2402128c0ab0086007423185b116f62dfc3918b81102a1ee44e08c5317622c4c0ecd0071aa902ae16c8043003a1aa4355824108c632f45cc8251160602ac2d88b7517261b645c58acd08ee06fc3918aa914d216dc5a280c51aa221d44b38981135227645e281190c1e33543ba81d9032a01241698cb09aa332ec62f8cc11d1e30646a88d0d143644b63d08f66a24718c460c8a1b0c953c1629c8f04a1e3240c04c50df8f6e270c62f8cbb1b16192c6868a1a89ff35ac29a84ff0d95420e147916c9aab16ec90887da84cf1b64a2d8e231cea276c10f82fb12ee3554133505197fe3352782ceed1e09413607a8a1aa067115c5ff4fed82ae01fa65ec2510086007435480ab05b229a45548b8b17322c0c5c986d91fda2dd465e85930b0e2d149568b57209a516c29c89db13be3c1c4bb896d063a30647c58a1a997b007416c8b9901562e4c36c8b8b0c3a010c35486ab009632f27f6c01d05b22e640558b930db22e2c30e80430d521aac0258599197b32f4315848a85b300740558df684c71e842a540ab84a2118c00e86b304c62e2c5cc8fed072247a43918631160629a45128b1b07860c645d889db13b2234c6e588bf11d2335466e840726ae0dd405581db05b220a445e905d1bcd401e2de86fa997b276c4ee89771b96388465e4cc98c62362a65ec7730a1e18c439180791991098e1288463003a16dc5ed85bd0b620a847f683910752401c3db8e4d138627244e08c5f198238845fd8c53187a098c65e9007954a28845328b8916022d0c58c86310f6a0f0c18c89c313822734152890118a620e40fb8fd923021d7a7f6c01d08c616c440a85bd1d39098e7ca8bb114822c545888b0b232a0f247368ddf0462098a753c6fd010e0c248f586d30a0a1d9265ec7190e463f9c8f58b1504e60e4c18c9050981f0f0c1c9831917e5098e6728cbc84a3303c00e8b990652010c355824104c62e4c36c8b8b0e4618c4315848b13b627644ee89e112ee372c4c68e211072192c32682511cda1aec3b984c91aee13a4100910d1232227a131c01d08c6098c8ea4dd78b62118a6dac59906be035c0e38ea6981f118c2d88463003a20546074cad816e4812607d1d50c3a16ec5ed8c1d0fb60afc3dc89c118a61e3460789b98776456242dc53509391df6108806c8bdb273c9034463974600744dc8b9e83bb2e6c7b48b1c82f305dc0bc8344803b40cc2db801d195a1a9459a82410efa175c0218b85171e18c45d08a71145a2ac45a484250bda2de46ce87b5138627244e58cbb124a25b46a78f8b1e8e0acc6ab884b1082118c58381f71ebe347c05f80c503b9118e00e8b8f195a1a9459a8ba10efa17b4231885a8bdb2d242eb85ed16b61eec6da9464995b40cc2db90330b6232b442dc85b206532b600e804317421edc5a48463195a2c1a231d0330efa0e9c5ed85a508c61c1c9894cad970a2bb40fe8b8f0c62270c18b82a4994f355c601cf5f24c62f3a49bc6f11bad23b610d81e720751df600e8043170a2e3c31890330efa24dc5d085b70b762f6c2d88c1d054223b249bd03323d21df681985b10efa216e00e8043170a2e3c3188ba10b6e2f6c150885b11db2de45a487b5139224944e18cc118be2c7c5388a2d15622c1c99f8393063234344f28d5b1f121a9482f8a1b03ee2cd460188ed21d1216e5d08b490f6a27045df82a1163e2e145c7863114e228b419490070d5e2cd412084251b3a385485190c903a63b523bed033003a)) (q (ReplayFast.packedGroup 6 0x96c46886af170600743d6836f0f6a273441c89c1183e27245fd89c318be32ec5ac8a2914da2ab45c68b4716ee2bac77f853924e240e443c8c310e321ff41dd90f9099d380e180906704b61abc5ca4a3b803a0c043d6856120ce28ec357d26b17b515862d6801d0b6e0adc83387ad04b623448dd91d90bae1abc35287b5138627244e089cb17f62efc60f896d27d6380c50a8b7b15c22d3c11492710cee1584815856706420c8c76451d9a376007418085b7056e419c3d6825b11a21abc35287b51c06270c4e489c1142a2a645bd8ae1169e2fec5df9271045221e433b87190ac21ff481583bb06420c8c1ad8ec981ee222a701c7b51386272c65d8cb700f225041b68e028d5f1abc3da89cb196e481c2da8ec8a37716dc12d8b94a3030044009893ea0cf00743d682b720ce1a948c091a10039419e00e82b720ce46865ed870707523642833d067003a1eb451d5067a0ce1a9400e87ad0b6e4602833c01d0b6e419a831c8d120c62e5281cc6e1137920d681c8b2888db169c41a4301803a200412d88d108da46848dd87b50f5a2e545c1801d100a272c4b689c917f622c44e186a5100228a45368aad171a2d1c5bb8b591dfe2bac93882290cee0c0422b8d9913fe0c8453b888b109617747c551bb8d4a1e04087880510021ed44a089cb06da32dc3d68e039c0628ac1a3820b240d468600e880108da1a943d691818f6e27045df89c917f6270c5c18b8d160a2d645758317149528ee51d8b58a18b19dc1a889b2a0cf096c4688b950f5a418e5c18b050f6e27045df89c917f6270c5148a6d155a2e345998b591c26114418b8d751d2a1cbc33b8901175608bc833446d803a200423687ad17063f3e5a38b33084a4dca236c6af003a201440082b704b6481c2da84630f6a272c65b846d1d9308447e7936d06be380e05b885196ee2d641cd8ace88db20044688b95170627045df89c917f6270c5148aad171a2ccc5828b591c26114418b8d750e5e19dc1d9c9010a7e15045fc42b7876616c442886a5003a0adc1d985b70f6a27045df89c31982096c4688bdb24d61eb472693ef08da366459e8af313ca2b62236ce4d16262c2c56a846d15dd214600e82b707661ed44e48bfb0d5e1eb470185fd0bfe3b24428503996f62cf4a328b4e9fe32c845918af11f5314e47b64f53962a2c3458492d91a8921465ed870710a13b2638c875100ea00440078013248a2584709893e9c07007415b87ad0d5e0ecc2db87b513922fec12d88d117b60a84383926b1c9a380c42887191d922dec5948cff169d3b263da89c3198230f44e48bfb1c3a36645468a4d16a62bd49368b229c3b2cfc59b8e131641380e04180850e9e0f843fe4d939782004c6c943b3a53a007415b8e030f5a38742f8825b11a21ed44e189c913822fec5df8c1f171a2e0c58e8b4716662d6429c8c311c261c641d94e1d8b5a380e00e8e030f5a2d6494e8a3a9c074a7412d88d116ee007415b87ad16b21ed44e189cd107227045df89c917f62e5458e8b8d155a29b451486af1666114467f86770e321cbc3988dab160a481c2da830f0766175c2fe94910a620d7c06c91ef0f2d0ece5568a6d14521ff41dd83b29b57330418c839314e6240400694569b1b380c5704c0396b214e46c64a3b968e1fee29c8b831c2e2cca3c5d41d15c10e6e0df89ec856f096c00e8801100a23443b4839b0f6a270c4e489c1139632ec62f8bfb183e25b45148a6d155a2e345c18b1d16ee2e545a38bb308c62d649b98539084a107c4d98c3116660c9419386a51806208c575893524e20adc7aa85dd1f81118e3d6801c87370e6c00e88010f6a27045df8b1d0f5a1fd45ac831f077a2fb456780d906be47ca1d9c31f20c638121cdc01d10021e043c5825b11a21ed44e188e9198232ec1d98a2914da2ab45c18b1d160a2e541c989e51ab60c643b08aeb03da1a94599926d168e481c16682732431096e1cd86f3180a00741cd84631d3e053c89a86ef04b628ec65a85ab1d6e1fea51dcec90735265e1ee8ed100f9118e1cd8e9f0dde1b5c2dc929d21890e6e1cd801d1b5628ec3a184630b6e1b342d6920705721e5c94e89969b570e6c70e825b003a1ed44e48bfb1386330435788010f16118c08787430b72481c2da8f931ea63ea45c68b83163a2c1431883930632356c6d5833503da26d49c380b7016a08fc07d93fe9f532a0c65e4f5388c6481c1cd825b003a1ed44e18cc110020ecc7a981ed163a356c5824f53851248b270ec01d10020e6c94e4dd7a342481a1cdc4630736481a4cbc9970bfa14c251dc0691475265e3a187fd23b22a0c7f84463803a3554231485197b616ec18785310f2d118e00e8fa90f5a375c4cb86a504b61ed44e08c1f10a22d6459984630bae416a231c7430f5a1a942cf87fd25ee118c0bf8e1c90a3265c352825b003a1d0c7d482410d661da42f887fd23b221441508f5317053ea64cb86a5003a200440287b51382307c59990391f52175c2fc8b5920b72e34a328b469f531d0c3d686cb16b212f425a85a90baa05fc0bd905b01ca02d40d78fa91369416e5c68ccd168d40e63f8801ca00f2fb45674dd7803a375c6aacd5517b5375e12d801d0e86375c80387fd0bfa17fc62b8a9ea00f0f741ef8a83153d375e40287f10e863b4475b8387052a375c2fe85ff1979375e3a18ed1201e36f44da4997932e) (ReplayFast.packedGroup 6 0x48ae22c8bf6a4332df45308cb1168142de0128b1314822c645408b0b162e2bbc58690b722e912de0418017096e05642d551ab95f636148d58b00879f01e407f83cf0d561bd44d7866303da15bc3db89c91162416c8fdc9c1177e270c6608d5b2859416e58a8b1915aa0c1482d43cf80f20f3c4d7849d87a22f6a1e7c0790b6200741e78079093a457e3f691d4a28f09cc8a3449d80f22f6c15085bd0b6e0074359915f0f5a3a743da83911386273466088e91072393463890ad06ee0dd424e8333184e075404f8163184b0fc41f982d1030a30928afc01d0fda0f3a8adcafb0c622bf21e7c01d00f216dc07f86a904ca007403c87b5139a20e44e089c311d2330462f85b71c9a1eb463890ad079d127657d8afd15e6127457a43cf97b616f437e8dfb079d42b61de8c7196262c545858b0d093b18c46cc43cf85423c541e78afb15fa28f457989f915ea18c429c8daf21f2366476e841f18e10f3e18c8d5b07261d7c0f6837505f6457a132c7ad23aa00745ed85bb0b7a1f4c3eb8211021e3e4c1e780830a6a456c4e8807b06920d0c067826509390f3e10893c91f06003c951430197b616f49e08e9c80f303fc18092dd00f21a7c18080ff079e0072759cb1516322c2458690e7162d0c0618087f49c7b16ac9d893c68d631d64759430180f20c044d783d118090d6631c8f6c816702cc8ec8e3c860303fc1ac830125b90f3e3da89c917f61eb49c44359803a1eb403c869f060203fc988430180f21ac434f8359003a1d6c3ac8719145229b45568b8d163a2a7c3da8aeb030627244e08bfb177e3d843d687ed0fee2d64180831f04522f0c8568679079e116442b50c3879e47b282dd0c315a91ac603c89af01fe1ac48eb824108c6416a8ebd20707a3084c7c3435980f203fc1ac93e901fe2e6c5998359172a2e3423190e716b10d6603c89af20ce475c5758b8d04522c7418f8b77155a29b45148b470f6a118c5e189c116b20f441e78bbf183e14e41ac80f5136647b631d863d1046222c7fe8564a3af03fc03c89af04821a7c231906720b72ccc5c68b5908a22e6c5bb851d155a29b45148b470f6a48bc4e489c101ee03bc07a892517f6307c70f848320b6105c02285d917f220f433b863d179d2eee5dd884a81fb03f458a8b190e362c5a8a3c13906f93aee31c8ebaa0cf16e490390af1f0e0aec3664f838976273a5f6c7b50f02270203cc01d171a2e0c03c87b5138218c43d6878080f32c7400e80790e321ed45c68b830c622ab45368a29139227045fd8bbf0ce21eb45ac865988b2115c6dc4079971a2e0c3188b1d0cb203fc354801d0f5a1ff45ac83bb0f6a0c7c4e189c119762efc03c8bed159e164c4a08559160a02dc1c98c269b07116481946598f6a2e345c18631003a19645a38b1d155a29b451489c913822fec5df8c1f0f5a2d6429c8c311b0636e618f91d69b07107c71243b797ae0af41db4135833e06a409a4c03863e018a5f2d2e127c12f0625a8be48cb316b432c493b809636e23c0cb1d18062d1a32cc0ff102d195e9538b9a84b72d1c5ac8d53160903fe00e825b01fe2f048fd8b9e892350745c5429f88a250745fe8d7e81ff096c34c8697003a2f048fd80ff0bae17f42ff85f9053e1ed44e08c1f09221a5c3768d831f06196214fc01d23f6419c8f9829e81ff096c5e091ed003a1a5c34c893b0cae1e0414f87010e1e1dec41d814f0ffa03fc985914f1d31195e00e825b0d321a5c5e091ed12761d3c3c087fd07760a7c32b870f23ea12523c0c781053d24ee3a186ed228e403c3668a83052e1eb49069245001e01d43da892b005e258449d88f5136e114411489c9138214e49178bfb177e307c6a281951afe19e43cf863d215a3a5427b8856a41b0f7c6de807aa3db00748f691fb90024d928f6c01d23e647b414f51f38e06481a8f6c7430dda375a833c7430b092f0612d89af003a419c37f8d9117b60b1c331416f833605bc5e051e9842e481a523cb8d163a2e5457587b516b218e452351e5832a17a28ecc4d50b5546ee58584411da9419e9f3825a9f9f4bdc748c6cd0112198a12dc01d04b646847484eff97b61c1c89d4d8398ae3a7c0a791348bdb12ec2f6425b84b6007474887ad16ae16dc5a28b1b17162e043188aa914d2289477f8d830bae0ef472dc31f1565360e40085b7168a14e46c18e5a9dff096c7488b81003a20041dd87ad0b6e35545ed926b19572e2c3188b57168a14e458d831f120226044a988dd155229a4512939f186232aa6aac6ef1aa93b2674f8a829d23096c5cf4e5b8ffa1c6467f8673166208a43528ae89c072d045a987b51d222c5a638c325194d291e4e08bbf13922fec4e18229063e291a2b0c72f0cee0c7c480853f0a822ffc5fc85dd1cb50c0663887fc84b70c0483386af04b62e0a15bc45723c9096e00e82b70be20c0483386af0ac21eb412d88d11c06301415087b5138627244e089cd18be2fec5df8839145229b45568b8d168e2d645758eff26e621e420f87190ffa292c1dd8a7721f2212a701c01d0602419c35785610f5a1a947e74a3b953a022c54242b7803a0c0483386af0ac21eb412d88d10f6a270c4e489c1139632ec5fd8c1f12da28ec3528e03056e2e0c2eb93eb16b228a45368b8d168e2ddc5758eff0a723e447c59271207230c407b8bd4856f380c51d86a50ac20c048338329056e))) (q (q (ReplayFast.packedGroup 6 0x388416988fb244239423f3c7230bb61f9a5eecaed15c231cc3918bb10c623bda09dc13b137f2e149528f1a827718c437286e3045250744df83bd11ba238447188df072e32ec5fd896d11f62f7466a8e4314de21e478a8bd309ea04ea8f7cb1916fe18c41134c29900e1aba070cb8d185201e407091ef0d3a4e3a954c9ab0eed49ce24b8bfd221147be03c87a900f2038461491ef24e54a9e4c09324a4e701e43d2927299270ef4649527d83ee3092939d27d18522e6c5c18b3317462d642288cdd1d0a16b45bb51ef8d4e4e3a553c319154d45aea068b9c9a872e0c5998b59213e30065cd872317451dfe5bf8723170913f610e8289010e45aa218c0831a85096e12d8ace86f7138c38b414d96922d6c6318ad081c301e43d28c29029a01e43d480e10d3a50ba0a6c0790f4a01e493986a7029a30a41bd85ad0efd0dee03c83610d4e30a41bd84fd021e10c438b855723dd0dee03c86a70f520d846148c01254e0dec4da8207243a16d4903914b27aa4ec49d683b686f703541bd9206a54f274425b8472a4e701e43d2927290b700fc03f885aa53f187438d8b96829b05343d28078a06b0044994414d80f249f434e814d285d3a4630d8b9c989f2e4457392ff189d27a681a867092674c645a9879d2399053603c927d18521ea4070c0790d3a1a6c02889af0f8a1f0c4f480e11266198c10791dd097612d4748806d010201f40bc80d3029a458c94ec10701693a463b28e90a52f372c67b8b3b166e176c788529596322d549708b2f16e60f4c687527da51e49f2949c42516694a3e3d48078a50f0b041618348a4fb01e45a38b590f4a2e0c6148b9b00f22e8c391909f16661a9c939509f884a427c7095273985250da936d22913b53186228851d18c146060079180a4c714e4939422795ce2f941134c29971a01e434a8b830c621a8435187a904ca2d6209bc0d906c6165409b46078c0e2602596cc2901de2cb44ad4d4195b62bd418c8d409a1f11446874c7398e62b6a92ec5db106d479e1e98b0aa2ef140424e5085a31e2c1a655d2cf17090a7e5a0872d1691099658e8b33053e2baa09fc31f0c6214e444b87a3210a2fec213841f0ce219cc736845904622ffc09f8baa80f301e41328b9e893b479c2d544638a3a2e2c38d8aa9144a45da132c07901fe12742d88b7517320994655869f166214741208b8b17261c6c5548a2508c645de5ab8d0108a2261c6e5892712da26ac241901327f6497430a4cab80f22ba407f8b99093a2c6c5c98be797161244450cbfd2649127613289af00f22c6c07f8b99171649b437a86630ade2c0c1c9849d137e2ba2132c01d01fe45dc03c8b9916362e7c5c08b930db2099438c8b8b0c6216dc5ed8b45054232ac19487ad063e2d5c93192d50a72263c2138be71202225c75d845913022fbc8868673183224c44508518995701e458d9177173e16dc00e8cab170145de9368265003a457c8bb926d00f2099400e875b0eb2250c0c18b8b170218c407f86ab04822c6c5cc8aa914d22894581831908c62d5c2db8bdb168a0a8429c926311821e8c48089b3210a26ac46188d911ca26044b984271f1230c48775177a4da099400e915f00f209949368b0308c62e2c07f8b9916ae2c6c1c9831917021b9435987190c6216dc5a292630a7219141de8fc911d623ec4c08dc906ea26840638e6d18493c9e0638cb084cb007403c80ff17322c6c355824104ca2e7c5c08b930db22e2c38d86310b6e2f6c7938b4505420ca43d6831f16ae4b549318539084e263c4d589b317ce3aec608877312e613a4886827d183224c4853c8a104013c9e03c8b81003a2c6c1328b9f0b6e32ae1de87ad1955268607a80bf214d0c069bf912284cb49b45ed86fd1f260a842de8079003a16dc5a28b8b170218c458d80ff17322aa45348a25060240948f584bd04e626843d6809b04ca2d5c18f83bd160614e41c98fc9018e3c9c50d91769e4f0e4c1de831f26fe36bc32589450dc62efc4738d571a4a3c9c1b94265803a16dc2d886a904ca1aaa8bbcde7252a2354467841f17f62efc60f9176a4e70c7c45f526d80f22e7a931cf8f16ad0f3e5ed87d3079d0d665c492e117220d6458052579ab62bfa91ecae315ca18e456c8adb1f522b4a8fdcb1116162bbc5e28ab8a16f14142604e89a83a2b9a701cb87283a2b9207ecb71037e2b2203cc0790b62380c4d78bdb0e1603f41e7c2170cc503f607f8079079e16c470189af1d122f6c38587b701fa198c0f691fa9d132f6c38589af0426198a701c0ff079e1aac1208079003a16dc5ed82a10f5a4b5470187b51386317c96a8e89216d48ee0058daaa4572c4c8ba8b18a15b2d3c5aa846b1f832d4438d8b549c071ed44e1832911a23f047018be5063e1ed44e08bbf13922fec4e18025215a2404200922b0a722d3c5a88a4d06aa45d411790c8a4572cfc59b922b24313f063da89c1183e27245fd89c318be00944688b1314822c5458c8a8116222c2c58b8b0d25b21b6420f871b1cda0b4c5e88c311f822ffc2ee85669d1339341de8e88a4332cfc5248a891c0a2cda744c7b5139a20e44e08bbf25aa234491d875f1d1200941c99218a4772bcc916cd9915e948663db89cd10720fcc78a89c917f6270c4748cc1138223446ad8c2702ce48647b68be506ea0ddc2a380a304fa061459f8b3711162fda701c8d11c05) (ReplayFast.packedGroup 6 0x479c3d48fe19cfe3f844688e4d267627f45408b15161629045868b1f0bb60f2455953498b7616f45ed8cb90fb60b0c994533b9cfe05827f0cfe116dd4c563d49314a6531e6c7588530a62b09946148e4d0f4a201c07091df1d46479c614880702c2254672d88d10b7a2f6c65c830f0fb61e4c1c88719262a2bd457c8ab7160e14e42ed8950a62b05343f189db11a622fc19a8539018a2afa8efcb11161a4b6458f91df1571331e6638af4a5ff2cec59b8af3157a32ce8088cb32349479e2dd86ff19d909963d48264a0f3507456f4b2d96162cfc59b8b49157a479c5908ad9088203bc2289079165a23843ce93f492bb15044ae514d841e45321aec66d06b94a5e391929699872b0c6618ac89557031455550918b3a4242661c5db1e0d099666180e125fe2c745c68b4716b214e413287a517464c546008bb113b6237c993cd7b283a2b3c575836323fd4c565ac8b8d101a071c98c8b33159e4c747e18aea84cb2d641328b1d160a0e4c18c8b470a722e3453687a5077a26845d181dd11ee276c4f088d3117e20e451a8d5d1031099697f880d160a2d645a38b8d198603843d281c704ca4be697c901e84cb2c741c98539172a4c5431c8acf04ca4c7e2cd930ea63b08541b0914ca633166c1b187d0a03f1bb432e865f09a6407a98ac3191a7e233c4d9863917294c3e1b287d0a60f16ac60284d30e0619720e3c80d0b2e14bc3e8862f0392071c6028c150e1e0b043cd52ff963a2e345a38b590a721e945d192c1219a37c44ed88df19ee159422b8459155a29b4514831f1c09318e1c9831918c54be6376910f8cba197c26982130412477280ac8df117e18e47014f1f89a63bde64080890da5396e59d8b3716922bcc55e83c3202a3c7c6694d279af62b0a661c7a9168e2d6429c8b8d170618c458e8e5b01c21e945d18cc31dee0772661cb5917062e34406899f16660c7c29c86311985267e40685970fa2267c0e4440d8c4e1034252499f901a14bc69381291e4a1036251840d133d0726406852f0c5e05ec60281c90106020488791178f361e6437987669987330c88b497180920e544b84e5b8f4a396a7c7cf8f13b54bd618f890111ba45e2978c5391ddb37c477689d8a4f73bdc6f851178a7218c444b8bef084a384c93d864b0e32445a971c0b102e2037a96dc7a117ea0d1296bcba3219a4d3a72dc7a91cb5460e8c18acea3df2cd431891ee9cb72c745c68b47145229b45568b8317462d649608631219a396a7f0cb6d16762de457c8adf1fc22dc2947c4e3251d4b2674f85d5251f136c3cd525da5824dc2070c0e10b6e01e2663cb0d166e2d346638abea4a314e463051ef884a3cea8abcafb0db22bfa868cdb115a53ebe9718b428277005c85b85aa80f301e43d2813a9e0b16ec5ed8c1d05921f6a09dc0e10b62038403c813b0f52383634a869d0d364be43df8ce6879f0f3c673cce717bd04ee07085b100f21ea409d4647a4a22dba31ac16115aa48cca15916a827718d472680790276090435386a310ba3a1458a8a1914ba2a7459f8b8f16f62bf45b78b5116560f4c29c8d1b1c1a276c4ee89e112ee391c46988df117e388441c83931dba43e46ae8d750c8e43ba742ce4d10ba328c5898b29170a2cf45b68b4f07a64b3a651c54325b52a9e41c8d6690bb2e245a18b7f0c6247ba09dc63500f221743508aa7027648ca553caa71711217631a885d162a2e3c5bd8ae315fa4afc651484796262bec5c28b3d16da3ebc56245839c8e248c67b896d0a9a434424245438c621c8c70e8e851e0a211c2a186e50dc6109428e8583161a28245468a4d1762455c4ec4f0595ea4b345784847908e3872742cb27213e2d32423c6310a8610946e088471699150e5848b230a863c1270ecb3716763a1470e523382c22c528f7cb55257a4acc9194f3b9e761522553c63500f221743508b1916fe2c0457392e10c622a9a42ec0e10b6218d4703933f02c22c345858b0924ba2c4231ac0e100f216c442e86350d4e0d8494786ad162a2cfc5c78b7b16de2cac5a892bf07a6109428e853919a6276c4ef8e47124633dc4b6854d090a4ff4868c3990c2602dc02090d08d5b0904614832925aa4b2231ac85d00f203842d88c290d5a47bc23b8b15167e2e3c5bd8ae3063e0f4c94786349d6b1b6475a4635971e2dbc54e8a5d14322d4495f92fb0a72276c4ef8e47115e33dc45f896d1dba0e646cf86350c6e03d4411883f060a3e2c02389fb049d217603c80e118522c645c48b7f23de18c4353928f10ba2cba964d2c925ad4b5696a832923aa20249648b29170a4a9459e8f21169d4b2696492db96b62cd47e58b4918c22de2964c72325b62c3458492c916214b6e39186311762276c4bb892319ee372c51d8e431c3a19c43398ce325b6150c5918d831f214b6e4bb84251836192c15981d3063e432445f52d598522c645bf8b2f0c622176614831f173a2d0c5f292e116aa254c42e94650c3a4af440491d4a59f14e468752cd8bb622ea964ce851c2547be03c80e1185247bc96485b10f5204ea964cb9d189f187462752c796822d4c1cc8b70a5772c3458f8b1315aa2c4458b85db060a4ab636c8e74a3df01e40708c29251e475440491ef027704ec58f8b1328562b5209dc13b24432db45bc942b15bd04ee3568bdd137e04eca158c73860a28b45389435283a0e541cb88e111be)) (q (ReplayFast.packedGroup 6 0x21746518543162a286452e8b3f16de2bf4a0192bf16562dec29c88f725f6147421289db1c8e248c67b90810a9a12148178e8a8a87328c2a18b3d254a3c84594485d90ba2c0231ac6f50cba3c7c32f44ff844e2fcc3d2826509fe475431a836317b61f5c3e983450686033c15d820b179a1b3403e93a88c6b0384132822709fe37a423b80430f4a2fcc3d9863511562c545888b0d25b22ae439185db1ce2377a455cea30c8e4bec59f8b51257e276c29c8cf727f9191e3918bb113b627744f088df1b96388441c84490c8e28245468a4d169a2d3c656831f1cda3e143188395072e35e445f46478e462ec44ef896d13b6237c6938cf70a72372c46f87230bb60e64779856512f211646bd91c88c6b2dcc58c8a2114ca2e245a192e116aa2b2c95e8b7f0c6206fc6f889db13be391c67b88bf12da3b742b28325064e184c6d084571046423227fc0430f4a09941138bf301c218d437a865d0cbe10e40f684ff0a0613f42ce916b138e1b3436987190a0a3bd4251804102c22c445868ad50bb60c146ef8c531156093a281c503198e318472d8fe70e460f0c3234cc796162c4458692d915722bbc2ed8be098c31bd432f81ed1cb62ec475189db198e234c67b8d5b1b5918d602187a504ca089c5f980e118c213f431a8e0698c3010c3d28bf312e325c4423480f8632203a4b8ce4d23be3a8c72d92fb198e276c4f08539117e20e431892e48a071f2458c40438f4a089c5f9826501c2140c6f48c6101c2099411385031bd247543d2847712e20d8c5ed87d70fa60d141a180cf0576082c0214de98dea15bc32f49718f4a2b445f98b9d1f962de45a48b5b11c72e140df8ab1145a2c7c8518d7b01de237447188df18be32dc47d8edd022e43e41f9921f12e1140e3d28265044e2fcc070933f1bd213f428186f5221d140e3d28bf301c20994113933f1bd213f47428b8e89fb13f437a85030cbd13f61b2859d009639fc2dd85bd17b61f5c3e98ea722aa13fc27e84a5076a1b4a4f4cb5b171e29c45588b9716f22e7459a871b0c72114475f851d26a227a46e585d90bba26ac08d830505fe46e2825c8d112013ebe46f8363283a47fc56c4e1d97ca276261dc8df1c9a2bcc8dd92971a4a359c59080e5187536b657c8ab701de0e62656cb4d11fa2afa224cb371af62af2133d04b1af5089e132822710122fcc3d280e117b61f5c3e982671b5a1ea47c7836308924f0c656444986c63ebc95c861d11a22ec44ed8dcb089238749318b509c3b0d8c7d792b90c3a2ec44ed8dcb0892391c1a28343016e08444df8d9b2889112659f8b3d1c3a4bf466a82110096112295cc61d16322e245a192e117224af45d88f072467276c72392da9f5f0d8c5ce83430422186a6d6c267044e09943e98bdb01c236b47c7c2170cbd36b6133822704ca2fcc3d287a90fae2f6c40487b31f1e36b499b8cac9b5b18747d78dad1d462ec44ed89d911be372c4c6923316a228245468a4d16a62afc5a7919519ba1b64235831f045e0d5c07580e704623a3c27783ff175948ce5d889df12da276c6e58cf711be349c29c85db0732288c779856512f214546cf91c9958e2b1481991949b5b2cec59b8abd1682176c6d686909f5f2dcc56592bd1b5a2ec27c7c80911a22f6c1508b8516b62d245c78b1f145a29c45588ad1172e2de47e58b9d253e1b6409f85dd019937a65a48283163d328e5a88543169d217658c831910b931865a48c611739203e1e18bb11f1e331a3e4c3c31f5d0a0e5ad8ad118c62c1a133c26517b60a8411387d310122fcc3d280e11bd2099c752933f281605849198aef101e2b52133c7a92392099c4fe8a81162a2c2c5208b1316222c345778b190bb60a0a133c61d0f920d944688e4d1762276c4ec88bf17ca099c0258ca31c39099e30e8bb113c220e446889d917ca26344ed8dcb257214e45a88a09151a2d4c57a8b4d169e42b48ca826714e613c490552b9967e2cec59b8b41167a176c13351c991a239345c28b5b16922e3c58f8a2d14e22ac45cb8b7921462e7494f86d91566177409f4de98f4a089c13287d317b620240708de90f5239348ef8ea502c137a61328227101237a2113c2650b62099407085bb0b7a089c3848cec844f09942dd8bf30f4a038411391c906c63c1409387d0a393393446887c91cfe1ea442e8e1d18c218748e48bb113b622fc651c53916a2328c5a751c99c9a217458a8ca3162531865c28b5b171e2de47e58c611669387659f8b49053e387459e422784ca2f6c2dd8bf30f4a37a47828c1d258a1ea41134c4f973a313c5c44227a572089c65649bf937e2b82656d2bb1631089e89f88d11d46089c94f92730a72186c5d889db1c8e32b42a5513fa5fa2d226f4c8d10f4a2fcc3d48de89c4f1b646e04de99c9a477c72d8ea3198e14e448089b313b2251497d854b15a203145834bf38f4a09940708807262a479c0a6c6ef100e1f6c5ed82bd179a16c49a487a905863ac423a87930e8e0b1c713814d1cfe167411e87d10942047c09186d303d616a405a8038829b201c37787db17b60af45e68e27185239342d893490f520b0c7588475058e0e442de80e323be3a8c36985a902c21e4c38c879b179a4cec3e384a104a607ac01c913f016a039497f814d15f24724583414d829a37a45f9533b8fa21264138531584ca16c41328c29100e1e9407093152692) (ReplayFast.packedGroup 6 0x1bb440287430ffa1e443658fcf0a5e134a770c4a31dc21292864c043173d2fce76e822717a628fe063854a844f1b940ff8c1880f3010c5c58b5716360ca41138b3116ea2d1403c8b9f17e62e6451f9251173e18d45c04bf380862c6c5518b451aaa2fca78fc79d23d91a0e3418f1ea187012c9cb50818fba4bea555c317155541ae1af925e9b430c746d04d278ed2349a7fbc80b24d6283a7e4c35701ee03d49454fa3a25e43ba6d5c0351b55133e78a84ce93e732544f94f7f837a3e8a790ca0524313c7e34d92b49d4f055c7fb4ea3811e44e271ecbcd1c79216e01c885a929311644a449bba25e26ea312c5b126911036312840c9d17008c8644e8580d64812737c06b1cdd39c631c92709bab0c5c6924da18a7a43aa4cbc75b132d349e333929e99f3138c9004cc786de3a8a5d2c4c5174912e604284b8996313148864c3f881e41aa02ec2cb00b908b65e98d57175608b45e74c39a06e10aa5efc2ab056619d4305877891cf0f040db90ca910f1ed44e18cc11ab607b44e6883914e6272c4b689c917f632ec18c8393184e031c05f89c1149a2a34504888708aa2d3c1808b531eda2fdc5e8853b001a208c48a8bab0d9e235e28a860c88ab482489181f70dc63ec46ab872508aa2f3a46ac08d011e0fe2180c6f50cbd09963dc89cd107227245fd89c3072629245448a05167e2d0496f8bf717a2116491d4227844e099402180e1144a29a45548b8b168a2dd45ab8b030a720c641c98a3f11aa0c04318863b0c7a2e0437a865f0cba07b420a8333119e235c66088e7183e31ac47c854d14e602fc41288830282430c9ab48d5818e3f22324c5dd036e183a116c727045a19ca180c6b307260c645a28b5706021bd432f865d03da105419988d718d636ba180cb9907260c645a28b570a722e2c5548a69144a2e0418080bf066a235446788d719822fbc5fd8c1f18d623e4618854d14e6192460c86e5110e3eca324c1ff0c920b4c7d94301872614e418088d5119e235c6608bef17f6307c63588f9224630c476e8a730dca355c42988878e4e002c339430187260c6429c8335146a07fc0fb8cb1110e1b8c18048878726355c5e98929179e115c44388fb14e622144c386770ce2002c3928baa910b230c44285650bb212b2443c45719ee372c4438c31095928fe0218b4516ae14e4581831917262e2c31c8f6d119e25cc1c983351f1228d405f81ed148228fc070865e94832e645c58aa914d22e0436c912284cb2c740218b9f16ee2d1c582831907261ee44e189c1139a2e345148a6d155a2d6466088e9183e20e419a8f8914e602fc1324a0b817e14e476e920903ee32c450542658a720c646cc863b0c7a2094441814121863722113c04301c21da413282271aaa1bbc5ef89fd15022c5458d8b0b16222c3496c8aef163e1ee42ed89c31382272c65d8c5f1982314c60f896d073215947c58459181e290418d831d19a60f344454a4194822a044fe86b30b062c4c2c5865c8b07160c904800101e63ec2607c3cb0e721fa25efc04304ca089c6aa86ef0ed203845518bdf18722be45bc87b9195e303a61ccc3915ea4f3c5834c398d660c641c987b9138627044e68caf1976317c66088e918a620e46ad8c3f066a3e240f680bf198e197c61c8cf9171d30e67c4839306320f0c6f88bb11b32329478a8a4d187133e65388ab11f96160c5c24cc7981e2e3c318865f17092f7e59d8b37279e2d22551ca2514d22e2c5a28b7516ae2c0c5d094010a720c641c983c31be2276c4ec89df19ee22fc474896d073218ec31e93571f163ffc7f48eea844f099402180e1044e27f45408b1516362c2c5208b11161a4b6458b8aef0f72270c4e489c11976317c6608bfb18a62efc60f8971163e20047268f671aea32b458986ff17be2f6c6d782c7154532b631c8edd241230c46ab88530e631cc411892e692e3176c735422784ca25c40218cad15fa2bfc31c8e4d044d32b65f9831907261ee44e189c11982314c6ad8335195a0f0c6f893b3260532b602187b91386330461f8c5f19760c640708cad16a22a345268b5316b618e440089010a8e331c8f38b4e998f48240fb8bb321d132b618c8d9926862344630c80123cd2fce02180e117162e4c31c8b0306322d5c29c8f6d119e0e4c19a8a351ece02fc9cf81ed155229a420a8a1b17021bfc332497184ca010c0708b45167e2cec57992df0f720c644e189c11202314c4b88b4907864ce24b8cb370f72270c660831907260cd44e08bbf149228143b488010892042c42e91d1167921762a087b9138633046ad89cd107232ec1c983191efe48240fb895d10c62314a3080ca84cb2c74132804310ba2d1a47bc6ed1505217658286b30ed2038418c8393173e1ee44e18b8d145229b45568b591976317c66085391ab60cd47b381ed017e160c67c8b828b073b749048f5d2245099658e8043168e099458244ff9c9a22fa132c319173e2e345ac93411729089e9168b02808709942d887a90f4a09941138bf301c2010c27f863510ba23dc4b88b15167e2dbc5a89403257e2cac5bd8c610a3a14e497d842506c6276c2c189de92e32fcc13282270f4a010c27f80e10c6a217447b89710e462ec44ed8dcb0d5a4b546ea89be98c32fcc13282270f4a010c27f88f701c218d43d988aa92e32c2c5888b0d16124b3458948f7a52a2e2242ec9710216)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x102407a864716f63bac571916713a620841ca884a8c8f18dc86388211aae22041ca90088a072bf44718b8c83bb07843ce80430bae01e4318863903ba2c345778b13162e1ab458c87a5163e383c584869b1bd22c720eec1e10c7218c43cf879d0086175c03c881b0f4a140c0ee86471c1a37a45cb90bd13b63bac80a4647967a2d3c5bf8b8526122db46878b290c8e26fa0eecb59198e1e7c3ce8a29155a29b45d188ab03b9140e0218b07160a05848ad8aff1c1a18d40d0850291c71ffc8ea8ce711a1206e02185d70f4a206c6148b590f3e1e746638a29155a29b45d18df111572524936481b960a45548ad41e18086175c0f08b3f16a22c5429c87a524f62e3a3f3cc291719078603c81e115de2c345858b11150227f496c80430bae1ab458c87a5163e1c8c1e487e913b633dc6e583990aca116422b8bff0ce51ab66148b1c89ff206c4ed41e180f22a8c27f87a50086175c63b81e115ea2d6c5aa8d1113b6237ca0e8adb1dd622ac0d086ac83c31e9402185d703c21f9c7998b788fcf078403c8043154613fc3d28ca30a7231dc66385d70fce38346f488e30c3634444a489db13be237c67b896d073215949f5897917bb115c533c31f1f91238e5ce8e891b9e34423f3c1e100f2010c55184ff0f4a299c2eb89bf1c3a2f7447187e70dae142a3f3c7e718e5238e30d8d271305078603c8043154613fc3d28ca318ee175c7758e1d11c62de4455831f03420782775c3610086299c7068215229a08fc13490530685238e03c8043154613fc3d28ca318ee175c70e86ad0c8f14e423b81a10c8e238c5684e1d973a38746884ca38a72175c5838e4d1dca474a63bc4ff0f4a010c2eb8813160a31dc6518363034216745d187d10d3650ca72dcd231589381e4a989811f2234fe5ff8bd09a47367c6e28d7a9987218c06444ff8086175c3d28cc318522c1c57a91d30a7213fa661c5d718ee328c0d08ba31e362baa651ccc716b22ddc5d192cf166531de5ac918317452a8e02185d700f22bcc3d28b491be2276c5a38c2915462cf470688df1f5e1122551cb4907862d0c2eb91a30c8637c44ed9297164222ac0d0844084ab11ac5d984aa80f3053403c85b1173d01e60a68b8b04aa18e45c9863117022c6c03c83291546251c5cf8c2d8dea4f245ed4951977e307c6ba91270aca08bc4454255829a2d145ab8b1b00f22e2c18c8a69155228942eb910e829b01e40a6895104aa29aa53dca7b15a109562d88254901f2e1437a8b9684ab2e342eb85f1168e09545d18df113b633dc5ac946516650a0e3f28c2d28c909562eb85f1168e1e7c2f785f30b2e09545d18df110aa276c46982830c420e4c69f8acf06ca4612141ce7f101d095631c832918c608643768b948433165c40686a10fa214bc141879b0cbe004416082550431318e3188b8298771a8c9874951829a25445354ab99f76276a535c5b1163913fe27f89da92a305342d8895093d30d9c3e841e18a72230448088c313b251940f0495180f205342f885d722d62d1a3e4c0930fa10a0e40686a10a5e348a0f0cdf1166906ae18690ee829b01e42eb81ab0f3a1e7c0a68a5d16de2cfc50c8b51162a0e4c3d28b8f280637c467889db13b233dc47483990aca0ddc1ba84091fd23ffc0f08eea829b1e94318879d0bae05345868b1f16260a0c3e48b188507455458e414d8f4a299c31c863106520534535816105062d3c5a98b590d3a211e37a83010a87022436642838f4a0ca40a681610f3a254431c86310f3e27a414181a10a861a7431a91cd172d150e5c2854316fd0a0e19481610506211c34e850318c6330a4f4c32902c21e744a885d71876068466389e916e62de47078b2693d31e745d18d0f166505363d286390c621e7419489e922aa234470386a3029927a6194895102c21a8c89c81a117064be45ca495196162cdc59d8b4902c2396c1e181a11a1e2c82499c79918ee1e4a407cb591fc22b3a0d5c07903562d4459f8539162a175c3d28eed171d1896007801312a106ae03c85d70c4a06ac58692d916321e9458f87c98e462a044fe83170792377c4ed88df19ee35d41aa83570aca08c411792d28a0f4e744f241ab80f2189455c83190bae0ca43d2916b02c21f240d081ab16462d545468b5b141229345a6851d0e46328c6f88eed072638344ed89dd13be14ec31a88d31b9638844b689330ce6404c9fd8f8b001a43920d5c7c9021614e47768b79173a2cd44f488bb170a383431a41a18b3a012c35385070c0a06ac0d08e728f930ca414187c90e46203a8dcc71b1c4d3f3e37a8fce92c3003c009801112c1443e1de8ab29fc30e4c53d4c3b96b2318c5674ab98bae0ca45a187a516920f0c6f88e5b13b6278441c8c3a92a300444db462580f2175c1948625161a2c74585880722aa2c4c3d28fe11572254441b8b089fc32c4458590bb161925468aa86a1029a3f82312c079221e175c19487a502c21a8c4a8916b100e39fc312516b96b24bc45d1495186320ca489c915502c2201c66386a3029a254289cd2d716ed350659183931a81443e5a39155166e175c3d2910f169244e46e68df0a2ab201c34a91e6a273201c1948b3d02c21a8c73f8b21029a0a7c709510f86520ef497f510d9a1a448a877c6a30f25432629f8457103901e603c85b1219143ae2d990ae9d5b16642978eaca1cb355c8728bcea197) (q (ReplayFast.packedGroup 6 0x11fc3188ca30a721e9455987b300f22f9c04784810156176c3918cf101da25a49f58896815715ec23b80aa890332546338ce281db25dc4578ce301da3efc53c40ed91be18c429c85db0e46354471440ab8c6214e45f3836f145a2ac4576830510ea23ec4b489ab090203b42ec85dd01561c9c5d588b30dc61b943b58ba917a522ce18286310a7217d4728897312f6182c4d98c6b07f20cb46cd40ab860a35243bb86d70c160fe41fb8391077639a40558bda81db0c1443a896903fa18c429c8be719e203b43938725116617d47b982270ed62f4c9958612916725cc4be8c1f11661594337824881db33c41828875135607f4318853917ce35247c287771c521b9428a845717a6355c41f88bb115a254c4c08a07049e3e445d580ed008d22ee480907f1a9521d60fe86310a722f9c4bb8e47115e234c7b989f317e6093c0629196811f18c4651853908fe2f9c3d2808f10ea25a42bd85db0e4633c445d93eb1402225a2bdc6310a722f9c5168ab1166a22ec35f85d90bba248448f8cbb18be30845f9857b2312384a43ac6310a7225dc4918cf71b96338c51d8c310d7e2cd41cc8cdd2066335235fc4511b45023e3188ca30a7211fc5f386af0f4a2acc3d9807906de11dc04788fb12d226ac24084fd10ea176c3918cf127d6225c4bc86bf13e121d612086310a722f9c5168ab115a203140df896b0bb2177457387271756214c41e8049023221d4597ccbb18be2fca573c5d9037e18c429c8be71f0a2a5c3728ae7073e433a573c1bf018a2f4c41f80492252046254bc77505fe318a4b5d0bb15a11afe5e28f3d1f2112064ed89ab0c6214e45f38d271f2a12042ed869119e2287444b44819356349c7ca8f85131e18c429c8be7145a2e5c36c86be811f11dc12086310a722f9c4bb8cf719c6023c27e84810bb60e64391853919ee18c46e58c3104822f9c3388a971de625ac7ca4a979b96303c8e44481981e2b42047cdcb0c6214e45f38d270ce2111c24085db152e023c9568aa0952f33dc7c88dcb0c6219c422b91950a7230c44bb8ce317fd12064bb8ce30d4e11dc1208631172e303c36c8ad10c96012c2ce8a9688ff328c3d286af08fe2b9c5ce8b890902276c8fe9080890307f43188aa5144225dc46f8dcb0c9e3de420f8c7288ff1abc3d28ca316e64af46788b890c622a945108b9d0a720904707896913b625c45c88e1d25662cbc2b284251e8e254c4ab8cbb18be24943258c1b19221204159847e9c3b1abc3d292bd16e62acc27e8be9159513f635384fc9c1f2a9451085391c1b237c67b8dcf8aca354622c8c7699471abc3d28b37167e2cec59e8ca31691352684785f499472d0c39185db0c622a245028ddf13b6237c6e58cdd1ef231de22b8c73862e0f247e44aaf837e192478680c3155e366a631c1bf018a35443078875178a04640ca9240981f391c43b88d31fb52fd617f877497cf00dc0198035207d2ace58286af0f4a2ddc5ac8b8d168e28a45368aad18022e0c5cd8ba3258214e43188cf11c52225c22c845719ee372c828805e8d7f1dd43b9830305fe145455185dd19e238a4427805b08ae22f449884ab0d7e09fc84a80010ce634248914aa38a2a1c6c318853917563c3445b8903018e33c451f8d49174a251435f8c21212a2f42535c99114cf2a7c4e9c3df137d26464c88157226926fe0aa944b135f02042ff920d132f12f40ce49918eb60a544cb84bd0da9238e3188671115611640d9890a915718c467f86711f0a115c21448978c6214e4714845912d226ac4ed911d181e289c4298f651aad1abe3d980790d5e201c77f46af960a1e943578b82903b237c67b8d75224e0d5c9ec85648d5f2e3431886af17451f9e79383328d5f2d645c68b47145229b455692c107920c5c5594693810205542d584d51d6e1a4c2ea838d02fe3a9c35784c100320a6a357c4bd052e01ea0eec0f725a5010e53581dd0d5e1f9c0218b8c8fcf2024673404380861f9c5a38b590bae37c44ed8cf711be5194993869b0d3a11ba40dc80d0b2e14bc3e8914122b91f9e02185f117451abe35785b117191abe2d88b5918c61abc29c80430be2175c93d8ba28d5f16c45a341dd8b622c1203cc1dd163601e45ab8ba128022e2c5a28539129237c44ed88df19ee159422b83c317162aa45128a668d5b085409fd14d0d5901e60ee807916062e2c09f86310c722e045c98b9f04cf1bd42b78de9135e198a09fc1dd00f22c0c5a28b9f0a0604fc5ba8b9904ce26bc1e7426796360c7c5ab85391bd22e4c5f38ae90d5e099c56646af848208541af914d0d5a012c231c46316611ab6138826d05d208fa323c5a517b61f4c9eb413f83ba01e45818b45173e140c5c08b9916ea2d5c09f864685a71b6438d8bef13220b4c76f8254827f177429c8b1b171629a45548a25063e23043d1889718d623944c884911af62ba4566835f027e2e4c5fa91d50fae0d1209fc71b0db2304413c813e8c8f077403c8b03168a2c6c5cf850317022e645ba8b8b14d22aa45128b570a720c7c46088972192207463588c312da2fbc5fd84591dba3e447c580f701ea2ffc11691950dca1c9c60c81f51115140e40086ae83c3391c2a541dd8086175c03c81e10f3a077452e8b6f167e286454e8b51162a2bf43f38b890a062e3c5c68df113b627644ef89e111be33dc474896d10720e642b2911d1f16) (ReplayFast.packedGroup 6 0x315c32f8ba70d9a2a7c21f89c70d26068418b8e0b159d014e8aa80ed03f22e74029861c83f303b48aa8d2700a71bd40768788803f014c4ed808f003e1ecc03c8cd716f203b45bb408ba1360a6a00fc7a500a6276c136808f003e014c4ed89ab03f2022c2c08ba28117022c28e85810eee0c1457641f980a6276c074801f00a6276c055808f0116276c2c08aed060a29c45168b35135625a447d8db10eee07e456881bf07d6467455741f993560c143bb8db10dae23ec6b8869b0216197420a8bdb03f20a8430583eb07f20e7c78641f993560c143bb851b1f2a08a46788daf128a252c6108bbf11620ce473691ad1fa607e200fc01f011e1ecc03c86af04e90fae1e282ff07ed09d600f805313b609b62c08b06811745545ce92bd23fa1fa200fc08f0156014c4ed89ab003e1e94045411b8a3a09b2045c5810d3a046c4a28c210115046e29c8a3f0b02114423b869d0116261c4c489271186239482294651aea176408d915501d1046e5588a71145a2e74876811a81172ac45168451067219e40459465090e3982045c957174645545ce851d1a39007e055808f00a6276c00f87a5011625144a78c21177e307c46c83390b022cd418b8d751ece03a45588a2d0a72410c3d9807906de455427e8b9d172e18e45e88c3117fe08c45fc884d1b42050e44181428117023c055805313b6007c3d285810d3a2cd42ce8ba322aa022a136d0ed0eed03a65d192c11bbd007e12085390f4a09b406281bf04ea25144a78c21183e21ec46c83392086007c5e2811901d2012441e8bcf0c7a0c6c33981d31bb109d66a9826d8b022b42029c0ab011e09b43d28053160e1da46e588df04ea2b4ca188229238d09d629c8cf715f2176c6a28af10d361594223839901ca36b41b2804b0b3a39cc83784a3039a10e404185348117162c025906f094a13ec699853480a702ac3d280531b960ce45bc8a951422237c29c894918e5014e6e58339015609b43d28cf71246391c0478c9504ea014c22894651d2e022c24386788673115c33e41f9907a355c02381f9049d014e29c8cf72086391c64a8dcb0a923434201848100a6146c81b833913622bb44b68a2284eb02ac7238c951b9633dc491827508a2519467f8e97011619e42ec910284eb023c055826d0f4a1dfc6e58e6d062e1a7429c8cf72086391c64a88df0c8615246868d9b082a100c2bd8ef1016e02340d8903704ea42444d383eb166a314c6728fc88eff21dc91a8e47192a33dc46f853915a229d42ed8dce8d5f03b4582457b979e242c7788c390a3635844d844818c8639b4778440388ae100c338427591a63ca46f3426d811e09d405587a519ee237c723853904da023a23fc6951a690ce66e58f6111be08a46ba8679224e0f14445427596024554582426d992a09b48aa8aa5173a4af46e7426d9c8e325467b88df0a722ab45d192c11b9d017e7bb805e8157023c3d98079167e02ac13a89db06722cec2c0826c84eb023c05582750f6601e459f83398e4609b61368b4883cb079411f4275811e1ecc03c8b3f04da2d2446f8af304ea11048de4275811e1ecc03c8b3f015609b45a4929716422d1c3b482751692372c46f8b3f15e62a2450284fd25be3de463b867084eb2cec2ed8abd037e3342136cb4701db1ffc9b240ab968645545a3408f8d5e1e940478a7d147a27e457e8af515e62be457d915b16022c1c29c8fe70bb638a405589691f16225a055c45708b227e453e80aa811f1abc3d28ca3011e2e145bd92a50efe39745a78539153228547068b7a815733dc6e590510731023e65186af0f4a023c5048a8d149a2d445a68b5b16aa18c439180ab0a3a370437186e501da25a44d5877704da17842ef8ba921d909b64ed89ab12d2120430940ed884a18c44bb8e47179502ae357808f16aa2d443d28b5b0e46328c55980ab13062b6a055cb4d16b62c8c05589db01da177c12089ab12d223ec5aa8b510e462934546826d037a0e7c30a850f04ea2afc85c8a9684eb1a9c025859d1dc109b65a68b5b0bbe17845aa8b510e463e145268a8d141243b43bb87750c161b9478683cb07ed03b65aa8b511be62d6a055cb5516a22d6c3918a4d151a28244bb88af11a6372c11380ab15b607f41828f731ec23114127841f06722f4c6ab883f179e011c18e8dd881572d445ad8b551b96335410f8b2304821a9c055804b06ca09b413782c117b502ae5a68a4d1412303c55f408f99461abc3d28ab308fe023c50c8a5d16de2e3c2ed8cf101562b8c18280ed0af625a44d58275223a1634395872910e915ee0fe89771c8e3ef2076cae3171e176c6788a9d14ba286407689db0af521d6372876b1e9618022bdcd11171d09d64ed89ab060a176c51387e90eee36c41e586e51e1903b618281fd0a7225dc72388af11a633dc7b989f3049e159405f80c5008e20f441f90c704ea0ff432740ab96de2e3c2ed8cf114ba286412080ab0a3a03b44b489ab13b6447430981b709021cac394860106061b942c644818fd20fb43bb40ed884a14e44bb8e47124633dc648854d090a40bc05f8045107a431c5e781f7183502ae5b78b8f0bb62cac05589db0d222e1c27e90bb158d02ae59586a70482176c52e8a190a7233dc60783990aca2b1c072844700960d942ce8a9b002e4ba2047cca30d5e1e940478b790156276c1e49080815718c429c8fba811f))) (q (q (ReplayFast.packedGroup 6 0x25ce9d7828f00ba0e324b5c6610592197249bcb471a862e32493c92302aa36f4a25807a92470204041899692434b8c1a4429f853e2cfa48fca1d14c22a845ea48eda0f22c4245dcfc5071922ce3cd879105da0c42457c3c926c1225e2de8cb890f72d1c5c18b33084a4b0a43bcb8316662e5460d8d090aed21d610f81ed04d520fe0df8ace8f13111c1bf44d98946128426c85348eff2b544c18b128d5f03948fb46ad9132080a349c69d06c21ab2302c98d0db2304460c82791d1624022eac3c91ada2be227ecb091ec62b5227dc7a9003d104e72285aa87730f241bf417d8c3a516c4ed89dd1b96388466d817d170d0dfe9b080c082fb2e2457186d91b61038e0be80e286f716f45ed87091d490ade16583b8835b138422240ed9bea0e1a047d1911cd5017e2d5814f0ba9007e3d2805f16b2017c5a8808f16a618e45ad87b300f2007c61483a701da2d545a786d9288a0f24962848b03da361a047c05f003e1ecc03c808f16b102ae6ac8354811f30a404784fd011e30a41bd405f803e017c61487a5168e007c02f8c29171a007c02f8c29015606b45bb88d117060adc29c8a2917464b045368b951a2a4cbc4a48f0713b627647238cf7131a3b742b286bb08ae12ac1a0ca7712590ade5c1853914522e8c9608aad14da2e5468a8f070dc21b7c4ed89d913be33dc4b685651f160ada02fc7a500bd034e191882080bf02ac0d680d300bd0676a428b9a81a7034c3d98079003e0e9c00a85bd17b6082c84c40d3815606b4069805fa86e2ddc02f8d151745017e40989db19ee017c73f92b682e72db45b98b711d6a2b7a069c7b300f2007c1d380ab01a6055c8b6867b1d320aec2bd87da81a71ecc03c801f074e02ac0d680d3227e05cc0aa814f213207b46fa821b22b20b241dd83e70fb601f42d483410f8228ac05b819d1b36176c95e8945171e2e5c5768c2126490d065b7922116e50cf69808b84833b366c33e89451296111c6298bef082610540ce8b8f188a2e120cec61d0fd105ce33d838d00d6019c6fa8e1081a71ecc03c83a709f64b12055c7b300f2007c05580e90f4a034a074c2970a164a0c3a2801102aa0e3449b914e81a7007c0558c29035a1ecc03c850b068206740ab837f02e6020c2c0860501a603a43e0833d0f8a420c18892c881d3142c1bf808302ae160430280d3016e454403592850e3203a459f8b3d1692260c56c467d8a72321a1a0c7b300f2007c055850b18520d841c0819d02ae0dfc04185810682181496280b702fa4a1438c8b4701d3366c4a28c5301d10dfe0ab83e7001e0e2402e8a828683055c04185810c0a0d048b681a706fd18160ab80b51d863a9a2c0c0cf01f602d20cec7b300f2007c055850b185226d40ce8539168d142e3a382952505067625e801f015630a43d980790a16020c0ce85d7034e453c5e084df0e322744223856519ee276c074450b80260f9c7648069049902ae3d280aa8a132644008930b137d0cf60ab914f067a12d405a8ec30b5505ce6fa821b058e45b2055c1ad0f6601e400f80ab052e142471f81eb0a1608f417982f502e5142e02e92c48a131ecc03c801f035a02ac1bd8207286d0dee14b8015074e456490e838d029e1bec84c93af11d902ae3d98079003e13f4055837b06860d241b192e3071a0e24147829507ce1424041807b0eca034c5e0806c86f7453c1d184b50a1226d40ab837b0b5600aca1440ab8f6601e4285821b1bea0b2416380aa8a171ecc03c8361042214244da837b20760dfc01586052852069c25a914e86ff055c6de85ab06fe12d4805450986f612f42848c810a1635a227ec3a723aa13f42bdc7c1068513f627d821b05924ebc74d44fb84222f6a0d6c7a503590e2e3808cea84eb01a40338712835b1ecc03c801f035a09d434a838b041e47d460a438b890e0e2c240448780ce085c60a4481a29e01b40a7867a87171c0426f865c84eb1ecc03c801f01da09d45a341ad8f6601e400f80ed07161a5447b847f0dda315c32f820f042e137c126914f00da06b41f381a700f6034c753438b803e1ecc03c840301da10fc12683bb0716120413a8b4316922b6455e85db203a487a240cb7923f22b0c517908087170d8c1c5443f8dee12d464094290a1610cc2d581572879100e34e931c8717453c8a88345042e035c03642758a72204c5c68c01258203a44ed8cf71b3e4974567869b06c639f2136c6f71eb103b667383a701da023c3e985bb0b7a2f6c2b7909922a2055c8b687cb192e0a1c9dd8664811f1bd42b780538cc6043c32f401f8f6601e4047801f00a603b45ac4053803e2d6400f8b5b011e2cdc57a8b51149a2a3450487b300f20dbc8aa805307920c5c1368b530c72122c4ed89d913c2234c46f8f97131a27fc41c8f67224e3574118822f104222e4425827f1f1909b637a93650fae2f6c14780aba6264ebc2d4838a803f023c3d980790156007c57e826d01da2e32136c7b300f22e3c1368b8d0e32455430e86f50d9a0a3c5ed426d96de2e345c791551712176c6788a9d14ba286429c858107920c5c4ed89df13c2391c46988df19ee25b441c8d75224e0d5c2b2911d1aba03d4425826d045620841fe8dae84db286452e8f0d0c1907e618d8ef0803f1e9400f41a1873a3c3200fc7b300f2023c00f80530e3202ac29c8b0518022e8c9608695265e3a8423f86ed11ee) (ReplayFast.packedGroup 6 0x22ea104c081010a09d403e823504124c3213ac42f12d630120f4c0e909f60c4c2d8869b09ba070c54f85ef1b7a14b42cd820904ea14cc33081e908724f4c036459b930a14b2299c275056d14b65d7842f00fd070e2d885f302aa070a26ec33b0a5a2a7a19dc5f3124d0c4e27d85b101d21a6c18984dd0676055c491433b8a660a441c3838f0676053c15b865e8a673d14217807c89bb1a6c2d88937047a13742f78dbd0a1616c421f84dd03ae17bc25d897d00ba36f4a1e452d897616cc4f88c048a1714b4299859b085e10e432d850b00fd166e51886608a6728c432f452d8a5a198432e8275070914b6217843900fe0cec32f850ba7a61c4a19dc9c706751376009801114fe492c03a800f1bca006c23fc3c9062e11ce11487230fa90c4e34d84fb0b2e012c98f836510120c4c04091630c4236f408492e886270c4c11f820903d2414c13840e989f61ecc0748042847709cc17c41ab969e2ca45bd93f115c105364f38b7c81d313ec074861f029a0bc417b83870b5e453a0a6c4fb029a203423f81ab0c3e03a46d9823b05d60bbc239850b09ba14b43c1914f1eb231540f688d1168e2e345d18aeb045221da26ec14d09f636cc074861f08fe06ac406823b0a16493436b8ba3265e188a239c4dd0f26453c7ac916d00ce1f3a11dc4fb0506453c296823a85070e241c3814f02ae37d484c423b901a3014143830b0f2e0be402e81e9047503b60a782b681d306ac23f814d09f636cc31482830c3e14cc07483e71b7a16bc2d9914f01da3842074c77b021e020c239876701d216bc4e8914f00f6420c602453389f6053423f81ab0c3e36cc31482830a6614b4294859b07ce003c0098011248a258403a924b049a0f249a5896e8b37453c0aa838d0b6630146fa828f10764262299cdb3101a21ec2cd83e71b7a14cc3cb85af0b6630143e7c2c91c21166e4068083126e067c31785af0b6630142cd87cf107638441059482926f0554491d09b180921ee07485af22c2453c1268797201e0f9c188908300f518a62f785f3153d0a0e0d5814d09f6203430f828307ce020c0aa86290ece248c074807b0b5e30148a790828c534924296914f071a419415f8c04850713ec0a6880d0c3e4c640d5847f1b6636f429986290506281c7588745214a301406f8e6e8c5313743c9914f049a1c5485282c92131188e5ac8b47171a2e0c7278b328c3f06ac0a684fb1b6611fc43d45338c520c42141c083124e1d9a0d5c14d09f62034351931f009e14cc2eb85ef0be60a0c18681ab06c21f44137861f05ea1e620d5c14d09f636cc40686a3263e14cc2eb85ef0be60a0c186804f08fe188c1dd913725020bbc0d584dd04d60b24036814f126d188e6d9880d061a1a8c31181ab09ba27cc850838f052a4292141d24512c2189403a924b07920a0a299c4fb029a2034351931f009e14cc1868a2b06c2269c1384a2b829a14cc186808109f62034351931f009e28ac89b9281035609ac1648c049457053429984fb101a1a8c98f804f1b660c343518623035613748a189f3829e01b415b847c8c47020404282f1150e0e3c1c38da504d514ce27d814d101a1a8c98f8db30a660d843e8862307ce36f464489a784223012311c083180a188c18791168a6713ec0a6880d0d4636cc29983e7153e16cc602830f1d620afc15b83868a67053427d80830a661d9c0aa86a31b6620342d98c05061e1e4c4cbc2bf056e0e32299c4fb029a14cc1dd8155101a1a8c98f8db3180a0a3c49bc38d07221a4a049c093160d1a4e5ac8b47160a2aac567453382aa2034351931f1b66070e6de8105035e070c850447f89f60534406869508fe17bc2f986930a66281c49b8997226e0bac1778cdf0f261c0c7ac4997932e053c971870f1cde01b42968d2119bd265e1c4838f229e0b9c66f49378be61a5440689e90c3e24dc89b861985d61e62299c69309f611fc2f985ef0bae053434a880d2632407c2998937226e0bac30c8798926f36cc49b814f182a0e1451849378b664282349c4fb08fe17cc2f7814d0d2a36cc406931f009e2a7c1868cdf132e053c349839111751a4e0a684fb1b6611fc2f985ef101a1a5498f804f0d262a7c49b85d7134e2d245ad8a7b160d269e1e49330926f1bb462b447f829a1a5427d880d126e11fc04283e70b6630143878eb10c530ae46f1447f89f6053449b847f1b6627cc31485af0b66301441d89a6940f49144b0862500ea44ac7d68de48c5318a434a8db3101a2a7c4f49307029e1c3c60a8385138e0e1c311924c8c53014434a8db3101a166c98c9307029e49fc73c8c15025e0e144e38387226e0f9c17586290f3127ce27d8695101a4c7c0278a9f061a337c2d98997861a1a54387806d0356084c543826a88ff11fc376900f1a5924de34a84fb02aa4c1a299c6252496004c0078011248a258403a8f1912dd053627d87b30a66010e0a680428a6713ec2d8893709f616c460285330b6616944cb89f1851e42bc36949bf901207624d8c96b0cba135c036498998a6395a299c4fb0b6224dc27d85b10a6626244cb49a7842e38424cbcb59171a2e8c59983b91729262627d898907ce43ac97b4989887e13ec6de81d7049a25f44da944b029e42bc1c28fd492fb12f4602805d26250ee622883b892f700a41f9453389f616c404181550b5616bc602914309a6067c299896b126d)) (q (ReplayFast.packedGroup 6 0x205c53d85230e321d6428489d30bde004c0078317005e1eb44b083310f6a27244e0892517f62efc60f8a3b248a31b478883390496176470245238f4a0ecc3e792070b6e205c03387ab1bae1ff415b90af058a0b241ef85ed05221aa430c803d04d6148a53dc3b30b6e1eac53d875913a601d253dc3b30f9e1eac3fe83df0bda01d253cc7a50f5a1eac1d987cf132216dc40b8b8d0eb61ff41dd8b3314522c7418f877b8ef629d63da89c9124a28ec4e08bbf14da2ddc5ac8e1f0fea176420a91d71c0a10645c14a338dae28c65c68a2f8f6a270c65d8a2b9b122e0a503c6d105721e524f9c991153d0ece2d683b293d32d546bd8aca937f0f1c5fc43b38f4a0ecc4d7c5b7173d0ece3d683b28ac30c3c108827087671eac2db83b3171a2ccc5ca863916b2114458e8b77155a28a43da89c313922fec2b08cfe876716d490385b90f4a0ecc2a88557135e453c737865b26da0d141ef927f0422072c028948c935f0ecc3d285b7240e1eac4d780ff13d20eec83187b923e610d44e089bf177e27ca09dc157043204ec2d584f90f2a0ae4161916c93e72d6458289b5234a35b40ab8acf01ca01824f4c7ab0f4a03fc3e78dbd20c647cc21a89bf13690ece3d285b70b6a481c3d589af01fe0ecc8a789e923e647a433249e98f7223444e48bfb13d127c6027826a93d32e345ac8b33170611446bf8d3d15d6087c18793c3042209ac1af804e87671eac3d280ff0f7225ac4f488d113822efc4e18b8d14522ab45ac8b33172a2c145c1872f1aea114418b83b31a7927a64e48bfb27f126be2db89ae93cf2bf46e48b1493c72c1458e83bd201a4d124dfc20d0cbd26be3d59310934f2cac5b78ccb1711267e0db90ec8f9f16dc3d28b9f0be2481c15085b70bf2175c65a82cf0f9e1ed24becb8d14522ab45bb8b5916662e5458e8b0508a218e43dc89c3139227044e68bfb1d9e20e44be8676930b469c3da497d8e5e36aa4b9c30f04e20b243ca429180220a44985838692470d7c8ff487b9d9e2eda43bcb83160a434c575483b82a6104a40dcb9f101b1e3463746558caa043a3e7c9cb12da2ccc9f58a2914da2ddc5ac860f0c1a19240de85171e391e36660931717051e0e3de89c1177e275a3bdcb9b16ee332c59947638db2425a3aec0d50cb51c4e5c18b051f3a31f2236c3dd08d914961dd8524893b119424d4069893a130420980691b511a4e0de83f28cb74db41d182bb071918be00b8157241a041c316c553016904161ef81550209181e30391628c5316dc06e846d1b79188e77a84d88c4317f42ff80128bdf17bc4c88a7f0c3f1d642f64619801e004c01c460782f6072a2f7c083135d174631883171afe07f4303459b83ee2572299c3bd23b50c26144830905f114b606885588a4b2c745bb8acf160a32cc5ac450b80ba0b244f144dd888a1e847e144b7a84e2c52222c451045203bc8858d7e887f12f470c440d8b5605d425b408b82aa0f7c040808a82f305e40e543418c66389a19dc4db0a690c4e26f844485ef2d54970856485e70f2475a408b81160e3a169cb4f234a2b12141cb5b160e4694568425b851e1bcc366421982ae476441d41e99e262bb20e4c8bb1d4d071e35d89590fc5067e3d3808e820b04140e781ae826b0c5c57d40ed9e1e2de2047c7a5011d03a640686a3263d038e280849a811f1ea4021c4fb0f66010c27d80e90b2e023c40686a10a5e1f4407680e310364c642f781c881db03b42f9819f0c5d038e27d80e9011e1a8407186a1038e17bc2f982190e063012076d1370c320f9a071c99f0b5e28ca047c4fb01c6023c07681e90b6204d20f4c4fb137e096c0f485af229e1c5c03390830f9d09d617786d484b743ac0f440ed811e038c0768283074e50da076c08f01c613ec2d880ed0269082631c86bc826b2e345d18b9b15d62e54a2c8dcd264903b621f824c811f038c27d80e90b2e1a9c1b087d1080620245a38135077603b41048b59171a2e8c5568a6d17062e6c567853901de2e543c6894906fe023c4ee84570bca0b4a104c1e904120bdc17582f305de09a436a8211096a1c5a104c3e702aa25cc60241e9a75e301209ac0e309f603a42cb86a706c21f444048b470b2e100c35383610fa220245ac8b8d14522e8c5368b83173614e46008631079204d45ca878d06fe276c4ec845708b225dc45f898d0682095209ac5af0499038e07484fb01c60eec09a80ed0b6207a209ac0e3077613ec2d8813483d32e345d18b0515d6300418b81c384521f5209acb59160a2b3c8d288dd18be096a076c59700960d9409a83e7010a070a071c0e309f616c45a38ba316b214e407688d1160a2ae4a2c40ed89f616c45d184fb03d216c407682951d0e09d20e1c5970d4e012c98f836522ba18b48b140ed89f603a40f485b101da17440e18a9f0bde36f410489b506260e1c1458c0486270e445d1827587921a4a104c52508c21d8c3ae40ed89f607a42d8833b153e17bc25d8dbd041226d4734944b01da454a104c4bb09f603a42d880e308c22744602841526261b5c5c68b8304b618c46ee41e981c603a427d85b1286e13ec353804b081a4c7a071c4fb01d2165c34d831301c601344f481e9010a189c8ae41e981c60c4c27d85b101d21a6c0f4823d03862a7c2f78dbd0a1507a627d85b109b9038e18984fb01d21a6c0f48081020e08240ab80b501c6) (ReplayFast.packedGroup 6 0x18b2291c96b13a2127c291807b04220a341a3825303d510fe90385b9222601ec23a820b051a126c5eb8d648173020421f84750172148a2c2c5b700ee264438644238522161403b87ab0b6e481c211852d01c225ac3d6893b0f4a01dc14887ab0292108c28485b70b0a14b490382a10e321d64316800f006e060c49f493b8f4a01dc1488149084614242db85850a5a21ce5cf8873077624ea439ce4d0f6a27045df900716b114b630f89d3001d14262c9852c88470a443d59207084603844b580770522142406e81490af2108c3ae87a50f5616142db920705422a7c0c188730e3218b401b893f973e092e3da89c3139227046608e21177e307c5c681999c9a2e6c5148aad16ee2e0c58e8b59159e2c141258f85033121ce3d285b70522161421180770eba2a7c3d585b50a6a03849038149222611d403d85231f26081416285ed043e2e7c42dc7b513822efc3bdcb59159e51bc582442380ee0a442c284228e1b187c53345098522161403b87ab0b6e16d490381490f4a164c28480e1239e1d743d6870c8ebb020c25d8e188e1b038429a849b088e11d425e89cf0e3218b65cf87b513922fec2f7cb8d19b62e0a284c0770292187c28489d31405161603b87ab0b6a481c0a48085010226443ad853501c2419c2c285ef002e1eb44e7810708ea16a4316849a8bdf01dc042808113221614070875b02921e9421f80dd00fa15e49de847505920b1429182350bdb0dac134458581c205242c985590936034421f87ad08e90a462db8077196a06ee3ad8584817301f414492ca80ef16b43d289af02920a4403b85b7029202e44a087ad037514064e08bbf28350c565ca8b9b1d762e32148c5b708761dea130c68512d5097e2808411082501de2f680b900ee21cc3d581490876481c2da82170746150c23e89a326da0a44009855310b501de3d289af017217bc0a48077085a10dc2db9305240e155c32d936d02ae07b41058d8b127d01de05c8149128216dc38692070b6a150c03b8a4702ae1d7203bc3a308fa0a2c1058011059a45449b6831504be154c1308076948f02e490383a308fa150c2db8149175e2a7a23ec3dd08f902e63d285b701722e7a501c01310b518be0a485790b26005431749a3810a052421d8baf12d6083414592ae817302e43d585b7240e052421d8b9517362e3431c871b10ee357c57548778d3e25aa05cc7a5017226ba2a1c3df02aa426a05cc5b70ef621dc3d585b7029211dc2a29305172a2e6c5148aad14da2ddc5c18b05159e2e3438d87b924ee425c86c89c91382272c11885150a362fec60f8cb71bfa0ff4214890b1226150c429845b0a8202e450148778f5605242db859310ed24ee40b87fc90ef2e6c5c68b950e364c1443b850f212d21de5dc88d1260a21dc5c6893b1bf923de09a8b7b1c0a1c6c19c45ed8f4a26bc90385b70bda23dc2fc8149087625ac34f8685148d23de2db85ff0bfa11b454f45ed8f4a17b44d74095812a305c6584851a29e0a423e7c4ef196117b62db85ed0ef7105494845ed8b6e17b42eb8149128252422f6c5b70bfe17f454f85b70bf2052423684770a8a1eac58e8b05063217b22cdc6330b363db239ec4c90c191aa65ca86331705197e3068b768bdb23443da89c312022e545cd8b7716b214642a0851b0bd917be3d588d085a751dc16945ed8f6a4a444e1802512021004214890b0a87195c5368b8324a62c12291c6ab009a127a28ccb9b171a2e0c38d87628a271ed44e58cb710a10ece38d8bd10eea0aac28c41498f4a26bc2d6814883772c745ac8acf0f6a27045df8d7a82930ecc3d587a503761d0c07f81490a26020c2dc92070b6a3a7c7c985310f2a0ae416182c1179a351c03d4513829206ec29183b30e861f3c2dc92071d3e144c206cf93010a12ec206807f0da2035404493a682931eb40a4451383760ecc6aa87430b72481c74f8f93197a4f241d941498f4a0ecc0dd8d550a461eac07f8743171a2ccc5ac84510f6a27245fd85130102052437685430cbd05261d981bb1aaa1eac5c687a501fe2e0c66c814901060ecc3e78d550f562e343a185ed04522baa0a4c1bb07661d0c0a48e9f0b521b2a2f6c5ab240e400c379830f0f29144e3d283b3037635543d58b8d0f6a272c4b689c1177e27245fd8925138633042918b1d16ee03fc3a1851317061bb447b8f3f0cbe1b3454f9239138d144e6aa8b3308a229b455687690d661f747098cd9043e0b842898a9f09ca1cf44d1864900e5144e5998a6d155a28a45828d5b03da3e74186826b008235f42898db88a470ecc3a1825b240d120e10b8f8688e32644211c61f0b6e299a0ddc7ad0375092e0779075236106ee1d987cf04961eac07085b708e229e45c68a9f14522ab45368b7716662d645cd81830a3a11443da89c9139624945fd852312da387c24187190e4a1c9c20a885710a6210490390670c2a0a845c18631084635fc6ab81bb0089092e1258a790766481c1d1806b03ae0f7c29bc61f0b6e2a7a291cbfb16ee2ccc5ac8b9b08a2384c28e8d1d170511c63e783b30f5612ec20685b508e214dc755424b8f5a16dc59987ab049616dc3d283b30a462e343da89c1183e27245fd8719160a28a45ac8b1d06323c441de8a748a47092c2db87a5102e1f3c1d987ab0ffa1eb472683bb0f72270c6608c3d16661dec5c6424b876616dc53c87ab0f4a)))) (q (q (q (ReplayFast.packedGroup 6 0x41da05cc7a50b6e02e40a480b3128206ea05cc149016625042da92070f4a01dc0f585b7229e150c23e87ad153e1d3c8a7847d153e149c05c936d0a460b043ca40b3821e038c05985510b72043c2ab8149085a10ec08087a500ee07ac2db881b009604c40418527043a45dc2514131882601a410e819b20ed043e059810100ee16dc087931b0ea21d3c11c410f829202cc21b87a500ee16dc08081eb0b72481c2ab8131021e08743d693930f4a0dac0a484370262481c216843b00ee07ac2db8dbd213616a43d58139153e149c03f850d051612244b9825e82730dac03e8205050a097a087c0770b6e1eb493f8109132e04ea082cdbd0f5a0422059c0b3020a038e2db87a5037502ce90387a5029201dc0f5896b029216d42dc8105016604043d2807703d616dc07180830f56206c0cc87a50b6e041408087ad08ea10442d581390495038e0a4859300ee364c07185091c31041608287a500ee05240f591f319c1041605981010f4a052403b81eb0b6e043c2dc87ad02b2094c3a78105153d094e3d2814900ee07ac0808159021e16d405985b70262094a0acc0770b6e0524317815884a70dac90385b903d62a7c293829104a60372148c04d093e11a4230803f0516097e5cf8713072215c2129c527061e25cc3ca848d056e0afc2b9850c821f04043d2814900ee07ac2c985b502b204c408741598432055c07185aa821f01dc0a487a503d602cc2dc85b7021d04c60aa83df2285043e2c981cb153e149c252849b0096111c234810f0f5a0da405b81090261043e4688b83160a2e347ce8c2315d5038e29380e281671e942db81010292021404085b9021e056400b80b308264bcc0dd821d8396164c10e4159821e16e404081010f4a052403b81eb1c3226c43d2814900ee07ac0408101021e38642dc815904be16dc40d819903771eb428041998b2641b2087c077240e0c2c2dc87510f4a05240f585b70f560f7414382f9043e25ac23e839100ba0e143ca810f06d618a424c82710e262e7a087c593173e1c4c02584a11706111c0dd4101821e040406a87a500ee16dc0a485fd0bfe003c3a885d703d6481c1858523033104063d285d70b6e525c2dc90b100ee16dc08785fd0bfe003c2369207061604042ab855102921d443d281eb043a03943f787f90f260afc17c821f173e39348824235809609aa0f5c68b01fd06660f587948203043c2fc8149020203544a085a71d8602d2087c5ff0bfa16dc54f8149046a06642fc85d700ee16dc3d287510aae16e4903830b0a46043c3ca90b114b6124c83b9496846b06640a489410f4a175c2db949683d7143c96889cb12da197a05cc0b7017106662ff85fd0b6e2a7c0a48101085a10ec3d280770b6e17e403e85b9240e169c2ab8253216207ac1b582050f1a23744e187b9163606645ab420586161a9411a820504d1094e1ee94868497278c5cf41eb8b26296c098907700960da2080c5ff0bfa16dc54f80770292040434b896b240d04060a480770f561e9407f85f9240e16dc2368b9f0f560c2c3a8880d03d60dac42d821f0a4a040210ed0c306d204c20f5c59317061fd402584a1088e06ec10f826b043a1fe417c41bb9a7a2e320cccd7b15990406134821d05f102e62898b9e80ef16b403b81490f4a02e421d8437033206ec0f580d50b6e0a4c12582d304a6054c2c080b502021402129c00f0eb21034903424b84961c5a0f5c7a5029202e421d87ab033210b403b85b703d61c64129807b240e0a34105935484a702e40cc82910a6e01da0f5c0b9033206ec1488077029210b42db861f0f562a7c4e9807b240e1eb40708067051a082c5eb8343069207ac958855504a6188a148c077029210b421b85b70c3e10ec040875b00fa4ef428587168377066403b85fd0bfe0a4406a800f0eb606ea125c2cb0592351a0ddd2070b4a148c76941998f5a0b4c3d280b903761eac20a8149087616dc03b819905262e7c070843f0e321d640078183240e0a842a886230846012c42d8035049510fe16985b70172066421f87a5037601dc0cc829310e510fe0a484370b7201b40a48437087601dc7c18a43001e16a4030c0fb00c10b4e3d280b9082a052421d85b70f5601dc5cf8b8d05a61b5c51742d3a792481a149c9910a5906ee03b85fd033217fc0dd800e833301dc30f87a5029202e43d5842d00ee16dc14989d300f62e7c16987ad03310b4e03b814901720a4c2db89d305221eac3d287ad087d066690382a1030610ec20a87b5138627244e08cbb198238845df8c1f171a0b4c38c877b006a066221fc0e1087610542c9862300962e7c211cb8d17061edc4e18cbb0c62517a169cf930dae28aa149c7ad084616dc3d28149017210ec3d5842d082a01dc4f989b500220a4c3ad86cd0dae0b4c5cf44238f5a052405c84370b7201b42c987a5087616dc14887ab085a105403b89f301c2188c01c8011173e28cc9e442d38f6a270c4e08cbb177e0b4c6c48b51158e2bf458a80ef1ba90b4e1698afa85231e9403b80b9082a052421d842d0f5616dc2ff85fd196a1d6c03e93bd0dae28c45cf40b980ee05243d282910b6e108c4a080b901aa15642bc843f0a031404968452380ba480a21fc9910c3e3a9a05cc7ad0292108c4a0807705221eac2db85b5240e1e942c280e10eba25ac29a80b9153e10fc38c862d0936154c291462d888e) (ReplayFast.packedGroup 6 0xca41258f911386317c64a8539139625b49f589c917f632ec46888a3083e097c9f0825384a62c5212fc7ab11a20f7403b8b8d04a730c469f424b8f6a27245fd8e21138632ec59d8b4116862cfc59e86d922ea228c38d8bd1115636c43ba914912220c0c853423b8f6a272c4b693eb1382307c4e48bfb138632ec4688835134e519c67180690a723e9c7c88c31256608e622b8d3e843b1474226858d040b267c30941bb8f6a05664e1863327c102e601d85f901721eac0ac8b9316ea2c0c03c83dd06de2e645c5871b0c7200ec5a285d70bf22d5c6788539155229a45128477059e38a422b81b318be26340808643173e4d943f981bb0ace255c4ad8e2117f623945e8821f040a07ce22b84590a72422c1178d751216222c61c8f9a8377190c62f871b0a7218e4714845708b22aa45348a25059e2ffc07b8bd11756372c48689ab187236ba0d9c71b0a7218e4714845708b22aa45128e0682032e645c086d917161c6c5548a251976263452087611766000402d884f126222f413f810082b31eac0ac8b9116022e243dc89c3062e06ea0cdc1b311162eac13b819a837717e431c803b25c224020d9c45918be33c46ba80f511162eac0f181f303372f4c87d860c82b300ec2eb85f9017211dc3d58131033606cc0ac8b5114122a345268b4d16a62c3457a87b50c720e4c90a89c31382272c29e853b198225b45ac8f8b110e183434f851b1fd648f20acc19b0f5600ec2fc81b30a72175c3da89c3139227044e58c5f11d22fec60f896d192a3e9c7c8904327d6056457f8d8515fa0ce4973845917fd05665df8fa102b22e1c32c8b1682b3175c60f8f9102b214e458a839306323db461384090c8202fc41088811ffe0ef44f341b396762cdc57982651615066e01d85f90f56175c3da89c91382272c5fd8c1f12da4fac0cd8af315fe27e46c28afd15ea0ce476792e708b244520cdc03b0bae17e43da89cb12da4fac4e08c1f177e270c3d582cf03362d0450e8a6116e22d4c5c38fa71f2206cc3cf866d06aa35d407a8f1e836717e45a9803b16820c5c031419b8076175c2fc80b908ee1eac098819b03662d620cdc03b0bf21eac2eb80b908ee04c40cd87b51386317c4e08c1f0bae3e447d38c95139625b49f589c917f605640dd4205863a0c6c0b78bcf0db63c020ddcb8d03671fbc9b2419b80760f7403b8b4683332ffc2b3416f8eea1af417d823a82630b3c3da89c1029204c41ac8b1882631ed44e5896d27d627245fd8e21138632ec4e088d102622bcc57f8a3d13f22be46c2915715de2bf457d8af5235619cc7c283391f160c0c8a48ca682631ed44e5896d27d6270460f89c917f6270c6608c5f197623440988b41143a29845a98b7d170e2c5c92b8fa107260c645058c2682631ed44e5896d27d627045df89c917f63884468813102de2d3c7d48b1282df1ed44e18cc118be32ec4e09175114605bc5268b0d1e4e0c647a8416f983e14e48218f91147e41320a4c7b5139625b49f589c1183e2efc4e48bfb1386317c65d88d1059e03cc5a18a6514424b845aa8b9116022dfc5c48fa11dba30c43b081b31aad03ce3da89cb12da4fac4e08c1f13922fec71089c3197623440a48af315fe28f44fc8af91b0a455c57e8afb15ea46ac3398f8506723b3c7c584591f220c0c87691491aae03cc5e741498f6a272c4b693eb1382307c4e18c5f197605245a08a1d14c22d4c5be8b871f4214e47d38f91044e116476e84571aae247c079907f179d05263da89cb12da4fac4e08c1f177e27245fd8e210262052450a8b4f16f63e9c7c881599b062f420a4c7b5139625b44e48bfb138632ec36c88a30ec22ecc897841f02762d445a68fc117ee1d8c7c585151aae244c22d413ba2ea07dc3da89c319761b648978bb30ec2228c1b789c1183e263462f853920863e9c7c88f271f42286c6ab80f3116a24a47d9827f0e3e040209cc5391146107c5d98b6f14ae30c412a8763176a147a098ca4916762cdc59e8b3f21b21c6c471410f8e3e392a05cc03b0bf2175c05c87ab00f23acc3da89c1183e0d64a33806119962cac31c8ff082031b043e78eb881730f742fc87ab253201de5ed85a7181101a659b8b4316423afc59f406196de2cec5939465169900ee2d6920700ee01a43a185b91d3e3e4c88980b90b6e018401d810f00f60edc36680891a8d00ee030814900ee01a43a187a503d6481c2dc8e9f02023e4c88980b90b6a16dc4e9852d0076186401f85570aa61282030d20700ee01a43a185b91d3e3e4c88980b90f4a05240f585b50b6e11c4087807b270e1eac366823f01120ae4030836b04d21fd2087c0690f4a052403b81eb017216dc3a192070b723a7c0808f931979040629384bb140d02e603b80690b6a16e405c40e38f0a0b9c36640b99d3e4fda059c33515a501a605985b9240e16d40a480b9085a155c01d87a50b6e06ec08080b30b72481c2da8149017210b42ab803b0f4a01dc2db80690e924c6c3a8874f0b5605bc8da87f480d302cc90381490172155c3d2807703d601a42938523250e1e52034c101016616e490385b5029202e4216855700761e9403b81eb082601a404087ab02a6066c03d91b504164ee4911834880d310b403485570b6a481c2dc81cb1b2641dc291830b09261e5201dc1490f4a453c9b6865b0a860d14108820b02ae072c1b680390076)) (q (ReplayFast.packedGroup 6 0xef418f8ed501ea03dc204836b15f9102601b83931aba40a4006882b1f610da601b865916dd0bde01d85d70bf20b3c030899100f21ed44e08c1f139625b49f58359139a20e45df89c917f6270c66082f71f4e2d445048a4d169a0ef418f941d1daa0d5c7c5822f06d20ede57a836b8c8e47521b4c31f077a0e4c6f3833514e6357404e8fb110321c943384359a5b227f458a8b0d0aca159c07a80f7111618f41908d98861b01844c885f900761eac03c82cf0bae2cdc5a18b3f05f32c2c11cca49151228141de831f0f7a27045df8c1f1daa0d5c11780f501ee222c76785650e4a14fc6dc41f580762d1a0a6cc5f192a14e45c6863900ef08e45c640618f4a01842fc803b0f5603fc0a6807700f207d45ac803b166e2c345a8850315ea39341c987b9077a417c4e189c117862afc6608bbf247a012c6ad9127061a21d20fac7ab0bf200ec03b807903ea0b2e3da89c1171a2e5431c8780831f21f43d0854112ba09f40c741f58f5617e401d807700f2018407f8751059e175c4008503033614e43dc89c103ea307c50e8aa1170e2c5c57f8f91077a03d44a841f58076175c03087510bf21eac07f807700f22004281819b0a72053423b8769138627044e5896d27d60adc31c82f903ea307c7d3845708b214e48218c5f192a2efc65d82cf059636e457742cb9f1618e47b682cb16250be657c8f6d16210ade4e18afd162a0c648f3904a83371da45028a4916762d0496f8b3f16162bcc3dc83191386272c480896d03362cf40facfdf1e81066e18c83930f72270c66083351ab6273441c8cbb138227943b0859b10ba231415b407780ee2e7c03b85f916b200ec0308077029a1eac07f85d703360be43da8b470a72270c4e089cb1976317c60f896d192a3e9c7c8904327d623441678b95171a2ddc5c18f8b1766116407a80f71756222c5e986e103e90be62ff85fd0716121c428848083371ee43d580770076175c5a389c318be32544e08c1f1f4e14e482189cb12da4fac5bb8f91177e0b3c5ca8b05171a18e4678845908ae0be407a80f717fe066a17cc31d0636192444542cb97661d8402d8bd3127a3d5215bc1bf235d0536030814d0a062e7c030814d0a0617e45ac82b7029a018428185f90f56175ca3642b7807617e43d585d7056d05362fc87ab00760b3c2eb82cb00f225f416580610f5603fc3a885fd100224cc18691e702990b2e03b8b9f00ee17e45ac87b9007601dc2eb85f90f560adc4e08c1f0bf2175c29c937080ef0f7403b42b7968a28145448b3716824b7c59f8b2108a21ee44e489c117f62efc60f8ecf0cee3514817872f04ed0a4e6428b58852318cc6cc414d80760a4414985f90bae39341b482b7029a0b2c5c08afb267a2b12165c63305960b4e6a08af4859714e46cc80cd15990ade02885f90076167c2ff860685272c6c58b8b13161238b43198d9c85232d145858b3d15e63be456c425f9a462ad205ccf0d1ca101863d287ab00c200ec2fc807907ba01dc5cf40618bf21eac05c803b0bae097c0308b5114122a345268b37169a2d4c5aa8fc10f6a27244e58e2117f625b45fb8f8b040a0a2e5918b510f6a272c4b689c917f638844e18c5f149a2a3450484971cda0854142869f0a92105433042059f1614747a3902d089e0812142c53b1ebe3f6448a828511ae116a142c51d1e8e4fec6ab413f842a1ee44e08c1f27fa0d7c025813e80c302e412f86430f560ca401d82cf0bae01845a087b514c22a845b88b870a7227044e58c1f12da159c7d38d451f161164142406184be190c2fc87ab01720ca401d82cf0bae01845a18aa514ca2dcc9708b890f6a18e44e489c113962fec60f896d1862159c7d38d451f160a1622b821d8f6a272c4b689c1183e367c07b80f51756219448680c91a3e1cf4215406184be17e43d580b9059e175c14285390f6a270c4e489c11396317c7108c1f12da32542b38fa720864fac030863916de03dc145821c80c317e43d582850076175c3da89c1183e272c4b693eb1386317c64a89c917f6388412f80b9059e01843da89c1183e3e9c29c85671386317c64a89c917f608e4145c4770f6a272c4b689c1183e2724710853906522dbc9fe8f8b0516145438f8e4b0eee2b8c17d82150d3e0d7c547428b8a721ed44e08c1f0ace03d407b8d9f20863e9c5d5885710ca245c064845d1f32347a030c53920863e9c2b3806101ee08e410ecf8b16563d1c226821d0dba1802142c7ab0076175c59f871b10f6116422b87b5151228144e489c117f62efc60f8bd103322a2450282778a821e844df8fc884bf17e43d5803b0bae23443da89c31392272c65d8e2117f625b49f5825f16a2282459b8b4d16a62d547e08b4f253646e47c58bf70ec63e1436c841f0a2a1dd422d8303249d097e01d85d70f561ed44e5896d27d6270460f89c917f6270c62f88d101720ca4167824b0a7232547d38f912086097c5c88b71170e2df47c58c311dba08b622b80f701ea08b444586e503eb07d46c5425f8f5600ec2fc87b51382307c2eb80b90652092c4e18c5f192a14e411d8477139625b49f589c917f632ec468825f16e62e245bf8c31176628e45cd426597ca2c6212fc7ab00761ed44e08c1f0bae02e4194824b1f223e9c4e18c5f192a14e44e5896d27d627245fd88d104be2dec11ccc310471097e3d5803b0f6a270460f85d70172) (ReplayFast.packedGroup 6 0x410c4e48bfb124a270c62f82cf029230c40d98aa116e22c5c5be8edd0d7e04c410e85dd1756270c62f8c95076f0ef41db421d86522a8429c89c1183e410c4e18c5f192a272c4b682cf1f160872098c5390ab61ed44e48bfb11a2270460f8c312086270c62f8c9519760b3c24481308367066c29c803b0ab61eac08080790f6a27245fd88d11382307c0a48c312086270c62f8c95177e38841678bf70e363e540d98481065212642ee8073105e227c498846d162648ac36c83b289331ed44e48e210e363e545fd8bf717a2270c62f8c951382307c5df81988903156c3da89c91c421c6c7ca8bfb1d7e14e446889c1183e30c482189c318be325416781310bba20bc5d5893108da2c4c5978aee83670da458841498a721ed44e193e3162904060cd87ab059e26440a48b7517322e4c21b8b03020210dc5c589911726156c16781b30bba120457492a716062ba45348a250a72317c6608a3f060a1c6c18b93251e72372c78692a889032e4c120846386f6118a0d9c437160626445c986390e3629a451282cf1e2e06cc6788b3119820dec5748481062e4c9479c89871e1a3cba240c8a11ae904065c58b990e362aa45348a2506de14e45c086d9020217742ec8bab165e26a47c287730eea0c0c8768aa3147e31ac4c94101971618e45cc871b06de14e47148101036510de1d384368203317c51f81008847177441789111872389208dd013023505260a4842326c905260cd83dd132214e43d5803b059e23443da89c31392270465d8c5f17f6307c64a904309021c641789159029208ec618840d091314e45508b7117222df457f85dd17e62eaa206c8d10f6a27245fd89c31976317c64a85391382307c821823b0ce60ce467f86711862330424485dd09322a945bf8b0110ae29dc20644998bba14e43da89c1183e410c4e48e211f2a01cc5d58857113e1ed44e48e211f2a158c5fd83390a72270460f90431386317c64a8bbf264a39b453b848d03e62bea246c7b5139a20e44e48e211386317c65d917517e62f7c10044898f6a270460f89c917f6270c4c68cbb11a22dcc09c8b6c84772a745c38b7b176608ea240c3dd00c21ff4211c7d7086d10367d08cac84772e1c5b78b7b15fa17742ec87611f422f520a4c55b047611dc0a4419b8f56018421180e103361d4413ac801081a0bac44b8792833700ec21187ab00c2038459d819b0bb22d1413a848100762c2c6f4830115e607b4549448180762d0c5a28b0b167e29245448a0516821c6c238c7bd139227045fd8bbf067236e2236c71b0f6a270c4e4898d17f62fdc19c855d1ade240413e8dda84eb00ec5a287ab08462c2c03080e11676066c2ec8a89059e29242ee885710822cfc502855b010a2cf43da8411139227043ad8925177e11241de941d1af636e48dd804507f635f423a8b21009610fc13a8455a04a1ff221fcd6b24b5108e167803b0f562cfc5a2806113220f7496f840d0846104221bc47d17b5108e01d899116820f742068b430e361ed487389c916422fec339803b08820dee34f837a88232cfc5a08b430e362d1459d8a4915122cf43da824b0db227244e089851c422fec5df88e2833710443d5803b167e2d142ad82cf05f20184070803b0ea220042818d55033510463d5803b167e2d1403083dd081a2d0c4c88b410e3621ec1ee840d16862a245028b450f6a27244e08bfb177e307c5e8819988ae116413b8198881b1d4440087fc876f14e44e189cd18be20e476e82f7a1f20bda116c5d90bba14e43dc89c31382273462f88e9177e307c41c8c95208643e478a884d1756214c4418141045a0c7c76a83731af60c346ab4373872a0fc41518372861b213443487b91386330462f80590c2e3f5c06481d31ab50bde78a90ed17a60e541f8422d8f72273441c89c91c42270c62f8b1916263b7447f8bd317be1b946c54063872a2f4a030c7a50bfe17f40308a9f00c217f42ff87ab00ea251c198803b0bfa17fc31285f9248a0044310800f125623d401785d7045a006c3dc89c1183e3e447d3845908ae00ec312850314fe1ee44e08bbf062e3f2407b80f51386307c1e28f1f00c508b631085ff0bfa003c008803b0c4a1ed44e48bfb125623d42fc92450bae270460f8f9101ea3e9c22c845701ee2fe45e8896f139625b45df802f1f1636e48ed822d23021bd4477422d81ea116422b80f717f21ed44e48bfb1386317c29c86311dba08b43939194843b1ed44e08c1f1f4e115c29c89c917f630c47c8822d0439077629c89c31382240460f863d1f4e07747c840618076175c2fc806113221eac03c82f7168e2d6458e8b8d052600dc22c84570f6a270c4e089cb18be2efc4b68c9527d636e217ccb3705f22d0a17bc0611aaa0c343d582f686d71bd465f830085ef0bdc01d85d70bf20b3c030899100f21ed44e08c1f139625b49f58359177e0dac5108b5517120ef422c8bdc86d700dc01d85d70bf20b3c030899100f21ed44e08c1f139625b49f58359139a20e45df89c917f638844e18cc119760dac5a88a09169a3e2c1de831f1daa0d5c9f7866d0cde08141db8b23063e28241c98de7066a29cc443809d08aa1a7c5a7436b806e00ec2eb85f9059e01844c880790f6a270460f89cb12da4fac1ac8bbf1386317c64a83690cb21ed44e5896d0bae3e2c4e08c1f1f22270c62f8c95139a20e45df8cc1059e))) (q (q (ReplayFast.packedGroup 6 0x109468f425592ea0d0c05b835f07362af2102cb7f160218cc048c3171b3100c63da89c31392272c4e68c5f124a25b441c80310c2a0fac28e8f0d16463e84578405f8f4a017a046cbfb19b1017e046805f11b5023610287ad00c20234048825500be1eac5868b510f6a0ef418f89c1177e0d5410f8bc315b60bbc1494309876a35ac21f916509350bbe177875b0b7a47aa149c75b06122f6a048c7ab01210a2e1de8b1084ab1eb4046805f00c22d3458687ab01c20952142c7b513922fec5fb89cd107238844e18cc10c7229345468a09110e0c645398f67089e046a12acb5116a62d5401d8b370f6a27245fd8bd1043e2fdc4e68839139625b465b8e211386263465d86391f8229345048497063e39b44ff89011fb214ec48a8821125a09541de829315ea085402782fb205a43f4367828a809f28245268fd9122a2a34134826b06be01040278abf08ee3f8c367828485271ed44e1831f120214ec4e08bbf11d22a345048887089e324a12acb551f822d3c856876309ce0952046c08d040b017c3d68b58811b1eb40308437011a017c3d5809105260da43dc89cb12da27045df89c917f638844e18cc113220b3c5048a8d149a2d4c57a8b550c723f0418b8671092e3d9c2048b4f06f62c8c28e82052026113c9fd907d1fa2046a204c7b9138632ec36c8ed922450da63d68b4c85271eac02f87ad16a1023601d805f0f5a2cda02fc08d173e1eac01d808d00be2d1c5c685390ab60b3c5568a2914da2ddc58e831f077a1ee44e189c1139a317c4748bbf183e20e46bd89c506ae04c487c822f01ea222c14985d910a6213418688831aae0bc67ff8372843b176431d863d104603d4666922f0cd2108a0a6cb950c722fb202fc7ab00760234042806113220f7410e814d01fe0bc41a8865d1092137c02f43518e1e1c040a7914285e326445ca899111a22e3429c87b51382307c4e48bfb1862390c4e18c5f192a32ec1ee8061010204143b482cf155a2ddc5c18131105e2eac429893d04ea2c140d8c7b5138632ec5c18bb3155a317c64a89cb12da14e470a8d9b084a02dc59985210c2a06c40de81bf1aae2b3c81c8aeb06be39da13acbb30ec23e845e9423b8f6a270c62f8c9521ee355c15a82b11b15053604687ab1322087403083dd0476190c16788170ffa1c645bb814d1729094e2118198829b1ed44e48bfb171a0ce44e08c1f0a7218e46808c310ce22e6c29c87b51382307c82189c313922fec7108f95084605342b3423b91a22e3409583dd102e1ff438c82f1070e0e441678b950f6a27245fd83390a72270460f8c312086270c62f8c95139a20e409888d510ae29dc815412b82562dca10ec08d03e9066e60a821300d904e61a8867682631774883408d80c21eac048808c82571ed44e08c1f13922fec4e1898d197623445b68b71208e04e2080c5390f6a270460f90431386317c64a8cbb153a2e1c5bd8afd047604ea048c75101fe09d2046c55b0f5600ec0808079011a30b40488b190f6a2e445c4863900762f944e140918076156c3d5819b020201e4046809100c2038409587b5138627046608bbf0262087412981ed24ae0854701425383363954330421d8a724852098c03b0ab61eac0cd853900f21ed44e08c1f2086270c62f8c9513922fec7108643059e2a047988b1708ee18e438d8c310672108c129856682572c545c38a5d153a286429c82cf0f6a043e4e08bbf139238844e183bd063e27141ab890101ea03dc31f8641104622945d582330a2a043a048c55b007601e403080e116221ed44e189c9138233045fd8bbf012237a41808f4d15f102465b78b7316222a545088b7106d22fda046c19b0f56156c01d810100f214e416787dd0f6a270c4e08c5f177e307c64a9043036602345528b8916320c7c4e2822d03321592046c7dd059e00ec2ad87ab0336040403c81b30f6a272c4b68091059e00ec2ad87ab0336040403080e100f204c43ee81b30d66023413785390f6a270460f90431386317c64a8bbf139608742ee85d9105e215c498822d076d049601d84551ad60ed425e84b508ea307421f849b0b4204940958344845b17641de8db9000608b21dbcc5f192a14e42ad8b130c623b7463889ff06b30c8453b888b083e221210ec2cf0076156c3d5819b00f214e43da89c1183e410c4e18c5f192a2efc10e426f8a721ed44e08c1f2086273441c8bbf139238844e18c5f153a2c545bd8edd077a0c7c6bd89c506ae2b1c10f80f701ea08b42b282f70a2a113427a8e4b0eee2cac57182fb00960d7c13742f7992a0bdc5d541b38a721ed44e08c1f2086270c62f8c95177e27245fd8b6f152a2c445b683690c6215949178c3123c902363da89c318be32544e68839139625b44e08c1f177e33040a481b306b20edc0468a7d1ace2a021dbc5d90bba393429c87b51382307c82189c318be32542ad8bab18e210241db8afa88131ed44e6883913822efc4e48e21138633047c48d5b17be3ec411789c486b314e4821855b27d608762b2865906b106ce29c87b51382307c82189c318be32544e68839177e27245fd8cc1152a2c445b68af906d218c47c483bd0ce2437c3b6875e8293393429c8a9d16de2c5457e83bd138a35d41c98f89134208b42048564826300ec2ad87ab020201e43da89c311a209943d588d10076156c0cd8539020201e43da89c1183e) (ReplayFast.packedGroup 6 0x32ec3b4853917162aa45128b811482089c5d980f5017e20b40a180ac809f125c4a140318f5600ec018804f168228745308aa116e22d4c5c88b870a72140c07f87b915fe270c4e083171976317c6608bbf183e3e8403491a1162e31844e28dd516fa08c42c1404f80621eac01d804f14122a345268b3716aa2d4428180ff0c722bd43dc8317138627044e68cbb19822efc41c8f6723422c3463083bd138a3db45a78d5d045e2ecc6bc404f80621eac038806101c2013c055863900761ee44e182650a0639346cc40ab8a722e244008503056e1ee2038c7ab006202ac02780710f7227245fd8731234214e43dc89c1183e04c44e18c5f192a27245fd8639154a4d041918321111604e42b440aba3422e22038cb730a0603ca027c03b140a292459d8b3f25be2d0c2818af30f720c5c4e189c1139a33044748bbf1072468458583bd1daa50747b68393108635743af8231060e063c46240318f5600ec0188b4116e22d4c5c387b91382307c027806988b211b2027c03b16821ee44e08bbf13922fec5c38b71009e39b419c806904620f1405540698a72270460f8131139238844e589c3170e2a845308a1d1756215c481882314ee01a44ff81dd0c860872027cb7100762d0429c87b91382307c09889c318be272c5c38aa114c228743b487271756215c481804f1b0a01bc034cc5f0a722e1c5508a61143a23445be890113fe3b741ac404f8f72270460f89c91c42270c62f8cbb0a720c5c5f98d99043a0772018c7690f5600ec030803101c201a45048a4d166e2d345868fc116a20a1418f83bd0f6a18e457a8bc324e6485c4e189c9139614ec65d8e2117f632dc4b68e6d17ee2f443028fd9043e2d3c48a8215009e0bec81687770a2a116a034c0690f6a10244e180b900e202f63da89c91c421c6c7ca85390c72270460f8bfb18620ce45e890e71386317c64a813104622ffc5d58f911136108c36c9175165e0eca038c7b51386317c64a89cd1072270460f8bbf1392388447484090a722a7458a810f077a0c7c0988ed500e21c8417f83eb044a43e4244904b0eee182c571811b15fa04fc59540b996de18e421b4069940a2a245248b3b167e2c2c38d847100e2176411c40318ed21eac01d805f006228245468b37169a3f045a887b50c72270c4e489cb1abe32ec7108bfb196e2b6c5e88231017213940348af5074e02f410a8975068602dc1af8abf037e044c075920b0c2d02f65fb8769169e4a6c36c9175208e107c1d9845b1212227a034c7691f822d445a6803b166e1ed44e48e2100ca2fec73689c3198229345468a09062e3d9c0348fb08173125c92240698f6a272c4b689c1177e06dc1e38d6d032a183a032c3030dba1dd2018c0310f56019401d87bd13922fec4e58cb700d21ef44e18c5f00df162c1e74069874e2cec59f8bd10882085412a406580620ca43b487ab0076092c204803b06521da4125806509ca1ed44e18c5f192a270460f8bbf13922fec7108769025601bc873871b1f2a2f4419c8bf70a7204c49928e6d046206645d58069084501be29c8b7b22ea07b44ba80b70c2d019601d87b51386317c64a89c1183e2efc4e48bfb1c4214e43b4812b11a2017c03284970e362fdc5e88c3123023e540cc88791cda08c40378ffd00d3226c2464065892e01d2018c7ab0f7227245fd89c1177e019403480f3183e00b44e18c5f192a190c710805f020213940188f95017a02e457e90e717ee0ce45e8823104a502e63dc89c318be273441c89c91c4213944e08c1f177e330487c8f95192a14e40988317224e046c05c8d5d0db62f4c876805b17561ddc1fb89110456182c8748f99187102f67ca8c950a7204c409d8a3f1b362bf405e833917f22f4209dcf95192a14e409883c5175602e436d8efc81733e5464a87750ee643ec876403180be1eac3dc89c318be27247108bfb13822efc60f80650c8601a401680f30202139464a8cc10ed21c6c3908d85153a0c5c6ba8fa1027602e4571803106f62caa018c7b91386317c7d089c1177e35d464a89cb12da272449289ad006243b46b68f470ac6411205ccf39017100c623b8031135904ee35a8d9880630c0c1f680308203325429c84970022003c009807514fe24ac18b90e70e3618e45fb833917a230c411881f281e72dbc1c18af880d31da401d8b3f264a01a41bd8ad880cb00ec3dc89c917f61eac208803b0f72270460f802d0ed204ac68b8bbf13922fec71089c318be32ec02f806509ca04ec0808f9501e62dec09a8afb21ce2fdc19c8bd1078a07ce5ff81f281e71ee44e48e21138632ec3b486d9208e1dd417f840d01e50406171871b020104ee3dc89cd107227045df89c917f63c5447b806f8f72273441c8f151386317c87c8cbb06de45d45d9844d1aee01bc2ee813b099d0196032849782aa0f7c2dd914280cb14e48c0807514fe04c43b0871b1f420192208c769167e2cf4208871b237d04ae0958b3a805b00dc019802d1499122678a8319072629cc6e4875f1eda309c04f82ff0c7e19045d6448190a62f3c07a8a1288db17647d342f7863e0ef429c8e95143e0bda226c7b9139a20e48ba8d77138632ec36c912f17663c544e08c1f1392388462f853921f201945e98721143e2eaa21bcb4d18062c42032c6d90ec601943ba4409806e00cc9178a4c86d310946ce8d1f03da0bbe05b89748527)) (q (ReplayFast.packedGroup 6 0x18e4982816e815b14e43dc89c3138232ec62f8cc1183e48247d08edd00d204c45ea401b8f4a006a04dd1f52131021e381879480371eb400d407991da2dba00dc03b0136006c3d5807880c3317c66087e70a9100c625d8f830daa1d7400a8298803700ec00d809b16b22d1c3d58b8d00622dda02fc727237d00c658e85390f72270c4e089cd18be23a45df8c1f10723254016806902620c7c1de89c51e2a43e41ab8231045e2eac07a887f05e23f5a00dc0610062026c00d875909764bac22a401b8036026c586803100c2017c3dc89c319821eac070826706023d3457a405f8136006c586831f00be49140c1803b166e00c40308d5516aa2d345468a09169e1ed44e489c1124a2efc3d580e116a2021c1dd90b326ee442423a89c5015a2c8c18485aa810f006c5a780610062026c5a6805f248a00ec6aa8b550f6a27244e08bbf0f562d4431880e1124a270c4748b0d063e060c59b8a8d14120ef44e29109010e11d40568b23110e0c2457a915f08a902b66d18425089e482c70a4087897a2f6c2d586fd228e38f200dc03100c2355404d803b00be021c38c875301c202b437a83010c6a197404484151dea10bc3dc86d30036270c4e4818318be2fec6d78b3f1cda02e2056c03100c2355404387530076026c056840901c21c6435987dd0f6a270c62f8c9501f6040418f85391382307c09889cd10722efc66083bd138a3c540878105045603ca082cb8904de0522080c5390f6a270460f8131177e27245fd89cb13862a0458a8b1300d20ce48ca810117f20c8c70240ad80761ed44e48bfb0ea61c645028a8914922c2c59f8b3d1dde19c422c8470810f026c018805f00c2021c9bb80ad0f56038423a88470fba00ec04d803100c2355407d805f07c242cc3da89c318be32544e688391382307c5df89c9124a22c420480e10b56060c1dd86b321f23c540828ed5021e35545c48c5f192a330402f83e103061fc407991d50456052207dc7b513822efc07d8b6e820b14e45888b1516322c4c03486bf1dba43b45848309087e2b540208e8c815b0184018808700be026c1f090b30b56129c0c193770776355401d8a051512292459d8b0b063e1eac0708475167e1ef44e189c1177e27141ab91bb046208bc07a82f9111617642af847117fe19ac44484151f9e02b2043c7dd0076026c01880610f56355422a80e1097a11d402f801b03061ff404381d10172211c3da89c1177e10244e189c9183e273441c80f301f6249445886b3020a043c1de8f14821f1ed44e08c1f00d2270c62f8c95177e272c0808ed508e208c4337822d1f4d04166aa87ab08aa12f423a80e100762c6458986bf161204941848e2d20b504061de83c51756215c48183b681f72c4414581b3063e08c41aa40f398be325454e8b15077a2dec62f90f911d214e476e8071083e36ba038c31f06ae03d44128071110605041b940b9894e28145448b3b167e2c2c1de831f0f7a270c4e08bbf1daa46ec1ab823101ea0be444585d90abe3c8431d8889082a3c0c056cb3d06121064590408781c208fc03d81530b7a1f5c8f587b50112021c4e189c11396317c5df8cb7015a366c05b80b50692039407d8e4d1a4a47ea056cb3f16160ef422491bb01f609a41358129035d006e29991db0c4a003c008833100ea0c7c29c801b11ea00bc49587b5138627044e68c5f177e307c41c90f91af627141ab8069026208c407a8471061a0bda04dc03100c202e43fb809b09764eac36a409b81720f7c04d80ac817300c405c87590d6201745e081d68173026c0308031124e02b602f8a9e813700c40ec8bdb0fe23a6a045c6331b2d01c64258d571042120407a9074806300c45cf803b00621eac165803116b200c403887ab173603fc0fa808b17362e545c687b91382307c29c8b77155a00b44e18c5f01360eec6cd87b91386317c4e6883921f2270460f80690a7204c44e48bfb0e622eac43286390f72270c62f8c951382307c29c8d9913fe0c8418b888b2519026e1a8865d082a3852045c7b91382307c01689c318be32544e6883913922fec65d8b8d11a214e41b78061155a2ddc5ca8b8300d204c45d987311756214c13a823b160a022c04d83bb21f20fc426782ab0dc2362a04dc083126a2e5408281b08117017c0308a9f0116055400c841280e300c45ac803b00621eac5a38b8d08122e5405e8b7680df43f47fd404f85760a6a018c7ab007600c403c804f23422e62027c05f0f5600c401d8079009e13945ab8b450a722e2c5c98b75155229a4512806f11ba254c4c089a902624c94574807116060e9c38d8bf70e6239b419c80ad1116057c04d832325463f2475e89b880e32e4c5c58b7500762d1429c813100be013c2728aa914d2289418b8071129e23647b380ad8e3601943988f0d17561dcc36d8bd280e3139429c8a3f062e04c438d813b015901be01d807916ae32ec62f807100de2e2a055c21506be0d0a037cb0300762d14055806f170102b638d8fc906aa000c002833904623f5c6e589ab00c901be01d806f168902ae31c86d90c9a07b44ba80b71b3501c662f8b8b0e362d5c01d8b4515522894038895712b62fec4728bf70e6239b46ba8d0d111501c65ab803b168a14e462f8b75147e13945c5807906de29a409880710156118c57440ab84524c945fe8539147e1c6c5e891271b9626ac09d4071862e) (ReplayFast.packedGroup 6 0xbe45b740df8fd21c8c5b2409b841e03fc1d387d30596344c04d8dbf057615ea04dc09b03ce0aec06f817f0f820d1206fc0df00da0d145e484df0f961972107c29b041e0b2e2db819e85370e9c3ed84e3005e005414c8e9d00da3a640588e848533019c0bf8bc8841f0e9c3ed84e3005e344c15f8dbf00da026c0bf81e7179103fe1d3836321520d0c1a2819f01ae033c01f82bb00da03fc27187da81ff0e9c1b18345019e0d0c854819f01ae00fc0f3811b057601b440487ff01fe1ea476b820f01020a6c37d84b30d961c646ef89db1c8e0e9c1b183452152067c3d480b700e9083e0ad88bb2511046e03f807d00f60b2a01fc3a7007d03fe3ff8363074e42a409240759672366c5a5403fa4264562017c3a70fb630cc384870b02ea47d4107867a803b2c245918d231575004e1d687da802339ec59e400f86122a7c00780110026007403a83c9061a270462987af248a334c49785b1066100761658943003a3794175924b0f7a27045df8c5313922fec4e18c5f0022004c007803f125623d40178d9504520f248b3835b21b61e7c3d083231a2203fc3f186770bae158c0ca8739248a2eac2ba882308960ff44b085790a9226da07fcce90e6e13cc33c403d8f421e7443c87df178500e637a9020803b0c2454f801d0662004c008800f2265007616589430f6a27046298d1106f62a7c4e08c530e320b2c3ee80130022003c01c803d0bb6491449787af003a0f9c03a8d730e4603fc08d86ef0d961b3425a89f50532022415c826a86f70f241658c5912850d6629786a509450d463468a16861b0b2c3da894286130bac92542f981de46341cc42f78d421e9c0f242f189ba1e747e142cb8596004c008800f05e226d2165c7a705950bc62db894c858b165c16242eb80362532165c08f12990b163508fcc84e3019c14791ea807714fc01d41e58b2a012c73f83650c0e020c040915d0f1e2a2c0f28270856f030c2a542ab8f420cd2145c4df069247d42ab85ce84bf0c7c12f8adb1eb62d4212fc31f1c16097c7ad8ac6826701740c0866309be103c099806c850b2a4400d8ab080c70e5c03142838c1e06fc5604275958635ec588426f96b22b3c5d192c104dd09a62ed82691a2909be1e487e504d3276c46f8cf704cf3a0c8bc4265969a14e459d42559f96006c1164253871a0e1c0d2913684a30eec1c3823a8497067c5b4423b8792428a11ccb33084a2e0a116c14d167108ae6638ed4844f0214188421d9a220f24991421991be38c20fac6e3232507ce5c7822923590776225844f1759075e1fe845a83a31f6c1d48a0e8367190448041b1a152066602e9226831f1194217849e82df01b43848cea82a7138c2e7414d8a722d2a0a4c6850cb9050e34d8591239d04fe21d8a3682770c4417382eb070d04e63048b5b1dae371a095c8090fb604a62e28c1c81c307f44aa8907017e031c86040bd8d4e4c7200fcb9d037e18245c78a71003e2e8440a87bd139632dc4f680e11692031405e8b0723aa2e5a070d36503b2038200fc6090ab616dc00f4101963e2c1c2ad8393077a0402092c19f16d5043e11988a51152208c039853f0bb2114c2b2410185062b4446f88fb13a903ce8578663042e083c8ee84d500d903862db801b17462e6c5ca871d17061aa49828a6d0f6a09443b189c31382139c65d898d18a64bbc35e8da70fc632c416d90f080ef062480d403b8c7e2402018cb4925262e1200dc7a5020201dc00d85f1007602143ac8125006101c63798a4f0f2500ee00d85f100ee043c3d5803b01e604a407080710f5a18243ee8b9b168e2ab45368b8d163a2d643fa87430a720c7c3fe87b926ee27244e090cb08ea2fec5df8c1f170635ec69291310c622b3c07b823118623ab42f4937080e301dc3d680f30252006c3d5803b00e104a60798a6a821f01dc087801b010a04942f887590061049625d8759003617c46098c050b56444c7f6411b802640d2087c01b1006201403b87ab173600ec00d880314d61eb4038c6090fba2e345ac8b47155a28a45368b1d0a721ed41de831f138627244e089cd18be23a47108bfb177e307c41c90f922620d5c118822f01ee03d44458fa70bd2287c8bd833900e2133471241058d0e424a03bc077020303cc5cf40ff8026003c008896e80ef1eb4079803b0f560b2c03b810501e61eac00d810101fe043c54f85290e9e1e643c882c51809043e00d83df126d04063d58100820b006c40288030f561eb4080cb9b172a2e3438d863914da28a45568b5918a211640808471163904065cd8b95171a1c6c31c803b0f6a27245fd8e2100ca270c5ac8b4718a229b4514836f0c7219cc22b84590a7226344808a7701f722e4496907a81730c141128f7107ed01de3d5807701e62e7c5c6803b0f5a053203bc0b9003617c41ee87ab0ffa1eb43a880f325ba2e7c00d87ab16b21d44536803b168e1c64304931100ee006c2f880850432472c03e8c05085e21da079c5b1003502e63d6801b10062e7c3d5803b0036200c16587ed017101de3da89c318be32544e08c1f177e27245fd8cbb11a214e45568b95171a2e6c5c185190bde411c19c8c31176601dc28f8935127229dc84540b98036200c5ac803b0036201440187ab168e0f745ca8b8d17364b7498887b5138627244c68e2117f62f4410f80b9180a389420a887681732e345ca8b9b0e36))))) (q (q (q (ReplayFast.packedGroup 6 0x8fc04d88b306c21f4409680ff02f2073c04181210ece3bdc1a3412d963e007c5c28b49171e0c7c8f740ff8f4a1ea42dd87a716c2026c40385bb0b8a3b5c11d87190fd6276c2e4822d02e203fc1bd9027169d03fe67b8e4706c2026c2e485bb045a171476b84d50fb606042b38d450aca03942238ee301fe02dc6cd8449164103fe17683471dee081c12b876700f604b407f423f900e060445980df076102ce3d487a70f4a201c3ed8181072205c40368c1d24220af416382c31c9a1e6c3c98eb10e3202cc2e085b10a5e08b4058823f16be2d8431887a3120223944c0846f1c264fba0b9ce4d11a605cc25b423f81d227c2058c0b1047e1d9c00c8e1a8167201c3c987191c9a1e9411d87a90f4e05c499482e90b9e3b5c2c887d10ab2024c05b87eb13b6234c46f80b305ee0cd455b917915e902ce72684b717d602ca174c7a70b6e13ea0b8c6ff0d2a201c17540b185ea0ba43c9403f874e25d41c680b102e200fa240c27f117a24645d2438b8d2e0e2a1e0c3bf07820e54921436b9ac60dac145447180362054673446da62609c42828c3e82a7054c3ed43e5875e0f92095c20f00ba04aa231caf515ee176c00d8b0688c313fc348445d877a2c3a0b7c69b08a605bc1d7844c88b320240958309075e1c2222acf230fb504a60948803061103ce01786f5186600240c080f286130c243ed44538e163e3a227cd33116511361b192308073135426f803882df1a6c0b7444b8e8a1d1c007444190963f1c85a441d8e4a33d43b94139970a2e3c09c8aec8707208c20e8bd2834b1a941c141258e8e1b1c3a28743001e069402e812482730c5c2fa85d317d504961c683e282032fac56e40cd8d9a141436940bd8d9a1b5426b84be803f1a9c05e8b07088204945a487a90b221f2440380cd0f4e007c0258607010604e200fc1251692164435387a7017a2c1c3e488070f522d6c2208b7915a22dac00f8100819b024c05ec6a706c2026c3d48b1f16b6112c3d38e7f0fa22e3c56885910b2e095404780bd1dae2e1431880cc88971ea44048807024a2d243d3859102862e3c3eb811a824b151409241cd8b3a012c35392e91ce6005c0e6808308ea1362220c8090b2e1f2206fc7a9033e173404d80df15ed0cee1c68387034a0f9a09cc33b22b9037e0cf8b39033e04e42e688070ffe08b45ae8ed7062e28345488b6516962dac67883c901be317c6608daf1a2a276c4ef89e111be33dc4b688390aca3e646e9911d0c1a35742748c73249e117206fc9d901be1e9c5b04139889611043d4844d0896067c2e6809b088204e43d4822d0d4639fc3d387a516d62bdc5928b4b16c20c5c41b8f0716be0be45b14139889611040cf85cd01361e9c2298e7f0f5208b45ae813915fa2c045788dc715e904e673f87a916ba04e4592406198be113c0308d9a827304e422a842524ce251462f8c1f12ce11646a28b6088b3374c5aa4455969e2dfc6e38b7a82731a743d282f916c20c5c09c8f0716c504e609c8b9c88a71ea42258441089b067c2e6809b0899018636b8e0900c1113e65d8c5f22190f961f287da889b08b457b8b5d17c22b02225c19f1671112659d8e7f0f522af459b822d1b6d11063d2819f204510fe578946515e910de2dc808e88470c5c6ec44139a222e3c576941d163d104614b838c87ab1ce41ea87e284370b2410d407f8d0e47fa03ec71d173101ee03d807f00fa003a11ac41117461d0434682350f260c3c3c886cb09a211040364235886e1bbc3a086cb08261a3411a90870f2a0c3c21f423588261ebc5ad8ba1086e1bbc3a086cd16f21a34220844915a2108c187827105762c7c11d8235063e3aba224c1bf0dde1b2c26a806d061e09c43ca8b1f0a1e35ec89286148883019c21fcbdb16d510de40884138826202c5d14423a50a2daa209c413061e283c5d144138d1a1d043c984118dde2e8a206c0c503fa0c5c6ec8c5d0b1d10263a6874b001d0fb6355833b09490f8611687dd1dae057418b8d1113b622fc31887a705350f3e58a8d7b158d0ede00d8b648767006c5b34383846a17b21bdc31f16190d662cc804b06b10cf64118fd907fa1532198c69f12450c363f082e30fc907460e883098b8e1c2217cc6f505d7197426f8cec841f171c74e417d9fba2b720b9c8df117e18c46c6415d969e396c589411b8f4a046c3338dbf00d642ac29a815d06864f0c164804d0fb61efc8ae415d8cce36fc035853522821f148ae411b8cce05746df80d52156026c0b9811b243a013410583430b6e155c76b817d0f821f6a0bec6670dae1bf419e8e9102fa399433393df0c3a276c4ee877f11be38843b98e8882e7199c0ae80db215610b42308dbf02e60d0c9e182c9009a1f6c3df84a082e710b4333809b06c245042508a5f0f96143c3ed8e9d0dae313c693861b1bde335a0aed0ab01360d141a485b70ab245046df85cb085a3a1410587cb0236188c07fc08302ba4a7204dc7a905962d2c0b980ff01360e9c6a382171b7d03fe07f820f10121ffc16582f882e7083c40487ff0596026c40380ff074e0bac1dd817316d50bae04d8015074e325c0588e6f179105ce0b982eb16b905ce00b801501aa351c1a28bc906c201ac16482bb0cb6094c0a883e7010a12fc368817316c62d9434889e110722b7475a921f15890be65ae8b6b05d72ce417c8ac085372b1c5c78b51167e) (q (ReplayFast.packedGroup 6 0x119c2c38574804f2b540138b18834f30040bd87e283431eb4600417d95ba11cc5b0417b87922e8a0bcc3c916d505ce41f8b7682e33f0c560415f80561bd45b4415d96222b0c6918b4c82772e8c6008c58805700ac09d86f50f4e2e7a015c01b21d61bd409d802b284504ee37a86ed005604ec3d9801b27a104ee09d86f5011e2e7a09dc6f9240d00ae37c802b00bb481c0cf402b8df2301401586f50dda017485786f917362ddc5cf813b240e2d1a09dca6d00362e8c5828a290bae057c09d87b91382272c6298bbf12da45a418b860f0c1a01dc0d0413b8bae2ab4536801b174628a40af87b9139a20e44e08bbf18a6270c66083c9062e379c8b4912719ca0fcc6ae81d3036e3ec202ed0af029e01740c0841080bb42bc0a78c790df21bd409d807b00ba05fc0e4402ba15e053c37c815d0d9216ac857814f0dee453c45d81a70056003a0aec26d207500ae00d802b0dee4aac126413b897616ac0ba815700da10cc03d41398a72327209bc42f093904d61db92bc81ff0c5c3188f3681db2e6c3d380ff01d904b690781218b963a7207fc5b716c903b60478b6481c32dbc2f38b7881bf06f4309409585962ddc98288d117060b2c00d8ba30a8a02543d492c0812b2e6c5c6932f172a3edc82789db13b227746e5898d1c42107418a87730a3a025206ec3c9160d005e00b85ab2666037200bc017010620ea05ac0ed17622c42049d041260502366df870b227501863ac875b001d00b60a3838e80131e9406f80090d422c9401680df00121a24030809b16c22dac00f87a91fee2d2c6878b5c80c3037c00486890d4605c45af8add16c22dac57b83170452018486d402d81be00b43d4822c805b02d406f80090d421a8c028868902e2201c04685950f52024c09b802d16be2b7457b8b610aba1742046c80700121a8434481710d4602d406f808d0f52024e5a78b2315b62d44586941d00c2486c57a408d8f421e745928add158211145b0402d8f5200b2030c8e117f622c446e8cbb0c6208a46bf81fd24f211ec622402d81be00243508b2501be05c45af802d016a002434486a300c22c3457a8adb0a0e2d42030c0090d12037c5b0817100121a8c06f802d016a018422886311afe2b72030c98119822bdc0be8b0e805b002434480df0d421a8c0b8822d005a2cdc59e8b2115b22cfc9f6822908a202344ab402d900e002435080df045a024c08586890d4605c40168a4514022ca45788b2315ae2a1459583170b8618c4647842703fa3ce47b3833700c202fc4568440805b002435086890d4605c40168a1514b22a6457d813515c22d3c5bd883508a2254c4ab895b0cfa317c660892517f6239406390451e722eec0d5402d81fe00243508db301be08b434486a3084a499c4a2894b129e307c5f7892511b200b451d80e11a8a10fc2e18ada81c30024683842501be1a24351880715fa2b8c18b8f7d1e721b5c07084c308a903fe06f822d00121a2435086a302e2393407f8121161a2c248888b1482432ce4592822d01fe39345b0863122220b4a07fcb13169e2ca45bd878b1b8a351206fc0090d1202c62db808e8127002435186a102e21e9404980b50b8202c205ac8070167483c69c40b182c22c3a00fc3c3161d007605a807a80131e940048cb902fe1c1c6df8bdb02e21bbc697805d0f52007406f823b045a05c43d380b111a2393445f89db01fe04b200ec17100121bbc3838d2f17b61ea476b8dbf045a007c3c38cb902fe017436b87a701660d148a087c7062202148ae801c81673b5c116813b0165042658f8319160d024e59c8af716be2b04592840d15b9007e0048cb902fe1c1c6df8bdb02e21bbc697805d0e0a1b5c3d287a70f523b5c1168093003e0a6422683450162007400c804d0f8e110c792401f900e024c3cc871900121c1c6df8bdb0f5205c43778d2f0f4a1e9c65c817f02ea017436b8109045a3b5c0b888d1100e037c00f8e4d117e230409689db11861fac1e98f52812700243838dbf17b61ea411681710dde34bc3d28ed70f4e234465c817f02ea017438286d7100e024c0908531010a007409c80df025a393414e88bf04a2276c07f41398f5208b43d388d10f4a4aac8a18e4d280a08ec77280fe803b026c22680b1165a057414d8c070039048600487071b7e2f6c3d4822d02e21bbc69787a51dae1e9c4688cb902fe05d402e86d7100e149c00f8109053211341a28019009a1f1c23a84a082131ea411687a51dae1e9c0598389071a0eec139810902722c1a084c7a711a21e9407f89db13b222fc4c6831715fe421435e40ff8f4a1ea476b87a70fd62d8c3968b608167234472688bf0f46276c4728412803f037c73f801f0162393445f88c113b6230c9a393fd07a64cd476640b186c20d12049c7a9045a34bc3d28ed70f4e05fc0bd817500ba06b4695848f0926005c00c87d10532024c05880df18760f8457b40b191a20d9c09780e5021206a48a18e4d047605cc46089b313b6230c46787eb258e1cb425b400982e2201c3ed81810f4a1e9c3d480b30012137c0369211057a0b1c1618e4d04761e6c3c98eb10e3203fc2db85510b82155c76b8c3f01621f4499486d30126124c3b387eb04d602044ed83670396237c357907681ff137c18980430a5e173a059c7a90f4e1e9440387db030205c4059806b09aa4a3c2e285bb0b92136c116879105da) (ReplayFast.packedGroup 6 0x3a7c092802d08950fb62d6804285070e9c84e815282cb0c7c58d40b1850a00cc474831f176237c41e98f0b21c20f6c27b8ee700e602a405288bd12021c441be82a71e9d00de5ac8cef168d00d61ba837d02ca3ffa019c0b1006a00cc5344035806a1e9c52e4035806e29343d48a69016200ce01a803318fe229a058c28314e100de5288033006e006c53880b114d20fb452a85db1cb10fb60588a69006600dc2d6922f149102c633380b114d9034e19080d2861b0a1460f8f9101ea314c09c87e5061a0d3c82c41c78e5a0dfc20281c6828f0f7c1c38389028e054437d8be30d950f962318af882a30a5c1478151028e12cc03643e181020cea173cb6500122d9a142caad050a0b9c554413f8af204fa0a5c14b00d90c468e082110b7d0b9e1658a90850b1ee44e688391e2a0f241424085860215bc22986f50cba3bdc0428dbf09a501c6366879300e20b9c18843bf9012083a1dbc6cb0d9a135415e806c84473d841118cd909ea116a1a6d0570c1d0c96147838c85cb29a45128bac8507006c528424b88023ee20fcc15707190766397887883531d5c007419f983a0d2405b8c750a9d05f63da8c490ef1004e5d1801316d5042631b83251365004e0848013163e20545d08b9d16f211c48ea85b7170a2e5c5a486d90c661ed46c589c3139232ec4c68bfb264205f40cf808b04aa07640d481d317a207a63d78b8e835314f420f8a2d14e2001c49881a883b314540ddc71f0ec506a65cb8633173a1b6465887af1d81067e3da89c318be098a0bec547037504260098815160e4cfc084819f04822c7c1c98ba1173a28b453885450f72270c4e48cc11c422fec6ad833503da02fc0be8b8503b22e3c0fc8133172e06a490a80651ebe1ab2099cc3305f2358c09981e883f32e140f6863d03a62f443398b97101e1c6417c8d63174e07a634f8d2c83b32c7c1c989c319820cd405f89c1177e1a1c17c8b9703f207640e9822a83b32efc5168a7103d207620fcc9cd107232bc17f800b077e1c8413d82e483d3208c7ec903083b3199c12088a5046608aa0becb1f17421ee44e18cc11f12356c65d8b9d156228b4538825103ee286c62f834d1d1d004e40a8013172e07645b5401396f220545d08013170a4d945b540138d662e74321817d160e0e9c1f287db09c601b41648523057e454401f9159071a16dc1dd87b721b24b8c4e6801306be20e40f4417d862e05f2009c36f00263dd20bec7b7138218cc1b78ab1145a29c44d9817d0a7a067e7ba8b6a82fb436431987b7138226cc20089cd1072272c4b689c91c42270c4c68cc10db2362c0fb81ff21a620a400388bd119a24440be819f073e3d9c0de842907f20bfc7bf417da06e13140be419f8c66213c42588bd10420ffc235817d8d861c8413f416982d205ac08c415d80320eda044c24b033e02240768add02fa2bda049c9df12da276c67b8e471b5e325488e8f991a1a07e477440898596026c34d808502de049c04d84590f5208ec5b2822d1dae024c0ae89df12da3b5c141408586021bd477b865d187e10e4217808501120eda047c363011e481c06c8d0b21510ede36686d30a0a12fa125c3b70a8a092a1dbc143168d05f612082cb024e0f2418b87a702f90e3e486842a8707033c00e4127824e2daa1bdc38316c90bc617882cb16c60dec17882cb1e850e0e38e8b6286f71e9417882cb16d50bc65b4801b289e2e520d4cd27171d049e1658ba2824730045c6411d884a3ae2018c41f0c9d004e00d801305e22c1a009c01b0c86151401884150ed21ecc1c88b1f0b622f6c2dd881500261ed47428f0522960afc4e180b7071a317c6cd85a725c62d6c093835f024604743d781a907d90bc600d86d90c662ac4538839f1b163b6450d42c58e3a11aa145cdbf075a36fc10b83491b7e085c2e587090aae198a046c08d1b7e16dc3e9821704e30a2c33141eb95ee2c140f58afd058a2c0c569801b160e0d9c8c7801b160e0d9c38c80dd178639341388bda83d70b145818ad315ee0bc463f8ab701de2c0c00d8b0706ce1c6406e8a7d13f228f48bc916706b61e7c3d08323043e0b843dc89c31382273465d8c53183e327441c8e570ad22eac4298447104619fc1fe907315e207ac3428b0115f60c1432590fd03e90bc63d78af4858b1e9c162808f15ed0b165698afd0452013455b837b15f60bc43d287a9160e037457a80ef04d20d6c57c88e117f633648ca8447058a3f9a178cad315fa0bc455b437b95fa2adc0a182f195e20bc47d243678fba037462c4361973644845ca434795562b0218ac3cd12f50c4e41c917085ef17ec2fb800e85eb058414e41b3864206ca176c5e5230d0bae674873722790116212879d189a353c0fe81ff03ee3d7c41e8d570996153c24280c500890ba618b83da85a7288c72989648333178c64d41218332048214ecb0f05962c720e5c1f7039641fa14dc7430b8e283c6fd820e853313dc16b885284ef10ac740852084db02dc00e42518dca0e740ff9088849b1784014860e847f05ac2a74207863a02fc19b41cb8f3a1e8415241c991fe193432581f7070501be1828d7121fa01bc42981f51ca106b623c8548835714fc13b415b8c621072071c2ed01c503563a08ec48087006c021407b81aa01ea0a5c14b00f505460a8807a81a3034403d40cf819e01ea0abc15700f5005600a815a8353))) (q (q (ReplayFast.packedGroup 6 0x18f42384089824e3b5c68889db19ee08b45a5856701ca22fc04480cb96c23514592408981da049c06580891db6125a065c365039901e63d480171696005c3d38b610136032c3d2812701a6005c11d87a9045a3b5c3d38d1113b6237c3188b5f080605bc03c8d0f08dd032e14e87a9002e08b43d280d31dae049c3d38d1113b6237c0a1825f0c620d1a016c7a50f52005c0698ed7024e1e9c68889db11be00b404d811b0286032c13a8b4c82870f3c5a840cb93b6002446f809b053a1ea408d89e90f4a034c00b8ed7024e032c391814313be25b44ed828b080238ac55f414384d22c8a08dc36321561f5c0d840cb8012034c3d48143023500b600487a9002e2d2c3d2812707921e943d4801701a63b5c09387a71a22276c10c88bf0a8a278441c88df11a62d941738a1116de2be42ea835d234a11fc07a88631aba00b46f38337073e032a173c8bf19ee1e9406987a9002e3b5c09387b3061a0b9c4bc821c85cf22fc46f88d30f4a034c3d480171dae1e9c1738b6106bb33dc46f863d0c76079407a835d0ad90c363d287a9002e034c76b87a722b62bf40a18d4515e10b9e8d2854506ae03d44318d5d01d2032c19b8b6117d600b210ccd1113be25b44ed88df15ee2d2c29f8b5d141a2d845b2845b0a2a288a095c1b701f103a61cf869281a7034c07480170f4a049c3d487b316960c3440482e70e4604ac57b831708fe2b7473f8ac1043245e2095c7a5024e005c3d9830d05ce034c39188090f52123411687a708b2026c095829d19ae0c7c82589d8868f100c5af417183ca0142074c0170f4e2d8400b834709262c943d4848d002e08b4074817116950d1e0748017091a11441a38b39002e2b043d281270792005c246848f15562da41c88009077e0dec21a8b24891f1ea400b822d0f4a049c5af8af70c624bd414e809b16d10d1e00b8b69080611440748017091a1e94404830907222ce409383c9068e2bda228c7a9002e2d2a074c7a9002e2d2c00b8b25091e1e94069849901d110d684f8b5e81d3114407480ed0f4a049c39187a9002e123411689490fc639244ed8a0d0869123e00b87a5024e1ea43d3848f093512760838050893703b45b083c916962b7439182291e1230aa24cc3c9024d125e5bd8ae108fe2bea249c01715b9123e00b800916d112362e0830d802e2da2069c7a7002e2d82019c03301a50b96019830c850b0a14172404580660a1402240938066024a244c033050a43720e4c2850066072214cc28500660a62037c285006601ba19ec0330679018e1428062878300cc1e041f5850a07d20eec033050a0772242c28500661cfa23dc033050a42d2087c033050a043a23cc285248d06ae14281aa88eb00cc1428fd681730a1401980b8815b00cc14280ac88e700cc4ae4471850a2072235c2851eb9116e1428c7288ab00cc14290ec88a70a140199122889b00cc7ed444980663a2a222c285006633ea220c285006643a221fc285006634ea21cc033218d10de0198285223d10d60198285245104f61428033027910ce14280331f4510be142920a88570a14479441d80663a8a209c033050a27ea206c033050a286a1ffc285006627da04cc0330131025e142809687db0a1444543b980663f621c2c0331ebd0dfe01988fe86a700cc1428fb085eb0a140198fb2859700cc786425380660a1477340078066001a11ec03310490836019882283f300cc41041e580662f3a0d1c033050a2eaa092c033050a215a083c2850066214a07fc033050a20ba068c033050a2132039c033050a01ca04ac2851059023e142884e80b70a1402d405d850a212a029c28517a501461428d56808700cc774402d80662062015c28517f1005e3d487a707da1e9c3d480170f4a049c021808f0b6e2ddc1ff8b58802f1ea43d380430b6e00ac3d480170f4a049c0168b7710262d6473f83fe805b1e9c3d487a50086005c01586a700a500ae3d487a70086005c0a187a5024e16dca1987a90f4e010c903802b0f4a16dc0b0829d051e10dc74f825b005a315c5e6844b04a616a411e81a3070a4f4c00e80d104dd00ae00b802b0d420b2c3d487a7008616440a187a5024e2e349608b83265e1f844ec8051160a03fc575805383ca09ba028c08f04dd00ae3d487a70086005c0a18094802f1ea43d387a5024a00ac165805d002e1c0c95b401780ba00ac09287a90f4e010c3d2812700a607b410b82bb058e005c32e86950f861a0c9768559070e0c5c05b83bb0b46233c19b401780ba0494029821300a20b1c10682bb0582085c035802b0f521e9c02187a5024e195421a85510aae07e41c6801d053a0bd499487c106a63b0c00b810686a71ea4834860685eb215497641f98f521e9c0218125086a01740298213041a085c3d2815705e900ae3d487a70086481c092802b00a61e941098217057608341638bcd03f20bd2092c1250e320b2c3d281270f521e9c5c68b5925822e0c59987e11b9a384a092c353024a1ea43d38043240e1bcc4e786cd210e0ae43cb87bf0f290d4e3d387a5024e0dfc1a98b6f164e0ee45b8437f85963dea1a9c2cb0f4a049c3d487a70bb62e34599932f172a1a3c2b58e2306a60dfa134c269157510066e58cf71d96384c562412585962ddc3d48b59024a2cca1ffc269159d04963d281270bb634444ef896d1ba603b208dd2250b22046a016c6d30daa) (ReplayFast.packedGroup 6 0x2c3c5b387b9138201e45ae8c531a3603ae3d78b4a81173b440968741102901e604587ad00f1022e5b581a5011607445b040bb836a03ac089408b8f5e01e603c8af716d2022c0948b5e8117022c0048b6703622d2c2138e24811700245b381b1169606940a687b5139a20e44e08c1f139222c44e18c5f16be01e45b4808b0c12283487c8a0f1c4a366c150841f00a601744488867030a2b7418283f7031602ec0888413049d06164e18c5f03622d2c6cd80b716d201e457b8a0f0b8a27045df818504224db45299173161d06165078d9b075a02dc134414d80f22bdc5b4812982522dac045800916ce06c45a581a50f722704629904116c6283c7128415090501e60048b670362022c0d28b4b0f72270c62f89cd107243e44e08bbf18a627247108cc119762da400f8b0f0c1235b46ba91a5062e03d46ae8079098643ec908814d030e223c44881850612200c5b590ff020e0bfc8c5414d80122d9c0d2801f161e2da403c81b116961ee44e18cc1139a20e404583171aba27045df8d6d01ea35d462f90f918a632ec1fb83eb060a2b740a68b6b21fe41040d18b63030a1bd41a58a0e830b28345af86e3039105360d8800916ce06945a587b91386317c03c90fb13822efc0458d6d01ea35d44e6883921f232ec5b4814d0fba200c0c28b5f0dc62ecc2298475090a425a03cc1b100122d9c0d28b4b0f72270c66089cd1072022c18b8d5d13822efc6b680f5234a35d462f90f9183e314c4e48bfb16d205343048a0d00a622440e083f707d6115487f8a1f16d6200c0c28b5f00f20642045c08b16d105e60c981971f21022e045880302f1022e5b4808b141e0ea41d6815081172da40d8800916ce2d2c3dc89c318be0eec0a68a0f1b3605e405b81850fb6083c5af82bf16c60e1c0458e851c9906361e68444801b0ef41c983171386270466088e9177e3d9c6ea89d7066a00341bb80bf031a050448088810a7607e20d2cb6516d236cc587801f034907460048e3716cd06ee34f840e83632ce42e08b68834b3fdc57b41918f562d820c2c12903a2054657b801f161d00ae785911b01ce00aa0a5c295051e054400784b10972052a0b3c2c10955058e233850c821f0f1c0d1410da2920c841aa409fa29208ca00fc3bd003d025604e9172803f0e4c0048b6705e2273441c83f30632270c660833502ce007c81483f11aba356c4748a0d06ea37240ea8185013e0b4461281411102220c44e809501a2080c28881ba80ef0e4c18c88fb11f2234c474833506ea372416e8191013e058c1e8401f96ca0e4c18c836f034a0ef417889c31382273400f807719822efc41c8d5b066a275c8b98d5d07e2002c121809d021a043a0d2c00916ce1edc55389cc8197366459c401f961e270c4e6883913822efc660839300122d9c18c87690196007c3d581a516c22d741de807708da2f0c2ec8d5d03620fc211ec8c5060d007e58783190726270c6608335139a20e44e08c5311d22dac00f85e507e20fcc6e48167083a027c61741a5961e2da440589c1177e1eac14d8b6116c645cc31c855f1ed9032e58789c316d20c641c98cc1066a356c4e6883913822efc6298a0d019637c45ae8b6b10160a6c5b1803b13ae45cc6b38d7b03a603d40b38187047a224a065cb0f019600245b3855b0f6e2c3c1c983190ed2270c4e089cd19822efc41c8d5b066a29cc1de89d722e635741f890110486002c04e810f81f20c1c4658870819700245b3839306520ef418f8769141a2d2c3dc88e7138627044e68cc1177e307c41c8d5b066a275c6ae83f103da3fcc10f81d30486002c17d8add060e043c0d288c50cce11cc06544759382307c4e48e21143e45ec6c0909684c31a146708261215e1bd423a426188761a141308ce119f21a1467086ff0e1e11d62dc8b6888e31d043ca446f99061242141c01b005e0e9c6c881530fb20a0c8fa835f1be911b611883c506a901de4e6883913822efc1e3807707e506261f8818907f111a64e08c530792329468889c917f645f422d8bc3007a04943cf832310de43142b180f888b708a47174459862e41d2228c0d7182909364e5896d1382314c126422193822efc62989c312fe08840584435a2e235dc664440f84263fba201c1f912591006064823d10d10f460a0887f03450f3e18189ba839f039c1ca839708e905de0bb81ce875f0ebc0e043bf886e01421d7c0d111250dee1068de086cb103c32e4363916e068a0b8c0bf018e05c21aec73107d90d2e23683d082bb17246df85b7051a05721a3c6a50a561292186c4690a4e128a178c0091e910b9e39481a2838b47843f1417f82fe0ebc1a240178f42308460f8016825f0714834812e858324a40284275811e266c374426986be0d2a12fd0690039089e5a78adb1d6a2d4a10cc903034507364599329044e14c208dc43d023506c603988cd060d019e0338087058230520b7caf722b22c3a0a1c6390e46180c3f089db13b2372c4c6867109de3aea03ec2f100f9046e380866481db28b450c872d143901f603e8b9281a71c9c5fa404380861f9204dc3b3280102260de81b7186a014203cce6d07da336a00bd0c50ad1002600b800916d100b60fc81248013005c0048317063e0a7404d8af6801300243d287a9002e034c76b81270f4e1ecc68889db19ee00b411688bf00f22d2c2b38979011203bc5b08ab70792)) (q (ReplayFast.packedGroup 6 0x191204ec6d709861b8c5b48b65183a364203dcb6b000e01ec003800916ce01e45ae8b390f6a273441c89cb12da270c01f800315ee2dac5068901063e27fc1908b0f013a0f140518095037a3e2c70a8615083e083404c40a38dae1b945b48b65074e364204ec3f322e206f404ac47b1c2901be0db817907e500fe0038b3900122d9c3dc89c318be2dac037803f1dba01ee3d6822c80df270c62f816b00dd00fe003800916ce1ee44e08bbf0006042c5b58a0d007e10ac02e886700f60254064407b80122d9c3dc89c318be01be3d68074807f001c59c800916ce1ee44e18c5f1976000c1c88b6b05620ad401f80b700bf152c3ce8d8a807f2bdc9968add137a0642003c00716d1005606c932c800f2dac00386310321001e0048b6716d6000c57b87b7139632dc0038321063e0c8c587801507760d3c01f8e6f1b7d00fe03c8b5d016e03642108ac0802b2bdc1d3800916ce1edc4e68839139632dc4e18cbb00f22d7450680151b16192c0f68d7712ea20cc05b80d904822b0410081bf0232226444f81e5108a10640244015874e00245b3925916ca1edc4e6883913922fec710807916ba283437286d90f562d8c5b08dbf028e017c147847d007e253410884e500de2b72003c00916ce2dac0018af724b22d943db89c1177e01e45ae8a0d013a1b645b18015000e2c3c3d58b611b7e0a3c74d803f0776084408040078f6e270c48089cd1072272c4b689c1177e23a465d83bd13ae45cc05480070c9e092c03d83f70ee2185203dc6e30dca06f404481f506fa076c0f240078f6e27045df9173015203944eb83bd139a20e44e5896d138623a42a281ed03a601ec1fd81e5000e07d405181bd07d501ee03d83491f6a0072003c0071119028e054853f08e603dc2af820d03ea068c28a80de813b00245b38b6b00062bdc92c8b650f6e270c48089cd1072272c4b689c1177e32ec2a2807916ba28346c5864b03da092c04e8b0f077a45cc6bb810d01520794003889912162234100855f24c21cf4214409d80122d9c3db89cb196e01e45ae8975016e0364560839b02a1000e5b5819116d200245b3807916ba2dac506809d0c72000c0598b650f6e1c6c36e86d90db627244e08e2117f62efc5fb8317242e101c39893251cda02f405480a31ada309c1e3839f07d20b2c3bb40bd83ca22640288203073e31f2059c01f161e0c5c0594003862e18e40048b6700f22d7400f8b0f141a02cc5b287b7242e1c6c71d80bd1386272428d85150006028c4c68e21184e3aec032839f02cd02ce0048b670f5a2d2c0658801016502f631c87b70e3638ec4e189c90a3614544c68bfb1d761af45fb8bd1080a12ac0ed8402813b2da40048b6700f22d7400f8b0f16d628345b1809d017a2d943db89c3139227044e68cc11c422efc41c80d302220eec1ee83df01d2253427283171ada449c6ae822f01e2048448081ab02a1048631d866b03ca1dcc28d805081e31edc4e080a901e226cc165866b212d044603c8b6b00122d9c5ae801f161e2da45b180bd16ca02743db89c91c42034c4e5896d17f6270c65d8a0d022204b4090839d073e04a437a8b5f0c62192c326815b06562404125814d0a8205463d68b4a829b18c432681f70c96072422981e5000e068c44680510bba1cf2090c317025a00245b387b71386330465d8c2702a2053459c80bf08a62d7c37a8120829b007c0a68b0e82a3007c5878f67167205361c3828f1b7d04b600f812d161d044603c8b6b00122d9c5ae801f161e2da45b180bd16ca02743db89c91c42034c5fd89c3198232ec50683912422130c088871900c236c43e687730eea060c28a830308aa068c44d890d18fa0c5c73682031ece18c4325824b0851044600f8b0f24222f6426a86ca817b1d0c37780bc813b2d8c5b4801f161e2dac36b809d16ca1d0c05ecd9124220eac26a8ec4813b00245b3807916ba007c5878a0d0f6e27244e089cd17f62efc41c80bd02220eec1ee83df13aa03a41f883f322e2253417f876d036e139418b8e6d1ada068c1a98c27013a3e02088c0bd00122d9c3db8b6316d2053418b801f161e2da490884c30752270c6608a0d066604446df8b3882230acc4e18cc113823d9c02882750c6207dc088414d8dae048436b8be2817b1b5c5b18b69003e2c3c1c880bd025204b60a3806082530e44090c01f161e0e1c365801f161e39a426a814b228502f61cf839d072200245b387b7139a20e44e5896d13822efc5b18b69003e2c3c1dd83171ada11b405e4111870a26ca05ec3dd07be2534272807916ba283405e8053034606540db8d710ee2184205ec6e316be1fc4619408b863a07e200cc5eb01a2257a00ac01916d200540458b0f003e2bdc3f8812081171fc4096401996d2002400c812d00f202f440a401987c600565b4801905e227046298b6b01162d8405e8b651ed2005458740bd8dde057200aced11cd2512c21883ab002900660458b6100122d9c0a88af70f5a2d2c3da89c1177e0614587801903ce50746bd81108033054457b8185161e04a45af808b16c21eb45a5814d00122d9c3da89c1177e18c400c8a0d0fda02f4272831f13ae06ac4d94185852e45620a8c14d003e2c3c3f68ed0829b04b4090815082532da40af815c82232b048e08adc81171eac075800916ce01e45ae8b6b01160eec650408b96d62da400480790116) (ReplayFast.packedGroup 6 0x4d5a0d5c0090fe906960048832832700249ad4191801234da0c5c00906d906260048ae8830f00245ba4185801228920c1c009102905e600485a082df00245c9416780122e620b1c009102105760048b9e82b70024598415780122d5a0a9c009168905460048b02829b0024566414b80121ec20a3c009171504b60048b8082531b340a586ca824f03fc4d2412180124b4208cc009173e2d649608bbc822715242a580c308f504462be84df002a4704835914f23e102361d3808c821b16dc0014101a3aa000a027c1e7009d03de1b1827e81e3006c05e40eb917a4252073c5b90005006e00d800281bf055c00140d383de0832065c1b7079a0fca064c29d163502f60938ba08167451419d40ab861e0b32051c72117e9017e029908c800f1bb436692750d96421c93440038006001c57b82f113822efc8de800305e22704629805f1a2101e6266846a80bf017c5b080a300f22d74001800715ee0bc44e08c531d2645f48e181a31386176c0558001000a41fc0e58894815701e45ae80030bb600245b3805f16c2028c318800715ee0bc44e08c531d2645f48e181a3020e273441c8bbf13922fec4e18cc11976283405580b301d21f8c028866f055e0c5c6b690c5015302a412940b38792000a055c631241210d40ff831d0fbe313410683fd19b5028e00182f11382314c66b807916ba000c05185db000e2bdc17889c118a63a4c02f8b6122fa470c092886f020e231444c89cd10722efc4e18cc10fbe1c8c18b91bd1ada2fac6ae822f060e080c1fb8337037e207a051c2f11382314c688800280bf000c1e4800305e2270403c8b5d18a6334c075400780122d9c5db800318a60f2403c8b5d00063a4c02f8ac1000e1f943f18ca500f22d740df800916ce0ca43dc89cb139a32dc4b6883907ee0fcc16b8299055a231447889350742015c0b586150ede34a4290405f800e2c3c19480030fba00245b3807916ba042c1e48b69074e017c00a8add0f6e27046298e931a2211a47b78ed680bf00245b3800300f22d7459c87b9138227346298bbf10723a4c68a87e3194a017c30b809d813a218c05080c902d61a4a050c0a11a9902764358107103e0b841ad405f8f42017a03dc61704c6017e29e8252800f00245b3807916ba2da400183c30f72270c4e089cb139a09346298bbf12da20e45d88df119a6001c02f801e80c30f0c20e83ef10fe014c151900480bf1c641e1807916ba28340df88fd07ee18541ca839705f60b5c14c850f059601445b285170dfe2c9434b8794800f00245b3800300f22d7400387b91382314c6f88bb1139a20e44e5896d049a270c59c83c3141a2d7c02f81bf11fa0fdc1ca839705320144213919b1d1d017e001807900122d9c5ae87b91382314c1e18cd317622efc12689c3003f329418f80b10002094a003cb6900122d9c03c8b5d003e2bdc00183c30fba1ee44e0824d18a637c46698ed7000e2d7c02f8ac120d6088456e405f8fba01e45ae89c118a637c476b8bb1139a20e41e18a0d037e23f41fb8395072e0a6402882af1edd001e00f828b15ed000e5b4800716be000c57b800916ce01e45ae8a0d00be2c3c0308391183a130c3dc8075863e0ef44e189c1139a23a45df883922e60dd41bb83f307e20a8c052808880c300245b387bd16d6018456080ab15ba27045df941d032101866ff8b6500f22d7450681bf00c22b7410a834906d602dc5b183bd05e227244e089cb139a2fec5df8cb71072275c8b9811901760fac1fb821f01ce010417d826b0d0e1a7c5b08b25045e07745fb406180f22d740048b67077a48fa02fcb6b00062bdc0038b5f005e20045b2800900f20e9c5b387b9139222c402f8ac101562b74182806103da0924114819080c30e9c1a480d70e1209c202fc00916ce01e40038b5f00062bdc1d3808d16722d743dc89cd10722dac017880116ca0dbc506810b037e018402f82ad07ee0eec1c492e312ea37e41a2406180f22d740df810b00122d9c3dc89cd10720fcc79a83bb15ba0e2410a892080bf1ee44e68839037e0fac4e5896d196e270c62f86151c56145428d842b02d6153c13180bb04960e3c0d14007800e2da201fc4eb0031001e0048b6700f22d7401f8ac10f76273441c81bf00062bdc0038391074e11741f94007800e00245b3807916ba00fc56087bb139a20e44e5896d1386317c0df800315ee2dac506805f0dae02748ce8d9116ca1b647158dc30c2a2d8c59285d70a1e1dc41fc83f707820eec587842b02de0e240a382951cd205ac030800f0296058c03a405f800e2ce40048b6700f22d7401f8ac10f76272c65b89c91c4206fc0018af716d6017c5b2807b03da0d2405b81130c2e08b429c8dc322f606543d785eb16c2258c06980fe80f700245b38b6b1992064202fc00916ce01e44008d9102a61bbc8fa8b6303da363a01fc00916ce01e4003800315ee2dac01f807b0f6a270c4e489cd16d2388441c80a3161e0e9c02f835f15ba02cc5b28801050502ce03c8b5d141a0c146d88e511e260fe40c482e3077606f40b782cb04e607ec430405f80122d9c59c87b51386317c1a28343016e07b402f40a3807e001c59c800916ce01ec03c8b5d0f6a273441c89c1177e270c4748cbb141a0c7c1de917307e60fc41bb8375021a06f405282a3184a2ecc044407b80122d9c0038b390f6a270c03d879d0f3e)))) (q (q (q (ReplayFast.packedGroup 6 0xa14036416d89a626c20a2c6990289052615c830b067505160b68188827b340c09640f180b60a0c0ae405d868a0d2410a818a80b703c402e814502de05c40a9805b025a08840b382ff0f5e061c36b8157041e14e409e841512ca05246e9815a844301740a2816f02e2054c02d812d0dae1a0432e841505fe1ebc107c1570a7236bc09e894483c314e40ba413d98a626cc35a87e081570a740364043830e06140ab809b0085016e0b88153028a0174096816f0dae051c0f0805b035a05743ee817f030602260438243053a0a543eb806d04260a1c05540878d32021c0a7865d09be066a043c699043a0a7414a8365098242dc03684f9061e021a02dc05d028a05c40f08009028e054c0b780c9048218e43ee812d030e061436b815d1762276c4ec89e11f2e22fc474898d13fe20e4044839107260ad41cb87db02a20a7414a8183042a01b43b480ab00b609cc7c6408987a61c441ba820f04f60aa413e86db03f2022409e85df0a2a333a107c53d06ea0ddc13d82a904fa0e140fc88c5132a220418386eb07ea015c0db814083c300240a38145038706243ee81d1038506b60ab809b28b903de16d80f682e304340ae408d853a0cd2027c08d074e0d141a192e3009d05160a2815300ba04b40b2831702a202340ae414580ba057400d80bd02e204b40b781ad028a07440f0894518a6122c3d7814683c31b740b387a10dae152420a8e01028e122c18989e0835b1e843cf816f0986131c2668549128a314c4c587af028e00242458bb10d8a0eec064827324220e1a0a2c15d017a04b40c386d703a205140a881ad0ed2060c01782f1019106b63d081850dd6016c4ca899b133206f4160891b13b6277c723896d0a920d3420b8032828b057405e87a1030e061436b8319063a06b43b4814500b6276c7238a3e835b03240c1817f8fb60a54908417181e20c5c0a8805d02ae061c2c487dd02ba026c0ab87a1025a061c0b282d319ee15942748e47005e060c2a481ad0ed23e640b8405b80b62674375416d8d020c3207dc3fb03c9017607d87a1041e0b8c0b78221017a1b8436f818703a2017418d831d028a276c723854b065a0cbc06380251bd9051619481850fc63a4c65282c101021cd4168805110fe0bdc063839f028a05b447c405d82de1b7c370815d04420b8c10780fb03a2032405e86d902a205fc02e8975016e1e840c381e113b6122c669814702eb1ebc0ab40818fc61cd417d405d819205441d3816f0c660cfc040804f065605d419a80bd1cde0f9c167805c865705d4105833480bb0c8c19081ed030e061406f83fb0066083449c805d05f606f44ed89df12ee25b460d834c82ff083c064815d074e088417180fb03a215141a1834502fe013c971832b066b0a54036404f871a22ec027432b86460c841a28343017a061c0c282bb04160cec06782cf07f6083491982fa861b39040a342fb9d2632940d140818102013c1f040fb84420744171830d044202f417d8009028e083c0b786e1030e03ec2ef87eb13b627646e5898d23c602f429d853d0012051c0b78185045e07e445c9095181a13bc06040fb8a7614f431986e1030e061419585e10fd627644c68335045e07e407d4335830e17848f1432b830a10bc9b08576861b088405e82fb028e083c0b786e10c6622fc4ed848b017a061c0b7814700123c1c2ef85e10c6624044c088bf131e0f2c0d188b7061209fc0ed85768613068c4818633181a35bc20280c085f70b8c0b78221017a1b8436f8633030e06143d78157013614e445f896913b6395c7c583bf0fc10bde0a881850fc63294160873505a212bc02842c19d2610dc3f1420f85c605bc11086e10dbe0bec05e81870bbe178417b816f0c6606141e182ff028e002424589db13b222fc7cb88e9131a14f4160827b04fa083a160c3751ade0e5c16042ff8f5e026a17dc16f04420b8c17b82fb017908d61e982351a210bee37086df0c660bec13e800107a6061c0c28df113b2277c474896d06fa022430742fb87a60bec39987350d6e49ec0c2853d0a760e140fc8051027a0e5c1bc42fb830e06147ab87eb070a277c028896d1f150bde1b7816485e30c640a887db052a3072171c15d021a054a170d16f02a10b460de81b709390b363eb92da801718e4005926e856718e43978c4685631ed44e18c5f09d643ec22240ad862e02b200bc79f002d04a68db81288007169400142ad8b6a000a14ec5bd00050a6e2d48002829f053c001415582aa000a14ac5bb00050a2e2f98002850b16cc00142838b62000a13bc5af000509d625d800284e312f40014223896a000a002c005044504ee09d815c84d7308486241c9a25e0722013c027019100de01b815c84d31ee40a942638cae05720cdc699033505c62648276804300840b84025804a11ea011c02308f101ae035865a849f1a2c18641378d0a04da0c7c685031d07be00d81ee849b345c0c2424998da0612121c2f7000508762d58002836318740b3814702de04b473589591821029672680c9030e05446f88393043a37444ec89e111d220e40d8837501d20fc405282a303b6309211ac393277d00260048826845b0024237409b8012026a110c0090765087e0048f6a82cb00240b2420f80120a12009c0090025080e004901683df002411a41e78012435a0eec0090921074e004849483a3002431541b18012) (ReplayFast.packedGroup 6 0x176c5a98f9f0bb62d3c3dc8e330bbe178439a84370fbe176c504810d166e00443b480938f72270c4e589cd1976317c4b68839126a2ecc013805101e20b4429083f3084a08fa016c28301c21ebc141802d16e100be935808c805b0a0c5b68e3505062d342f284370fbe32a41418b4d021a2cec01687b51386317c87c402d9676284431987b5138632ec5d98051004f1b846bb864c80230a0c0c1802f02fe00441418183005e30cc0c080f3004e04340c9802d076100be1418027030e029401789e11072276447489db11a6024c0a8812d021a054c00886b30306040407480c906320e4c6e482e11aba0ccc1ba80bf24f900be017828300261f8c052c283004e004c008818307860404064402f804e0a0c0098093005e074401380110d660a0c0c1801302020292017c1670e460bfc0a3402d858e04ca013c2830306004401781430e32043407987b7139a20e44e08c531386330462f86f5186606041c8802d002604d40658bb102fe326458c89fd15de0ec409882a1057a0b1c06681330eca009c16782cb21e9050e37a8c3303020eda09acd3119ad04c68968a3e805f0a0c0098e35021a0a0c009802d012600bc3db89c3197633cc4e08c5320023f9c0988723040a2dea098c0930506004c0168fe7021a4004008802f0f6e270c65d8cf3139a20e44e08c5303062dfc5c480f71be22c64080c29d052a484474e40f78e721cdc2f087df039603a421a8352805f1edc4e18cbb19e6270462989c917f62cec5b98b6f1a622db457c8ea90c62316c17587e101ee0632016c0110506060c086802d005e03cc17c86850d0e1edc0b089c91c42040438c817f09fa2c62080c6f50d9a1b2c4e384d31ac500be62182830026335c3da87af005d024e00882830306040203ec24913f100be0178283002600b403e80931a2a2d3a049c9c318be028c4e5896d0506004c3958729005a024c37286e30ed603c616886148147325450440938506004c01680110306270c65d912f02023444102846280fb04341418013005a00e63d78d15166d00be62187af0506004c09a91fd0fc900b600882830306004c01680f318660be457c868709522c4401c9210805b0a0c00987b51382314c66b828316e6004c5b6810d1a221ebc3dc89cd1072270460f8bbf1386317c65d83c90e561ca459d8a1104ca2d34176802d0442041c12640118022024c0a380f102ce0a0c009807d030605bc051813113ba38844ec89db1b9604340a9802f0ab618e40c3818503a227fc31c87cd02862fdc0e38e6d06f504c65d88258805f05bc078818702ae026c0d68971106200bc0b240a3802205bc04981470506004c03e80f1021a054c0b38187025a0d040a180a30ab6087c4ed89d912ee372c4c68eb917ee3aec0eb8915120632c2051c12d02de051c31c80f102ce061c0ab809b12e2388c0d88e75209e27644ef81db060625b411340938f5e087c4ef896d13ba38844ed8cf70506004c008816f00fa03c4086815302ce061c0ab809b0a723e2c051402f8c8600bc04981508147061403280a30ee604c4165425982fe0322113c153030e055c04d853908c23e2c48080a70049087e0088283002601f405ac1d10fc5004614180131bee0a0c00887af1886004c05a9303043e1a44154421f826a4f72008c7af0021081665d8cc104a2317c7548e9321e6072c0d18353077228fa008c283030600440bfc17f053a1c22008c28303060a7414a92110fb6087c1418013021a1b5c008806d05920afc908810d0692456412c80b70776185c677822725c10046009836f0022090415a87b9138627244e08cbb18be33047108c53177e0ae41438539040a3b747d0825108ea2624219421f8506004c0868b4116762d0c4f58b3681670a3c0594201870a01420fac29f05cd079e3b080508393438421f417da6ea2c7a063c3f723320fca016c2751136178c39581070fbe1ed44e68839139238844e18c5f197643e40fa80c7020e24d40fa8293084e0ac410f864b0c6e00b209ccf6718ca43e207bc7b913922fec19c89c118a6289c4e18c5f0a7204e475481a3024a022c6cb863d1a1a0832016c17d1ca20c0c1004021883e00b2008c1e7002205bc09682f3031100463db8011138627244e08cbb1982388462980f716fa2bfc572947d04a2434c0fe8f73083e1e7c31b8021066d03de4c6871d21a21dd418193e5039603da008c0111681031e3da89c31976330412889c118a6317c72b82751b36031c05f81c8840b2e441028b4284b30e9c4ba834306be0962178ccbb18be24048e28c1a8527147c22a8778849b093429c90f9052607d4050837f1a9d090e37d8242824f049c39d42ef87b61222173cc43193100460088b3d15e618cc3db8d8b138627244e081ff03ee26347108c5301ed0b8e019812485a7085c17740f79b4e410438e917b032e03da12cc25925c63a6215ccb7d170a2f1c5bf408b8636022a138c27102aa112a15acfe506cd03de07b8c10843f312c329421b8776456411d42118692082c10840e196f2038471a42118692084410f4015a6da005410d42a99e562c32143cb53178e2d52087c3c5021d06460c886cc84f7088c3694271829e08c476380de846309c436541c587b21ce411881c484eb1cac173420f8eaa083a121c2430d95096e365825b0487088c036422198a604e472b81a2841f09d4365417184ee)) (q (ReplayFast.packedGroup 6 0xbc3dc89c31382314c5df87af1a223a4c66085db0bbe0f941e489ff062e108c12987e2805f00b400886ff1c02105408287af0f7227045df8c531386344462f80a30bb62b6c1e4916701020ee42a4402d80221bfc7008415050604343dc89c3005a1ebc132402d98be1522012c10d16920a0c59d83c90f72270462980392671002e00580bd004a00240a3812d02de0a0c02d802d021a054c29e85390f4202f41418187030a00443b481d1016a070c4c189db13b227844bb88df131a20e4104802f021600fc0a88d6d224e11b411783b910da231c07c81b7018d00fe1948097019209e413e8449183100be3d08185029a06fc3ea846d018e08bc1dc88c6805b002c05e80250012080c0168151017a2ae405a402d8506002c05e805b02de080c0128147001202f4096810d016a260c4ed89d9031222fc4c6816504120e9c04b8273071a053c971821106690096005810d02a60784005828300b605bc10180250f5e04b408681530506061c0168157017a04b408681531a22276c4ec897719ee22fc4c68fa7088e02f41418187021a054c1cc80a70cce0614008816506420e9c08e815b02061a2c36186bb04e61c648ac83e1250219fa016c151017a074418b8901136623e44ec8945119e357476e82f6804b002c14182fe8017002c3da4017837a05ac1a683f907e624d416a81068017272c4b689c3021a00b45a4828316f22e145cb8a2d002e3e2c0058b07197602fc3b08c5f0c66072c012400b821a00b45a4828316f2272c4b680171f16273441c89c1177e270c65d8b85172e28b4008802f171e2ecc01f800b163e056411d822b086a08bc100400b8ab6270c65d8b49170a2ecc19489cb12da3e2c4e6883913922fec3198a2d0ed20dbc02082b31a9e0da437080f70856023c00582d080830dbc2ad89c319762d245c28bb3139625b47c589c917f626343198a2d0ed201040db81bf15a2025c57690391ce2014408388b512261cbc0028c5104fe13bc606404186de270c65d8b49170a2ecc19489cb12da3e2c4e6883913922fec3198a2d0c2603ac04781d900bd00fe4e1810d16922e145c7828316f2272c4b68f8b138218cc516825516b624046dd80a7007e2c7c0768109036e03ac04a403f971e0a0c0868b49190a115c6dd80a716f2270460f8069138632ec5c28bb30652272c4b68f8b139a20e44e48bfb116228b41b7803f15a2025c576903900de0ffa01fc9c1183e043482a8b48805f005c086802d0f5e2d245cb825516b636ec5c28633138624040538b49145a06cc1a780cc802f00b45c289c31982317c65d810d16922e5c3198a2d002e2c1c0e581310ec202fc012c38512020c74012854d065e4a8200bc02d172e010400b855b138632ec0868b49170a2ecc4e08bbf05062de45168011005e14f401f8b1f013245cc03a819501f2018c4364099805a2e5c0208017021a0a0c0088b79005e00fc58f87a10ab6270c65d8b49170a2e3c5d989cd1072272c4b68cb713922fec6578633145a06fc07580f115da39c407b83971fc6030c30a83f907e62164122824701320dc442f83b881ef14f429d89c917f6270c65d80510826244c1c28c1b000903c60868283005a2e5c5c28041171e2de40df8017002200bc01f89c319762d245d9876904822c7c4e6883913922fec516823b0e6201d40638063118d00fe3d08b85171e27245fd89c30c660a0c5bc810d169228b40088769007e2b4404b8a6f15da13cc5e18229021e086c1dc827303e2078a04bc3a706be4cb41a180d7052a1df201fc36f0652156c5a48b85171e06fc07589c319762ecc4e6883913922fec4e58a2d0e6200fc047805304822f0c04b8a6e81d7273441c89c3197603da01fc1bf12da32dc0618615017600fa047c42b011e4952017c02f16922e5c5c286331386240465d8b8f1766175c4e5896d13922fec62f8a2d13fe06cc398831f163e0da459a80f115a203ac2c38a6f15da111c27990390aea0b4470a82cd0c2a105408f8dea81e3273441c89c3197606fc07880f78dc219d460c40f198be044a00bc10d16922e145c7828316f218cc516825516b6177400b40ed8c66005e4e1890113922fec4e0801713fe06cc1ae40a58c661b8405240418f5e04340168b49170a2e5c31989c313fe270460f8c5f05062de4516801104aa2d6c48081b3012217640be8b07074e00bc1b48b350d160104066834f021e086c2b4833d1bea02dc1a44041966a2d6c12a89cb196e270460f89c318be2de45a48a2d048203ac5688179037e03bc08b8569008201242238a9b01f620f2075c35f059903364e18c5f139a20e487c8cbb0c66009c04a40cb83ca330c2a6406f885601ba052c1fb0c9900b60168bf0812710bc16c402d814a00b42f085df00221da408680cb019a1ee44e08c5301262df46b98b7a8127234471a807d0f72273441c89c3210a024c07b8b86819b2d0459e8b3f053e07d4579927706de1edc4e189c918b232ec4c68bfb07961d8403980eb0611032e052802d00221da4141810d019638d419488d101da32ac3ef85e10bbe176c0498b870f721ce44e189c1139a317c5df8839019a042c070c09d00f503363dc89cd107210d42ef85e101fe24f4039899b119a272c4b689c917f62b2407e82af018e0d34373803d180d024e3ef85e10bbe1cd421b809281970a7c71a40bf9766079a052c7af005a) (ReplayFast.packedGroup 6 0x1acc0e8800302a20c5c005800901920e4c3f2823513b627644f0827311a623a441c81911bce3d9c6ae871113fe49f2004c29500020024008400b801a000c0a8831703a204b40868153017a0a0c0c38185000200443b4809b0bbe178414a87af028e18c400480c9045a0e4c00c88eb11f6276c1ba83f117620b74151829904790026377827124220022001c00d017a0044000800b019204b400181470c6205940e8810d02a60a0c0c381850d66008c3f2927b13b627644ef89e10a7614f446f88e912da20e41158f0b08da3e2c11781f9110222e401a8fff06e60a02011c00d017a0044000800b019204b400181470c62059419481d1021a054c1418187030a1acc2ef85e1052a0a7403682a1003223ac47d896913b600bc1ea8631020e068c431887f116e01442138f3b0a7a10bc0a0897f06fa237482e8cbb18be194417a8c8d2335006646f88bf085e08aa00bc6310f72270462989c917f6270c65d82eb0396016c0928353011607fc018400d80021acc00887690506043400b8a2d16922de45c287b9138627044e68c5f177e20e400c8b8f0c62009411d8b1f086a08aca0e822f005e00340168edd004500be0de839707e5008e011846b199100b63188385089226546648c4d084e1b9a012c6310f72272c4b689c31982317c65d8a2d0d661da40058b07062e04c490489ff0396365c0128453077211ac265810f0c1a13cc27b8c50804b0c5c3dc89c1177e0d541178beb06ae11b405689c3197633049048c5f026218c44e5896d196e272449289ff1b2e114c1dc804508d6466c436844d025500660008011050607bc0018041267d005e00086b300221da4141810d0072010c01f823b002e006472687b913822efc62989c300fa335c7498ca5004a00b40178901085e0d5202dc6310f72270462989c32386072c6cb83b90345013e2ef85e101a201cc43888cd018e06fc40f8616807f000400887b91382314c1e486ef0fc61c6401f4043850600e43dc89c1177e314c4e188e90022000437786b30ed2199c3a086cd04e6010411d8e4d19ae010c7498e95087d010e5888c7b15f1010600080110dde1d0401fc29d04b500e63da89c31382314c6888283021a00443b480030002002c00b823b00321acc012802d19ae0c7c14a829d00da0a8401c4005800a07c46ce40398bc2177c8be8107118a176c3dc8bc3138227341838bbf10720fdc0df801e805f19ac3c1402d962627f43dc8631138627040e28c9f18be2efc2ef85e1024a00b46cb842f21b500b63d0845f0065009658a87b5063e3bec4e085e118a62efc0e4401996da2c445b7831f0f6a18c40e289c11b32314c5df82ee802f2cec59f82690792270c4e089cd18a62efc41c8b0b193237c4a0e8d1b07aa0f5c27b801f020e0092005c6ef04e20e9c004c38d053a0a5471c40038022000437782830e82083c85f82310d9a088c60e829d00060a6c121825b051a0aec14483e30692003c06780af02ee06ba000c0010022002c37f8643050600244ed88d3002e03240b2801902a205841c9833303da04f200cc00102de02f408681530012276c00b81651f2e0324005801113c220e467b88df1c8e074414181850dfe0ca4682818903ba459c8b98e010f5e10540ab809b21f2099c29c80f50195005e0058011000202f400489db11be391c4ec81d1021a054c141801702a246f418b802d031208a40a3801903c22402016c3170c86016c021401780160044000816f017a00244ed8dcb028a277c4b68283030e005c0a6804f17d2062c2eb80408013000405e8283030e02d468a81750011005e14e829500da085c228897480030a0c0008b71172e00443b483c90f72270c4e089cd18a62efc41c8cd3002e2c5c66b8ca51d260c7c74a801f020e049c5e18025837e2314063401780020a0c0088b9716e20f243dc89c118a6334c5a9800b0f5e2e1c00b8aff062e016c9a940178002043401f8b408003000431c802d03d2005c0168001004a08ec2ad86410c721e7c14187b91386270462f88e918a62efc66b8ca50e6a1ae43d7802f1432302c58a8e930162073c8fb4017800218e4012801100161ee44e18c5f002e00645c740178506002c01280010f3a005c3dc89cd107227045df8c531386330403e802d0c8218e43cf87af005e344457e83c91d26177c87080e91aba0d4a016c0010c720094008800b0dfe00b45c78b5b1caa3802016c001004a004400586ff050600e470084150afd00663ce86ff1c0210542a44017853a0a5430b82d300d90006012800b00220a0c00b8a2d16f21ee44e18c5f198200b401f8b070262052c000800d163d00062ad8b8f0f7227045df831708da27245fd89c3198228b400c805b15da07cc5e18f3910f20f1c397812506a621bc6e1800101f1016e0bf86ff011100665c785d700822bb40f98879032a13dc00c40418dfe021a01fc01100161bfc14e829500da085c7d5819e805b004400586ff1c02105471287af16b5005e3da89c118a634443da8283005a00bc01280390ab600443b489cd107227045df89c30bc2177c1e48d7313fe1f8c160808114321cd446280170f420ee41299167037e031a00bc7351432270c4ff89cd1072272c4b68c5f0bc2177c0d9820d053a0a5430b8549083601b420b80170542180201ccbf118d24afa017cc6916dd00b6012801100160a0c80c81ed005a))) (q (q (ReplayFast.packedGroup 6 0x36024800798b6016a001c01b004a000c0068681000e00e401f803b05160554008821d20c2019a008c1550516020c001852f04ee0a140b8870f043a01dc0268011031e130203bc681061e084c23888490cc900fe340906100760a2c0aa803f043a019e142816c807f055414580830d0214bc2cc8137050a1c3c13b8171007e11c4260821c80771a04204803b001e0a140b8870f06161e4c313879480771a04294803a807f0b0c0a4403b80ce05c201cc0570046003433380070ed200fc034804f002601bc01c8393188637c45d88e570632329403b875f07e60bf414c841d087e223c045805f0f72270c660803b146a41c4069408b809e18240859061038204e4016403f8f5e0036003800304ee0a140cd800c800f009401f87af000e003604c808a800f009402b8059000e00b402487690f72270462980370482003201bcd15009d00363dc89c118a645f40118069177e156c04c87e5062e0d540068d6c800f009402b803702c2004c00187b700c227046298007015f01246b98062800f001c38c87e307760ab40059142806f00fc00180610d32015c02487b51382314c04c8d73006e018c37680af087a1a64994830f0163039c03640af8d3210ec2bc813f0e1e06ec7f7806d068e095c94740379a6a0974031400380060092000c001006d02b6000836081570004a2740a980020682053c0010275028e0008172813700041374099800205ea04bc0012741025600086a881270004131408d80020672045c00103a5022600092c0810f0004997408580020482040c00126b901f600092ee80f300049824075800206aa037c001219901a60008a2880c700045ca40618002058a02fc001159d016e0008b9a80b300045bb405780022e8a029c0011665013e0008b588063000438a401980022baa009c0011639000e0008b83003600040188b8d0002000c00c87b71382314c0d38012800700c4001804980022e32001c001003200c400187b7138632ec6798ba300022c1400087b71382314c4e48bfb235218c41758c1f1386330465d876916ee3a4c0d1805700a62d6402789710a7e1504024820c80af1edc4e08c5313922fec8d4863105d63a4c08388c50346241409289cd1072270c6608cbb00aa015c1cf81bd235e07f42fa8c4506661b9c04583fd0181014e3db89c118a627245fd91a90c620bac74981a310ca273441c89c3198232ec2a28053073a07fc90488c923660c7481e919c80a71edc4e08c5313922fec8d4863105d63a4c0d18053055e156c3db89c118a627245fd863105d62efc4e194530f420f243f180a91ad9013e318890120fe0c740008ba314522d6408c82ed07d90126000863114520c6c0fb89ef21c60ccc60c864f02d601e2023c7a1064e0bb41f680ff034624c410684ad081500c600d8030808b00045c18769172a4bbc1b082c51b4e410416d84f1174a065c10c4043841e06a2020c3cb1e5900fe0009100807300045148b1d219a0c641c98c43176237c465280770ebe0c541f982d705322314183805500b235747fc806080631ebc0008019220100463a086cd0d1614bc008879501c6412200cd0610005005e1e983db03910046297868b0f21000e000815d005a002400180170036004200bc01b0002008c333800314522e6c5d187b71386270465d8cc10396314c5df82511d5205ec18b91bd05d232947b3810700e601444548f730465004600087b7138632ec67989c118a627245fd812317462e3493b87e30bde1f843188010800700040ae8001168e00045c1801b0006008c00c80010f72270462989c31982317c5148ba3171a2ddc8be8e930262005a00cc001000628a43d7800116ee2e8c3dc89c1258200645ac400380060092017c0c10aee122c16f83ec8007000c016c001168d000e00d80028017053c74f82708007000c004c0011705000e0058023000600045148b3304722e3431887b51b3a270c4e481f703fe32ec62f82f1124a011402b84408007002c011802d001200045d18b8d000218c4514855b02161edc4e189c91382072c5fd8c53177e0bac18b89010a7a0ee41748002801300040058b8d0c624e840048022805b008c0058477000228a45678b8d018a18c43dc83171386272c6cb82a518be33040e589ff196e0aac1c281fd107a01240b4840d0a9d0096000815c801700040ae801b00022d1c3d7800116b24e843fd8001004a008c5d187410016042c23b868b0b3214bc016804b06b2129423283b51cbe110a016c001062e2e0c5148aeb1f3a1eec4e189c119822404103843906fe20f40238c37044a0882012c7af0002008c5ac86a90121002e00d87af00020574005800116b22b3c077817b121e1ee2005c025156e2bd400580ef22321ee422389c1177e07ac06e90d506a1009601180010d524e84004402380022c1200cc53918a63a4c1724011832e13cc049400b95e614e457a4009862e365a000c01b0001000e43681a301f21162000c00100060044141810d0012002c00c8151017a032401184a880330434008800100060024005828300320584011c6990602084c04640198506393411d80110ed2043458f89fd16162c443dc89c118a62efc86d835719a62c343d78b15178611b4688800d8f72273441c85df0bc210bc027400b81e6021434b8a630446134c24180aa80070034096810d02a602f400880010dde) (ReplayFast.packedGroup 6 0x2704629800500b6273441c89cb12da016405180990fc60fdc3b78614800b004400b876900221acc00087bb139a20e44e08c5300ae01640518e9300160014024802907760e24017801504460352014c7e31a3210fa002c057000e00b4000805f0f76272c4b689c118a601640518cc51d26273441c89c917f6270c62f8cbb001201a431891a9006e041c07f81a30ab6231448e8029003200141dc82b71dba01448ce89bc8053090404c80c6803b075424040078036001c02d87b71382314c02b801d00c60264820401d80ae00a4003805b0012000402f87b71382307c5df8c53138632ec03480110f5e0264027917901de0c8419187e31cae1e7c3d0856904ea007410683fd0c9500a6003801b0092016c02b80238132316a003c001000e1ebc00d90610135001e003801b0046015a00ec6d7055a039c01780b300d9001e0088007055a002c017838d1bea00e2007c2ad001600bc1c6828f0161001e008803f055a02c2000c01d0002016c00d800700ae026400c800f009a316c02440078002016c182810b0036001c02487af009e021404c8057138227346298839194a010a003c09900ae0004003401d8002016c08587b7139227044e68e2118a620e400e8019060a00d40468e5109da00a4027801b0087015c04c8ea91cae345487e83af07ed00a6000805b060a156c00d805701323aa468883f70052182c2224035803a006400087b7139a20e44e08bbf13922fec4e1800900b601a437186e5006a02641e283c70f5601243188229008621e466c804f0e4a115c1718a4a808718c40548878806b000402d830500d200441b78f1321fa00d200ec24100021edc4e6883913822efc62989c3131a317c65d800900b6042c008801b00ae02647548d11008a316c3f18ca500921c6400e8043009e022472b8d1500960494068802d113a310444990f9013e070486d83cf07ed010e000805b0036015c04c8c5b0f5e012200ec6d7008608c48db812920d2011c00e40438dae010c03c400d801a023a001cd050005017602e800280ab33f4001404d80fe000a025c3110005011e0678002807f0e04001403ba6da000a01cc1a5000500d6006842a805f453c001402b81b6000a010c3450005007e1d18002802b0e940014013842a000a007c35f0005000600d8003001e00040098681090e05c2009c00f00ae004400087b713922fec00980170101003e00880010026003c00a801f0d0200c401c401f8022000400987bd1382314c4e48bfb002a018402b809901021f8c38c8020802f000c13b800b005e05c200ac0030dda1c3c1d2814f01ae45fc74c401380060d7c015400f80060184198800f0dda007c00580130042033c12f844a801f000c34b838b090e453c036814f01ae45fc33d4001802a00240078057002e026400680190f6e270462987e30e322efc8b3802d139a20e44e48bfb1386317c034810b050a00d43d7804f21f200046d780a1083e100201ac00300320044024808108b6007c74f800b046203941c14017801a005401687b7139a20e44e08bbf18a6270c62f8057021601647498099006900568308003002e036400787b71382314c4e48bfb00ae004402c809919a61f8c02787190afa1ebc73180e7055a0204609825b229e005200bc017002100be8a78324802f000c06c85930ab2039c156842d00da4db410580df00d5003e00180110012015c00b8311005e00b4031800f00a61ed44e08c530132122c02487af012e385a007c057001e0d6404c87890091005e0068057021601643da89c31382273462f8c53177e20e47498099193e334c3f18ca50112027400b807b005900d666987e3194a0382017c003070205c200fc00300160a5c208914f0de209ea007c0030d1a36d40078e9f005d005e088800280271a5c73340118036004402d805700261edc4e189c111d2314c5df8c8b00de0c7c795897f1e160f6c65280d100e6220c45e831f006a076c14082a700aa4022008c011002e1a04018805700263bec3d781710111005e008801300ae002401f802d007618243db89c1177e314c3b48667063e005c148801e807f004c3db89c118a6004483080571be21ebc044403b80ae1ebc0448efa8073018422781cc802f0c7c00b4031890e000a017c0030a5e1664198835f0096158425284e10061003e001852f0d1616641af804b06b208dc1278465001e033c097400f881248dc007401180360042015d26500050046024805700de001c0018057002201d467e8023810e38d2010c6cd0d9601c49348697210d004600880690092004c02b8009009e18c43db89c91382314c60f8df10112418401680971b3204243188bfb1ef20c9c176919f07aa00bc0108046803f0f4c18f8c53177e37c48708ca5003d0046008804900ae002431880130c12156c3db89c913822fec6298bbf07aa0bac18f8df1003f0f6c22240118ab601a4024801300ae002402c806f0c620c7c0e287b7138627044748c53177e1f8c652848b07ae25fc785807301a2007c01588bd1106092c01a905d189900361948003804a008c01d802d000600e402787b9139a20e44e08bbf18a6270c660805b062e02446ba8f67002206641e491791a2a46f405c8d75001a199c0cc8ea9237a077c092403b8f6e2704629803900221f746889061011100e63d7800d8036009402b800301320032008c01b00ad)) (q (ReplayFast.packedGroup 4 0x45f46b98d11000e1f8c65281250346018c38c815f00aa04a48db801922ce2f0c22d803d0f3e0c8c01980e504d60cf41fd826c8007015c000805f00d20014001826100a6002404c87bd00b627044e589cd18a62efc60f8cb710723aa46528007024a1ebc02780ef22f241cc019400380ae0124001802300b5000e00880050006012402b800d00c622bc040400d801e0042004c00100221a0400181150062062c017806d00560082003c001036a0f1c05d83f3072202dc02e400380261a64001811b0e1e00ac01d400580360024008836f00ae1eec4e189c9138232ec4c68e2118a600140318041000e016c04980ab00fa02b41628da700ca0072003c009000e00b43dd89c3197600140318bb300d21da40068019014a007c00b8050803f007c02b87bb1382314c0028063086e02643f14017802e001c01687bb139a20e44e18c5f0f5e013c04c90f8803f005c3dd89c118a6015c72b87af009d003602b8007005a000402f87bb1382314c0028063008200244e18cbb176602544e68839139632dc034801106de090404c8ca50fca009c0068107118a01440dc80c6801b01a40da81951fea003200bc7bb1382314c00280af00ad00163dd89c118a6001400ac01100ae02643f1871902e2007c14789cf05360e32005c099014d001602b80010f76) (ReplayFast.packedGroup 2 0x250036000402b80030f762704629800500b6026482080630f5e005404d4005800a000c000868100621ebc0b8809a80070124005800100be000c01687bb139a20e44e58cb713822efc62989c917f6270c62f804900ae01a400280110132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438096 : (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) p2438096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  intro h27 h28 h32 h44 h45 h52 h58 h59 h61 h62 h64 h91 h105 h110 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3292,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,Z3915,Z866,Z866⟩,(R u1 Z1649 1),Z2430⟩,⟨⟨(R u71 Z311 71),Z3445,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1027 u5 5),Z3987,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1823 u44 44) u52 52),Z2674⟩,⟨⟨Z513,Z3620,Z513,Z513⟩,⟨(R u32 Z1174 32),Z4059,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u71 Z1997 71),Z2791⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3786,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨Z1457,Z4150,Z1457,Z1457⟩,Z2255,Z2896⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3321,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z900 27),Z3931,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1704,Z2471⟩,⟨⟨(R u1 Z376 1),Z3496,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z4005,Z1057,Z1057⟩,Z1849,Z2690⟩,⟨⟨Z566,Z3653,Z566,Z566⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4102,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z2034,Z2810⟩,⟨⟨(R u71 Z721 71),Z3823,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1506 u62 62),Z4166,(R Z1506 u62 62),(R Z1506 u62 62)⟩,Z2272,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z141,Z3353,Z141,Z141⟩,⟨Z951,Z3951,Z951,Z951⟩,Z1742,(R u57 Z2506 57)⟩,⟨⟨Z433,Z3531,Z433,Z433⟩,⟨(R u70 Z1095 70),(R Z4023 u45 45),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1901 u69 69),(R Z2724 u61 61)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3703,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1312,Z4118,Z1312,Z1312⟩,(R u57 Z2080 57),Z2833⟩,⟨⟨Z761,Z3858,Z761,Z761⟩,(R u32 Z1537 32),(R u110 Z2367 110),(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3410,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z995,Z3969,Z995,Z995⟩,Z1773,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z472,Z3577,Z472,Z472⟩,⟨(R u7 Z1129 7),Z4041,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1950 70),Z2760⟩,⟨⟨(R u6 Z635 6),Z3756,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1416,(R Z4134 u45 45),Z1416,Z1416⟩,Z2185,Z2854⟩,⟨⟨(R u1 Z811 1),Z3886,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1581 u91 91) u96 96),Z2392,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3302,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z3919,Z875,Z875⟩,(R u1 Z1656 1),Z2435⟩,⟨⟨Z315,Z3456,Z315,Z315⟩,⟨Z1034,Z3993,Z1034,Z1034⟩,Z1829,Z2678⟩,⟨⟨(R Z526 u91 91),Z3629,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1190,Z4078,Z1190,Z1190⟩,(R u71 Z2003 71),Z2796⟩,⟨⟨(R u7 Z694 7),Z3792,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4154,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2259,Z2902⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3325,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z907 27),(R Z3935 u62 62),(R u27 Z907 27),(R u27 Z907 27)⟩,Z1715,(R u110 Z2476 110)⟩,⟨⟨(R u1 Z383 1),Z3505,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1067 6),Z4009,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1853,Z2694⟩,⟨⟨Z570,Z3661,Z570,Z570⟩,⟨Z1269,Z4106,Z1269,Z1269⟩,Z2045,Z2814⟩,⟨⟨(R u71 Z729 71),Z3827,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1516,(R u110 Z2311 110),(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨Z164,Z3373,Z164,Z164⟩,⟨(R (R Z973 u28 28) u52 52),Z3957,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1748,Z2560⟩,⟨⟨Z442,Z3547,Z442,Z442⟩,⟨(R u70 Z1102 70),Z4027,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1918 6),Z2736⟩,⟨⟨Z610,Z3710,Z610,Z610⟩,⟨(R (R Z1320 u89 89) u122 122),Z4122,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2837⟩,⟨⟨(R Z786 u96 96),Z3862,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 (R u27 Z1541 27) 32),(R u110 Z2372 110),Z3095⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3417,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z3973,Z999,Z999⟩,Z1778,Z2606⟩,⟨⟨Z478,Z3591,Z478,Z478⟩,⟨(R u71 Z1142 71),Z4045,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1965 7),(R Z2778 u62 62)⟩,⟨⟨(R u6 Z647 6),Z3760,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1423 u91 91) u96 96),(R (R Z4138 u45 45) u62 62),(R (R Z1423 u91 91) u96 96),(R (R Z1423 u91 91) u96 96)⟩,(R (R Z2194 u44 44) u59 59),Z2859⟩,⟨⟨(R u65 Z830 65),Z3899,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1589 32),(R Z2406 u45 45),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3313 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z3923,Z882,Z882⟩,(R u65 Z1679 65),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3470,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1041,(R Z3997 u45 45),Z1041,Z1041⟩,Z1837,Z2682⟩,⟨⟨Z538,Z3641,Z538,Z538⟩,⟨(R Z1210 u96 96),Z4082,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z2014,Z2802⟩,⟨⟨(R u7 Z701 7),Z3806,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1481,Z4158,Z1481,Z1481⟩,Z2263,Z2906⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3331,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z916 27),Z3940,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1724,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z399 65),Z3512,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z4013,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1881,Z2698⟩,⟨⟨Z576,Z3670,Z576,Z576⟩,⟨Z1286,Z4110,Z1286,Z1286⟩,Z2059,Z2819⟩,⟨⟨Z739,Z3831,Z739,Z739⟩,(R Z1528 u96 96),(R u110 Z2358 110),(R u123 (R Z3050 u91 91) 123)⟩⟩,⟨⟨⟨Z190,Z3380,Z190,Z190⟩,⟨Z981,(R Z3961 u45 45),Z981,Z981⟩,Z1754,(R Z2566 u58 58)⟩,⟨⟨Z451,Z3564,Z451,Z451⟩,⟨(R u7 Z1113 7),Z4031,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1935 70),(R Z2750 u125 125)⟩,⟨⟨Z618,Z3716,Z618,Z618⟩,⟨(R u27 Z1336 27),Z4126,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u110 Z2154 110),Z2841⟩,⟨⟨Z792,Z3868,Z792,Z792⟩,(R u27 Z1546 27),(R u110 Z2378 110),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3427,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z3977,Z1003,Z1003⟩,Z1796,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u27 Z486 27),Z3598,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u71 Z1152 71),Z4051,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1973 7),Z2782⟩,⟨⟨(R u70 Z664 70),Z3764,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1442,Z4142,Z1442,Z1442⟩,(R u123 Z2215 123),Z2875⟩,⟨⟨Z849,Z3903,Z849,Z849⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2411,(R u123 Z3244 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3317,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z3927,Z892,Z892⟩,Z1696,(R u110 Z2463 110)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3488,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1051 u69 69),Z4001,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1843,Z2686⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3647,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u57 Z1223 57),Z4086,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z2023,Z2806⟩,⟨⟨Z709,Z3813,Z709,Z709⟩,⟨Z1486,Z4162,Z1486,Z1486⟩,Z2267,Z2910⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3339,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z945 u91 91),Z3945,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1731,(R u57 Z2499 57)⟩,⟨⟨Z424,Z3521,Z424,Z424⟩,⟨(R u70 Z1086 70),Z4018,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1890,Z2713⟩,⟨⟨Z580,Z3691,Z580,Z580⟩,⟨(R (R Z1295 u28 28) u58 58),(R Z4114 u45 45),(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u57 Z2067 57),Z2824⟩,⟨⟨(R u32 Z751 32),Z3839,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1533 u96 96),(R u110 Z2362 110),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3386,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z990,Z3965,Z990,Z990⟩,Z1763,Z2583⟩,⟨⟨Z463,Z3570,Z463,Z463⟩,⟨(R u7 Z1122 7),Z4037,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1944 70),Z2754⟩,⟨⟨(R Z627 u69 69),Z3722,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),(R Z4130 u62 62),(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R u27 Z1346 27) u28 28) u59 59)⟩,(R (R Z2167 u105 105) u122 122),Z2846⟩,⟨⟨(R u1 Z802 1),Z3882,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u27 Z1552 27),Z2387,(R u110 Z3204 110)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3437,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1013,Z3981,Z1013,Z1013⟩,Z1800,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z496,Z3615,Z496,Z496⟩,⟨Z1158,Z4055,Z1158,Z1158⟩,(R u71 Z1988 71),Z2786⟩,⟨⟨(R u70 Z673 70),Z3780,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1452 u61 61),Z4146,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2251,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z856,Z3907,Z856,Z856⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2420,(R u123 Z3256 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3293,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z3916,Z868,Z868⟩,(R u1 Z1650 1),Z2432⟩,⟨⟨(R u71 Z312 71),Z3446,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1028 u5 5),Z3988,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1824 u44 44) u52 52),Z2675⟩,⟨⟨(R Z521 u91 91),Z3623,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u32 Z1178 32),Z4060,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u71 Z1999 71),Z2792⟩,⟨⟨Z686,Z3787,Z686,Z686⟩,⟨Z1462,(R Z4151 u62 62),Z1462,Z1462⟩,Z2256,Z2897⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3322,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z902,Z3932,Z902,Z902⟩,Z1705,(R u110 Z2472 110)⟩,⟨⟨(R u1 Z377 1),Z3498,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1060 6),Z4006,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1850,Z2691⟩,⟨⟨Z567,Z3654,Z567,Z567⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4103,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z2040,Z2811⟩,⟨⟨(R u71 Z723 71),Z3824,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1512,(R Z4167 u62 62),Z1512,Z1512⟩,Z2275,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z161,Z3355,Z161,Z161⟩,⟨Z952,Z3952,Z952,Z952⟩,Z1744,Z2541⟩,⟨⟨Z434,Z3539,Z434,Z434⟩,⟨(R u70 Z1097 70),Z4024,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1905,(R Z2725 u61 61)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3706,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4119,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z2086 u45 45),Z2834⟩,⟨⟨Z769,Z3859,Z769,Z769⟩,(R u32 Z1538 32),(R u110 Z2368 110),(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3412,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z996,Z3970,Z996,Z996⟩,Z1774,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z473,Z3578,Z473,Z473⟩,⟨(R u7 Z1130 7),Z4042,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u110 (R u70 Z1951 70) 110),Z2765⟩,⟨⟨(R u6 Z638 6),Z3757,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1417,(R Z4135 u45 45),Z1417,Z1417⟩,Z2188,Z2855⟩,⟨⟨Z814,Z3895,Z814,Z814⟩,(R (R Z1582 u91 91) u96 96),Z2399,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3304,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,Z3920,Z876,Z876⟩,Z1661,Z2444⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3460,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1035,Z3994,Z1035,Z1035⟩,Z1830,Z2679⟩,⟨⟨Z527,Z3632,Z527,Z527⟩,⟨Z1193,Z4079,Z1193,Z1193⟩,(R u71 Z2004 71),Z2797⟩,⟨⟨(R u7 Z695 7),Z3801,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1478 u125 125),Z4155,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2260,Z2903⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3326,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z909 27),(R Z3936 u62 62),(R u27 Z909 27),(R u27 Z909 27)⟩,Z1716,Z2480⟩,⟨⟨(R u1 Z386 1),Z3508,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1069 6),Z4010,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1874 u5 5) u45 45),Z2695⟩,⟨⟨Z573,Z3663,Z573,Z573⟩,⟨Z1274,Z4107,Z1274,Z1274⟩,Z2049,Z2815⟩,⟨⟨(R u71 Z730 71),Z3828,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1517,(R (R Z2328 u105 105) u125 125),(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨Z187,Z3375,Z187,Z187⟩,⟨(R (R Z975 u28 28) u52 52),Z3958,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1749,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z443,Z3548,Z443,Z443⟩,⟨(R u70 Z1103 70),Z4028,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1921 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z612,Z3712,Z612,Z612⟩,⟨(R Z1321 u122 122),(R Z4123 u45 45),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R (R (R Z2140 u44 44) u46 46) u58 58),Z2838⟩,⟨⟨(R Z789 u96 96),Z3863,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1543 32),(R u110 Z2374 110),Z3096⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3422,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z3974,Z1000,Z1000⟩,Z1780,Z2607⟩,⟨⟨(R u27 Z480 27),Z3593,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1144 71),(R Z4046 u62 62),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1967 7),(R Z2779 u62 62)⟩,⟨⟨(R u6 Z650 6),Z3761,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1424 u91 91) u96 96),(R Z4139 u45 45),(R (R Z1424 u91 91) u96 96),(R (R Z1424 u91 91) u96 96)⟩,(R (R Z2195 u44 44) u59 59),Z2862⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3900,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1590 32),(R Z2408 u45 45),(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3314 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z3924,Z884,Z884⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3472,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1043,(R Z3998 u45 45),Z1043,Z1043⟩,Z1838,Z2683⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3642,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R Z1213 u96 96),Z4083,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z2016,Z2803⟩,⟨⟨(R u7 Z703 7),Z3808,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u32 Z1482 32),Z4159,(R u32 Z1482 32),(R u32 Z1482 32)⟩,Z2264,Z2907⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3333,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,Z3941,Z921,Z921⟩,Z1725,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z405 65),Z3515,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z4014,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1884,Z2700⟩,⟨⟨Z577,Z3672,Z577,Z577⟩,⟨(R (R Z1291 u28 28) u58 58),(R Z4111 u62 62),(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,Z2060,Z2820⟩,⟨⟨Z743,Z3833,Z743,Z743⟩,(R Z1529 u96 96),(R u110 Z2359 110),Z3052⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3382,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z985,(R Z3962 u45 45),Z985,Z985⟩,Z1757,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z453,Z3566,Z453,Z453⟩,⟨(R u7 Z1116 7),Z4032,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1938 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z619,Z3718,Z619,Z619⟩,⟨(R u27 Z1339 27),Z4127,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u110 Z2156 110),Z2843⟩,⟨⟨(R u1 Z795 1),Z3875,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u27 Z1547 27),(R u110 Z2380 110),(R u110 Z3198 110)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3432,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3978,Z1004,Z1004⟩,Z1797,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z487,Z3602,Z487,Z487⟩,⟨(R u71 Z1153 71),Z4052,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1976 7),Z2783⟩,⟨⟨(R u70 Z667 70),Z3775,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1449,Z4143,Z1449,Z1449⟩,(R u123 Z2216 123),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z850,Z3904,Z850,Z850⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2412,Z3245⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3318,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z3928,Z894,Z894⟩,Z1698,(R u110 Z2464 110)⟩,⟨⟨Z368,Z3489,Z368,Z368⟩,⟨(R Z1053 u69 69),Z4002,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1846,Z2687⟩,⟨⟨Z554,Z3649,Z554,Z554⟩,⟨(R u57 Z1225 57),Z4087,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z2025,Z2807⟩,⟨⟨(R u71 Z714 71),Z3816,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1487,(R Z4163 u62 62),Z1487,Z1487⟩,Z2268,Z2911⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3341,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z948 u91 91),Z3946,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1733,(R u57 Z2502 57)⟩,⟨⟨Z425,Z3522,Z425,Z425⟩,⟨(R u70 Z1089 70),Z4020,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1892,(R Z2721 u61 61)⟩,⟨⟨Z581,Z3694,Z581,Z581⟩,⟨Z1306,Z4115,Z1306,Z1306⟩,(R u57 Z2072 57),Z2829⟩,⟨⟨Z752,Z3840,Z752,Z752⟩,Z1534,(R u110 Z2363 110),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3388,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z992,Z3966,Z992,Z992⟩,Z1768,Z2586⟩,⟨⟨Z466,Z3572,Z466,Z466⟩,⟨(R u7 Z1124 7),Z4038,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u110 (R u70 Z1946 70) 110),Z2756⟩,⟨⟨(R Z628 u69 69),Z3724,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R (R u27 Z1347 27) u28 28) u59 59),Z4131,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R u27 Z1347 27) u28 28) u59 59)⟩,Z2170,Z2847⟩,⟨⟨(R u1 Z804 1),Z3883,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1553 27),Z2388,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3439,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1019,Z3982,Z1019,Z1019⟩,Z1803,(R u123 Z2625 123)⟩,⟨⟨Z501,Z3616,Z501,Z501⟩,⟨Z1163,Z4056,Z1163,Z1163⟩,(R u71 Z1991 71),Z2787⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3782,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨(R Z1453 u61 61),Z4147,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2252,Z2886⟩,⟨⟨Z858,Z3908,Z858,Z858⟩,Z1640,Z2421,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3298,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z872,Z3917,Z872,Z872⟩,(R u1 Z1653 1),Z2433⟩,⟨⟨(R u71 Z313 71),Z3452,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1031,Z3991,Z1031,Z1031⟩,(R (R Z1825 u44 44) u52 52),Z2676⟩,⟨⟨(R Z524 u91 91),Z3625,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u32 Z1181 32),(R Z4061 u62 62),(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u71 Z2000 71),Z2793⟩,⟨⟨(R u7 Z688 7),Z3789,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1468,Z4152,Z1468,Z1468⟩,Z2257,Z2900⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3323,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z903 27),Z3933,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1707,(R u110 Z2473 110)⟩,⟨⟨(R u1 Z379 1),Z3500,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z4007,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1851,Z2692⟩,⟨⟨Z568,Z3656,Z568,Z568⟩,⟨(R u57 Z1234 57),(R Z4104 u45 45),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2042,Z2812⟩,⟨⟨(R u71 Z726 71),Z3825,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1513,(R u110 Z2304 110),(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨Z162,Z3357,Z162,Z162⟩,⟨Z957,Z3955,Z957,Z957⟩,Z1745,Z2547⟩,⟨⟨Z437,Z3545,Z437,Z437⟩,⟨(R u70 Z1099 70),Z4025,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1912 6),(R Z2726 u61 61)⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3707,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4120,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2117,Z2835⟩,⟨⟨Z772,Z3860,Z772,Z772⟩,(R u32 (R u27 Z1539 27) 32),(R u110 Z2369 110),(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3413,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z997,Z3971,Z997,Z997⟩,Z1775,(R Z2593 u122 122)⟩,⟨⟨Z474,Z3579,Z474,Z474⟩,⟨Z1132,Z4043,Z1132,Z1132⟩,Z1958,Z2766⟩,⟨⟨(R u6 Z641 6),Z3758,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1421,(R Z4136 u45 45),Z1421,Z1421⟩,(R (R Z2191 u44 44) u59 59),Z2857⟩,⟨⟨(R u65 Z821 65),Z3896,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1583 u91 91) u96 96),Z2401,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3307,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,(R Z3921 u45 45),Z878,Z878⟩,(R u65 Z1670 65),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3465,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1037,Z3995,Z1037,Z1037⟩,Z1834,Z2680⟩,⟨⟨Z528,Z3633,Z528,Z528⟩,⟨Z1196,Z4080,Z1196,Z1196⟩,Z2005,Z2800⟩,⟨⟨(R u7 Z697 7),Z3803,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4156 u62 62),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2261,Z2904⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3327,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z911,Z3937,Z911,Z911⟩,Z1721,Z2481⟩,⟨⟨Z391,Z3509,Z391,Z391⟩,⟨(R u6 Z1071 6),(R Z4011 u62 62),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1876 u5 5) u45 45),Z2696⟩,⟨⟨Z574,Z3665,Z574,Z574⟩,⟨Z1275,Z4108,Z1275,Z1275⟩,Z2051,Z2817⟩,⟨⟨(R u71 Z732 71),Z3829,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1525,(R u110 Z2356 110),(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨Z188,Z3376,Z188,Z188⟩,⟨(R (R Z976 u28 28) u52 52),Z3959,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1751,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z446,Z3550,Z446,Z446⟩,⟨Z1105,Z4029,Z1105,Z1105⟩,(R u6 Z1924 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z613,Z3713,Z613,Z613⟩,⟨(R u27 Z1333 27),Z4124,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R (R Z2141 u44 44) u58 58),Z2839⟩,⟨⟨(R Z790 u96 96),Z3864,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1544 32),(R u110 Z2376 110),Z3097⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3424,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,(R Z3975 u62 62),Z1001,Z1001⟩,Z1783,Z2610⟩,⟨⟨Z481,Z3595,Z481,Z481⟩,⟨(R u71 Z1146 71),Z4047,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1968 7),Z2780⟩,⟨⟨(R Z656 u46 46),Z3762,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨(R (R Z1426 u91 91) u96 96),Z4140,(R (R Z1426 u91 91) u96 96),(R (R Z1426 u91 91) u96 96)⟩,(R Z2196 u59 59),Z2863⟩,⟨⟨Z845,Z3901,Z845,Z845⟩,(R u32 Z1595 32),Z2409,(R u123 Z3242 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3315 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z886,Z3925,Z886,Z886⟩,Z1693,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3479,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1045,Z3999,Z1045,Z1045⟩,Z1839,Z2684⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3644,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R Z1214 u96 96),Z4084,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z2019,Z2804⟩,⟨⟨(R u7 Z704 7),Z3810,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u32 Z1483 32),(R Z4160 u62 62),(R u32 Z1483 32),(R u32 Z1483 32)⟩,Z2265,Z2908⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3335,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,Z3942,Z925,Z925⟩,Z1727,(R u57 Z2496 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3517,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1077 6),Z4015,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1886,Z2701⟩,⟨⟨Z578,Z3689,Z578,Z578⟩,⟨(R (R Z1292 u28 28) u58 58),Z4112,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,Z2061,Z2821⟩,⟨⟨(R u32 Z745 32),Z3835,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1530 u96 96),(R u110 Z2360 110),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3384,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z988,Z3963,Z988,Z988⟩,Z1758,Z2579⟩,⟨⟨Z457,Z3568,Z457,Z457⟩,⟨(R u7 Z1118 7),Z4034,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u110 (R u70 Z1940 70) 110),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z622,Z3719,Z622,Z622⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),Z4128,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R u27 Z1344 27) u28 28) u59 59)⟩,Z2158,Z2844⟩,⟨⟨(R u1 Z798 1),Z3880,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1549,(R u110 Z2381 110),Z3199⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3433,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1005,Z3979,Z1005,Z1005⟩,Z1798,(R Z2617 u52 52)⟩,⟨⟨(R u27 Z490 27),Z3613,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1155 71),Z4053,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1977 7),Z2784⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3776,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨(R Z1450 u61 61),Z4144,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2218 u105 105),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z852,Z3905,Z852,Z852⟩,(R (R u32 Z1611 32) u64 64),Z2414,Z3246⟩⟩⟩,⟨⟨⟨⟨Z35,Z3319,Z35,Z35⟩,⟨Z896,Z3929,Z896,Z896⟩,Z1699,(R u110 Z2465 110)⟩,⟨⟨(R u1 Z370 1),Z3491,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1054 u69 69),Z4003,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1847,Z2688⟩,⟨⟨Z556,Z3651,Z556,Z556⟩,⟨(R u57 Z1226 57),(R Z4088 u62 62),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2028,Z2808⟩,⟨⟨(R u71 Z717 71),Z3817,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u32 Z1492 32),Z4164,(R u32 Z1492 32),(R u32 Z1492 32)⟩,Z2269,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3351,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z949 u91 91),Z3947,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1736,(R u57 Z2503 57)⟩,⟨⟨Z428,Z3524,Z428,Z428⟩,⟨(R u70 Z1091 70),Z4021,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1895,(R Z2722 u61 61)⟩,⟨⟨Z583,Z3696,Z583,Z583⟩,⟨Z1307,Z4116,Z1307,Z1307⟩,(R u57 Z2074 57),Z2830⟩,⟨⟨(R u32 Z755 32),Z3841,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 (R u27 Z1535 27) 32),(R u110 Z2365 110),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3390,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z993,Z3967,Z993,Z993⟩,Z1769,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z468,Z3574,Z468,Z468⟩,⟨(R u7 Z1126 7),(R Z4039 u45 45),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1947 70),Z2757⟩,⟨⟨(R Z630 u69 69),Z3752,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R u27 Z1348 27) u59 59),(R Z4132 u45 45),(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,Z2181,Z2849⟩,⟨⟨(R u1 Z806 1),Z3884,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1575,Z2389,Z3211⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3441,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1022,Z3983,Z1022,Z1022⟩,(R (R Z1820 u44 44) u52 52),(R u123 Z2629 123)⟩,⟨⟨Z504,Z3618,Z504,Z504⟩,⟨(R u32 Z1168 32),Z4057,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u71 Z1993 71),Z2788⟩,⟨⟨(R u70 Z676 70),Z3783,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1454 u61 61),Z4148,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2253,Z2890⟩,⟨⟨Z860,Z3911,Z860,Z860⟩,(R u1 Z1644 1),Z2422,(R Z3261 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3301,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z873,Z3918,Z873,Z873⟩,(R u1 Z1655 1),Z2434⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3454,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1032,Z3992,Z1032,Z1032⟩,Z1828,Z2677⟩,⟨⟨(R Z525 u91 91),Z3627,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1186,Z4062,Z1186,Z1186⟩,(R u71 Z2002 71),Z2794⟩,⟨⟨(R u7 Z691 7),Z3791,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4153,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2258,Z2901⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3324,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z3934,Z905,Z905⟩,Z1710,(R u110 Z2475 110)⟩,⟨⟨(R u1 Z382 1),Z3501,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1065 6),Z4008,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1852,Z2693⟩,⟨⟨Z569,Z3658,Z569,Z569⟩,⟨(R u57 Z1235 57),Z4105,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2043,Z2813⟩,⟨⟨(R u71 Z727 71),Z3826,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1514,(R u110 Z2306 110),(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨Z163,Z3372,Z163,Z163⟩,⟨Z963,Z3956,Z963,Z963⟩,Z1746,Z2548⟩,⟨⟨Z440,Z3546,Z440,Z440⟩,⟨(R u70 Z1100 70),Z4026,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1915 6),Z2730⟩,⟨⟨Z609,Z3708,Z609,Z609⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4121 u62 62),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2126,Z2836⟩,⟨⟨Z778,Z3861,Z778,Z778⟩,(R u32 (R u27 Z1540 27) 32),(R u110 Z2371 110),(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3415,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z3972,Z998,Z998⟩,Z1777,Z2594⟩,⟨⟨(R u27 Z477 27),Z3589,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1139 71),Z4044,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1962 7),(R Z2777 u62 62)⟩,⟨⟨(R u6 Z644 6),Z3759,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1422 u91 91) u96 96),(R Z4137 u45 45),(R (R Z1422 u91 91) u96 96),(R (R Z1422 u91 91) u96 96)⟩,(R (R Z2193 u44 44) u59 59),Z2858⟩,⟨⟨(R u65 Z824 65),Z3897,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1585 u91 91) u96 96),(R Z2404 u45 45),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3312 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,(R Z3922 u45 45),Z880,Z880⟩,(R u65 Z1673 65),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3469,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1039,Z3996,Z1039,Z1039⟩,Z1836,Z2681⟩,⟨⟨Z532,Z3639,Z532,Z532⟩,⟨Z1202,(R Z4081 u45 45),Z1202,Z1202⟩,Z2011,Z2801⟩,⟨⟨(R u7 Z700 7),Z3805,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4157,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2262,Z2905⟩⟩,⟨⟨⟨Z88,Z3328,Z88,Z88⟩,⟨(R u27 Z913 27),Z3938,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1722,Z2486⟩,⟨⟨(R u65 Z396 65),Z3510,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),(R Z4012 u62 62),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1879,Z2697⟩,⟨⟨Z575,Z3668,Z575,Z575⟩,⟨Z1277,Z4109,Z1277,Z1277⟩,Z2054,Z2818⟩,⟨⟨Z735,Z3830,Z735,Z735⟩,Z1526,(R u110 Z2357 110),(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨Z189,Z3378,Z189,Z189⟩,⟨(R (R Z977 u28 28) u52 52),Z3960,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1752,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z450,Z3563,Z450,Z450⟩,⟨Z1110,(R Z4030 u62 62),Z1110,Z1110⟩,(R Z1926 u46 46),(R Z2749 u113 113)⟩,⟨⟨Z616,Z3715,Z616,Z616⟩,⟨(R u27 Z1334 27),Z4125,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2840⟩,⟨⟨(R Z791 u96 96),Z3866,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u27 Z1545 27),(R u110 Z2377 110),Z3098⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3425,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,(R Z3976 u62 62),Z1002,Z1002⟩,Z1795,Z2613⟩,⟨⟨(R u27 Z484 27),Z3596,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1150 71),Z4049,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1971 7),Z2781⟩,⟨⟨(R u70 Z661 70),Z3763,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1428,Z4141,Z1428,Z1428⟩,(R u123 Z2204 123),Z2869⟩,⟨⟨Z847,Z3902,Z847,Z847⟩,(R u32 Z1601 32),Z2410,(R u123 Z3243 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3316 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z3926,Z889,Z889⟩,Z1695,(R u110 Z2462 110)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3486,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1048,Z4000,Z1048,Z1048⟩,Z1841,Z2685⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3645,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4085,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z2022,Z2805⟩,⟨⟨(R u7 Z706 7),Z3811,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u32 Z1484 32),Z4161,(R u32 Z1484 32),(R u32 Z1484 32)⟩,Z2266,Z2909⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3337,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z3944,Z928,Z928⟩,Z1730,(R u57 Z2497 57)⟩,⟨⟨Z421,Z3519,Z421,Z421⟩,⟨Z1079,Z4016,Z1079,Z1079⟩,Z1889,Z2704⟩,⟨⟨Z579,Z3690,Z579,Z579⟩,⟨(R (R Z1293 u28 28) u58 58),Z4113,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,Z2063,Z2823⟩,⟨⟨(R u32 Z749 32),Z3837,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1531 u96 96),(R u110 Z2361 110),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3385,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z989,Z3964,Z989,Z989⟩,Z1760,Z2580⟩,⟨⟨Z459,Z3569,Z459,Z459⟩,⟨(R u7 Z1120 7),Z4036,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1941 70),Z2753⟩,⟨⟨Z625,Z3721,Z625,Z625⟩,⟨(R (R (R u27 Z1345 27) u28 28) u59 59),Z4129,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R (R u27 Z1345 27) u28 28) u59 59)⟩,(R u110 Z2161 110),Z2845⟩,⟨⟨(R u1 Z800 1),Z3881,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1550,Z2382,(R u110 Z3200 110)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3434,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1011,Z3980,Z1011,Z1011⟩,Z1799,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u27 Z493 27),Z3614,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1156 71),(R Z4054 u45 45),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1978 7),Z2785⟩,⟨⟨(R u70 Z670 70),Z3778,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1451 u61 61),(R Z4145 u62 62),(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2250,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z854,Z3906,Z854,Z854⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2419,(R u123 Z3255 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3320,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z3930,Z898,Z898⟩,Z1701,Z2466⟩,⟨⟨(R u1 Z373 1),Z3495,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1056 u69 69),Z4004,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1848,Z2689⟩,⟨⟨Z561,Z3652,Z561,Z561⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4089,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z2033,Z2809⟩,⟨⟨(R u71 Z720 71),Z3821,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u32 Z1493 32),(R Z4165 u62 62),(R u32 Z1493 32),(R u32 Z1493 32)⟩,Z2270,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3352,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z950 u91 91),Z3948,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1741,(R u57 Z2505 57)⟩,⟨⟨Z431,Z3528,Z431,Z431⟩,⟨(R u70 Z1093 70),Z4022,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1900 u69 69),Z2723⟩,⟨⟨Z586,Z3699,Z586,Z586⟩,⟨Z1309,Z4117,Z1309,Z1309⟩,(R u57 Z2078 57),Z2832⟩,⟨⟨(R u32 Z758 32),Z3854,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1536 32),(R u110 Z2366 110),(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3403,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z994,Z3968,Z994,Z994⟩,Z1772,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z469,Z3575,Z469,Z469⟩,⟨(R u7 Z1127 7),Z4040,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u110 (R u70 Z1949 70) 110),Z2759⟩,⟨⟨Z633,Z3754,Z633,Z633⟩,⟨Z1415,(R Z4133 u45 45),Z1415,Z1415⟩,Z2183,Z2853⟩,⟨⟨(R u1 Z808 1),Z3885,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1576,Z2390,Z3231⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3443,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1025 u5 5),Z3984,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1821 u44 44),(R Z2643 u113 113)⟩,⟨⟨Z507,Z3619,Z507,Z507⟩,⟨(R u32 Z1172 32),Z4058,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u71 Z1994 71),Z2790⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3784,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨Z1456,Z4149,Z1456,Z1456⟩,Z2254,Z2892⟩,⟨⟨Z863,Z3912,Z863,Z863⟩,(R u1 Z1647 1),Z2424,Z3291⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438096 ok2438096)
