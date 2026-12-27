import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2470943 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3260715) (lf 155655) (lf 155655)) (node (lf 1035920284480454790) (lf 128655343566906) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1477224663142154308) (lf 129757942939812)) (node (node (lf 1695889) (lf 3244383) (lf 1695889) (lf 1695889)) (lf 1433647) (lf 14027448523) (lf 16175177963)) (node (node (lf 963853893275631750) (lf 10201636888) (lf 963853893275631750) (lf 963853893275631750)) (lf 136901614280857) (lf 999917878962077846) (lf 132507192074417)) (node (node (lf 12819112095) (lf 12482723857) (lf 12819112095) (lf 12819112095)) (lf 1144019321196232862) (lf 69825364418639) (lf 3195139))) (node (node (node (lf 1089541) (lf 3391803) (lf 1089541) (lf 1089541)) (node (lf 97318121824393) (lf 126458065109076) (lf 97318121824393) (lf 97318121824393)) (lf 128106595131529) (lf 130857387475110)) (node (node (lf 1712273) (lf 3539303) (lf 1712273) (lf 1712273)) (lf 12819226795) (lf 62127843418185) (lf 69826572574799)) (node (node (lf 7969822190145161576596) (lf 15033475168) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819325083) (lf 136904298930389) (lf 24831082578)) (node (node (lf 87046200935750735069642768) (lf 16107044881) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 13356277955) (lf 140202699612367) (lf 3195149))) (node (node (node (lf 1368199) (lf 3342663) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 16644784248) (lf 102816082665643) (lf 102816082665643)) (lf 129207314768067) (lf 15638012073)) (node (node (lf 29138736029715) (lf 3359091) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849709) (lf 5839167571) (lf 140203907735783)) (node (node (lf 2214830107) (lf 11274616839) (lf 2214830107) (lf 2214830107)) (lf 499765) (lf 121510733373595) (lf 7315628093)) (node (node (lf 11476983971) (lf 131951596797976) (lf 11476983971) (lf 11476983971)) (lf 14295834821) (lf 1585320401323032608) (lf 3211543))) (node (node (node (lf 1417361) (lf 3391829) (lf 1417361) (lf 1417361)) (node (lf 3288703013) (lf 139654620758136) (lf 3288703013) (lf 3288703013)) (lf 14027432133) (lf 130307900137643)) (node (node (lf 117110136348821) (lf 3416479) (lf 117110136348821) (lf 117110136348821)) (lf 169328347742228) (lf 121510330671253) (lf 9372026984762097385646)) (node (node (lf 14832607389) (lf 15435874311) (lf 14832607389) (lf 14832607389)) (lf 1040447) (lf 12839366271999003951132) (lf 140203773386943)) (node (node (lf 12148121765) (lf 109963242962996) (lf 12148121765) (lf 12148121765)) (lf 127007083520195) (lf 9445746397716005191840) (lf 3277089)))) (node (node (node (node (lf 548899) (lf 3375413) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 116561655005256) (lf 22542605918217) (lf 22542605918217)) (lf 1477224663142137864) (lf 61029808136231)) (node (node (lf 1433759) (lf 3375457) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 13893198023) (lf 15906726061)) (node (node (lf 13745439023113) (lf 12080685108) (lf 13745439023113) (lf 13745439023113)) (lf 136351858458776) (lf 122060220711062) (lf 141303419347153)) (node (node (lf 14966579355) (lf 14227767313) (lf 14966579355) (lf 14966579355)) (lf 4094042145) (lf 123710025195735) (lf 3326211))) (node (node (node (lf 565253) (lf 3375425) (lf 565253) (lf 565253)) (node (lf 128105521160357) (lf 139652204838996) (lf 128105521160357) (lf 128105521160357)) (lf 8560262138234951729288) (lf 15638257833)) (node (node (lf 5570207763) (lf 3309933) (lf 5570207763) (lf 5570207763)) (lf 16040583343) (lf 101553901283135817486237712) (lf 61030076833839)) (node (node (lf 1269787) (lf 15704563818) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 136903762026649) (lf 3080313)) (node (node (lf 725166411895472272) (lf 17046683665) (lf 725166411895472272) (lf 725166411895472272)) (lf 1613893) (lf 8265145767599913156766) (lf 3326221))) (node (node (node (lf 79790579942186610048679940) (lf 3457353) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167038635) (lf 131956428636256) (lf 129205167038635) (lf 129205167038635)) (lf 6241755211) (lf 136904835670185)) (node (node (lf 46731190542357) (lf 3506547) (lf 46731190542357) (lf 46731190542357)) (lf 1080961229026328720) (lf 5839151123) (lf 140203907735727)) (node (node (lf 6241394717) (lf 12482723847) (lf 6241394717) (lf 6241394717)) (lf 4094074909) (lf 122060556427418) (lf 7248511036)) (node (node (lf 29139809902627) (lf 102265856147496) (lf 29139809902627) (lf 29139809902627)) (lf 47833655337027) (lf 141302345490649) (lf 3408153))) (node (node (node (lf 1679533) (lf 3539285) (lf 1679533) (lf 1679533)) (lf 7315234853) (lf 15906480325) (lf 1071986469458493610)) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (lf 12416622741) (lf 120960574849172) (lf 62129856946225)) (node (node (lf 2214846487) (lf 16107044871) (lf 2214846487) (lf 2214846487)) (lf 4228341791) (lf 121510733455565) (lf 1153061708313116862)) (node (node (lf 56627600613411) (lf 123157382692916) (lf 56627600613411) (lf 56627600613411)) (lf 118211393151171) (lf 7181492323) (lf 3227941)))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 1597573) (lf 1597573)) (node (lf 1333088032240467976) (lf 126457259802696) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 110514274869385) (lf 1612349146650951718)) (node (node (lf 1187857) (lf 3490145) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 16040714439) (lf 1957999)) (node (node (lf 1261021641035644936) (lf 13422862408) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1414164371881812010) (lf 119311441764505) (lf 132506789224625)) (node (node (lf 8191210140627843104918) (lf 1785873) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 175926021586976) (lf 123710025162959) (lf 3482023))) (node (node (node (lf 1613957) (lf 3506497) (lf 1613957) (lf 1613957)) (node (lf 8560081976655523119240) (lf 128657222615126) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1486230763086635074) (lf 136904835915977)) (node (node (lf 10109185061857406386195) (lf 3309935) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 62125695688745) (lf 132506252353743) (lf 69826438291503)) (node (node (lf 120407194837147) (lf 16644087928) (lf 120407194837147) (lf 120407194837147)) (lf 499771) (lf 136903761928345) (lf 141303956185273)) (node (node (lf 2617548835) (lf 102264782405656) (lf 2617548835) (lf 2617548835)) (lf 11953832472922519257092) (lf 1843297) (lf 3260687))) (node (node (node (lf 7379382255801213173892) (lf 3244363) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 837765199746654370) (lf 131956831289446) (lf 837765199746654370) (lf 837765199746654370)) (lf 7315529805) (lf 59930565173291)) (node (node (lf 83418980732527781374738436) (lf 3408249) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1482915) (lf 51132995510293) (lf 140203773485263)) (node (node (lf 10805813403) (lf 14227767303) (lf 10805813403) (lf 10805813403)) (lf 103915929829532) (lf 1810525) (lf 210015244632158)) (node (node (lf 95119098552483) (lf 14631108648) (lf 95119098552483) (lf 95119098552483)) (lf 56630687899719) (lf 123709890961617) (lf 3522841))) (node (node (node (lf 647185) (lf 3473751) (lf 647185) (lf 647185)) (lf 12684992683) (lf 5436465227) (lf 7584194667)) (node (node (lf 5838675991) (lf 57349) (lf 5838675991) (lf 5838675991)) (lf 4228177943) (lf 52232641372183) (lf 13577312605488510795824)) (node (node (lf 4228112411) (lf 17046683655) (lf 4228112411) (lf 4228112411)) (lf 8523341871) (lf 1008927827197264028) (lf 141304358904033)) (node (node (lf 56628003266595) (lf 136351522422836) (lf 56628003266595) (lf 56628003266595)) (lf 7896134315035445444742) (lf 7181459491) (lf 3375401)))) (node (node (node (node (lf 1335443) (lf 3473719) (lf 1335443) (lf 1335443)) (node (lf 101716168335525) (lf 139651399532616) (lf 101716168335525) (lf 101716168335525)) (lf 119311039013061) (lf 130857454854310)) (node (node (lf 663569) (lf 3408231) (lf 663569) (lf 663569)) (lf 11879702695) (lf 53331750412361) (lf 62129856929839)) (node (node (lf 101715631349911) (lf 14362386518) (lf 101715631349911) (lf 101715631349911)) (lf 105016045559963) (lf 136903762043081) (lf 9445818464107209818288)) (node (node (lf 6509830175) (lf 15435874321) (lf 6509830175) (lf 6509830175)) (lf 5570601027) (lf 140202833862815) (lf 3178761))) (node (node (node (lf 319495) (lf 3195205) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 15034171488) (lf 1400875) (lf 1400875)) (lf 129206375243971) (lf 16175145161)) (node (node (lf 10403111059) (lf 3457393) (lf 10403111059) (lf 10403111059)) (lf 7583703085) (lf 8265082710607389065360) (lf 132507192090855)) (node (node (lf 120409073901723) (lf 1105937) (lf 120409073901723) (lf 120409073901723)) (lf 4094124077) (lf 9150593986187843141784) (lf 140754200363192)) (node (node (lf 6644129827) (lf 14630977560) (lf 6644129827) (lf 6644129827)) (lf 13758931139) (lf 53332555735073) (lf 3178773))) (node (node (node (lf 630801) (lf 3342673) (lf 630801) (lf 630801)) (node (lf 3288703019) (lf 136355146301546) (lf 3288703019) (lf 3288703019)) (lf 14027432139) (lf 13355929156955920744490)) (node (node (lf 117110136283283) (lf 3506553) (lf 117110136283283) (lf 117110136283283)) (lf 102266662305938) (lf 1531274456545656852) (lf 9372026984762366017742)) (node (node (lf 10805813397) (lf 1785863) (lf 10805813397) (lf 10805813397)) (lf 4228341791) (lf 6510321741) (lf 1720444884026638398)) (node (node (lf 12148056227) (lf 131952670539816) (lf 12148056227) (lf 12148056227)) (lf 98531217785703672605851654) (lf 141302345474209) (lf 3277083))) (node (node (node (lf 647215) (lf 3277149) (lf 647215) (lf 647215)) (lf 12684992677) (lf 6375989323) (lf 7315742765)) (node (node (lf 118207768879251) (lf 1187845) (lf 118207768879251) (lf 118207768879251)) (lf 20804059158) (lf 1540282755446259734) (lf 141303419363565)) (node (node (lf 6375858207) (lf 11274616849) (lf 6375858207) (lf 6375858207)) (lf 105015844126878) (lf 69825498701911) (lf 141304291786976)) (node (node (lf 127004935774371) (lf 117660227125306) (lf 127004935774371) (lf 127004935774371)) (lf 8486466157489704943750) (lf 15839592644) (lf 3506473))))) (node (node (node (node (node (lf 286727) (lf 3309867) (lf 286727) (lf 286727)) (node (lf 1035923583015338118) (lf 131953878499386) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 12101424440460528091144) (lf 1892455)) (node (node (lf 1302663) (lf 3277151) (lf 1302663) (lf 1302663)) (lf 3288719403) (lf 14027448519) (lf 132507057873101)) (node (node (lf 963857191810515078) (lf 11274616837) (lf 963857191810515078) (lf 963857191810515078)) (lf 136901614182553) (lf 122060287959190) (lf 141303419363537)) (node (node (lf 14966595743) (lf 12483436602) (lf 14966595743) (lf 14966595743)) (lf 4228358193) (lf 69825364418591) (lf 3219847))) (node (node (node (lf 73733) (lf 3440955) (lf 73733) (lf 73733)) (node (lf 128105521160359) (lf 128657088397396) (lf 128105521160359) (lf 128105521160359)) (lf 8560262142083443769540) (lf 16175145191)) (node (node (lf 1204243) (lf 3391851) (lf 1204243) (lf 1204243)) (lf 16040452267) (lf 62128917192781) (lf 69826572574767)) (node (node (lf 7969822186296669536392) (lf 15435874309) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015911211163) (lf 123709622493337) (lf 2039929)) (node (node (lf 123705863954589) (lf 16107315312) (lf 123705863954589) (lf 123705863954589)) (lf 13624713411) (lf 140202699612319) (lf 3244301))) (node (node (node (lf 1630343) (lf 3375433) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 17047437438) (lf 129204361732267) (lf 129204361732267)) (lf 981897982156300482) (lf 136905372803273)) (node (node (lf 46730922074131) (lf 3391859) (lf 46730922074131) (lf 46730922074131)) (lf 132503030849705) (lf 5704933443) (lf 132507192058063)) (node (node (lf 6241361947) (lf 11275395112) (lf 6241361947) (lf 6241361947)) (lf 499757) (lf 122610245001371) (lf 884828)) (node (node (lf 1368227) (lf 136349643374616) (lf 1368227) (lf 1368227)) (lf 14295867589) (lf 123710025212113) (lf 3227927))) (node (node (node (lf 1679505) (lf 3424597) (lf 1679505) (lf 1679505)) (lf 4094042157) (lf 14832771277) (lf 131407411765419)) (node (node (lf 6641530511650192507012) (lf 3359103) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387141674136010772) (lf 120960776315076) (lf 9372022478413690945710)) (node (node (lf 8117414157133615939732) (lf 15436144742) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8523341871) (lf 123709890978005) (lf 140754603065566)) (node (node (lf 6641602578041397330052) (lf 116560312827956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 118211393167559) (lf 9445746397716005126304) (lf 3326241)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391797) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26940786663433) (lf 117661166649416) (lf 26940786663433) (lf 26940786663433)) (lf 114912455614661) (lf 1612349146651181126)) (node (node (lf 1695903) (lf 3408225) (lf 1695903) (lf 1695903)) (lf 3154468903) (lf 14966972619) (lf 16175177933)) (node (node (lf 18143619768329) (lf 12482723845) (lf 18143619768329) (lf 18143619768329)) (lf 136351858360472) (lf 123709622509781) (lf 141303419347121)) (node (node (lf 12819095703) (lf 14228267092) (lf 12819095703) (lf 12819095703)) (lf 175926021685296) (lf 123710025195727) (lf 3350935))) (node (node (node (lf 1122437) (lf 3408193) (lf 1122437) (lf 1122437)) (node (lf 128105521160329) (lf 14631485526) (lf 128105521160329) (lf 128105521160329)) (lf 8560262142083443769480) (lf 136905372803303)) (node (node (lf 1812127763) (lf 3342701) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715651750) (lf 101553901350691461298487312) (lf 69826438324303)) (node (node (lf 1270031589472165906) (lf 16107044869) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 4094124085) (lf 136904298930377) (lf 3080313)) (node (node (lf 1008894837821505680) (lf 17046839422) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 46734143692867) (lf 9371954918371161129118) (lf 3162383))) (node (node (node (lf 79791760533807327459983364) (lf 3490121) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204361715875) (lf 136354475212896) (lf 129204361715875) (lf 129204361715875)) (lf 7315497035) (lf 9150666052579047833768)) (node (node (lf 46732801155093) (lf 3539315) (lf 46732801155093) (lf 46732801155093)) (lf 1080961229026295952) (lf 12470386349580669698066) (lf 140203773485287)) (node (node (lf 4093878293) (lf 12483354682) (lf 4093878293) (lf 4093878293)) (lf 103916399665325) (lf 999920078253801626) (lf 7248511036)) (node (node (lf 29140078370853) (lf 109962437656616) (lf 29140078370853) (lf 29140078370853)) (lf 56629748359235) (lf 123710025179297) (lf 3424537))) (node (node (node (lf 918828892453732484) (lf 3359063) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315365933) (lf 15906611405) (lf 129758144315562)) (node (node (lf 1677910035) (lf 3473791) (lf 1677910035) (lf 1677910035)) (lf 12148056213) (lf 990910679573102740) (lf 62129722499121)) (node (node (lf 4228128799) (lf 16107233392) (lf 4228128799) (lf 4228128799)) (lf 8523341883) (lf 121510733455517) (lf 140203706269886)) (node (node (lf 3154452519) (lf 126455917625396) (lf 3154452519) (lf 3154452519)) (lf 127007486173379) (lf 6913024067) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1204359) (lf 1204359)) (node (lf 1333091880732508168) (lf 128656283091016) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 119311039013063) (lf 13208364209366475784230)) (node (node (lf 139273) (lf 3514795) (lf 139273) (lf 139273)) (lf 7449468967) (lf 16040845519) (lf 62129856929895)) (node (node (lf 1261025489527685128) (lf 14227767301) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1414164371881811994) (lf 123709622509769) (lf 9445818464107210014928)) (node (node (lf 1318945) (lf 1786001) (lf 1318945) (lf 1318945)) (lf 175925887369248) (lf 140202833862871) (lf 3514795))) (node (node (node (lf 1105927) (lf 3522881) (lf 1105927) (lf 1105927)) (node (lf 8560118005452542083208) (lf 131955757547606) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 113813212455107) (lf 136904835915945)) (node (node (lf 10134659219) (lf 3342703) (lf 10134659219) (lf 10134659219)) (lf 7583703087) (lf 132505178579145) (lf 110620845065368920025317422)) (node (node (lf 120407060603027) (lf 17046683653) (lf 120407060603027) (lf 120407060603027)) (lf 33539064504365) (lf 9150593986187843240136) (lf 141303956054201)) (node (node (lf 2885984291) (lf 109961363914776) (lf 2885984291) (lf 2885984291)) (lf 11953868503918561476612) (lf 53332690051153) (lf 3293455))) (node (node (node (lf 7379454313395251101828) (lf 3342667) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053937981860438178) (lf 136354877866086) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6241755205) (lf 13355938164705535475786)) (node (node (lf 86321931657363) (lf 3424633) (lf 86321931657363) (lf 86321931657363)) (lf 1482899) (lf 1531274456545771588) (lf 140203773485231)) (node (node (lf 10537361557) (lf 14228185172) (lf 10537361557) (lf 10537361557)) (lf 1564735) (lf 53332555767885) (lf 210015244632126)) (node (node (lf 11342749859) (lf 123156577386536) (lf 11342749859) (lf 11342749859)) (lf 56630687883331) (lf 141302345474265) (lf 3162395))) (node (node (node (lf 647175) (lf 3490135) (lf 647175) (lf 647175)) (lf 15906218155) (lf 5436465223) (lf 62129722712141)) (node (node (lf 5838659603) (lf 1105925) (lf 5838659603) (lf 5838659603)) (lf 170428463366166) (lf 1540282755446358086) (lf 1657386792661942320)) (node (node (lf 6375596059) (lf 17046757502) (lf 6375596059) (lf 6375596059)) (lf 8523341855) (lf 1008927826794610844) (lf 141303956250849)) (node (node (lf 6912532515) (lf 139650057355316) (lf 6912532515) (lf 6912532515)) (lf 8486430125394151096454) (lf 15906709701) (lf 3408169)))) (node (node (node (node (lf 1597587) (lf 3506487) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 117661971955796) (lf 92919941079177) (lf 92919941079177)) (lf 128107132035269) (lf 1071984270166769830)) (node (node (lf 1187977) (lf 3424615) (lf 1187977) (lf 1187977)) (lf 12819243183) (lf 62127843434569) (lf 69826572574823)) (node (node (lf 119307280490633) (lf 1785861) (lf 119307280490633) (lf 119307280490633)) (lf 12685107371) (lf 119311441666201) (lf 9445818464106941382832)) (node (node (lf 2214830105) (lf 15436226662) (lf 2214830105) (lf 2214830105)) (lf 6644342851) (lf 122610245099727) (lf 3211529))) (node (node (node (lf 581639) (lf 3227973) (lf 581639) (lf 581639)) (node (lf 58827831861283) (lf 15436824678) (lf 58827831861283) (lf 58827831861283)) (lf 129207314784459) (lf 16175145129)) (node (node (lf 1237139) (lf 3482023) (lf 1237139) (lf 1237139)) (lf 7583703081) (lf 8855378520966094717072) (lf 140203907735787)) (node (node (lf 120409073868947) (lf 1187975) (lf 120409073868947) (lf 120409073868947)) (lf 4094124061) (lf 9150593986187708924056) (lf 140754200232120)) (node (node (lf 11208532131) (lf 123155503644696) (lf 11208532131) (lf 11208532131)) (lf 14295802051) (lf 1585320401457348688) (lf 3195157))) (node (node (node (lf 368669) (lf 3162451) (lf 368669) (lf 368669)) (node (lf 3020251173) (lf 139653681234026) (lf 3020251173) (lf 3020251173)) (lf 13758980293) (lf 13355938164155175485482)) (node (node (lf 99516339658901) (lf 3539321) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 121510599237829) (lf 9372026984762366017710)) (node (node (lf 14832378013) (lf 1785991) (lf 14832378013) (lf 14832378013)) (lf 8523341883) (lf 6510321693) (lf 141304358887647)) (node (node (lf 99517413531813) (lf 136350717116456) (lf 99517413531813) (lf 99517413531813)) (lf 98531217821735768159698950) (lf 141302345375905) (lf 3522847))) (node (node (node (lf 9961593105864873607174) (lf 3342685) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906218149) (lf 6375989319) (lf 7584194637)) (node (node (lf 118208171548823) (lf 1089553) (lf 118208171548823) (lf 118208171548823)) (lf 170428463366166) (lf 122610110881991) (lf 132507192107217)) (node (node (lf 86441664369572614550798358) (lf 11275477032) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139650796044462) (lf 53332690001951) (lf 141303889133792)) (node (node (lf 127005338443943) (lf 14631256122) (lf 127005338443943) (lf 127005338443943)) (lf 1646665) (lf 15839592612) (lf 3522857))))) (node (node (node (node (node (lf 286739) (lf 3211569) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 136351925076026) (lf 1384489) (lf 1384489)) (lf 1477220814650114056) (lf 61029808365607)) (node (node (lf 1433735) (lf 3318163) (lf 1433735) (lf 1433735)) (lf 3288719399) (lf 14966989007) (lf 132507057873069)) (node (node (lf 1253401) (lf 11275378728) (lf 1253401) (lf 1253401)) (lf 101716906541208) (lf 118761685827734) (lf 141303419363505)) (node (node (lf 10671579287) (lf 13422362641) (lf 10671579287) (lf 10671579287)) (lf 4228358177) (lf 12913153249393488019486) (lf 3227907))) (node (node (node (lf 172037) (lf 3522875) (lf 172037) (lf 172037)) (node (lf 101716705222821) (lf 131955623329876) (lf 101716705222821) (lf 101716705222821)) (lf 7969930299079227113608) (lf 16712016103)) (node (node (lf 1543675923) (lf 3441003) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 62128917192777) (lf 69826438324327)) (node (node (lf 7969822190145161576584) (lf 15436128358) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12550758555) (lf 136903762026697) (lf 3080313)) (node (node (lf 123705863954585) (lf 16643981329) (lf 123705863954585) (lf 123705863954585)) (lf 13624729795) (lf 140202699579599) (lf 3260685))) (node (node (node (lf 1122313) (lf 3408201) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 126458870415456) (lf 102815948431523) (lf 102815948431523)) (lf 1053955576194228418) (lf 136905372803241)) (node (node (lf 46732801122323) (lf 3424627) (lf 46732801122323) (lf 46732801122323)) (lf 132503030833321) (lf 5704933395) (lf 132507192058031)) (node (node (lf 2214830101) (lf 12080021511) (lf 2214830101) (lf 2214830101)) (lf 499741) (lf 122060556427466) (lf 884796)) (node (node (lf 1400995) (lf 139648178307096) (lf 1400995) (lf 1400995)) (lf 7822338331541218279556) (lf 141302345490653) (lf 3277079))) (node (node (node (lf 1417373) (lf 3473749) (lf 1417373) (lf 1417373)) (lf 7315267629) (lf 15906513101) (lf 130857723322570)) (node (node (lf 7822230218758660702340) (lf 3383707) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1387141674136010772) (lf 120960776315028) (lf 1974385)) (node (node (lf 1302559) (lf 15704342535) (lf 1302559) (lf 1302559)) (lf 8523341855) (lf 123709890977997) (lf 140754603065534)) (node (node (lf 1368103) (lf 117659824472116) (lf 1368103) (lf 1368103)) (lf 127007486189767) (lf 9445746397715736690848) (lf 3178789)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 10920688686960707141640) (lf 14631370824) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 119310502125765) (lf 1612349146651181094)) (node (node (lf 1695919) (lf 3440993) (lf 1695919) (lf 1695919)) (lf 4228243499) (lf 16040714443) (lf 16175177901)) (node (node (lf 10330320810210796666888) (lf 12483338298) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1531963) (lf 119311441764553) (lf 132507057660081)) (node (node (lf 14966579351) (lf 14362001425) (lf 14966579351) (lf 14966579351)) (lf 175926021685280) (lf 140202833862875) (lf 3416479))) (node (node (node (lf 1220741) (lf 3440961) (lf 1220741) (lf 1220741)) (node (lf 6789194545579406164104) (lf 123159664394326) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8560262142083443753096) (lf 132506789404873)) (node (node (lf 5570224147) (lf 3244399) (lf 5570224147) (lf 5570224147)) (lf 1450033) (lf 123709085573321) (lf 69826438324271)) (node (node (lf 1270046982769180699) (lf 16107217008) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 4094124077) (lf 123709622395033) (lf 3080313)) (node (node (lf 1008894837821472912) (lf 92369177608216) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 46734412128323) (lf 9371954918370892693662) (lf 3211535))) (node (node (node (lf 110512261243017) (lf 3539273) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167055019) (lf 139653010145376) (lf 129205167055019) (lf 129205167055019)) (lf 5436448837) (lf 1925227)) (node (node (lf 46732801187861) (lf 3252619) (lf 46732801187861) (lf 46732801187861)) (lf 1080961228892078224) (lf 1744981) (lf 131407411994831)) (node (node (lf 6241361941) (lf 13422362631) (lf 6241361941) (lf 6241361941)) (lf 103916332548268) (lf 120960977551514) (lf 2089087)) (node (node (lf 10773096719422698307588) (lf 116559507521576) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 47834058006599) (lf 141302345490641) (lf 3473689))) (node (node (node (lf 253969) (lf 3408215) (lf 253969) (lf 253969)) (lf 11879686315) (lf 8707854109071898132676) (lf 130857655943338)) (node (node (lf 2080579607) (lf 3506559) (lf 2080579607) (lf 2080579607)) (lf 101716973625493) (lf 1761367) (lf 1657386792662171728)) (node (node (lf 6375612447) (lf 16643981319) (lf 6375612447) (lf 6375612447)) (lf 69823216705583) (lf 123709890928845) (lf 141304358969585)) (node (node (lf 56628003282983) (lf 128654940913716) (lf 56628003282983) (lf 56628003282983)) (lf 127008023044291) (lf 6913024035) (lf 3162407)))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 1335431) (lf 1335431)) (node (lf 1333091880732491784) (lf 131954818023496) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 128107668906183) (lf 131407277777095)) (node (node (lf 270353) (lf 3539297) (lf 270353) (lf 270353)) (lf 7449600047) (lf 8781650092566125297862) (lf 69826572574827)) (node (node (lf 1261025489527668744) (lf 14228168788) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1414163272302936090) (lf 136904298930391) (lf 9445818464107210014896)) (node (node (lf 2214846489) (lf 15033171985) (lf 2214846489) (lf 2214846489)) (lf 1597507) (lf 123710025162911) (lf 3547567))) (node (node (node (lf 73735) (lf 3547567) (lf 73735) (lf 73735)) (node (lf 8560118009301034123400) (lf 136353804124246) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 120410416455883) (lf 128108608430249)) (node (node (lf 10403094675) (lf 3375473) (lf 10403094675) (lf 10403094675)) (lf 3288703017) (lf 132506252353741) (lf 110621361578709332567638062)) (node (node (lf 120409073885339) (lf 17046741118) (lf 120409073885339) (lf 120409073885339)) (lf 33539064504349) (lf 8265118743802991411352) (lf 136904835801273)) (node (node (lf 6644080675) (lf 116558433779736) (lf 6644080675) (lf 6644080675)) (lf 117111478853827) (lf 53332690051105) (lf 3326223))) (node (node (node (lf 237585) (lf 3178833) (lf 237585) (lf 237585)) (node (lf 1053944578930204834) (lf 139653412798566) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 7315497029) (lf 13355938164705535475754)) (node (node (lf 117108257235091) (lf 3449251) (lf 117108257235091) (lf 117108257235091)) (lf 1532067) (lf 1531274456545771540) (lf 140203773452495)) (node (node (lf 12684861595) (lf 14362001415) (lf 12684861595) (lf 12684861595)) (lf 516155) (lf 6510321749) (lf 210015244501054)) (node (node (lf 99517413499043) (lf 126455112319016) (lf 99517413499043) (lf 99517413499043)) (lf 56630687948871) (lf 123709890961569) (lf 3195163))) (node (node (node (lf 385055) (lf 3539287) (lf 385055) (lf 385055)) (lf 11879686309) (lf 6376005711) (lf 62129722712109)) (node (node (lf 5838725143) (lf 1089543) (lf 5838725143) (lf 5838725143)) (lf 20804255782) (lf 1540282755446358038) (lf 1657386792527724592)) (node (node (lf 4228112407) (lf 10200743953) (lf 4228112407) (lf 4228112407)) (lf 140200551866543) (lf 1826911) (lf 141304291852528)) (node (node (lf 6912598055) (lf 109963645616186) (lf 6912598055) (lf 6912598055)) (lf 8486466154191170060422) (lf 15637979301) (lf 3424553)))) (node (node (node (node (lf 1597603) (lf 3522871) (lf 1597603) (lf 1597603)) (node (lf 128104447402149) (lf 14631469140) (lf 128104447402149) (lf 128104447402149)) (lf 128107668906181) (lf 127558852591782)) (node (node (lf 1319057) (lf 3457383) (lf 1319057) (lf 1319057)) (lf 16040468655) (lf 62128917192783) (lf 62129856897103)) (node (node (lf 6789122479188201341064) (lf 1785989) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12685107355) (lf 136903762043033) (lf 9445818463007429755056)) (node (node (lf 6509830173) (lf 15704342545) (lf 6509830173) (lf 6509830173)) (lf 5570617411) (lf 140202699612375) (lf 3227913))) (node (node (node (lf 1122439) (lf 3342661) (lf 1122439) (lf 1122439)) (node (lf 10994520702001000833058) (lf 15705260138) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 120410416439491) (lf 16712016073)) (node (node (lf 1269907) (lf 3506545) (lf 1269907) (lf 1269907)) (lf 91882494582086001678942224) (lf 8855446076609906966672) (lf 132507192090831)) (node (node (lf 837756402579759250) (lf 10200743943) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094074925) (lf 122610379350219) (lf 136904768684216)) (node (node (lf 11476967587) (lf 126454038577176) (lf 11476967587) (lf 11476967587)) (lf 117111747322053) (lf 1585320401457348640) (lf 3227925))) (node (node (node (lf 9887797121271134814212) (lf 3227987) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4094009387) (lf 136355548954736) (lf 4094009387) (lf 4094009387)) (lf 14832738507) (lf 131407546245323)) (node (node (lf 117108525703317) (lf 3187075) (lf 117108525703317) (lf 117108525703317)) (lf 169328817643556) (lf 121510599237781) (lf 8855513644349823500462)) (node (node (lf 12684861589) (lf 15033171975) (lf 12684861589) (lf 12684861589)) (lf 516143) (lf 6241820749) (lf 141304358887615)) (node (node (lf 11611218085) (lf 139649252048936) (lf 11611218085) (lf 11611218085)) (lf 113812943986883) (lf 9445746397716005191888) (lf 3178785))) (node (node (node (lf 1302673) (lf 3162463) (lf 1302673) (lf 1302673)) (lf 15906349229) (lf 7449731143) (lf 7584194605)) (node (node (lf 118208171532435) (lf 1187973) (lf 118208171532435) (lf 118208171532435)) (lf 101716973658265) (lf 122609976533143) (lf 141303419363561)) (node (node (lf 10805829787) (lf 12080021521) (lf 10805829787) (lf 10805829787)) (lf 139650796044446) (lf 69825498701903) (lf 3162371)) (node (node (lf 127005338427555) (lf 123157785346106) (lf 127005338427555) (lf 127005338427555)) (lf 44535120453701) (lf 15570862244) (lf 3162411))))) (node (node (node (node (node (lf 548883) (lf 3309873) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 139650460008506) (lf 26940786663461) (lf 26940786663461)) (lf 1477224663142154248) (lf 56631493189671)) (node (node (lf 1695879) (lf 3342687) (lf 1695879) (lf 1695879)) (lf 4228259887) (lf 16040730831) (lf 15906726093)) (node (node (lf 18143619768341) (lf 12080021509) (lf 18143619768341) (lf 18143619768341)) (lf 136351858458792) (lf 999917878962077846) (lf 141303419347177)) (node (node (lf 12819095707) (lf 13422960712) (lf 12819095707) (lf 12819095707)) (lf 4228259873) (lf 12913288357932668928030) (lf 3285391))) (node (node (node (lf 303109) (lf 3350935) (lf 303109) (lf 303109)) (node (lf 97318121808009) (lf 136353669906516) (lf 97318121808009) (lf 97318121808009)) (lf 8560226109437932765320) (lf 15638257865)) (node (node (lf 1812111379) (lf 3195245) (lf 1812111379) (lf 1812111379)) (lf 16040452263) (lf 101553310987325458780586000) (lf 61030076833871)) (node (node (lf 7969822190145161560200) (lf 15704342533) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855787295844155546) (lf 119311307448473) (lf 3080313)) (node (node (lf 123705863938201) (lf 16644186232) (lf 123705863938201) (lf 123705863938201)) (lf 111063963566275) (lf 140202699579551) (lf 3293453))) (node (node (node (lf 40134926082057) (lf 3424585) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204227498147) (lf 128657893703776) (lf 129204227498147) (lf 129204227498147)) (lf 1679437) (lf 132506789159081)) (node (node (lf 29139004497941) (lf 3473779) (lf 29139004497941) (lf 29139004497941)) (lf 797232803100295312) (lf 5839151171) (lf 140203907735759)) (node (node (lf 4093911069) (lf 12080701492) (lf 4093911069) (lf 4093911069)) (lf 4094074925) (lf 999920078253801626) (lf 753724)) (node (node (lf 1351717) (lf 98967321215016) (lf 1351717) (lf 1351717)) (lf 1630279) (lf 123710025179345) (lf 3375385))) (node (node (node (lf 1679517) (lf 3490133) (lf 1679517) (lf 1679517)) (lf 4094009381) (lf 14832738501) (lf 130857723322538)) (node (node (lf 7822230220957683957892) (lf 3408255) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12416622757) (lf 118761551593620) (lf 62129856946257)) (node (node (lf 2214846491) (lf 15704580202) (lf 2214846491) (lf 2214846491)) (lf 4228341807) (lf 123709890977949) (lf 140754602934462)) (node (node (lf 2751782947) (lf 14631206964) (lf 2751782947) (lf 2751782947)) (lf 127008023060679) (lf 9445746396616225063072) (lf 3195173)))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 1335429) (lf 1335429)) (node (lf 1333091880732508196) (lf 123158724870216) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 128106595147973) (lf 1612345298024710182)) (node (node (lf 927837191354318982) (lf 3473761) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468971) (lf 14966972615) (lf 1080994218401956012)) (node (node (lf 1261025489527685140) (lf 13422362629) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 34638710399019) (lf 136903762043093) (lf 141303419314353)) (node (node (lf 14966841503) (lf 14362484822) (lf 14966841503) (lf 14966841503)) (lf 1441185969645944864) (lf 123710025195679) (lf 3449251))) (node (node (node (lf 1351813) (lf 3473729) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123428) (lf 126458199326806) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1663051) (lf 132506789404841)) (node (node (lf 5570256915) (lf 3285391) (lf 5570256915) (lf 5570256915)) (lf 3288719401) (lf 132505178595529) (lf 69826438291535)) (node (node (lf 1270046982634954770) (lf 16643981317) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 4094124061) (lf 136904298930329) (lf 141303956185305)) (node (node (lf 1335331) (lf 98966247473176) (lf 1335331) (lf 1335331)) (lf 46734412161093) (lf 9371950412022486253726) (lf 3244303))) (node (node (node (lf 6198790635083801870468) (lf 3162443) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167022243) (lf 128658296356966) (lf 129205167022243) (lf 129205167022243)) (lf 6241787981) (lf 61030211084331)) (node (node (lf 83417800140907063963435012) (lf 3375481) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1532085) (lf 51132995624981) (lf 131407411994799)) (node (node (lf 6241624093) (lf 13422878792) (lf 6241624093) (lf 6241624093)) (lf 103916332548252) (lf 122060489179290) (lf 69826438225983)) (node (node (lf 10773132750418941878276) (lf 117659019165736) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 56630151028807) (lf 141302345490593) (lf 3490073))) (node (node (node (lf 385041) (lf 3424599) (lf 385041) (lf 385041)) (lf 11611234469) (lf 1695823) (lf 1941613)) (node (node (lf 47830836387863) (lf 3539327) (lf 47830836387863) (lf 47830836387863)) (lf 846777897163456660) (lf 47834326425623) (lf 1657386792662171696)) (node (node (lf 2080595991) (lf 16644104312) (lf 2080595991) (lf 2080595991)) (lf 69823216705567) (lf 123709890928797) (lf 141304358969569)) (node (node (lf 6912548903) (lf 131953475846196) (lf 6912548903) (lf 6912548903)) (lf 127008023109831) (lf 7181459523) (lf 3211559)))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 1597575) (lf 1597575)) (node (lf 97318121824421) (lf 136352864600136) (lf 97318121824421) (lf 97318121824421)) (lf 128106595147913) (lf 130857454854342)) (node (node (lf 401425) (lf 3359079) (lf 401425) (lf 401425)) (lf 11879702699) (lf 1712209) (lf 62129856929871)) (node (node (lf 101715094462613) (lf 14362001413) (lf 101715094462613) (lf 101715094462613)) (lf 1414164371814563866) (lf 123709622509721) (lf 8892402629997261095088)) (node (node (lf 53328528793625) (lf 15033573472) (lf 53328528793625) (lf 53328528793625)) (lf 4765294659) (lf 140202833862863) (lf 3383707))) (node (node (node (lf 188423) (lf 3178821) (lf 188423) (lf 188423)) (node (lf 8560118009301034107016) (lf 139652339056726) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 120410282221763) (lf 16712081641)) (node (node (lf 1220755) (lf 3441009) (lf 1220755) (lf 1220755)) (lf 62125695672361) (lf 132506252353737) (lf 110621361574202983892762670)) (node (node (lf 120407194820755) (lf 1187847) (lf 120407194820755) (lf 120407194820755)) (lf 4094124085) (lf 9150562459341049888920) (lf 140754200363224)) (node (node (lf 2886000675) (lf 117657945423896) (lf 2886000675) (lf 2886000675)) (lf 13490495683) (lf 53332689952801) (lf 3424531))) (node (node (node (lf 368657) (lf 3211601) (lf 368657) (lf 368657)) (node (lf 1417261) (lf 131957099724906) (lf 1417261) (lf 1417261)) (lf 7315628109) (lf 13355938164705535279146)) (node (node (lf 117108525670547) (lf 3473785) (lf 117108525670547) (lf 117108525670547)) (lf 1532051) (lf 1531270608053633044) (lf 140203773452463)) (node (node (lf 14832345243) (lf 14362402902) (lf 14832345243) (lf 14832345243)) (lf 4228341807) (lf 53332555767837) (lf 1720444884026638398)) (node (node (lf 11611185315) (lf 128654135607336) (lf 11611185315) (lf 11611185315)) (lf 98530627489893313900199942) (lf 141302345474257) (lf 3244315))) (node (node (node (lf 647199) (lf 3195229) (lf 647199) (lf 647199)) (lf 15906250925) (lf 7449747535) (lf 7315742797)) (node (node (lf 84023517438318590189256710) (lf 139269) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 20804255766) (lf 1540278906820018198) (lf 132507192107241)) (node (node (lf 6375596055) (lf 10201735192) (lf 6375596055) (lf 6375596055)) (lf 140200551866527) (lf 53332690001999) (lf 141304291852512)) (node (node (lf 88859811084653856798556166) (lf 116560715481146) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8486466157489772093574) (lf 15906414757) (lf 3457321)))) (node (node (node (node (lf 873787397950718084) (lf 3359035) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716705222823) (lf 123159530176596) (lf 101716705222823) (lf 101716705222823)) (lf 119310502109321) (lf 1071984270166769830)) (node (node (lf 1450129) (lf 3506535) (lf 1450129) (lf 1450129)) (lf 11745452199) (lf 53331750395977) (lf 62129856897071)) (node (node (lf 7969714099905612644488) (lf 15033171973) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819325099) (lf 123709622493385) (lf 811091)) (node (node (lf 6509830169) (lf 15704662122) (lf 6509830169) (lf 6509830169)) (lf 6644359235) (lf 122610245099679) (lf 3178765))) (node (node (node (lf 1237127) (lf 3227975) (lf 1237127) (lf 1237127)) (node (lf 10994736874783114616866) (lf 16107913328) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 129207314800843) (lf 16712016041)) (node (node (lf 1220629) (lf 3539313) (lf 1220629) (lf 1220629)) (lf 97318524526761) (lf 8855446076609772716176) (lf 132507192090799)) (node (node (lf 1286173) (lf 10201653272) (lf 1286173) (lf 1286173)) (lf 4094074909) (lf 122610379350171) (lf 1153058409375531192)) (node (node (lf 1351843) (lf 128653061865496) (lf 1351843) (lf 1351843)) (lf 13758963909) (lf 1585320401457250336) (lf 3277077))) (node (node (node (lf 1286289) (lf 3375445) (lf 1286289) (lf 1286289)) (node (lf 7315234859) (lf 139654083887216) (lf 7315234859) (lf 7315234859)) (lf 15906480331) (lf 131407546245291)) (node (node (lf 117110136316053) (lf 3219847) (lf 117110136316053) (lf 117110136316053)) (lf 169328817643540) (lf 119311307415701) (lf 9372026984762365821102)) (node (node (lf 14832345237) (lf 15033491552) (lf 14832345237) (lf 14832345237)) (lf 516127) (lf 6241820701) (lf 141304358756543)) (node (node (lf 12148088997) (lf 102266661453876) (lf 12148088997) (lf 12148088997)) (lf 118210990497987) (lf 8302034753247350751392) (lf 3211553))) (node (node (node (lf 1433745) (lf 3211615) (lf 1433745) (lf 1433745)) (lf 8707709976289488486564) (lf 7449862223) (lf 13429734148749316948012)) (node (node (lf 711652314142883974) (lf 10200743941) (lf 711652314142883974) (lf 711652314142883974)) (lf 136901614280873) (lf 122060287959238) (lf 132507192074449)) (node (node (lf 10805829783) (lf 12080783412) (lf 10805829783) (lf 10805829783)) (lf 139650795946142) (lf 69825498701855) (lf 3187075)) (node (node (lf 783718705347707014) (lf 126456320278586) (lf 783718705347707014) (lf 783718705347707014)) (lf 40136939708425) (lf 15839297700) (lf 3244331))))))
set_option maxRecDepth 524288 in
private def p2470943 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21243e781150326067c48f87b51266164c5a28b1d1226144c26c890f0aa214242f183c7092e100a3dac023004a1ca446c87930f9e04540cf88cf0f2e238c40987b4972300a40118be296b700a40128b5a91ef1fdc07488f6971f0bc41c848f7925e245c014802500461ca446b88d90f221e4c42487cf022a067c48f8b8f0a2617244878ba90a111ed647b88f106c21d4c3aa82f508fe161414988870f1701ec3c587b4971f008c012892f0e5223643c987cf022a2e3c48b47878f621e1c4418584971f067c5f047f781e21fda5c6c33706252dfe25285be95f7225c4728842909700a401187f10ff21e5c3c988e310961d5427884048fef245c3fb850f1226145457d4b5d908a1fcc014802700462e3c1088409120612945bf47f781d2245c5c687f695f72bec48f47f78fee244c5f08afb805200940118be48fef00940118ad70a0a15d43fb87910f9a04540cf891f168a24cc1b08afa8fef1cdc28283c70052008c3fb8849080a243c5c88b5c95f70f1c57d4ba187420fca57dc02900462bec39b86310c92248c48181ef17412e3648b80e9005200940118b8d12661dbc48f819f022a1f243c6886117022b5c5ad8912971b0d8448b8029004a008c5c685150a1e247c4898be5833e04543e4878d10c22d6a5c6c029004a008c5c689330ede1db448f892b033e04543e587cd0f1e1e44416884907220e3415d83411206241c5c3890f17c712942044b8d922e03a45c68be1963a247a5c6c0250046067c08a8b8d0f8d2f7e345806a97bb08443fdc7950ff52f6e340871697b31abc3a84bd791aa1fd25eac57d0eb12f4e337874497a30f042fc4bcf8d161c725e6cb6f12252f2e2bc8754979316945e3c6d50ec52f161f3861697871d445e0cb1511112efe5d887c8977b0a940474bbb8f1e223254dca9b11c52ee63158736976f2ec44154bb58f9e1e4c46c8728976711dc3a84b5d804e008c3248b5c976323844054baf960e1d425c7c02900462e3c2048bad894a24aa5d5c5890a052ea61e38404972314645c84ba795161fc25d2c8d91747224c3e74afb8eaa243c57d88ec95db2bb43a94ba18e6e190c3188b9b1256248c34d8752973f164c3b34b9d8c861cda5cdc8e917331e3c40b82f48a0f2d443aa89230aea0f9c2834b978d4a184a5cac81311ca20a25c8c73715c62e425c9c78f11a51f4e46e87d2971f18ac3228b8f12452e464918649171f07bc4814b8d8f2e238c5a38754971720b45c4c78f11a61c9a5c3c649163d2e163aa847f0ea51f5646f87d49707009c01181ef042a248c15d862b12552e062ce891a96ff19144954b7d888215325bdc72916f32c5c3aa4b7789e611f43a84b758d421d425b9c79711c61d525b6c027004a0d04172880916da202a5b8c7f707161e444174b6f805200945b34b6d8f2e1e34471882b0ea60e2c374874496d71b1c258871896d3077c32085fa96cf130426b4b6586621d1a5b1c80f04222d863c887f696bf166c21f854e96bb08444814b5b8aaa13625acc5750ea12d5e360876496ab143c39e4b538a1e1cea5a1c51516852d463b987530d3624aa5a7c5190e6d2d36013802505c20bd45a5ca8b10112d263c68898968f15d42814b458a162d0e2c9850295ef2bdc1084b0996121fda5a0c59f0a112cfe5428812967b1a4430c4b3b95820b7259cc4410a9d2cde2b18548966b14545724b3196622182599c79711c61d4a598c78d165f23443944b2d8e562344470880b05c12cae3c98866965310141e38504964f219c592c89310212c8e4228b2191c2218258fc2ff0e792c76281858912352c6e34d8b198e5a1d4c58bc8cf162b23944714b138e5a182c588cadb119d2c3e2ce8508961b0f3c3054b0b90922c2645d88d6960f2a144714b058622207e3cb881e95ef2bdc3fb4b03804e00941704b01878210b257fcaf90ff12bf6312873695f7101457cc79310952bde3c888d70e592bd63bf87d302552bce292873695e30f54279847f0c152bbe4378aed91aa23a2575c3e70c392ba63d7883f919a20fa573c3d108092b063958ac110152b963b9873695c70f9c28c850495c31f64400c8af10012b7e19b82dc95bb202456dc8e5112d2b663b7852f0e752b5e287850295ab238c47487970f1e2024414881705be0e3408382f695a717f42fd84690d1a01aa568c5fd0bf611a41e24ac789222b1a567c6d70922023a566c24f0cd92b2e0fc86330c392b2635c866c958f0aa40474ac58eda1d8a561c31d0a912b0647088d0957f1c9c5254abd81ea03cc5594abb9376032c4f44ab985ea183455bc819156b22ec44e4ab383e607d4539ca7300152ac616e8aaf838e17fa556c3770b4e1daa555c0bf05c12aa609d8548954f03c417b4aa583de0bd2551c9bb0a62283a550ca9b10d52a7e2358664953b1e3440582de95371e5c42f4a998bfe17e431f81e2952f1eb43c1c05d0f061e8254ac6930c191df63be800a952711043354a91801601743be88dd0f3d2a3e39582f5151b233c545c8e510252a0654087aa951313cc543c86b150b1e5c541c8cf0e492a0646e885494ff10fc53ec5a10a8929ee1b5875294f30d043a24a7787ce13fa1eec3dd14eb10f41d34a7380f61e0446f87ac94e31eb403d4a6f918223944674a6d87461992535c1f90c3929a6026823294cf037c2734a6583be17f2531c02d016a054c09e807d00d5) (q (ReplayFast.packedGroup 6 0x1ea5ddccd317761c9266dc3e70c6214642154cd98a321cf266bc727134d335606582e099a712942dd4b4983de1c843068b49118533461b08b9b16b9333e474881791aa205a666c8e91997235444d4c27984e1caa664c6950cca267a663c729198b233c3cb88e316b921ae1e884a509e621ac3cb88890b75330e03088fd037e078a660c8731126206a460c79711821c8265fc86d11c2230a550c4f31542134a65ec19f0e5216f45ddcbbb11a532ee02386250c6e266c4d181ef19730aec1094cb781e2067c27a886b0f2e22242de4cb58982032c64d8c929967067c2de4cb1898232be54384f4995b212c4674c9b9936217a655c79710d613d264fcc9f05bd32a615d86ee994f1d0c2ba85510bc532962c685e2994713042694ca196960bda64fc84b1011327634a875099371e5c4358c9981e213d264bc6910ec5325617f87389927130426a4c91963a266a3cfc05d08620d3c3cf4c8f898229be3908a6f0e552dfe0cf8b7e991b11142a74c8b95820b92419c8ef071a1e563ca8832991307bc4bd4c878d4a182a642c695190715e43a84c81833e305a63fc0f112ed31f60f7860c98f712943764c79894a1bd263bc3d10c1d31d6352860c98e7131c3be4c718aea1512637c0f1022131b60788c6b86aa0bda634c5550e85319e2a883a909d131960f7860e98c7130c2628a90951b1cac54682f68f1f1cb4469878f06aa20b41c64c6185a20b4c00f4c5f8226204e40988e50f8d31761b08c5b85ea2bb440b4c598d22185a62bc36105f5315627b83ff0221314e0cd80c7021d1e0646f878098a3067c1c94a97952e01ea627c267189b09841c54c4b878e13da624c0f109ed311e07882f895f72bec2004c4586be03d417b4c438cb61954225843098831a945b64c3f83320d7c1c84c3d818e0b7a5b3c0cb16cd30ee3068a85950a225a61cc19f0b7d30de195838c986b067c0894c338f3e0172618c5750bc530be4d58695134530b626080cb09a91dfe2c689928efb1dfc3be4c2b8b12264a614c3d109e5309e46c8b2b09a922c61a08746909f032c16f47b38ce21d0a359c07b0d661ecc44288b08eaf0d6c3ab434f91ba213a1a6c34f00ca0d32612c79711c629ea5e7c4b5179d308e05d80fe9843119423085f8983f1b140fe861898030fbc6004c1d88ce0f1260dc01d07da185c30e86c503fd3066362871a982f011c08a4c15946e143c5144c138a06104c2844c1187ca185a607c8f911e61b5c36a808e981b14442824c0b8c5a1862604c57516b9301e1db85fc980b1c7414e8712979b2f344894c039662135a424c8bb10913006361861697ff19bc2fc4bfd8d222eba5fdc1e50c412fe62e7812497ef0f1c3104bf5878213aa5f9c61917e30d545f7c1e505e92fb61b58bca95cf00a40118ae697d70a241c84bcd8e522dbc59088d097070ca43a34b6d86c21d4a5a6c3c109cd2cce180873a90c30c0439c47f58f2e21ac27947938a3a1cf23c6c69b1665141e4978b4d0f2223fc283890716da245c3c9802900461ce439d85310a5e2f34487891f10c21e344228b8308111e4e01380250606240c170880b10221e343c987f310ce1fd439b8bcd8a522f325c0c6bb15892db63c888ff0a3a1cec3c888ff0a3a141c4838027004a0c0c48182e110161e343f987370feb009c01187f4969b24bc283890717022d3448f87730ede24ac499836116d92fa63c6880b15bd2d3628389070f2223fc5a6852917c6244a5a6cb4d0a0e241c013802505c2202440587970f1a238c3f9882b17ca24cc5f4873d0c7e240a5a6c507120e1e4447f8027004a0c0c398890305c2202440587970f1a238c3f9882b17d224cc1b08b4d0ea607940f786910c32248a5f4c02700461db449582bb041a0bc45f3c34107152f962bc8b5c970324bc5c0891697c70d045d6c5550e8d2e0e31b8bac97031e4447f851d0a0e241c0748027004a0b84404879711c6140c2ba8b5d170224ca5aec3610ea92d462bc8bcb15372bbc279486f91aa21ba425c8e510d5141e283879111fe0c044258739153624cc56c891f0e7614a42988913121e2dbc430878d16b92a6e3c888ff06c20c0454d873a9097141c5c1872f109624cc3b6892b0f2223fc18080e911f223cc0138023004218fc48182bb042a1fcc3c6886116de244c06f81230c7a014a425c5071706009c011836117c61dcc31f892b12060aec10a87f110961e5c48788e30c622d444914be38e9a2f8631b877897071e4447f83010052008c5c1893315b21db448f892b0e7a14a42988913121e2dbc2aa84a510c21e34422888b080613c42dd4b838f2223fc18083610e7a2a6e294852f1226247c5b78a9b17951fd65c182108a0f245c3c888ff0602147439e873b01d223e401380230a0e24cc56c876d0fea247c495891316b621843c687f30c7e240c5d9c2bb0429141e48b879111fe0c0428e873b0a0e1cf23fac30115b2147406f8ad7024213942d3815b0355141e1b0874d0f2223fc28e80e911f223cc0138023004218fc481863712561de415d82150fe21fd43cb878f11c620b4283839100a6064c092479181e21e425d4c1df0c7617ea596c5e9163b0f4430548f7804e0094596487d83be18ec34085fa8fef0cc418947cf88ea2eca3c8c0e90fee24bc07688f70f211ed646e887c8f23245c014802500461ca446888d711b21e343c8879310c2) (ReplayFast.packedGroup 6 0x1ee3d8807a80bb1ea402e47a38f4601723c4c7a500b9002e3c4800a8f0b1e140054c1b802e306a55ec03715792ace01c8ab29b87010c6e14d5f802e357a723c69316592e5e2f48b969beb0c0c6fa4def860637ba567c043159d03de01b80f6857b025c15e41a1812a0682068c02501a1073e01381ce839b009c0e641f7807207da1ebc03b07ad0f6e01d83da87b300ec1ec43b180520ec2253c099094d012e011804a8093008c02444ab813212aa254c0990951033e01280ce9c8718f466c4db9813e390a611c0a11b712f6e3118bda9743010c5d04c1d8062307225fc03f18450fe602183f887e3010c1f843f580860fd21fbc04307ed0fce02183f280a700f402944bd814212fa25cc0a1097112ee05084bc81c7028425d402d805a038a072c02d01c9039e01680e6858f027c16342cb813e0b2a166c09f059906a604e81a8835b02740d6404f807a013a028c03d00a12b1e0218ac681ff00fc07f4101807e04020ffc04103fd040e01f8102878b00c41e242c9813e0b220d5c09d0355080602082008407010410141e3805e078a6f8c02d1be1368622d8da09c8b18fc39e4e4384da0b22720c1610ae601a41a84e3f887e151271ec43f0cd538ee1a98b189c73166c2a24e3791c61d4a71ac43f0cc938ce38a84870e3938c630e8e2f83ca316a716c43f0d9a1992715c0d302c538a6026842a9c4f10fc24a4e2587421872711c21b084d38861b887529c3f01340934e1d83ca0f1c30e4e1b919e2c5464e4e0d85ba203646a880c914707742fd47ad91c2228a3d0ce0f0d5601ec3d688df0f42383433c867700b9386612082aa9c2f1a1c332845b0bf13856341868500d51eae3d5807a9c2709cc1294e1187a237521d9c40708120e5c1d94e0f8ab60d243a34e0d8e8a1d0c1a483470ab20172705c29505260bd2704c3730afe1d52063c0c706920b7a442c14d05bd1e1e3c3807a8f4f017444287a69c0f2e2445b4e058ce21d12701c3a9080133d62528cf51905380607882f9198213e26ffc1e51bfb03a417c47818f02002a6fdc5510a8920ee466883a9bf31a6c6414df7817e0b7a41cc8df107137d632485310e7d37ce32487389be302d40a980e69bdf013429881249bdb2bbc64c4deb8a621cf26f4c6cb0ed5379e2bc8bae9bcb07cc2f6860c9bc7117c3474de18d4a1d42540ca8100f5377e1ef85049bbb19c45114ddb87be13fa6ecc59d0ed537566ea860a9baf18fc39c48e58dda225e47288969177192466c489d91761a4444e86109bab1c7c27b4dd3877e17e26e8c66f0de92f7e3468bde9b9f0dac189437d8316063c56b437b86fa02241bd4dcd87a2372e3928cad09f13726446855b1adf35bc3a34dc786e637162c1875495db33d453d489b8c222bb444d4dc387e2120c24887169b8311cc2794dbf894a1a4c6dec6710dd936ee1988a0095a32b4401885fc9b73119425c4db786aa0bd26dac645192936ce1fe85ba9b6307bc55cc5e9157136be0e985fa977b01045de4dad8d9236ae1ba8764973b14645ce4da992b6023a6d3c6370c01369628784e49b4725bc0474cbf8e4232fc64c4d8387a2360a3d5c8dd0f5536861d184449b3f29042928a0c9b3b1c8465f84f29b371dec3b14d9983960cf416e4d979a9a13ca6cac19f071933ee67d89a29b271db439b4d919a061c5a6c7c2bb0de936362a88b649a3b028404d83c707a234726c5c1ef0c21362615d86f29b0f2ffc3a14d8590e231226c1c8c311c2226430548c391861c825edc0a1013e1ae45ed4d3f8a4a34fa431c8d510c5360636587629aff0cc43a44d7d8aa21eca6bdc2e70bf935e61db8c6090cf219c449881105b91f2e46a87ca9aef1544458484791aa211a6bac50d14ed35ce38c8d718d222db26b7c1470b7935b62f486a518f935ae40b82f6903b20d440e4d698d22355a6b3c01b017232326b2c07d00be358e05e813c9ac32c2c2004d5f80360fb407f850890171c9446888e11016032c6aec34105bd356e348866698c323f449d8c609ab31a6c6abc72511a7234c46a88e916d935562528d53833e17026a8c6c10ec5353e279860b1a9b2ad44384d4b8142026c49d8081085610b41da83f8962f2c5c3a84d49917220ba664c6911991351e66687509a8b07e430c4d438d221d4a6a0c6250c3134fe31e8b009a7b34d44cd4b018142026c58048b9917622e269dc3d1094a100269cc6370e3934de0ef86290bf92c964338b2505bd2cc659884d29a6b1a6c1e88d3395361d42698c6290bf134be17886109a5b0bdc55e82f48f5f1ebc03d4c918d221b046808c909a5703c4694c3d109ed349e31185f89a4b18ec4bd4d23999e0bda690c5c11123224c4484d1f803604ec6464d1d884a261a68dc3410e9534663378d178aa21d0a68ac44115260c942a74d13877617e430a83a69a23027404d83010a5233b2687cc7f05ed343633785fa9a170cdc3a34d09859e25fa683cd030e39341642588889a0719bc3a14d018d821aec4cd85e9133d33fe2b1899299fb26ac663c575198d33ee34d875099f301f449d8117016603fa67bc55119e133d637688e391c6239647288b499e71b843324cf18e8e0d04198897f19df0b3c4c14ced81be049a675c69b175d33a63498ce78bd2182a672c3850b79338e18380df06151e5e3cb88e319bd338628e8b3299bf0d843ac4cdd8c4a1b82574c3d715d2))) (q (q (ReplayFast.packedGroup 6 0xb7c062812a9ea7131406284d49ea32ad43d44b778b022dda7a7c47d09e52a6e2c08a9b17b13d362aa8d0a9e970cdc46888cf17622084685874506660b7478382df08ae072406284cf18661e8c3c288c10fa61ff42f7812b047e0c52792c57d1e493d264f7869b13d53d1e4f6869513dd3d1606481149e870f1c2004f418c5a2f1279fc0e905ed3cf605282f6965715e478747d586560d6c40488111762207c58a8b2b10560c4c18887530eaa0e341c58173051e11fc0a082b50f5629c43c587dd18661f5444381a10256161406584c91926114c26b4f3b94921a545234f399d1e0fb45684f37838209425a3c81511ce0bdc3aa80e9168d3c561958f149e6b14c478d4f33898228da798cb2519253cbe049809704293cb61448293041d3cae1478a96875b130c1d684d29e532e4c4114e7185ee382c73880f69e4f0ea42ff4f258f9e16ea791cf0f131d3c861898f1f8252152278ec5191cf52b860958ae1047d3c6e31e87369e3314c473d4f17898617bc3d84f1581963654789cbb705bd3c4612386669e1f130427a4f0d865606641c64f0b81e226b26b7c5571add3c2626087b09e0f0cd4782c0cd05bd3c0e00b801300813c06023821288971954225865a9d6f17f42fc81bb1d6d3bfe3408ef89dfb1a242ff4efb808e102277cc6230bf51f5e477879511ce2084474880d06b60cac3eb4ef781a21ef43d74ef589163682775ceeb06253bce2f68a729de31ab43a94eef8d72185a776c69514f539de28e87370c4a18dc5228e7714913bae41288ee9dd3189431b8a450d362922773c5570aa61e0a772c69b14f5318e0e481cb18c53b8e42487cc9dc312946c44edf8aa2334a76ec4c3098a1df276dc5531d753b662ba80e915ad3b5e1cb83da9dab129434a86ec9da7143c39b4ed19332258454b4ecf8d4a3b363938c25984a233a765c6a514f53b260f681e914e53b1e0cb8ec58f5620da761c51109c53b063528bae9d7f23a45c98ebd8e4a290275dc49f0b753ae62fe85f91d6f09ec0f14eb5984212e2199c33303960b72759c2bb18a13ac655a88eb14f53abe25288eb1d5b22e46c44eab94ae12945094ea98c4a18dc74b84a514a11fd63fa88ce97871a6c5e18cd29d4f0ea4752c1c70bf93a8e0ff8ea1803a06ec5684e9f8f2a23ba5cdc97306d607bc5cd4e9d8bd20f446a74e9b8c6e17ea74cc2bb07153a5e312863d14211f5e16f83131b2a0e340a080a702ce04ac06887bd0fad3a561b582f69d270f445064e9189220fc2747c6250c2d3a3615d8c789d170eec1d34e898e52233c58a89729d0f120c25c4e8585621bca741c36f06da2a5a740c62b0e7139fe3de87a29cfb12942034e7b8c621cda73cc099012a16fa6d4c9931b5139de1958e75857623d2739c3b1001620f2738c7c30f5d39be41a88e69083002c4204e6d91ce25ca735ca43147215e45154e69848619a2733c485091e10aa732c35506620e2a731c4a3093a2a5a730c0f109f1397e02382149cbb2f7c03583c30bfd396e0fe86209cb3093c70a86669caf38543324e55811a122c729c66d11fa0942728c62d0c2d393e021803f0a0939364b989b09c97123c1fc4c758bd231d2724ca5b14be29546dcc6930ca5298e0c4813c92a7004448e895292e70dac3aa496f894a011c203496b89261b844b3c0890b59258e04380830b59257e37e87070cc9256e0c6810280a7026c0294957827a15324a9c3bb088213a433288fd0a9a1a1c531494f81e226e24a5c01d038a110c336493f927e27ea4a3c9430ae2138a4a1c4e702be138a48eccf70ad2247249fc745066e279a49dc26d0ccd24e602180410c4124c641a860f09df13bc17c492d8cce24a647d85fe924b199c490c5fb11f7071447d491d8a7a15ac47e806a9233149448ac6310e7924461aa838a921b0eec484c441074d241629289018c7a1cf247ec66504e619b247dc26f03c523d61aa81ef11e70bd4470cb950715237e53683c30886199200fc92d003d237648c88e091ab245446f48cd92422372465c93111a9232649a88cc918f24a446548c592222322461c909118d22be48088c4914f24944614893920a22ba43bc90d114d21ce48e8892904f23f443b403d91f621ca015c02b007900ce47a803280430084413408f852e36e2029c02b00a5013e015804e80a300ac028404b8126012a024c0930091012e01a804a809300d40244017802e023a00ac015011d004e009808e803f25ac00f48e192ae007a46fc953003d23764af801e91ab25bc00f48cd92e6007a465c967003d23264a7801e918f251c00f48c5927e007a461c963003d22be4a1801e914f252c00f489392b6007a43bc93b003d21ce49c801e810b021400f40838106007a021c043003d0106020801e807b00f400f40338066007a413c8f3003d021e043801e807f00fc00f405d904e0172005c82700151f8e41387e280f722bc03d4789915e1e223d2c8cd0f491e1646687848fd323343f447c3919a1f0a3dec8cd0f791e76466879c90bb237c453485b91be21da3f3c8df0fcd1eee46f87ba8997237426547fd91ba1ff23f6c8dd0fd91ec646a87b081632354058483591c2230a410c8e1104105ee41a817a904b20d441247d1906a1f423edc89310e51c8646587208f6f232439047b1918a1c823d4c8c70e41132e42d84ca8f4b2174265417b8fb605ea058c7b70161) (ReplayFast.packedGroup 6 0x7945fb4fe1808e10127efc1890a993f7603d87e09fb7054c05a802c9fb30cac6ca83131faf20844154ed7808e101c76b84089cfb00ec01a8e7d12993f561b58fc09fa7189c5e24335866a22127e8cee714e13f3e22b8782987b0cd461e4fc59dc60c427bac20b0c213b8e11c8666851f0a3c4f3828f13e627a477188e911ce205c4108b6506d63f341b5855b0ab225f44838c330fa60bdc7da87f69d0b1a8c7424ee3851e27cc7dc89e31f8a27a47ba8ee312e51f3e3e7847d080d3b8e2a885750af216d42d989e50a1e2b5c7698da509fe1cec27180e9017e0f1c08b83a9081e26bc4f0810f1dc610027e5c0e91d293f261ad8fbc9eeb25cc7ba8a7a9f8b0a3c7e288e917261c944f84fc5851e27c44f98fb913c627a47e28973138e1ca446b8b6111a220844be8945120e15d42bf857d0af227947e585590ab60dac3a98fc914e21e0c7e6c3390e8a097c1884fcb8af227942be857f0aea271c39488d710922d844be8945120e1d1c3a18339067619bc1b587530d223f24538878308a219ec33b845513de27b433388fb0bf618e477d89e09f930a24358829313d6084c6ba804713c13f1e2938f6c9f8b26bc4f88fb913c627a44b985750af22794288836b0e52233c7e1ca8b05ee03a42814fc183de2a3a7bac7470e860ce419d8f749f7f116425c4fbd866236527ddc97f0026005c00a88c29eeb27a42bc89e50afa15fc337897d128a241c3488f7514e21e0c33d867713de27b431b89249eeb1a4435886ad0d4627ac4f689ef0c563dd27dcc9e91f6315545b24f758cca1c4c6008bc51ee93ea62aa8a1c9f131e0c7d8428f851e3e244ee89a91266293419b83551c1e3ea44048a8b103e0c4c1888d0b0e8a097c2ac8fb78f121f6417b8fb582de02ac0954fa994522b04530833705be02fc70789a912e224cc68587450aa215646d284e509d228dc29485250752271450c80c1008e3dac26383c91f520ccc3d3880305ba072418983111ec601d40b98f771b392b065608d0b066e0b7c05f83331452383c4d489330aa215645c484e90f46208c1e087bd06261ca450c8f63014e23640b7816701a22e8c02381129f670a1c1094fb194e212641e684069f5f05d40b581129f5b12641e684029f5705e42bb8a709f53208c423886f080616cc2794fa782e23d8a1cfc3371a16383c3a285510ab22b0419b8a291712208c4d4897112660b7419982df03921e8c3d380bf0f7a200c27483a907821ca450c88d111ae21247d380d11ed6011c202839f073a20d27d3c0a701520c5441a828d1eed3e261478f8913a60dac7d2c995123e3e8e19b8d0b0e8a115c5828fa10286053418982df101a208a7d0c5610f1221e27cfc337132a247c68587451f223e760a68f9b95820b7a7c8c4570ac221ec783805c9f130a3c1b58f891f2227327ccc01511253e464818979066e383c7c8875511d2239c406882105ba342c188825b036615647cbc7a31f2b1fa40e64f9380ea08fa7c8c579139e15f42bf85751c1e25044818979066e342c3a285510ab216cc795872913b6143c6d28ed309c613fc05f83a9078e103c16f89cb1f1f203c42484009e5723444678bb110422c5416e83110ea609a47954f8d802a232a7c4cf8b1c1e00047b84f858c4a3b4a000ce0f066e342c3a28559160a00043aa88e911ce23b43e5880d1042224458182dd05be0c4c18881c9014e39e43c187a30f4e3e32000cd0b0aa21c8c19b8579194200044c6850f1b4a2d1c05f8a9c9943141c6508b02800315fc19b8745160a342c2ac8e0f1f121e2400080370fb20bdc095881510420c4a7b8c3371a161d142a88559160a3dc47c28f8e9f1b3d8c42b87bd10063e327c2cf8511ee24ba7c7c75511d2239c47687cb101a20844488b0305ba0b7c18983110f0630cc3c481c9014e3d8c42b87fd0f7e3e3603a807702de059c068823f0ce216fc089804709513e167c28f890e5225b27c5ce0f1312244c19b8f8b0eaa23a4473880d102e208417b8d0b062605bc2ac8f629f1725444c489131f1315f42bf83371a161d142ac8b050f061e9c53888a91f121d4c47488e7101a20847b183129f131ab4351867e9f0f26244898a270e4e3e1619b88d1119e2ec44108b151a16383c18987550ab215fc7b14ebb8ab23aea7c1c0a5099213d27c0c6a514a53dfe05f84e49efb12642df4f7b817e36927bcc50f0a5226da7bbc651047d1e4601280230f2204427bac43b09713dce1e086009ee30cdc4d289890126026439488d111ae2ec442482df017e13a41d483c11edf10244c24f6d8782138a7b5c2dd06663da60e48a909ecf132405584f49ecb0eec2714f6386660b7c3c480a70fb204aa7adcdf709c93c1e5608332851f0a3c7a68a4c9cef05ac2de428f86d63d344e98f57051e0cdc783875511d2239c406886f10420b7c68583130196133c0b789bb09ea39dc5164f07866e05cc2c18313145a208c40682df019639dc4dd428f9eae274c7ad8995123e0cdc1478f070ea50a3e19b86a30d620a3c5248a45062218ac4118f61901a3d7e16e8f5d8e8a34360e38d0c9eb7274c4ae891f132a3d5619b8f59170a3c1e47488e7101a208478383331a160c4c2ae8f550fa630ca7acc3370f56342c3a2855d0abe30cc582c33304be2c144044f57866e2afc46888cf10422c543a283110ea619bc32782390d22199c5234f559e0e)) (q (ReplayFast.packedGroup 6 0x3c5c685855f207a32842ae878911060cdc03985b105be133c7c98f631eb21614189803b006e208c43784f680e701dc03980791ea93c5e6508f611e2d32863918ca09ec30cdc7d189990c4a3fdc7b0882c9f471a6c71b90069e2f16c47d14b0586d626844958969200a0cdc68587450aba157c58287a7115219fc7c8880d1e2e0b7c0628f6a9f23208c4748f90a00b16c44d0892b1f4529de3e888748faf29dc3eb4f078b623e823ebc3370b6225a449589a106d61d5447488e71042342c3a28fcd0626050c22b87a711521e8c406833715be0b7c33f81c9014e1e1478b8fa08a8f082c2a3836b1e0e1f5c4d2896d125e0cdc2d88d0b0e8a3e8c33d855f1e9620247ac8f9382e605dc1898d6b10453d6619b8f551ec63bac82e4f4b866e207c58a831320ba2e147ac47d7866e1c9c46888d7119e2ec441088b9162a342c3a2903d20120b7482e83350cde19ec33881c90fae0c4480287528faf0cd419b90090e9e401c3eb4f07866e16c452e8969125626843938f0711a2233c5d88821162a342c3a2833508ae1e9c454867f1e963e46188864f0ea53d2e4688d0b066e1d145d8833506de0db47a58f908a8f0cdc2a3836b0eaa23a4473880d172620846858745207a0c44189867b0ce2050c19b900915be1c9c0e489a51f251fd639384c10fe941b64158ff6a0d7158c2725069874a12241f85067999621bc828506589823262831c5950b223c0a830c30f0ea5401e04c9006a0bf02740508cf70bc541761b6905b8d461d4a82cc1590bcd415e04e80a119ee179a82ac03b006e13da3ccc6950ea5012e3cc804aa0a717a441a504b894e40e602e885894ef0d6c7fa8e9f0ea9151e7448a5c873f147c2b18f6c851f144c53b420b861a0e7c4f989e920720a3c10585750af2279c4f2904b16ca15442aa89e30a1e369456b84e309fe02cc7ef80fb01ba045c09e904d0a8e12245d0420b86b60cc44f489c70eaa23a44778817108e1e545b285510aaa278c82589e11f9226bc29484e30752082a828c3d1209f182c38f84f2a09b18ac39e420b871a0e2c17a85b904161022825cb650aaa278c824c5511fe1411e81e9043186641162ac867b0e85410e2ad904186761d1a147c779051d40fe4468dc91d7630ca81ec339207719f43a250398eee0a3a81bc2690e8940d619c8744a06719e43a24d8b8d361d4c4748ccb1b1540c631285fa9f13067c1c84c818bda07a43064c3d9fb613a249ac62717a10e7e147800113ba0e7c5308337149a30f44078811176221245d1882b1a16383c3a28551149a1554514866f135624d464089c50a5240b427180d501ba0eec1e188c900d6075c5f085fa99031544526855514523fc450c8559066e27744d489711266011c6408c151f7a31441ab8359056a3e22640c551149a15545148ff1143240b405f8c809fb308fc1884c3d949a30f47a68a28987b40cc4ee839f14c20cdc26689a912e224cc52690310a5230544e2857b0aee031c61e85591a1530f661e8f6314e20d5c7ec5031866e40c416f50338ef21b944ee839f14c20cdc16f80bf158228642668333135225c44998a4d206214a460a89c5018e030468585590f4e3dac45484c7079236742f7867f0e8940c605f902f9a1640b62a884e4958314945a6439f949a3d341cf8ac0a0571e0c7d5502987a21002813c2bb122140963ce87a2a0471e5444a5021a006100280fc5bb02da170280ec4a308aa1bb2793c1c71e4d406e53683c4a0330f248065017833a05342de501587823ba27eec0bf09d13ba628684e2957f029407b4921838e2aaa3eac51109c9000655f800113a6248477487d5143d3e967ee81a08fab247c4ca833712ba1d1433787d515be071c74d4ee986b63e92490c001157e274c524836b1f4a40543a98695148e1a4419b87450cde199c77489209eb305cc7ac5015943e0cdc4ca891f11d2239c40688211a161d1418983111f9a15742af866f0ce208e451c87890f4e291c7bbc7d910062a4c335843b2002071c17180c5099e04ac3d88075037306e47bb4fa5899a3e92809c80d05bd40464108d0b0e8a3f34189867b201f050c7d04fa78a6224023ebc7a710060cdc7d3400180021f5c7a689cc8faf000419b8abf06d61f5c3aa8bcb0aea273c56b80e905ee22c454585b510520e327c5c4a513950006000836b1e9a3e2a800c5fb0bfe18f41e24f938f4e3d8c4018f929f4f2b7c7d3900080032afc266836b0001403626384f2a0170adc33e86eea013009401382e2a00f025c379500584721a44351823f10061e9c333899c9cc7026473150039096210a800c315039208fa3ebc4cd0fad3ffe26084f287b7011c1ed4ffd8c622f1248ac53112293fee25286f287b73bec20383ab07b53fe628c8a76987b30f419987829fef0d6c7fac32b1d313fce24184ba9fe314947b64fdf9b4a3e7e7ed85489f0f12242224f2b9fbe151255fcabf1e553dc634085f89eaf1ef40684f2b94963cac7a68a269e57292c7b889da957f3cac4ae891f132a274c7c38a1f157e3d5c1b7836d1e953e1e2668f9e9e572c1c7c38941120625e41b58755170a15fc3938e0f066e342c3a285591e553e1e7a68f7106d63e1a7b8ce0f099a0dac7b84fef91f619aa7f6cfb506253fae0b482f69fd31ff411f4fe786b63f961958d949fc7129466981490b7d2a360748a8c8ce7128433986ec97ef) (ReplayFast.packedGroup 6 0x11ac0b0806aa35f12dc28f85dca35b18bc8d5c1fb0c3146a675d85bb0b7a12640a38a96a34f158c84b51a58e8e16d62da90c6a3471d4c5c2914b051229c28d0c2d305a224e41678e5307460e943108d3703fd22ae02e88ab0cfd428e8518548a33f25dc00a8017002622ba8cec15d0059466e34989eca333465417a82f703de03c44de5197938e27ac4f78e7513bd46565528a2ea327107460e51918a9a36a2831c2b9152d40361cb900c801b00348314f17801a3c5a84ac00d21293c0e0068f029cbb003472e4e59801a3962042c00d0109258e00689629caf003472b491d801a2472041c00d010500fe006803e810f00340434041801a0102727c00d1c9d010e00680429273003449c4bdf801a2f7a70ac00d1c292b4e0068ad29533003454c406b801a01aa8c7cda901420274652518d99ee15328c5c16102ae0c9a542ca851c8d4626293802ca30f149c08f5185801a4612138c45b0885003e138800ea30b143c727518382aa04f28c0c26f04a145fe006917e9ec311d47b0517f8d221a6c49c88a6a2fb15e42dd517b89ee11ec27a4c3189ea30c408751798326178a8bbcdc70f5545d6078810ea2e7190c8b451718a5639ea8b7c6cf21ad45b63658764a2d7011c77d913f080945a62958736a2cf0fcc284515d808e45728b2c58117b1458e3528752a2c30ab41c5515f833e043a8aec3cb0809456e290876f0e7545661b28a96a2af15546515155898220d28a9c4c109ed45462a2914f892619928a6c6d10b421daa8a5c16b02da1d528a4c29b0591451e3b586fd0ecd451644b86f2850b0a44142514383620b72142c285071545062628834a27f11cc255513d814a2a4289dc58d0a9144e60f282faa26f1bac1c951358982423a618c193186144ce09c8548a26303c417d512f8ee618dc39b512d8ee62ee2895c6910c3d44564748be49b170f446c54c4d81d2445219ec33d189a0b72894c7670ed61b043bd51278d761dea892c51109cd448e3178618a04b4094024512188f6182a88fc24d0cd94476154837ea2370d041b088e911de203440b879505ba0bd41038be6a233072c7b44f05867e3c1288bc581079a13ca88ac193023d30de1aa8c36a22718cc39e51118aee3df262ac0cb0982422416f88091022212c5d18c54a21f0d845a3510d8e761cdc31f8304a217044440982f8a0ff07bc83f510983de441e1e88e00a20b0be45458888a20707fc31051018d561eaa87fc37305ee05dc3aa50fd868e40ea87dc37301da0bda656c729195a13da87ccabd1e1d43de2ae8742a1eb207417c50f38af639da878c0f509e943be2d18544a1db17ac55e4c3b83de30ea5a4c6930bd22d22875c3591e192f563508bd4a1d31a842c08758a1cf0e440a3838aa1cb0acc70586f2a1c711342278ca2a1bb0e1c1c68149028a324a1c3c14f0296324a017c8d91122235c45c86f3070e1702008c6a10afa1d42007c31b04a100360068011001e437443b82cf118600bc53c50e186e629c22a3c5810a8d437e2c68766a1bb00bc86dc3310e8942ae19b8744825b1f4c0964031818a0b7a017c031005e42aa86cc3711c161d4a86bc24d0ccd43565ae8b850f0d434e1b082f4a1a31ae47a050cf9a0617fa866c1eb14e1432e0c78189064d43260cf90c797160e32862c6170c3a1b140ff50c3908e1022860c127024603ec0d550bf846608dc14c82c8a17b22e43774b25964a136285dc3030e7542e60f7820ea16f19bc53c50b5897e022c1f950b38bc61cbc2ef4c9f8982032c64f8c9890d7130443550b19782334a857c66f0e9542b645888c2a15719bc2ff50a9835605f484d8548a14f17a46a750a58d9a394a851c48b0a9942862a4909f830e0de284ed0230719426e0c181aaa1330d0c3a550978a16139284ac6890d0e01aa849c1ef0bd60be40798784a1233534307508f83de03c41e88047189221c443a8b610fa220741098113070e0bea801c3d1008e31248018406a11b0f4c1ea8a72a11704d42a650898982032c59284d6a10f12dc215508587420fe2841c5771cc142063488714a0ff22643064a9d953a205283ec355140d41ee4ee9079866239d283bce070dd908f614581b7047941d60ef85faa0e70d140cd8392a0e30bdc7ac835f0f5541be2278fa0a0971d143a183450686113c82550118bba179c0c181a8a00b265c00a801311993e4e01d8f929f47143c27f4f938f063d8a7bbc8970ddd2c9e16f8b2709a93dbe0c280fe9ec711ec7b0c17914e13d6617b829105f10f2626383c909ed3d5606082de9e9719040268428952b17a454a4f17802a005c01f4d338d721862650c505091e2e82582c3c31a4d240e04c80931edd220e05f8f9a80e7082c00189d906d601cc58289db110613344818979066e23a4473880d1042342c3a2903d06220c4c2ae855f0cde19c411c89d10f121e9c7bb89d6960b01cc5bd8941120625e419b8d0b207a15742af87831712208c474831320ba2e140b98a708faf032c7cd4073920625e42d887d713b601cc47388838ea61a4434a869b13ae220c4ea425b8366096c11f4883866e1d14337862512491f5e48189790b6201cc59745478d420f3469941b5836a0732001c20b0a8e1f5c582836b000501ce19b901080073d8478b8ca10006202403940039a16157c81e855d0f4e200c19b87450ce2207c58a8f4b06224174001823e80e7)))) (q (q (q (ReplayFast.packedGroup 6 0x13d25acc67d0e8a098c377417b88fe3d3a097c84b162a2dda084c93701220d8c87040c3a40613044bb84ed099a024447c810913461dcc3b889a71356186c3958537184e234446788db018603245908b1509a61d1c3a18b6507521154135866f0f121e0c3ec812f02f62d644cd862d0bf12d6649b809122ca29c4550c3630d621d4a0bdc0ef0b06452c1b2817a8213042455089ab0ede335a550c10916b2261c55087250c7a269a550d2030982028404d8725134e33dc29591cd085a10ac1d483c715412d66084807d00fe02046d49203098213341fd8725134e33dc6168edf16b21d0a5d9c04717652d66031866f0ce2267c2fc83c5088215146648b58985b33dc3978625239a34f2084d203098225dc04888f911a2235c4678b2116c2212c26a84d3185a1d1c3a180c9075211544bf826b0cde017441e85ff038e077c4bd82bb1cbe08541d88109072e13da901c0a1013a01fc03e8081131e33dc90189a70a2a477276fc8e910c63b7a5ffc3a917fd48168f28da8a40725dc03e807f0102263c61592031b5135966b28548a40733dc2a4880b12fe35961678d64a403071c10851ff8a92151422080bd1aca47f616a8826a3f70d0c1c551f988ea11fc37651f786c22a9a8fac4410a8947ce3518a70a3e30aec1c951ef80fe01f40408da8a3db1a546ab51eb8fba06828f3c9ab06c2479a8f2c0a1013a47942ef51e9819625da8f3cb7b135547962c4861b131d47768ee85dea26f067c89b85bea3c709941c551e18b720e4a8efc1e90f0947762c48da8a3b7138c27480d50a7140e681c84a899f701fc03e80810aaa33ec4cb51d981b213a28ebcab511d6320a8eac7330469474e09d854ca3a30aec25286f3116e332c63e51cf8aaa1eca8c7c89119a544ae67d8762a0bf33dc8c7501b931e164c82f4dff838607fa655c6910d961bbc338899e98ff1c8c2768b0118fe0c1c04e809b00fa37fc65580df05a6040c08f4dff8e4613b45808c7f060e25ec30d89ab20ae1dc44d182bb0e4e236c3ca8e6519dd33ee2c68da89957265c39488cf1096017c031898b0ae613b404e809b00fe01f404084c10aaa309c05f811f01d2040c27a80b90aea472263fc4ed160201fc03e808105fa3eec1a08727119e2a2c4688bb1013e027404d8b3b05be071c05f82311bfe047a580c09d013601f48e5461b99f6266c30d8623134618a44bd8cab1602261c49b809111f203d4079872d119e2c54545884b03ce406c80c899318fe29ca80dc61b19f6266c39688d1164232ac074809b013a03c44bb811f017e188c4d18b01130e47342a891cf1926262a63fc3710d461d620f3c1e721a5264e58a8b748c372c044c38cfb133632ac39488cf162a212c49b809111f2264c8e687550ea205d4348829518fe19bc3a28743029e186c4c584c10aba445c6a5ca7106861e0a30dcf6509da02041f8861b09ca03c44bb80d50386209a63fd1cd09da028404f80810e2e268c64e899f1a9617e42fd83bb07e2186c0dd882709ca035463f4d4b80c6406c2fc49939602261c6558729119e2c544688b21126e028404f809111f215443a187470cde09ac4c987550ea205d434882950e2e268c35091cf0cf629c44c583870f05264e6558729119e15443a1866f1326212c2bc84f1132e158c4c58d4b195f0ea42fc4cab995e262c6558725098223444678b21109613d48e685511dbf134c6c8c3a91b0d32be6558b01130e028404f8caf0aa2264c2b191cf132e268c2bc8725162e1a446c84caf995633ec4cd91cd150e13d427c83c70e4a233c58b8a8b225607942774cab9602261c67d899b0c46268c6558caf1316473c2714caf99f6266c31189a30c5225ec5808987126e024447c84c10e4a234446b88cf164222e442584f509ee45ec2c191cd0aa22cc41d783fd0e8e1d0c13583870f063a145384cab87523b7c657898b16621c942a888cf239a32aa657cedf19f6266c31189a31602261c8e791cd195d473e2a889930ac6265c2bc8bba9dbf01fc03e80810982262c6d48edf0af247342b189969dbf33ec4cd872511b222445d188cf162a13044c583bb00fa01fc0408da90be6188c4d186291602261c58b8c9d0d22267c33391cf20d6139476f8996a39f25ec05f91cf12ee011c08851cf8e9a01fc03e808101be03547dd8073104e093c4c151cd814202742ba85790bbe265a8e5c125024e02cc0814b0199f6266c050809b0c4e2c04215842d13160f1c1d48a871a971304050809d09e615d42bc89970bbe15445984cfb8142026c8e5872511ae233c55a8b15109634944c38d4b1316130427983c7085618e467d4d2590962c5449b80a1013e024447c83d1185213e4827871f0992131c348869b0d4a1abc3aa860f1346267c0ba86811d92349438b4d4b8c0613b46a586390782268c68e869b209d472e39288cf15b62c542bc899700fa01fc0408da9013a15d405085df0ac6262c26085510b02160c49b809111f21c9459888d107522c8468e84d50e861d1c0a5845504d61e0c53886b10c220a443a951c98a9236a28e3c5451b51471606f84e4a38710ac842842ca3831a1c1dc866509220e9a8dfca071ada2802488c35512223f5c18851bd849e19aa459c78b116546ee1ba86d30ed5416e143905aa37318cc58f51b78e861d1c33d833b1865413e56d884b209d46d617f8301009d46ce28784e2a363) (ReplayFast.packedGroup 6 0x43348f3461b8fba186c66b4c7f91be267c3ee8c7f19af26ac3b889a30ce229e46844c7f8016262c29189770a16335c4c748df8fba31fc3b989a70ee226ac005898b0d2208a404086811e46263c28591e511be138a791c7dd18fe1dc44d58773134e002c4c5861b0a4625dc66bc729119e2a2c8fb4c7f8fba31fc4d5876f134e1c944688bb119ad3476005898b131e142c8664cff829a3e8266bc2290016262c03f807d01020b3c16a82d71f76209c1a083bb1fba0b7a63fc6910fba08a4005898b0142027403e80810e9a1dd429085df18fe16bc83584e3016e0eec8fe4c7f813a08a405085df0b122fae114800b13160204031894b05ae138c1dd882697b71b8433347dd8142027411485e323de16344d5800b1316415c2908cc7134d08a60058cff1315030e3aa817509e9002e0618c7f0a2e14b44c78987098208a44688223164233ec0054223868a04262af8746801708a446d8795018631fc28b898f0982002c4d588cf025e2c5411181050b6224dc04888f90fba2f6c3c487830f561f8408481a117d61d4a114c22919ad2f6e1a189370122233c58a812f0e8a1eac33c867d06c6267c4d1875317b61ac44cd47dd818608a44d38223020a16c404888f90fba30cc0d083430e521d1446d82650f2a0e4a67dc55d075e134a63fc00b135608a44d3807f00fa020467b92048453002c4d583610451088e00589ab06ca08a44d3822316f508a604e80c30a5e026c266800b135633dc05085df0aea31fc180812501d21d54474886f04523c8a63fc07f00fa02047dd879d060625ec615d11b16b91e7604e809b00be049c09280b301cd08a604e8cf70142030c2978c2b0bbd088e00589ab018601fc03e80810b06263c67b8da90a2e4792005c0c3020a08a43b8876f1346269c90384c10446157c2ae8cfb0e4a235c46788db11722a2c42587950016266c3ce8f0f09ee45ec1e38c7f02f205b41c882bb12f644e4655c6290c3931fe3a685b118fe161c65587b50ed60d4c68e479d8452030c903876f134e1dc44d1822319f61c9446d8795119e212c2ae855f098204142d8809111f21e74348817b0ed60d4c07a8c7f16ee1e243f08d3d83420e4268ec5b1012223e43ee8c3303420d0c1c74c7f926e024447c8b018566418a3cec00b133608a406192070ede269c3b889a3013a088c2a880a119f6177c29689870e4a236c3ca88cf1096235c42488b90aba157c260874d020a16c404888f916b230cc3d187890f6a1e743f08b0109e60f3407a85b1126e02440d087ab056632ac377876b0e820d4c1c74b0182ee13c42c3849b080e3624024400b8452030c903876f134e1dc44d1809d044615440508cfb0bbe14b44c38725119e212c46b8ab51092234459084c10e9a16c449b88f907a230a427b81771602182c63f85ed0bd6135c20080a508ea002c69e4c7f87a21c9446b8ab5119e212c26084f70aba157c49b809111f20eac0798de50efa2ddc6194b01926e02440bd869f1e9d088e11480c3240e13043b789a70ee2268c90183a92036088c68e899a84471304276809d013601fc03e872918fe2c044678c27109602fc3d9811f133e03a408186cb09ee00641e38621044607fa80dc0c3240e480c11484c10ede269c3b889a3020a16c404888f90b9214b44c387b3075e1c944cf88d1119e236c5908a8b10961e54649901b13361b2c3b5835321ba48244bd82bb07160e441a083430f461e243de87e1019e06840b68f82a41318a45f78618a40f263c28b90cca40708a43b789a722571304598501b84521dbc4d380c30752406c8668d1d9a3a1c92866c0a1013a263c67b85930bbd3476467884b11a22c8404e809b1a3a324c27b80bf01d2047a80dc2290ede269c3b889a30186024447c85170a5a1c944c7898711a2235c46783d1075e0eac5908ab5109613cc27b84d502ee029480d8af120bf2acc307501b8e4a23445908937012223e42f6874716ee1df41c38c328453030c04e809b20ae406c297852d0982269c4c3920720be268c3d98b310e4a267c1d488d1119e2c8442584d5017e43344cd83d109ee03a408e8d030bf217fc114864aa19b01fc03e80810d9644aa82fd05f219a188c4cd50cda0be030c82b852d130e406c050809f219a1c6490185e90d02267a903c0a1013a154467d85e2a407027c050871907a21304340863b133e25ec829889918c9433606190570a5a261c80d83d10a5e269c3488d011625417e80d80c320ae14bc4d3852d130e028404f871b0d221b04680899b185b0f4458940c3985a26ac061807f00fa020482f50718c4a1ce2616d2030186028404e8cf70bc625dc260808100fa01fc6168deda1c23eea616c57512ee0b3c4c1835b1bda1d52061d203098225dc061855f0aba41c44d3876f0ee626ac4d190e112fe30b41988cee985b0d840788937012223e43a2866f0cfa1e0c616907512f60aec1c5882d1052205c437812f05f603bc8664c2d985a18f44c350e181960d0454e91f6a0e3030c2ae855f240613044bb8937012223e439488cf1516212c078917b21c20d0c8388c32a39b1a8c71050e18e52233c42580f122f632642d887450e52236c3ca88cf162a024447c90e104ca01743c18887239a161c0ca835f218d473649b809106c2468c1c650e1926e02441c5835d06c20d7c7a7c78b1a7b221c2c34b77868640ea077c0ef0b06)) (q (ReplayFast.packedGroup 6 0x9a40e690e508023c343f383cf14e13a360058997187e381c4cf805f07f601fc03e80610102018c746898b078a0e8c3358251059e15544588fba9d1b017c1dd8827014630fc703899f1a72266c4d1800b132e02041fd805f174212941d48937012201fc03e806111f2018c63082d701763eec4c182510e4a0d54335866711ae233c46d84430d2222e44248ab515161e5458790e508023794786908d131d34e602f807f00c21b2c5368d390ccd381e4d18dfd8ce2342269cc1c5104e0b5c1284d25978245f268ec0a1013e34e2687c7470b7a09ac661d14b235131fe252907692ff36842a249218cf2239633b8a968d6b01fc04086e10cce3474332421190c214d202fc05f187e17e204ec4a50d262394723405f80be263c04e89a719ee18dc31f8625134625ec4cd83d10d6a30fc2ff81d9115a084427984c113160bac274421180fe0184438884b156a248410848ad80fe01f40408c7e8d6b02744d386b50c7e330a108c00b132e0f442528843080e22d4723899f0cce1a447ba86f2813b017c10886290c46268c04e88ac92430b3c128409d92f6002c4cb84a507f60184040809d03c61c9c00e81bb11ae0fc445c86210d22362204ec98f013a026c03e8725119e2a2c16782d305d60b9c4c18103023a0d5468748ad842218a44bd8623134617fc3378e0700163a344cb421184221ad661f85fe8423084439183fb0c96077c0e3808100fe01f48ee8fba8423017c4c7899b07a21b9431d8c3f12f608442ff81c70e5a07bc49b88f911ae233c5b08ab51516212c30786110e3e17a42f6817b1e5a1ad484988ac8423002c4cb85790e5a235c4678ab51a49017e02f89a30c6e269c311899b0c7625ec108897f124207bc6fe80e920c537f661f85ff013a026c17582e70239248661f85ff038e269c4bb804703de2bda108c05f134618dc4d3872b11a22ec461f8cf70422262c2ff892109d130fe3378d088423268c31b89a70c46266c39588cf151618ec4bd81ef05ea0d4c46b8ab521a626ac10886911a021832108c00b132e13343b5859d1f5222c202fc00b132e01842528ec3134e18fc312897b1336017c416888d116e084415d8d8f0de619bc3488693153217fc4cf81bd0ccd2d8e0238b6319a908464cd897b0016265c67b91b31316129410889770016265c49b809111f20aec0cf8d8f0de630fc2e08f230d3a1a7c7e84211813a026c180851d024e363c33782eb0bfd017e76189a70c7e189467b91b300be205c5eb863f12f6084465dccbb12ed084631f897b0c4a266c0f7809d01360c0428e8dfd0249017e40b899b12f60fec04e809b00fe01f402f80811f7607bc10882f912ee03a428e811f01ce141400d83f29d872e240058997094a34244468cf70ce2267c8ff8cd30b7e15540cf898b1d8625da8ffccf700fe01f4040857523fe36a28f9c00b132e23a4008888d126e024447c8dc90b7e1d443c1914b23e548161989026a40718fc8f751fd8e5223445d88d5c94d70fc453551c980fe01f4040857519ee47228f7c52923cf0c0c39e4b3d83ca2cf287ac0bf1746045280dd0f511410ac6312873c842307bc0058997094a011c5eb8817108e084c10882f91df6101c15881c9072e0f3c80d4c7f98fe36a2684c74521b6260c1a08d08a3cb0d547de51dd86822cea89cc3d521050a1e1c68393050e0af2866c38d07261e0c14388050579418e39588cf20af2a2c17c501b926e024447c80ed01d629ca459cbeb0a911ade45986b698171b046054f7d803600b268ec07f00fa02042ba8da91a3a1522791c26504d60e4a71bc45708a217026b2c57d1ef934762208bea99fb1a5471b8ca899af0abc3d54c7f8aea35925f5c07d00be2fac00c824f02792fae03f8061104e04ec1284b29874a0fca3bfc7791665186e4379114845322242df400b8016262c30d8987045234fc4d342298016262c30d89870a3e08a404e80a10bbe33f404e82290142002c4c5861b130e147c3bf85de8fbb05241c6461b8fba269c30d898316522e2c7324b298c36260c1aa87dd134e0cc42d8809111f22ca44c787450e52099446888cf10422a2c5b28313154e115c0a187890fc2431c0b381a0965308a4005898b0142027403f807d0102142c8ee47dd8c36260c19887dd0452002c4c580a1013a14843b785df135615d41ad8beb131e46cc1d4897311d223bc4068817108e1e5466b82f7071a03a40858b28985f34444bb4beb8c36260c3ee876f13560d6c04e82290142002c4c585210bbe15d43aa88e9102e2034040807d09da16bc83580bf066201fc5f582df1f752fae68891f712ed237e0788e108c37002c4c5861b0a4608a402f82cf05aa0b5c413802d077613a230dc8df135634743ee876f134e08a4050809d0bbe186c3ad858d17d6267a46fc09d04520284005898b185e269c29085df0aea237c7918c7f131e1d447eec8e9102e47da63fc09d04520284005898b185e269c29085df0aea237c03f807d0102369405f875111d220341678c7e9e47027411480a10016262c29085df0aea1d44040807f00fa002c4c589771a223eec1a0809d0452028429085df0e9a23a44068cd709da16bc6fb906a99af020403f807d0016262c4bb8d111f7608a44c78df71b4931fe6ae8fba985f355c46fc7dd11be267c63f89a70ede1dcc6174c7f91be267c11480a1013a31fc2ef85750c36) (ReplayFast.packedGroup 6 0x54009801710ed471e1aa8d2c8f831eec3e04e5780161aec72b51c1854209428d6c00b07823db42fc85fd128611ac13d806a9bf32ad44758df8a33715e469a519787a2391c6a684f8a32312241d28442a31b002c21d806b0ace04c42a44aeb8c6a2baa8c0c2d705aa230a8afc6d70ed543962f085e30a26038a680c1851a011c262f087090bbd42360ac81a89fd319c44f64fd1831e3d827c2c6230c313dd631386189edf09243334f638d4a27b27b0c1870a911fb63f687e49e730d0c15c838a8e97236c3ca83450fba1d2a79bc23d0ffa30ca78bc8db0f2a233c54588d110420cc45b290db207a0bd4189831108ae050c3388c33050a06dc7f44f0d8d8e1d8a781c0fd0105387e1818e1e9da312047df4ec991ce29ea761c0e30bb93a3610589de9cab168c7dd4e0784da0b1a6fec51509fd35e6051877c9ae711041f84d3f88ba111269cc9df0662465a68ec18b06f134462a7854502ae04f2684c0650ae5340605c813c976b002c3b38bb50ec533e64d791e513bd33de00580131e2d33c668d89e699df2884664c9eb19772f8c5224caf93de466c4f54c9b9f5228e2648cc910a9e15140ab84630ae532462408459097532267a88ce8990f032c8af4c63835606b40ac804d024531860ae8350987f13046ce872107aa0f4c40e8d2c98631694617c6d10ec5304615486dc97d7130407880cb154e205440d8b2117461f6c26a855118612a7654e8aa6977b0a6c11a4bb583162b1a594c04d046d2c16153805f8016017a4d5cfa90e85000e102800280e71d34039400185b600024cfc625133d1b6e005815300d51b6636c808d0db5000e3a68002934f00ec846407385b601ca4d1c0391d9110ce21991c0933f3f4c79c499b92463b424cbc68b1609263e2498e54931717a464349878d8a46b24c1c0991ec125ee01d8f6292ef1b2c31041b984be06e249bc29f1e6d1e762448b28801f071400741bd837a4602048c0b91edd020600580150026005c453407f982201f60058013002e005449c406180162ef202fc0151e05002e02f8987001618f432086390c4e269c4bd89a313360aec39388d716c230fc0f7820f038e17fc1d483c1083a020403f807d00c23eec4d3898b0e5223444bd830701221e748f4410f821e23e63e888688017020403f807d00c23eec00589971a120d0433788f9175a262a47cc05f17a2261a456c5e918751f9e1e084e881232ec4590808100fe01f40308fbb0016265c49b809111f2135c26c85530aae318c17040a186d60bd2030c05f130e342433780611af217e204dc1ef21a5018603089a70e52236c3ca805f0136261a04fc19f01e22ed4087409b8c8218e44bd89a3240a33ba030c05f130e33dc69f863d1316026c4c784c1013e3e9c4bb88ad1936018204fc05f130e18f4684866f05ce17ea04dc05f130e18f4050809b0a3235e421640618016265c68485550cde32bc651405f80be269c0308c3f0c6e17ec0e3807f00fa020404f88e9101a1f9c7dd88b386820b723f3ccf100be269c0308c3f1a3a1db44d5809f11de1e541b0800b132e34243a08555071a262c0cf8c2e813f017c4d38061187e34743b689ab013e028431b8d710e2d1ad671283c480bf1ad44c787250fce233c54583fb00be018461f80a1013e01fc03e808111661c5c31d862312f6266c5d081ef05f203a45878da891671f9c02f872511ae2ad467b806100fe01f404086910d82340435d899b0c1a3684459875b238d22ce0308c3f0142027c38e863b19111f9e0058725119e2c543918061187e028404f89ab0eee35ca35ac7230016265c0308c3f0142027c35a89ab0eee1c643488de68d6b018461f80a1013e1c9446b88cf156a212c35a87170c46266c1e888b319ee1f9c30748b38e4a235c55a8061013e30fc05086b50e2e18ec4bd862303de266a3f3c061013e30fc05087170c46266c02f807f00fa020438f85e91852267c2ba8a6d0cce22cc6d446b599220182031c57907a21004827884280c3268c3f3805f00c20eec4d58c3f0102018c4c1844319921ad24c1c9a31bfa267c684867d0cf6002c3f3877900be01841dd89ab187e265c25283fb0d6a1a4434d866713362fac8e48983134e1c945c991f2930702043128e8f1da60fc235ac7e7135601844d18dfd133e002c3bc8c3f132e12944c189a70d6a002c4cb807f00fa02043a888ed112216fc0cf89771a22480c7dd911b12f51ad667b89ab0016265c2bc86b51f0a263a4c1c9a31a1219f433d87e71356002c4cb84a500be0ea404888f90e4a2c6446b8b9306c600bc42491f30ab6209e7c9840080c3268c0308dfd133d018603e807f0102017c61f806307f60f141d18da9003a01843358251064a46323f3cc3f00be0fec03f807d00c202040318e07133e33dc3f383c5003a0e8c3358251064a46423f3c05f077630fc3f389a71346381c4cf8d39133602041fd8ba10016265c25283a900fe01f46308fbb0682260c4139029131d209e67b808100c6143c6d2850509fe02dc67c859d104e1cec3ad894a930733dc422884d17621fec16e82df038e02fc2fd84e50c7e14a465d897a8fcf30fc703899f1a72266c4d1800b132e1c8c252805f07520fec49b809100fe01f40408e8d003a06bc63081c505aa06fc7dd8667130617ec392869106aa0cac32588d7119e236c83b8b3b040a22e44248a8b0f2a))) (q (q (ReplayFast.packedGroup 6 0x4bfc4ab8fd1002a0a84154801d06a60f041e18667263a3684168929b0a8a04a42ba93231cb64c1431b863f0a52143c2908fd79a7244247eb92811402275c6dd8e749faf27fc97b8fd71719442652889d9142a27048848a32a60b005415082a905a2199c982837aa64b03c48cb532389f60fc2982c29b055200741a9875f0b1a167425c83f10e32396c794d305140629744f787251e522e32990c7790e754c7600c931ca63f3a7c7e4531d89ca4c3c94d495785aa255a98dc37506ee005298cd163262733346b64957a5fe4c4c210841d0752189c320863d0c72255c6d09267002a063c9338f6100294c5e3938a04a5731d543a992d50d364b5a3ebca0513ee1f5c4d8526785520a84333495786a6255c2a2857524ce1994168854d0252054495c93150eaa23a45c9872713b6281400189f0a62b277452a8fc114c14ae60c783530b1a167418391cb1a724b1495c92e910422e32989c01d078a019c22d895792ae4c460c781870a95255e00c8956a61f054c09e530d93d627944f489f313de37e49814c77946e295463b8a18a61710742725305a60a1c945298a1714b228d452593099c8e4c1e44b8dbea60b234446b8821156a4c0c5c689f513f227fc7238a00a60727ac4f289ed1c8e2782980c1c30c414bfe16a92fd811a022c1bc52fb824604940ac80e6a5f317a430652f7948a27fc4f58fe513794bd650189ef14923c544e052f3898228b47a689e4a5e328942608a32a58b4b2c961872511a22c8441a92eb25de4b1455d84d6a5df288c2f48a20a5db1a4c45652c58aaa4b1290ed21d13a54bae51289ef16ce2702974c9f9098227da973c41d25cb103c27f4f819f022962971c7710bb94b865308a292592293296fc72514a54b7616392db8eee1c6296cc1ef24714b5e5228579145d4b5652f8a330af22922969c3d11461429e52f8a5114ae4b3c35290a6a5a3297c528923914ad4b3e52883d114294b369668a36a5974b2c52e52cd949a455c51452cb94b2289c8e78a4aa593155459852c7946a15e452552c596621ecc52c52c3945a286c960ca33239e28c295fc3d119114af64f589e513e227bc4f68a8513c14aee4f489ef13da473c4f152b9902a234439289c3154e28d295bc46107894ad60428083010e3e343a686e50dbe0fec34885630e4a233c58a87510aea151421d80e30eea1772959c2cf1fb54ac637786ed0e8a1d0c250814f255f098c7d052ad83de311a955cab305e94aa60c280b902054a9e0938e4500a54a9631c8bd0a5471eb444c52a185a20b544f98337140d4a7e0f686a90c194a762ca859124d300549344c898bd2322294dd0a31b421532441c88309d14a6638c8713052e09b431d82c6a52f328c51552958a3e49fa949c2d105a6010a948c1f919554a3e30b86210c5207fa946c6292517074c5685289917221243768bff08014a1e28891c4a04b06740cf9024a50b037c89252838c521862940c67114f149fe31391aca4fb0cdc702527b89ce250c01652798aa2138a891c6c1224549de2208664a4eb0fb4021527386820e32935d26724d549c6582861ca4df0fb4310526d85361c62935c18f09260aa4934c013002e2322933c493031e0aa400a4c4f989e0ad410a4f4583363d12932c71b0e2609dc16352638fd21e8a930c44123b9497e1988e04a4bb0fb41f780130085496e00b8013002a237285ec671217949663bd8766a4af2e2c7c4525596ca0c4c929c5511e3d44fe202913f08110b2611a823304ea0b22928c06b0786138a5d2c0470e5a2e940884af7808e2bda927c5230ada1392926c0530a66048a8c6c58f2319492e1618716a493070c0df8230a48f0b4c16888c8a48b03c4643524389823672880c6ad22013a763528e9ca27b13046564ce58af215543a38729119e236458a889119ca2f2a3f6c70f0e0e09fa142c5490a8a04d421d806a840f0d04142838b05ba0cf410381f70fda0732302c3610c0a17ac89e4fcf868220b44748be7071a29e44588265234605247e75241902e1ec42f58d2ca47f0e2c5db82dca47b14943218d92a27b0d043a988e911de203440b879505ea0bdc4588a79067a0b7c8a1814d08ae44f291dc1d30bf948e63528d4718e93e2615d8f889d231864748861ca46f0d54188523584960052919c6210c32189c1f852318dae1d92917c62700fd1ace3a98b850d65478e13591e2a45b0c8c8e051b18d7a1afc009400b801646c28dac00b23690036005800ca12b002c84a4e5d8016397272cc00b1cb1005600580148027002c00940178016005a5efc00b17bd38560058e14959f002c5674ad380162b4a027c00b009d01460058050958f002c563406b801601aa915c62d0d860f9430f52298016017c0098017002a010c30f5227801615ac2b4806aa44b037c911c15b09c93e3600580171f19368e00585a10b46368a910cd990f05487e1b08a5ea43b07bc522521b905a481290cc36105ed485e2f085e508c6038a90ac00b0b262e7c3b18377158e13fa5cec773173940e613e827b05dd405e2dd90172071484e3948f1786aa3c5a908c4ff0a12146c07f4f998016005c7cc4ca58aaa274465289d2a41f1234906c54f161e1514905c1571a01481e05980fe9d8f0ecc76385bea3ff0f3c24c8406a3e7187430b91e9854e07fa810d02109ed15b6005856d0ade01aa8eec66b0cca0a8c12851c98016) (ReplayFast.packedGroup 6 0xc049a692c10982328c42f88651096212427993530e8619c496752c1a58228b29d2c8d1119e2c845458ca323294e8e965933b96ca4e52964c37b02aa4b242b1898f0aa2168498e875f031e4e8c99d939fa73e4d2c3a1533b85a60b4499d53a3831e3d841bc52c9931e05542fa8467183a400431c92c906f54e8616882d31c9d4b260c78551075216742c692cb272a4e7c2d082d105a62d2604292c8931f05544c78b48a737288c9cd8a28a73f342c9cec9ef0f6627b2592ca0513e20cdc51389c313e2032c592539ba2c628829ccc9f901e226c2981d30313dd4e5e1548762969305545a485f5272d40a6507902914894e5e913856b12ae0de404682a10536368413f854f069a0b4c09e4b498bea055460e9193081e189c320863916914e564fb92e916614e4e7fa89f0a72327dc514807313c52d26233900108ce13fc5a4856700d615444ab837905420a6c979cb8304fd2d26233855106a60ea42b992cb02ae1c9446888cf16422a2c3a38b4905a20b4c99b854e969346546518b49066e27da962c01902060b4408f92c525d24bc49798ddca71f124c00b4e3d848e38f400a538585a60b4404150c996ca27f44d88a0513be0d04864526d96ca28128e0c81717261c9c4ed8aa514a53d86154926c931f006c1d1828a92af022c0c38da10a9d0c5e3928a27194628d2145c54f02df055c0c3813c82ab0d4c4ab815502de499c14583bb1fa2263c18b9381010e097431b86250dc247024c7d385062f0c842a4428b82aa499c0b7895706a6263c7b0818f27020a2c31e83b727050a2e7b0818f02de0554933898f12ae0d4c9b483170926005c145825c9ec3263c0aa92670bea05bc4ab835323ea2aa42a28f61010e232421d93692002189c31c8f8d01022c6c00f498f82de05544c793858ec2470618f8666931f05bc1bb815524ce17d44ab835323ea2aa42a280870082010c21d936912ee400432080811f1a1d767e088928703276488d89ee862f19a4191854c82df3f440aa926702de0e0212ec013270505be9c28fd102aa499c4ab83a907760f041e1825d131e472400988c5008600cc01e802100c215d41a9875f0ec216742c689770cce237498e9005010208e412883d104ae09b438c801f094a1004422884310922084425904f111e0c5c27c869d0d3e3aec7f1816f152d097693385491c7e04a409e8877027e01940a891c10cce09741c0428b8c6e337212ec6911c7e231401f8041008600cc01e80210a8a10fc1a98b0f0eba25dc35d88dd0102038c00f83d10bc640142528401108a210c423882115b6413c45b8317062618442bb857b0dda0a2c12e87ab0cf630ca9c2c15524ce255c1d4938f031e263c00b938d0c7a063c00980170aea0d4c9649384a71f05549338957075247d49c6841d081e106c31e8f611c7e00fc280938e9c7f38fc009538f86a6235404388771196237426087251662236c2aa8795200a177c0c9833107194e369b483c500d247729c5c2a90cc905560aa832125354e0e464857527054e2697f9387999a458a7bbc2bb0d2619c47bb538591962dec46453838eaa2c1c46553818026122c8e952c98b1a16746d180170026496c80288d509824b228a1caa9266e1512103d143040d4dfe52d8a1914be29545428a36a6a7284c4eb8a4f14624d4c4df537da2c627fc19b8f9121554dee97884c126a94de69b7875511d2332c9ae93778e8e15545118e0514492d264f789ed13c6271c5a489eaa6eb142427f851d01214dce39393629d3b130474e537185de02d42a64ed594ba292c3388ed4a6df296c5148a5f239e29329b6c9ff237e27229b5c6df00f93d1e7a389f2a6d3116c1d183c4a4fb281452c8a5d24fa27c29b3c9ff0d36280a9b2ccf7174214229b1ca0514c201cc4f85361919e2c543a9935f940e296c52f927d13e546568ca89cea6bb29245228a4725fe274a0aac15506f54d6e1898a04a6b309fc035535793f201cc4f253558ce228c26a7ca5b1432297c51b8a5507a213042f486931a9d4d4e1e88fe0a6a3298452c8a17146a294c8b183d1199a262a3c8c79111fd4d2e500867114054c4652d867114bd0556988895702aa0eec94d80bd267702141bc4155a62217d44ab8353267615d43af85a10ec216342ce8da100c24c749978621269618dc31f863d0a9a02f409480b514c605540a882d905de0c049a68ca5269f4ba44fc89f513fe272484789b0a69b288c50d8a09144226d49928a24994b0cc41898823102e2d948cc8ca4a6974cec3b093110b4201842ce932f0c42163498e8da10ebe15d44ab854d017a04a405a8a6302aa0b642fa835306f20a6c0428719076e0bbc965864b05fa1cb446888cf1042212c3fb9349a5d227e464c89b0a623022c6d09310a6874d0c9a3872711a2233c5c98821162a1d4c7b18b8d121625244c08fcea68f289c52c8a3514a613049a2c5e91cde458a9a1ca2914b628dc52a8a61268317a4647533f93ee280450191cf13f94cf61058a06a67715242a281871b4202341bc53398a92151405e93379b420e8c0435335a4ea1412999d32d0a953d8e7b189eaa6630364042532f881e4c9a996c0b509c94cae2e385c90e314ca605a929aa63f4c7c4b9532787420fc2991d0db14054c7620d846109714c3e3199102a60b004c00f52ff83de2a5205ac0b5261d2d262608b48a5ef2c1c95c495785aa)) (q (ReplayFast.packedGroup 6 0x276c52989f103de0d5461b8b9910593ca639388d111ae233c46c8bb110422124545889112065114794890b129227d44e489fd13be3aec8888c45244229c2794c331246d303e96283c102aa4a6ca25812927fe02f42d0859d0ef61d9460786dd010a0b44794927d0e4a235c45c943b06aa28044fa945393fe36fc5014c0f8b421b5c6078da3002a472400f9451807a484aa25d2c507824a6c05a84e502aa4ffc2ce944b0a71513e46b8ab518c95136183811ca89718ec0298623016a358c05e815125520474a24c307288f0b449f2544593f20d548ca5443866239d400f52c5a58a16342a2854926d2107420d85df286f05446b1542d9312244c4fb8f17144950ae5108a1b18522822962c3a9285250ac9628a7f285a50c43209436a8830194099808504a150fe73c8994a86f50dca1eca0513b6294c83c8a5ca86f50dca1d8555267550ee524943993fa265448f9212a86f26244898a25286b484c4fb5433945a155450d5431a6d24e34a0d8014a85b18e435d93ed27192d262d08b48a58b0554a1683a9285250ac3bd942f0a8a15349ea85a11ac602f43b2806702a21b741e28085083a108432082d11a724b1453c542f9b424fdc2d08768a857189ca15542d8c7250ae9b483c50a9a019c6b154298b3a151497393688faf1f5c4ef542798060534598542580fa396c49c542383ea03cc4d35421816600faa0fc5551489507609e92350926152a9f4d41b08764fb4333824327d1506e33282a30cd55066a0a869b282f25cc501541592e627faa09d0ab13e1504616f89eea81f1b4c9f68084a81b06ac8c3540b81121b849f3540981121b82a03ca031a1627baa02c6d30486199aa01c137010550066f48e2d22da168c3ad89770cce0a7c03e53ff8ed64fdc2a253fd8b1213fa9fdc7750bc605f40d453f9a15627a29fbc48d1b414fd636b93f38ef61d929f8c36b238223a29f7c33706294fb691a8666a7cf04c409b93e700d54fae1058a05175e281a9f4c06b04a2035c04253d58a8a4f542a653e79e22020a592ca4b144e1554592478f833e0cc43c753e5914e224c43b88cb27c70d547e053e19462291c9da8bcaa7ab062405a53d1883a106c2ee53cb8a162eaa9dfc72911ae233c55a8b1515164db45ae836b25ae46545e59163148d4ed61ad8a00a71f004c09e53179b76288c5d68a468633436c98b422b99f227a20aac15504560c649da938f0c6e42c2964d2c90d361a5452752c994a21a9452b50b18aa22de616793a88fdb162c24a43239f464f2c2824319a76a0eec1db85f504564e3c4ab83a302aa119c2a883a90fda42c42b3806b25920c8c9dd856700d60c641bf82a1053609fa18cc55106a60c642a787270aea2de49ea43238b12153c191831904fe0a6c1bf52c9a7ba4f5a858c55106a615cc09a854f0aea4f7485847ed8bea08ac9da938f12ae0e841d1815508ce4efc2b3806b2592153c191831904fe1c443f653bf82aa119c11593b507460e849c7895707764efc1ba93d1002e121425893df8a9e055c2b9538f874619ac9338a6d0646153c0c7938ea7bb0dd42d08016a7b7275c5098efb137d4efe3bb93bf06fd4f66124866aa7af0c842a753d5945244ac51b47ed8fda09fc7b0870127a7125400b53d186ea0ddc00b85a10d8e12529e7c6950ce233d29e6ca310af2291a9e5c59b19ed255e0c78956a7930b5c9e3c2d51c9d4f0e39388cf162a1d4c3aa8b850e861d1c7b18349278a458c9e1857f14894f168838a4ea787458c33b93c18d5a266a9dfc08d263a3d829dec0910a014eee52c87b314b94ee64589302a76f16749d88ac70ec54ed611582cf045605542a888b12301389e2d086d11c4d4ece45889f0a763167427f53afa4ce0924333866b087e1b829d6c18b19ed4eae2a893a8a713298452c89db14a64e2452e53a991624e729d3ca5914ba4d5e94089f0a327167497251079f82275a7fac20b13fa272450389f513fe27e44d881ef0af2441a71ed357146d347629e866509261b821bdc4db232508ae115837a90bf320c4fc422b90be499c2fa815508ce15447fa8e3d051608ac31b86250c7e18f480080530ac6138426d939306a60de468e8181023e34e468590c993fa280c4e489b123322e547c44ff58a7a1d84332422b90be05542a883a91c7a0a2c1158563183a464c210864124ce4e4c7fa818b03020c1c09290c8a74b28149d1cd0b13e1432699d8b249feb499c1bc422b82aa217c14592670aa23fd41e084e109b64e8c9d2835306f234748648181023e08ac09053a590be499c0aa855106a6014c86483071a3a048a997ce2d0c521b2c9978dff0c414e8e0aa885f0516499c9c9d38506f13fd671e885f02aa30748c984210c4e190431c93a31fe94bd689588d49feb499c2a8835307520c1c1bc8d1d030204948e0882d25ea27dc4e68a251fea278a97ad1c1105a4bd49d28727140a4e4c4ed53a386a60b44169875d914e1d744654e3d90be499c0aa828b25ca136c9138503031602ec71e803e8517006c220828aa5cb30748c992e4a593162c2e285c31ec2005a858d2c914c2285c52e8a4b21621d52964c725119e2c543aa8a19149a2eec52f485f90be0dea4c7c56700d5217e96483bb076e0e8400e801b131e063c0aa85750bea119c2a883a90b3a16343af87610b42018400b931d05b218847b0857302be058417793a30c7e) (ReplayFast.packedGroup 6 0x4ce45ae538da6e650c4a2088d111ae1a545d888b927ca401c957424392e6090c5004dbda5da36f43148e39271a3b326dec3a900a651d41e193331b7a4a6c05a92a9286e139429c811d060e51bc99cc2d10aea4ce2999ca0514b2276c5308a5d25cf1a5453d8e9f240936f6a358cc728d60ea4973849701c6120499985231b7a1c92a35c9a928d551d69b483c500ce4d9c9bf8cc728e951ee53c89dea8eb358c2a552ed8c4e19049769475140a0dac9c454758c4e190497692c928e71c9446b88cf156a2c5453d936ca5db297c5308a5b14aa4bb44ee5469a34e1624285908da11a1782a31d2c9175d517e4e08671137d51763c8947099eb33d44fe5441940601cc4f752af8ce238143d986950dde1bb40a7844f255d50c6500807313d950763a28fe99fd227ba9edcaf9117936f646b88b910924f6ca0e86951b79507650a89d91df62702a05c20b13f94fee588936c98ef2ad463b53eb93fa15544fb52e18dfe4b829f4c35b13fd0976031825ca71b4b2439288d7119e2ad458a8a7b140227d44ff945d14054b1e9638a60a6ff281c98890daa6cf281452c932ba4be29728d8c1850a113cce64189fc9d9b28141b593509c734dfc53046ff9e6628a2331d4190ea109760458da11e55090e64e8a02845b1e943d740638cc608b48a8842100c617d4121931d04b9198e11691510786108403185f50dfe4c7431186ff1e5618e43bb93590d221c0433185490aea167c71c4663826e198c04182d106990976766877726b1090e8a88ecd0cce4fb48d882430a924cac27293e923920d6c12e532b8b92171c9ac4243a8823974121938ea36345449f6866724d223249f48297048613949958e5d02661522766c6910d7e46c48e492691d9a3e329acd2990ccd38e671c885f11d221bc6658b930e4a285c5299051146938e6530872528e6233a42fca7b10be27f237fc58f0a924f9c0be86fd0dfe178a116c0630c724da49c686650cd61af4795923480c7108403186270c5238b411683c301c6519c9b99363119e2c5441392e70aea51ea413c20b130227f44ef8a0728da0d041b091a48cc74f9c098866326b108b69b48f2b2861018e21094690bea0ea471c864b283a0f0c8a8806326ce0fcc41385ad28ce08b405b80bb002651d460681ac845b0b6460781c503864fb414e827f045a01ac28880dd09c9209e1f9806326ce152405a84e5104e4f46288935b81221422413c12928ce209c50289f1066e4d6a413c82728dd4d9ea3080e325ce519c9b380b7002613942e59474a6cf0b6460781c503864fb414e827f045a01ac927c0dd249d4b9e3ba93fb0a461772031c08b28c65194a0585490aea51bc0315151887e454271cc3c10c8210841d493d1287a517c973843f1c714b9e21083a9078219049e8943d28be4b9c2ba9467267a082c9b393eaa7a31084320877527a215d42c5946726e64d8c4678b1528f72d744d4946ca29f10fc8a74827904e4bde97b835b28f327f42bc89f8904f1c9446b8849120623444108933140e297c52689f31432436c5b28b77208616cc5c6835708ae209a031ca171496294c5308a5d146a129434d8062a8ef502c05a5475a836150c0b1806b04860afc13f53fb8eea15242f1815127f551ce5d78a55146e28641e8904ea8e30cd47d0541da6d20f149c686650cd6506c0338019283a022c370491185762442a37c72d11ae233c4248b15120651b65ae946b9266281c9098a5ea8cf0b44169938528cd51a61a682d105a64e140439467810a303aa32c08b2816167c2a45463a8c2163ca058548a8c310fc2c58544a8bf1c944688b21259a1cb44678b1525720d6c4fe89f719ca27e2a2ece4713f14b4e5278a131d564b4c200545b8a9215342d08da0a8ab0c54a25c31102e204aa9adca05142e292c5298a3514ba12941e8835508022114410935aa8530d545c6540f9f36100417a80a5079e0f2c559422d80a20c2411652c5945e32644de50ef93824b3c6244b998de609943764b25862a0c4c146823e95f712941e8915716461002470c9f92866342a46fc8491a751f5e57d861088432e642d18549026e020c0d7813121de116c0358155258a503c9f386630d2206140be81291bd2193404585f50ece4e1421083c107e6038c587877b0bbe0d34291827f055a1f5c5028a3513860cc41aa88e1154d1f5e39288d111ae233c4108ab5109651444fa89ff13f2237c4d8442188b601ac12b854902520ea49b4942901ce1074210841b023e177c592872711a2235c5908bb1104222e49f287d725d60cdc4fe89f722ae27e2975c9e513c6455c4f447d78fae0c5418987450e8e0a3411f943308ae200c3fe92eb200e1e9c823855f143d503e2d1808b12fd4b162d1808b21de152422d8da10d764f9a5ccc155258a0f0c5cc858d0a921514a25945514fe503ca2cc0130266515ea02806aa8ab16349ff545186aa1fdaa25c58d0ee250bc35d87689ac3007c46688dd119623144538725094a0f446b0540fa81e303e7c680152392007c010945097332e649628c0f14fe0f040aa877b246d4f965818906a46f45b43b387650aea167434886d30026368c00a925b01023ca6462872507a2413c4674b99981e1aec3338239258a29fc9f683c10c76014c31185f502aa0ea48a38dd90aea4f9405b82d30176004c27283070502501429c811d1cba064c09f8f29140a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x295c8cd8a4696474d4c5918ed4843b0874155536b810a021c041936a821f03c408754bda72a2892a5dd28114a12cc6965872511a22c8476a92c3166228845128a8514112cc639288d116422cc48ab9395283e2a1450751f194ae47c44eb54b98d222ebc46454b18aea52c2a5bce4f12c552d63389076a96703c45d254b19196231445788a711ba03c46e654af8aaa288a96ec6e325b952b65098a4f1462525e1e89496a9570b3c03152e38b1a4b8a8ded1bd010e52a6332941b0dc1529e4748ccb26d9259e0468966a9474f54272546791d22d72a24c36b27d54b4e53d88e91feb205c6354fd7908e332c9ae92d3131631d47eb92cf14653f5e665948f03de0f444e74d4f9a9e28a2031c0630c7e189431b8fd728923fd4a3394a2a94b4cf471e820b13ea27244fe89ff14060f446fc81ef0d361842a51c6370ac618fc3128d39267a01cc4e489ff1406528634d949fa2362db2a4bc36111353fd6a4b94490786018c31e863f0c4a18dc7eb8ff520f65194039833113de52764f58e75138d51de9ea929b1b42022c05a54659406277c9408a009feb45441f98ff50a1e3694a3293fd0a0a1de425f81170e753fd6a3b85290a423fd2a3bd15109ca51dc2a48575016e0b640e286670d2238f483d8b5d11d2205ca4e89f520ce27faa4ec073293727ac63889c6a933293c73a89d699e7506c8a88cf2a92f018c31b86250c7e519a83dca0714aa41ec52f4fd780c618947eb54958aa24b92a49cd1b13bd4c964fa89ff264a280aa47ca1325fe272aa39c6d300293f5e031863f0c6e519c7eb855128e6522e45889dea8e7342c69c4fd780c6512431b863f02aa209ca33863d075251cc39785290a1e523c3b390df0a9a15d4094813305b20714884866b1fae0d544fa89ff264b27e44d89325140151ce9be84e5017e51cc4fa89fd13fe280c4ef89f907a212941a0948aa8e702fc198947314a227644f782df10122a2c6385473866202fca3989d513d60b7c5d894919056409aa47c72f0ece1d94a1785a30b4252363698013002a0b62a39c331017e51cc69c948d1cea273aa46ce7513960f44252948b9f1e0b7aa39ca4528db4efc524546785a60b444498877003e41e4453544980c618f460e93690bea400403390de95f727d44fe89ff13ee280c57d89f8a7f7289483c89cca783507c51053bfa0f2274a9cac5551491437e2a68f2b1ac5209e3b790de80c7209c031855125ca188c2a884211c5a519a97bc01f246f1ecc4634b838026303a413c0630bea209c31c863b183a13842a88b82904f018c469882700c60dec2a883a9246e30742b192f727424b9297bc72511ae233c4248b1512064b9492392f728d948de2a883a907824cec2a892e506f64e82616ca0f145a291452385e9185931c60f78db6904f018c4138c7109c215442fa92370c762e0e5c192e505de0b4ca24523782aa018c1bd882718e20f049be8467246d4df69d88dd909220fca91bc4bd0ef60fd42a884211c4e1d9c2d19236a5cb1d1c8c9c3310682277a638c5510752464c63893a505a247fe16988ca98e315449ca872511a22c8468592eb05a20b4c97a88dc904f018c2b1858d183a4b943208639104e234e6c68a04904f158c2a883a90e4e50b4467912b15165112210c7470e8636ec3388b65140509860418c0e84bb268c307406388420ea4031825d104e18e4311863b18e24df4469826129120ea49be88d304c24efc94391ff13fe293c50889d5148a26f4392836b11a2235c467882110922c5454590431f9a3bec53d90ff170a127c9e053bf84164fec39351ff87524df44698261290e1a94a394261935224cc4b88a0714c229544ee8a19149a082c94381ef0e4a27147e088d7008e2bdc1b4836716c221248ff8213081229c48218261093e1e0a9bed44f26fa4efc766537da89e3b34a27948b28fa3b3e39388d7119e2e4c55a8b1526da3b3c52789eb06d64df2767cecf290d522ea27872511ae233c4248ab515164d4c9b68ecf145e26f4a42c0f11d29513e5308a5b14aa277450c8a370bd24d0e1e8944e98e3209c31d86230c72018c2109343290a31c4a44ca0514b2276c52986a51d6235b2638d48526d231c49f8d48913fe4fc4a0a54899d82521e5008fd513ad52169b4946f248e4cf2a27d44f0e554d0e03188270c4618ec210863918ee521c9b4948518ee521c39388d7156a4db4663836b0a9604a49a1548794b2276c5298a27146a35b42f484c11ea152162108063104e18e4311863b267231de52d8a5513ba1bfc0f785e918ee1ea2a41ca451d9627f2a40ca01148e3f244df547f86b627d2a3ec523238951d60a48392a5db4bb496f872514b23a7650b8a271d3a28d2976c8d1119e2c8458a87511daa1a945178a2122ae291276aca31148e455c5114dbd8eaa4ed435293e8904f0974031842125da36f44138ed4a8a7123c1f9538da592235c46788b9162a1d4c1b58a0113ea514c4fe53298e4a2c2e5858efa91a74ca48d348278eea209c3149469271a234c394927ca71b4b249c688d30e52281452c8a1714ba292c252867115d9234e96488d2a8d351ac530538da34e037ca344827899a4ccca35933926e64e3446785b1162a209a76acdbd25da51d49b7947d0aea090c47488eb172622e43928a591daa285aa3ed3690a8951d69b4946f8b121512a1bc6710ddd4ce639388cf162a) (ReplayFast.packedGroup 6 0x5c1dd831ca95f0b3c95d431d875217d41db86250c7e0ee4029806b059e0c74192827f25760a743b2872f0e62472c59192811bf152b695a800f07463a742ba90a9043a0eec312863f26de0b3c5ae88e919964d7495d834126ed4dce31f8fd6a67352bc5234fd787420074987936f298223a4476889119964d741d483b71fae294474b8a21283e334a999ca251466327c4e052b5801e0e8c8548155043a3a741dd863f07463cac2c58017104e16242a681350aea0e0600e83b70c4a0ee436c8d4f040201ac5ae92c9048223ac15588b9055a0b3c1c086ef0ce2293c4eb81ef29593b362d085a30eca1b2400b4e9d8c6e087600783a3043a151271cca591d3a294a70dc4570e8936f658a884b1662286451b8a550e1f1bfc614421d843a003c1d181551e5642a46de85a10b3a163400b870f0ef648c41d483b707764b2c39292ed11a22c8476a925f15f51c3e6de85a1001e0e8c7958017003a42a410e801b0a9a298c032825502aa1b2400e86230c761d9438794c49b7b003c10e83a3215215d41db83bb256a36f4314937f1c364ce49994e1ba6e6510470d94309b7b15d471c936f1b7a4b2a71cc5750b123b3471c52b587760edc1d185750c4618ec95a946f27e253365038a291f6229329f8d3f129632814513932f9f62292a95ac57518ee3b367668dbd960e2cc66de8750857f52c4509421d801e0e8c854854d026a3cac10e85a10b3a163400b83a1075217d41db83bb077201ac12092b5057e1b5c18e8621053209fa15fd2cb0e4a23445908ed51662192c97882bf1c0a0ca413f52b5848217d495a421d801e0e8c854932f043a331e31482cf198e532e4f994c9a62229e2663c575198e27c452c89db14ba446c64e52ed944a52f48958a32843b003c1d190a9265e1b642a681351e5605541d483b707760ee432592ed00d6005c15f831d0439531e00b94c584020aaaa5cc3411ec52a1e5098a872963288c5278a3128031304614421d8482087413f532f801e0e8c854854d1e564cba9c1c48509261c62997c135075217d41db83bb0c460ee403592ed002e090495ac2c1063a09fa958cbaf0ea2296450b8a53146a454647485e919962c72854cf2b22a2506c00b4df993de28cc51294bd196a270266eca4f14b6284c5188a4714ae4b24606cdf916390bc63b68dac859728c464f89be801f0b2c007806329560bc416a914285e33bd48e982d5118e230c31b82f09587231c178d281003d0b2e03182f11586055403182d5059615d4178800f2562018c16a800f0c4a3032178c00f00c652ac0aa82d505960bc45548549050a230c01f8085010600ac0438043026a0924333850919ba209c3b388cd21521cbc39891cb005a13945f188d485e315d4165815500c60b5400782f12563209c997859d1cbb0b5c46688a711ba007c1d4863f0c7a224c46284a507a207bc200884315b6212ca004d61864a19aa178c2cb02aa018c16a800f2956189431f915119e6150c19382d7049a020ca6242cb8c6e003e16592b100c60ea4007863b0c820bc2606d15106352f6e46588a7003e33ac464431b85ae0c6c57bc08517b50bc616a94b90b3a163416b8d60801f0b2c72e92b100c652ac0aa800f05e218e416a9151298e0fcc2ba92b508b6150c9b4832705ae460412488cb007e00cc010803d114e224c46488c50e4e01ac9c181ef06e60dc45c98baf0d5e1eaca588589181a2334457903f03962bdaa58c963249e52c2a63c5750d76168c2ce82d727da237446588a7112623141e8872511ae233c55a884b18ca1c7c614400f8596397403182f1001e0b542ba8bfd85ae0c6c46588c917fa199a007d15100c61aec2d182d70cce4fb4042800e85e30b2c95880630752192c1e082f126cb0b54a5c42f18b460b5c16a8b48859752ac72e8063050a09242a481390a8a10fc55492b10bea199c34882cb0c822b0c13f82d523020ab415f93651196229c46288dd0e4e0d041e888d7119e236c55a884b0f2a184470882f107150b2e0318e5d050a092433385f5298e09fc380829d0595531e5618062a9834b243a852ed8aea166c2c592ed25c15006614871f0c1d477e2a2854908b604d40354ec1a5922db272ec06305aa17d495880630752450c2ba8ef523a6153479588cb114e231c09a94010c7618e444988c51cba3b044644e5d919617a401e8021006615d42ce858d11ba233439483d11692235c46c8b931b3a397455a88911b92132426382570c1e3aec8ef87a2a803018c8a18ef523a6232c46392b1114e15d4a00801f11921a4c5d7540180c6450c95883a928b6168c2ce813b11ba232c00f88a7118e2a1446283c116914cbe716815528021b2c2078dd907e14ac603182d52982018c8b7932f0c464ac4a5cc575297153162ba93811f7649a46158f98a9730b5c465801f119245fc5d752b5a3a61994a5c88caa5635304031916f265e188ca5586271552151414280431196230c01f8033004200f400f88c9118a4da412b82490e4e133433388d111ae233c3488bb111722c545458baf0a12473487f88dd1906160446692b114e24ad433d87830a46031c457532f82aa1b2c6ec932ea987123c2498620a983018c0aa86230c4e4a6c09d94bf02764ffc16a858d1196231449c801f118e233463fc6910ce231faa5fc2d526d51f5e0f787d6a6a729544ee8a19146e423c4e2519b9426)) (q (ReplayFast.packedGroup 6 0x1c022fac3d7059a058400784670be9214603593d916f11c4674e8a3086370f5c1668161001e119c18d863d0beb4da42a781570bea01aa1bdc6ff26a50c6e1668161001e119c2a8815507520c6c035813523160b5416b854f266e110421f824d06f6393c380c0830e210c6e0aa800f07ae1c041db831b29564eaa388cf8d002a4bd492d4701801e0b349b483d70beb4f6485843d782c2055431b9147059e0b3400784670c724da40b083c50a9e055c2b985b100d64f6409c83a1003a18ec37285f50aa205541d48c0d09da080438886910e021d1c194827f07ae22c44f543d78896095c1ca823904820f5c237801688972ad446b872727650f5e1eb8a6113b635b452c43d78e4e234446b8b210f5a21243a387ed0bd24be4225860b0cb610c4428834f107e38641eb8855120644fc26c8023029630ca70cc1ef13991fb645889ec8e23153c09c87110fda386400b4c0d859a18e49b4800f08ce05841e2854f02ae01ac9ec85f50aa20ea4606869123063f5c529912b14413f5e7eb8899156a2c8446b87271946289a8c1c8b113c93f5e74e8b2d142e44ac5044e9d94b244ac5114e5da5f218441e88a12981b0b34007846702c2153c0ab857300d604e41d085510e221fb400b824125e51fb625887ec8e231c4416093d28faf203445942cd82c230340aa82cd0ed61a448a3800f0ac6136c1d4863f0c7a0eec9be806305aa0b5c00f88dd118a229c4668893094a0f443eb4c0d859a003c2b18e5d244e136c0b0846702aa18f41dd84bd00c60c6c1c0813b0a8204e474e8c0d1d9b0b540424e9d85aa2ff2606c6d907ea125493480150102401492d92c9003e231446385e91819397631b82cc9bf3275452a83612331170e35d8a6c859b0b34007816102aa170c2b192588b8705541668161228d0c762f4860e859b0b34007922702c215440aa83bb00c60c6c16a838102764bda18dd3d90492150421f82d506360c9a166c31d001e489c26d8161078218ec1dd80630b864f641664bfd808600fc28045c38f3a13fa1c0c54f05aa0b5c99b431d801e136c0aa863b0776018c18e82cd0647158c335854105aa0c9c16b8bfd11ba23342bc88c8863b0eec31d922709b60924166c2d70639058619183810b3616742c481610b86003c29e85750c4a52a41664cc794aa277452d8a0725fe32d655b8c70994b276452881ef25a10b3631f8625059a154445894ae86470e042ce8589001e136c19183b500c60b5416b94b686470e042cd81610c4a0eec5d0806306462d2616a8b2385ae02124b1c9f513fa27dc43589fe8703003c233815502c20e0441389630ae6168c2d085c30a7a15441d485f50c4a18fc31e90010036005ca0d842100a6056c0af85750aa2462c16782a312b61d94397811f16461ecc6fc49638702170c0aa8161104e15d431283bb00c60b5472e43818b860584007853d0aea119c312863f0c7a0e044b589670cca258c7eb83c492c70eec03182d505ae258a1c0c1610c7a18942e1800f0a7a15d4233855102aa158c2b3858b0b1e0f14a548017084218fc1c045c38c6e058218bc76d1d990c2e4fa89cb18e22842121cb6513f90876151829f0c4105865a48317043a003c29f857508ce15440aa83a90b8615cc0b0830b17b61674a5683a126de329412188e917261c9c9dd4ca5864e0a7c151862128c64b2a5edd2cb25da1c944688b210f663b52185c5c30616166c98e83170b3a0874a56800f08ce2d242b981610a7e15d42a881550c76188c65293f117b532962ce8327052e0a8c96d430b801e119c5a485c30ae605840ad815f043a154400d83a90bea0edc31d853300a6329497282ef12b6047c1854ca580a614cc2ba82cf12b60c1c0918ca513e2289c51a8cb51385329639288d1164222c497545c38752003c2a885891692170c18b93bb2676003c2a885c3062e16245a4821d076e4eec2c68575198e518c6a745c3801e119c2b3806b043a426c16085c50b861c6431d83b70d8a1a4418b858d0b1215d4958944e96930eec10e4317843a003c29e83a914da453ca0d8691213652b400b8b490b4615d42a892e10ea223a44318b93062d2d2610e800f0a7a506c8a780170b46426c5368691152615d42a883b5244e09245a4946916ba2ebc4768a4b142e463c52e4b49843a003c29e941b229e005c2d18a93244e0924a5683b514da1a442ba85510d722d245edcb65140d2d265ae8baf11d2285c5299067146908760078063043a119c2ba83a9194a0f1431c862705ae0b545ed8083169132961bd855105aa0b5c46387b3003e18ec18ec3c10c460b5445388c71196393c44988c50bd24d0c46e421d801e018c1bd853d0aa20ea416a82d70cd6232c727824911ba489c97a400f801e0e8c10e854484ab27f48e789f6843b3a7400783a3215208740aa831d04aa16842d1945b0036298c0a891830252209c98e83a30b3a15d400e85f5076e0eec312863f19494ad69bb8a4708423814a5e4ca585b24dc43988301269a4c941aa8ca484ab0c7474e800f074642a410e815504a90b369b7824311d2332c9b6836b06624de212ad2b50746007400d863f0c4a1b642a68a6300ca095416694c4a56b15d484d92b507764dcca56c59b0b3e005a191c59f0a1e0c8a95ac4930dbd426e2c5858f002d0c7695a800f0746153409a8f2b1d3a15d4854821d02aa426ca5685a10b3a) (ReplayFast.packedGroup 6 0xe641e5ca53142e296451a86a51a8e2cb21ccc00f0aea0f2c392825d119e26644b0892313aa284452789eb145e2c543a88755052a330c1cc8a449987158c27184e90a462a4605f94b31379097639288d7119e2ad458a884b0ea21d545ec86a5133a249c5098a3113ae40641e88dcd04ba30a21e5ce390e4a23444678b21162a212c1e587510eaa0afc5088a2113d628bc14a86ab09823c3c67d81751522157c4cd8ba5868e40ca548cc930e8e03341a3899a87972c5442587510d4a0afa0aac1610aea18e431d800f0b12166c2cf82cf02a9091639288cf11b22e4c58a88910ea21d5412282950d561a945088a21148a3724a0f8c691db616f433c8199133505560aa8a5313b64b6452c415582aa0f2c4cc8961124627545088a4f13d6291404082810e562ebc46788d9162a22443d0875504f205d427184e90a2202fc5d289bc87970554266872511ae233c46c8b9310922c545d188910ea21d545ec943f052a3d8c3528965124e284c4eb8a471b923aec13c84e309d2144405f89bf174a011c60b81751d8e29c42dc8783068e1d1a13cc7550ea20a542a892270e8e16f412b8cc282ab09e4497896d134a294c51389db142e29644f88a4b0aaa1a9491c875103d223a44768863199622447a9815518d2383c76d83cb0cf22a4213cc725119e236458a88910ea21d54a1f82951ec6091435289611246288452287a1283e39da122c7550ea20a54a1f8965124e284c5118a470aaa343c63441618c7218ec1228161289e29544ee8a5b0bd2298439288d7156a4a7c4678a8b11a2286426684ed045b31941e783cb14aa27740f7897113524c5417c905302ea02b41164161a5da091431c863b001e058413c8c2d8896489c3d2c1e10bfd112e27184e901be14e213cc27914a6285c52c8a3514961a948a88c8284f31c944678b1504f226644b08923149e27ac96b8a4516e61d44356839986ca1e8213cc725119e212c58a88d7156a0e642a2842f04f226744938a131462275c5238bcb0af20f448b28dcd1852406412ec1750e3e132412e42798e4a23443d685e90d4a194c33c827887331c9446c8891119e2c545c98551244e1d0c12b8279133a25944938a131462291c5e58579089643cc8b2903f0d621eaa13cc725119e2c5446b8ab50d4a262c63a91630cee30b422587510522263448b89e51c1e3e4a0b0c2cf0c72091427692ed099a18ec0b0896d134a294c4ed8a1714b2292c2f481ef1ada48e444c889f114215f42bf883515f2207417c82f5015a0dc43d787c30f4a03dc1cc915c82c30914976863b001e1c9c4688bb104f227ac96d854925ea058296dc727119e2c545228e0913d6383c52788d91122154491387431e4a095c33b92db27854bd689280bf25e72abc17041618e4e233c58a800f1fb613a42a881610e8d09e6392827906c24f1213cc8cf162a235c55a898b22c60f1c1a985ff11f609e49ad851109fd09e62a4832704f2489a976c245001e158c59b84e309d2148c95952eb9ada231a970c43d010d4b7621e80169a1301a468452db86e2266a225cc8318590916122863b001e112c55485450a9204d496d85ff03c207640358435086e116404292dca5b7460c968ca29149a4ac65f189f2a307460c52989db14b227c489fc6a5293d112e31d82cf0aa20c8c2a8918314a6276c52c844b1ad9248658a913e848b18e431d8245059e24828ddc3432065463e8f187449243513c8c1892f12da26945298a27142e29644f89351146a13041b2836307a22a6c111892114f1460e39388cf162a2e4c89fc3610ea63d8c89f9163133225844918fcea27f26744b289271f9d09161228549027218e4a37879d155214247b0c4ff19cf145c07f485181962e92122c63b0c7209141678551230621443a388e902c2513a428cb93227e1c9c52983d1142d0916167800f0c7618e42b2856700d615447b083c70f3a44fc4748747048a0d4c4284245848a0f1c89f87470fda23a42a7813b05aa17fc0218201089609d41f4841b05561a440b08ce714a905861b08160848b153c09d82450482010c1f4841aa27f332c5c9872702aa29827b0c5650ace01ac31d800f09fe14242e985d10a2e44fc0c58f6106fd44fe2ff809111f642c613c832690a30584191c8b113e50586a5c875282ab294c4c58a5880c748146a48d8e801f0b343128155059a05841918de90ed64fdc36a8615228e457c007855107522144031920d077642c2428c4670aa2347c20d82d525ed106e00b81390a9d0c8e0b0800f02aa106c26d92270776018c9e488510a820e04124832290a3003c20d82cd0776018c913862302c2153c9ec813b297d106e16686230c4e058400784670aa20ea49b483c500360e842a7815710a2340409e8b41083542c699d93ba9abf13fc28b8d5e87af1b243b4431b868227c2166c3d70636018c1d182cd02c2003c23381552162209c9ef50b1801e058418d806307460f5c31b801b0aa2153c0ab813d011652a42104fd782ae153a74ec577157930361b5907c8e03014ca2645f5939e28bc518841d83de4be21ebc31b00c60e8c0b0854f001e0b341d0855107520f5c20dd33b24d90f5e0ab8d010a110c6e1668161001e119c0aa831b07ae18f4413936927bd103e50f84a514110f5e18d83d7059a058400783a90bea1074207841b076e4ec4a5593ab1c4e46ec2a882d505ae))) (q (q (ReplayFast.packedGroup 6 0x381433992af0dde262ca6092db239a157c767c2631f252ba628484150a0513c64a4898113fe272434d8c3b03de473487f87510bd60be430884f108f62ba2765cbb121562b7c3378aae9ab324b47658d590e4a0dac4678b150ea63d245c98337215619bc6ad4d2f87a234bc7084d5982aa27fc4968d5914053b2e0aa892d1d9e1904765531da306489c61e4ecb9d963f5639292c918493b2e9648949130227d44ff8a0314022a14338872720ee2ebc9b084a509360dcc1b88786925b05541668ecb0d0224b47ea85ff03c207648ee8441248d3f565038681059a27cc19b85ff14c227cc0e38b3a925b3b2c3408155059a24b42ff81e103b2477422091ff059a24b476586810bfe07840aa81d90c7647742208fd505a6224a7ead1dd08823f5498ac2d3114d3f568ee84411faa470271dc0e11c7547061698876925b055476586810c7624b48e044ab8f16216425551c193e2281419b836b2382356e41188e906221d4c11c8d5a925b055476586810c760b3449652ed82ee4bb297ac0e922794bce19b83109f6717b4849497b88ae51720f6c1ed1f6524b639388cf162a24b44bd89fe925b24b453d497b8e4e23445d893e5119e2a2c46b8ab5129226044e489df03de3f0417c837112f624b6348892c92f72ebc3068c810c2225ec2f58781014a4bca976c16d022512ae2028407089a12aa765c1550c763b2c9768a068337066c54b52ed94aa27749f18a60a5bf158ca3e4ecb82aa18eca44872511ae233c5c98ab5162a4db476592df149e0dac975c3311f221d1296fcd6d290d0b362f982cc9d97275476589d6924327ac6b689c682ab0b3c0aa89210d1219bc96f92e194f227c296fc66f1e5219bc68b8727119e2c545ae8575050924861678920a5b74b243a952d98f5a194a86bc517097d3e364748ccb14f24c0a490c1551f1a19bc4908575274e1c9c4678b1516ba532a490c74506361c9c46888cf1726248486b4f8d82aa1a0431d8f8ca3170d845304f8d859e3e328c1d2270a913e3633791831e5329e44f94e3987a230a430784c11c31351e1bb837500263e325b5ca090aaa283a100d38115510586167800f0bfe2dac31d8d470c7623ec0e3863902aa09d40eb82d7040246247c68d0f228e3ca40c4875b055605847dd8da3068238e27c6c35306ea0ddc7c65189a5c229f27c6c0811f1a3f047cc4f2985ae343c8a381890aea4e0c2ce8dad0eca02047c6801724b61a4479451518b423c325b5c155001e17fc5b582cf0c76351c31d81d723120b5c1a9875f06ea0ddc3ae8017064210f42a74b6b801e17fc8a882cf0c76351c31d815504ea075c8c58b6b23120b5c1ba83771f19454600785ff059e18ec0aa91511a8e462e31d815504ea075c68482d723120d4c1ba83770eba005c363843d0e32120c74551899a1e14fc8a351518c7616341e5827505ae451c1a9837506ee2dac7cc8fc10101453e31d86fd1e6f23ec3334b73962a2dcc96b9163279905860f1827511f6343c09c94c682ab0b3c0b081551e6e453ca54844126c93cde007815502c217fc72482d7237a3cdc21d843f049e075c333828500d61b84933918a9e6f003c72488c3010e02143708667049235dc1424e4988820e9c3328491295105860aa8161061a2984a6489f3001e17fc0ef89dd0e4a296c52a8a5f0d2617a498889331352234446b87ad11722ad43d98e051c921954805860d029e112479b50d794aa296c2f4931114be1eb43d98d711c91058616781609c77489c27446d987be0e9a0b0c1610c82055471d86d8a16335c43294e3b8aea530447488eb19962e4c45c87251c7540ce0ee92269c77294c50b8a5d14b2391c6df8a350b12292a36cc16102aa003c16a82d70bfe077436c88cb1c763b1e2a48545026a10dc0354e3ba44e0f2c9654e399676230a6b8c551085e151236cd2c91aad05860aa8161001e1b6409c8d7082c34b2471d81608db338e400781550c961b646a34e7789d2462427146d991f64b2436c827503ae4e9c71d82d704021c9c15588d7156a0f7400b8f9925d602021eec3dd010d38e600785fe82c30d4c9c44155801e18ec0aa8161059e08b43879269027238e46b8c2d51ae138e61a993149ae317fc687c8fb2162078a0b0c1550c76003c0b082cf0bfe23ec5498d0f1a8f0b540f14d0f83ae0b5c4654cc380263e320b0c2cf02c12a462608d2882c305840aa498f87960a12387c6bf21ad0f2e2b2898e82c318ec00781608733142407d853a84f3390419341618e4a233c58a816084bb1e742844245802e33dc8b3422d887e1af433241618bfe23ec6b8866682ab055431c8a190c76296c0b08245289e133452a85e913ba2984276859b0b3e49a4140872511a2235c4678ab5151608b2122ca6114aa15d439288cf109609143878a36848b29544ee85e91452298439288d7156a4a7c46c889112e224cc4d485750b1229342aa87470e8616f433c8199235105560b085750c7218ec007815507320f2c2ba824504ba26644b0892313aa28445178725119e236458a88911522291413c844a9523158ca3e8a9109d1091616d8575048a162c2c7825d133225845088a4f144228bc96f8081098223444678281025e2c8458a884b19f61d443aa8f0f02ea44043dc8cc3020a343c2af91bb1335343e6498747029602940674cc3945e1304962439982aa05842ba86390c76) (ReplayFast.packedGroup 6 0x3d3a64bc5510e8e52fc6dd8c9716594286573815502de428221ac43500d5556622e854ea677386417a50a1859a3c7c9d686390e4a235c4249537119e2a2c1a9863b2a4654648508725119e212c46b8ab50e861d1c99d8243297e09ac6dd802908aa2cb42f486a90d4e4f4c71c87dd0af62a5aa93cfbb066e472278fc6bb0d02555a573c2cd2ab615ac91382cd17be1e94a4a416f82aa0b3431d87070ee21bf4aac86392aae1c944678a8b06a605bc78f828115ce428617a921d0aaa549a573c72511a2548c467884b11ae2ad44248b21048652fc3a3874304d636ec33b85e927a62b9c39288cf1516151479f952e9e3f42840b7c3532ab20554166863b0e0e1dc437e86392aae3c7c39288d12a46233c42588d7156a21245908551048652fc3a3874304d636ec33b85e927a65574140816f15cf5464a9b83d1163a2b9c71c860f0d4e15ecaaf8e1882df1c944678a8b06a60b4c0b782f70a9e03a4a97555d8c7205543b895590e4a235c55a85e927a62344a918849164218ecaae95192a6e0f4458e8ae70c1e1aa435383791c320594aafc387152d55760aa953506f13c7e0aa87710e4a2344972855127d63c7c4f1855513d13c7e4108f1f1719556616695592ab715242748187016955663838551244e1e949725557a4ce555633381bd0bfd554e38787071b5949de6d186c905ae49da7ebc43f2a9e3f5c53f54fd887e53f2aa8c4c90af62acaaa7ce1504593b8e198882121b60c443378ee2aa9b15449d2554b9446323c5184931919e2a2c46b8ab511a207bc49855498d4e183c41a84c709922af4559857b1b9954de4cc94d513094eb62ce93ad2a6d551e1a08882aa8b29e44f1554380361112aa0c6a90f554eb6a8d8ae922a2451c36493acaa7f27fc4fc89f525d230a2a9ec08b011a1b1c1bc8768aa77006ca9cc01d05b132369c78017191954de2ce951b22a2451c36482452a6b16740c581872a5e153aa99c19f22e954c61958882aa5f2ba412e547ba1b651eaa96d52d0a9152ce0098017296554b605a84e8aa5754a42d084b89caf019c72b55298d761d8a854c4412151549e70c8a20aa4b1dc43b14e3b80ca38ea985d30b00d5548600980172a41548e5b594b6aa43496c04088d528022312a8fc5bd048554763a190db27d5546e2ce8762aa2f0b4ca8b5519a8662d944fc551790ee52bc5b2551586ee4c6c00b801311a9544e07c803e9caf10ec72b522d8ebe48b42a7501f8d3e1b9c80f8a70aa23092416b8a931191543e9ea84e8906720cc8b1550d89ca5424271550b86be34b2a84cfdb2535541e09d8086aa0b149c271550388820212a80c35b0656356aa7fc4bb084953f647e944ca9f740e491354f998d228a2a7bc3611f9d376e6ed93a0a9eb2d944d854f381520342a78c4c5019d53be29391c4a9db3b7446054eb800a06cca2a54e9862a0d6409554e7903a0beaa72c017200939a670a86bf1cd1538e3fe823ca9c30cac1c554df941615e450754dd813202542e054db8a72138a93bc2d524ee232c3428e150882489c84554d98e3e2af430754d792e6277aa6ac099012626341e88406a9a70f4473054d18cde42aa1a5c6850695533e4f683371401532e76388c68db7489c8c1854508761b6c27454c9834e01aa13fc22d04fe0052930c01d24c109fe35f93ec848f27f468589e883a30744123827ea98f21dc68588c2a98b110447e54bf96ca27faa5ccb6513ed52de5b289f4a9672d9443b54af91aa155446654ab826a153aa44c70f00290d2e1a582c50492076c13f5487a1b6281293bc2d524ee232aa34cfcf22b30d8c8ac54638d5e0f54305544f902a31c2a26d22705091b6622086d8a617489c71d80e12615506619891a488db1a0c21d84b3077a15a423653f1812a025c1c853e380263e62820c55f20814f7e04b809303de084a3eec8db0f2a0d143ee8746a7a700ec01c860ea3f70ad48fd53cd88aa1d0a084c349021145661119158a78b157c1c38746a78706742e053bb826a15229c6c17d02a206a29c4c4e90a4e3f6a9c1c23d0cb546be2b191aea70303a40895371a6e21c9a85ed0bd11d54de64ff86a514014b6696c88d0a6e729ec4fb492d94f6280a11fc58f0a910556496823f02aa51a29b8cecb11a14d462af855d186535662208e4923ea0dce2a78157212908fe1b98a53125a297434d8155140a0b341b58a7b11d2239c66588211bca35649a8823e9fab35f4a37423f940a29744d2892f24fa27c49d2903d0c9a42ac5c692f308ae19bc0a182390cce19ac3d3843f10061b84140823e9ab30dcc4968155287930962938a6689e326344aa878686e735640aa892d059a0dcc1fd864109e21c947ea88cf162a3094a0c847f0e9e1a444678a8b162a23444108fcd26e219bc84a86890e8604fc71d93730d361a8c510855d21fe266a9b9c9d91f8229429b8ce490bfe199c0ec81bd26cb0b4c04253618bd6182a278ca030e4e235c4678ab5162a2a2c2784fd5a5923f5445652afa3f211ec45b8ccb131522b64ff89c9115a28021b9cd5902aa24b4166864b03be4abc77e85ff0cde425471d837326a3077c2ff93438cde436a1b9c949130227d44ff8a0313ee1a6c39288d7119e22e455a8b15109631a437687530ea2473424d83731a5e1e1a957cfd50e4a2804501867113fe27d44c0890b2592235c467938d11722ad458a85b10f66)) (q (ReplayFast.packedGroup 6 0x4ec43ce854e99cf15142a4879d2a5e02f467393b098771544a0f4b8997124af419888230e8e2f6e9298b8c95d327fc50189f513f22a14500426f8ac6556a07ec155229e1b4c348802902c22f6c32590d715d20b3407e826f2421303e84a865d0ace303a137cd6704ae1a2477e826f037e07845498083026e1c9c2a488d10aa254ac39388d71172501c80387430cf61d1ca5f83311875484600b8b82a41f1a246b3514f82aa00a40b08bdb059a1dac1a99557214219bc2b3914f23ea152405e9446a29f1c9c46d879521b6280c4e489df06823a6286bc6d1087e23f41e585449c6b1b4471a4d67879646342a24c0f8262152a5edc15500520b34a638641079647d40b08ae928c20fcc5ed85450a9210ec8c6806b027e04cc6b386d3181d359e320876b0e4a235c424953711b61e54467884b1172234459083532aae19bc86d890b129227fc50189f513ee27e497491c92a7e33ec548828102ee47e479c8a9697b70f2ca3785092762463486b4ae9859a0e7c36d864a90771eb4a4d939e8733124490740298732453c348816126fa192c1fd930b15d21c9446b88b911a21eb4a4d8bdb0e8e1d0c014845504d622b48a3833b200e1ecc3d1883b149e552c2f583b095d34c2c0b0914f0732516436e808926fa192c1668ae91ace1c9446887ad2422526e2a894bd27824ce42a2867129354846aa9803f07be48426b3c0b91ace153c22e8548a617453c0b0839928b21b74044930aa8b305841cc914f091a5162aa9c7430cde17fc0ec939ea8b3424c2a2530b859a4c2a9bec399229e05840aa937d182249629bec6410732453c0b0815509221234906937d0e4a235c55a9458a6fb022c1cc82cd02c24c2ea9690938aa2108261dcbcd0e4a233c54588d7156a23445908949139227dc6408c8f070e424a1ccd30b073219048a781550da61b4434882cd02c203f439288d7119e22e455a8a8b18764df42ff81bd15264d669c281bf0106078c09b8d090a9140168fa8d0906e530ee8e48081002e005492d8013200a0084a578f99007a00cc00f90430e86402c640867b1876424e84987a281fb1b645748cf7030a03f401f854f037e19742ff530b82aa0b348a786d10da60e649ac937d0bfe06f4335843b2aa607849855553a5ca15449c4cf6d2712152285cd0b9139154ae4fc8ecb13c954861b986891dfa4dc61378a92a6b354b48e492271dfa4dc40f08fba8733453c16681550da21b4c0b0864b0db6531c1cc83f712124d649be85ff03be074c04181372a2f52542a4537d8cde425432e8743026215442a55359802a004c9ac94af03be433a1ccc155048a54d41b983f307324df21b9c44123ea0dcc93046db8db6531e0ee8efca93710bc6dc54898bd617b43c089a71f5613ca8a3d14714a122b645689ff14061a4c5005459884252f45b594332782391c99c541f8e8619bc2ff81df273d4e3e9f6945901094d6600a8013265f52bca634251811a10fc47e866d038a09428a7c15502c2366a6dcc5e91b71451e5198a57126324c44ec50b18ad6489c84a8efd04de199a47ec43f11f9428684a95569c7342c43a14ae795ce1d9a63ec9991246294490989fe95cf0aa4a9a8ae9158e483c67b41258302062c0924a9f8a92177c68081a701211d2697888348c9f10ec54f416f8f5a1d146dd86530d264c8a0b0c15502de193c3a4858d271e292c51385551a0605823a4c155228e193e0b78a5302aa193c166858d149628143a48fb1144d1d2631c8a170b3a28d41e88a050c76276c5738a590dfb17a455b464f82de281431c8a170c76276c52981550c9e4eb451a83d114a62adc37b83550bd2205452c86bb1dc5193e327816f144e28140aa8771265d1bde6388a528c9f05bc5298155059a1bdc52c85e9140a18e450b863b13b6193c9d68e388c9f05bc0aa8a53059a1bdc52c85e9140a18e450b863b13b638e40b78a0502aa0cc437e8a53059a1bdc52c85e90c76276c6ec83532ab6154463888151032208455a87490622193c63e4e39946a36ae1e88ab798e22adc63246f78c721aec3408f1f0bfe1da46ec914f0ee21fda0b7c63b0c7205540b793590aea16842d1859d271e1c9446b88cf156a212ca0f90a1057e058437b8dab002a005c92d8013010238e4462541f8c721a04aa994892a414e3e0aa858d0b3a18e416681610d1a2f7c913894309d2037429c535982de05548a3d0a102c21bdc3b150a18e0e058264bc2d701052a1e3468bdf026a460a494c6bb0d02199c124944c82df05540b7858d0c7216742ba863b059a24a464b8a871caf1aec3408e572a564d6264bc58d0b3a325c71d87f717be17fa64bcc970e492b9e2c6859d0d761a04333891d15cd24a60aa816f0b1a18e42ce85750c760b3438386fd12524284543c725150e235c4678ab51096548ca8c8e39220f2884a0f94be9c7317a471c50a182aa0b3431d863902de1c1c2c6859d0e4a30b464bc8cf15164b94a3d85510e82220ca4d89de925316342ce85a30b42199c33293ed088214f4573951712512b9e225892882df05540b7914682fb05f40a8938e8fef0784913844a82df05540b78ae70fee4282498c5e912611fde2d882cd1e3e4eb41a986390c761d3439288d111ae233c4108849156a2a2c425830b232a54dc64b85490252061c1bc8281220e1fdc4ff5107a20e17a499d8b2d27a638e454886a702ee) (ReplayFast.packedGroup 6 0xb34abb820b1d1a4e444e489f527d6557c0f7851d0e8626c43378aaf16c53b96014863f0c7a0b3417595771dca4184a524ee585d600a431f863d2aee3ac483d90a71c7a1a6c7728073139227d40f794969dcb13044ef89f31e92271c4f08907128a25f41988ee506b6436c5b283d111d2239c33e867b0abe21bc66587b110421e8c27b8c810bd60c4c0558784a60b27e485589e4a55f54d401452798a9215143ce9374a14f510452f44f181165022175c02909e20b34175930505d60b3427880292aee489c0f08efd214e1cc48df50a789e2489c166802903c23bf42b4863d2aba0b4471d863f2aee4dbc06c92af171217fc1fb866f1d1610bc37e8aed0bd236e434988a50e6b332ca9585f48dfb280c5198a5713b24b3c37e42eb805213c41668e3b2aee4c4c175873524f21082175d57709e20b3471d80290c7a5574989863f20c2429c8a2932109d2151421782eb0bfe41ec42f8aed0cde239c3d68db8a64300a42789577059a4184913936f09ba4c829b7c1e1207217fa989c2cd212a5552982c4e32ab61cbc3b352af8106021c0428c8ca37f55f43b3519b8086021ca7f5145a5921a4c52d50a7a5aa3292830c5630a42138a469c1571ac513c627880290c7a55dc83090a72afe234a853c0292abe1cbc9b348d3805218f4abb88d2998f288c6638a08a0c313c4014863d059a4184ab088270ede1d8c36986d107ee24249c94cb5940628cc4ec92cf03de32d4308506189e200a431e90612abe401428e9293270a12fc587506189e255dc12886d10da61a4401482cd0c7e33d431e8eb120c227e44fe89c913ea0f440f7907f894a0aec8a28610a0c34efc1fb89090aaa1d0c33785ff03b24d64a594251805218f4166876b04a20fdc48482d305a23d4604293929d634fec4fb4cf5940652f45b24cdd802a4c12469c8d318ee19c4ac58671198e473c86d89fc998f287c9848a1a98ef36ec9bb8a4691a752f421044f189e233d4014863f0c7a55dc12ac255198e297a12ad2c904aa37f41e388d315da19c46748ab5199623ac45b8a7b29312bb66738a0084ab4b24469931704aa19c49648aed239e3ac49ae4aed881e2bb2469ca5713b24c4c49644f199ea00a431f863d2aee234c63b84f11416284c2f48f5089e34b2466e84f1140227248df8671199622dca2c4f338902116407144f1a59233742d88f3320c228c42fa8ccd09e141868308ce69e6719c46734cdd94ae17a483f48d3a6de429c9648cdd0bd219c4ac28f3311a641848e78a1a89e31d443a9905d255e0dbc27850618bd2391c44c8ab50f5a23ac70290610ca9337666e8a310e3e466a853ca3325e24b548534cf5805218f4166957719ea3566aaf8d59270a147494984bf0a1133d601495770c7e18f41669555212a33d4ac0837b005218f431f82cd2aaa4254ac095870cde5624ac5d0db13e9562634d863d2b0218fc86d8d4d93f24ba44e489b107a207bc6248d4d0c21561e5018a3325e2276496789c103de0daca735581860214bc06d81a7254d33d6abb80290c7e41ec014863d2b021a6c16695550cde56149a18cf513f156165b58742aaab17fc72481e103b2477421f93650dc25552ac1cccb10de287c50d857920a156065018a3325e22854524836b16a154d6aaf872f0ece4d9c3b1953518620aa4122557f904e1dbcabec76325fa3042abdd0db13ed55e621d85650a8941fe4ec874920fd513e4ec8749289d55de31b8028aaeb28b44e789b71f9255ce5ca8c70a63f15e498f54e7989203c4a738874aae314bc599556f837601025a8c3d116a1234e4e98a2d143e0f4426088d2aadb082cab5d3eb25c9557eaaf8502aad34f84352885eaabb2b5caae8fa29e6727e458e8ab511d63ccaab3c9f7156e2732ab2c01b01fd558e1b589f6aac314545d5955f89fe55763ce920a9ea3272c5098a0909823d446b65553946e1a94518554b9ec627caa97ca230d4a28a2a95c81719962c741854dab941236ac4e653678ec654ac3b3426f84de1da2469cf5118c900a60b0802911a64d9aa95c3991821526e4528ccb25fd482e2a2920b0a9d234e166802902aa526c36886d31986234c8fa85490a8a04dc098843b119601ac0eb8efca93700a4502815511a647d453f85490a8a10ec86d866f2935234e01488d2a98f4bf46ec549ba7ce4e3c6614f099e1228d2a4cc9ff140628043499459940632a44e45451891a1112a23ca51283f31c44ec537d949e31c44eb530b94622a9c4df52bd948e067c4df525398221d9a8a3ca2f0d2628ca85cc9fd13f254cc4d84c3b87aa33a25c4c08b003610f409e854e95c327fc50189c9057642e2456c0a705070e2c1c6828302ce2b8207eca571b12275a014c02902c22e2432580fd24a622b461d9146a4a705845c480fd115a1c9c4688821273e15442a4812928a1451e392914721af497c673cdbb293130ee2898dda97b720845ed939e97130b340b080fd1712453c3208ce715d230ec0ef82d105a617fc90886dd07ee435a908c491091a0e9c0434ce782aa058407e8b89229e00a432083991822339c5cf514f8116022436e4c3b8e4a234446b8ab51d964c0a5c4c1550ec61dac5c48187059a03f40b08c3a97131904014815525fa0b341a980fd02c20de467383f715d22e240ef82d105a617fc86bc085074e10dc34780651ac630ee61d854899cf339c2b385d31ac6)))) (q (q (q (ReplayFast.packedGroup 6 0x3f3a5ffc83b0dd600a45ff4c89949a55a4523905311cd097e1988a1f143628a44f194b906b6156c2ac8b6b1796436c12f88e710424bca5ffcbff13fa27e49748a0713ea0d845a84bff84163b94ac58afb8d0217e42fd936903ba074c8ee4ae1a1122ffc85546eb907600a43758c8913fa27d41088a03094a2bec1d485fd0bf2071c0ef866f1392363c57087fb117d08466c9876d0421322637591e7107600a4a7f8fb1145a283c524946d09820f440ef8c892b26291a648c55508411baeab591e7107600a4acd8c9106624c1c51689e9141e29241aa83d11a1615448fa8ad12442071c91f86eb21b5566e5c08ac50eda1b2436387672b330de40c380eea513205c3d885e926f9479e41d91e72511565e0ec8ad0a3cf00a48f38b811d6256560ef9593a0ea2b443448372a51320ec9445591a6d2563ea0d9567837a19aa944c9e3143628241e889f700520d548f38b81144a103c972855123ea48861988ad1038e2b7c91f880f25121ba453c51e793ee526450d8a0907a2331c9778a252ace1db41818738907700a441d91e72b2248844fe93eb140e55d64fc857925d24d6676f8b5ca44300a48f3958f005220ec8f3959124421de439c82ff20f64d641b595752572130476f5221a3823ec45168a4d09820cc41aa922118da17a440b8a470d02356aac8d58d2b1f14c49e0558da93227da8f3d56b107600a4105931f0a62479aac5c3310e8a4b94a8c85552672130452683550bd21ec47c855898bd21ec2772ca1f14362d942a88ee4a63f3f9c8e09307256b0cc448f895d132a27a498f8a4ca3833ec44dd4fe7943e286c51489e3136a0d6c7f38e9f179520eea7f883b23824ad2abec3011f4d47061689587200a470295ac83b2ad53e664fe8be313ed324619892b4907753fc01495391f3224046489589236a55f4181883aa6b352f42aa93be907734e441d833100524d64a8b8d6302660b640df94d10bf54d66802802926b22f4c2fd483b90762054a0f937d239e4efaac4c42b085a4214248952ba5fa1daa7ccd4ff2a7254ac29887332afa00a41688c912b0e4014a90929305a6389c0158041010a007c16483311cea3e62ac3c2d100525614ac482d31ac6019c03281570d1e561c2a255898a92153c684845d0d1e0b4cac3d3370bf156168a7876b030e255c2a4854f1a12117434785f8aafb0d54abe557f837e17eaabed57d06620c4c0949516aafb208c4108817105608ac97288e10aaa55de63689baaa734feca4c953586063e9aa4cc355293154aea7f87670ec646fc1548379030e545ca90d005270953fe3b68767158a1b1c3648b8106f2061c07794a58eda1d9c01487391702255c6bd40ef8a92153c22e844501de54e2a4cca1f143626d4a4bcfbd29232e5463654098a2a140c6fe876f17694f06180873ca72714bc8f3536f86624aba990c76f0e6d4c7e1ad92aea01f3f348078312a62b47944db425d8a3209140c3818b04ba153a1d7c3af13ed4c4e3d88fcea60f15549724ff59fea3f3a957c0cb2027404c7e75221906a20548fb4f2190423c82864d2b114513fb62608eeb9cde25ca772c54902523b925b5c913131230cc3e98a29286615e44b988e7104223a4437835b16d614c41754b6ba8662dac1e88fed09f13b962aa8a2906aa2f941988eea9d5314748f34e979f620ebe5148355136a4cec5ca8fc885d728a450d931f1369094623584630e3903be00d94510a9d018e82788b50de500a6014957705d62944166863f00c627544f589ff066e3b2ca48406380520bac07782cd20c22914754957714a218fc4ea89ff04a2293c338806284a30b44a90931481df0bac4ff957714a200a4077825113d60cdc166863f13aa32d4413876f06a61d8c15483af2502293a1d7c6d10102303c2ff81c7057648fa128c0ef00520bac4ff957714a20b3431e92af04a2209c3b7876305520ebc368808107ee303c74b425185d655dc52893c104a21ecc527425180520bacabb93c101de18f495782cd04a21b443a183f70cde3a5e48485ff03b24c52692d20513a903be17580ef13d655dc1758a5513fe00a431f8072996b4f046854aaf9d061d4a077c2eb13fe55dc52880ef075f497c52740efaaee0bac52a8a2113fe2944014836b075e0b3431e8e971ab228bc98984c1027e56042a389bd154e205440d881716421f6c4748cfb207a03bc82e899a875f0bac4ff8a5506d655dc0148a4527820b3431e8ea91ab228bc69292b885d70bac01482cd075e4184abb863d155e4abc31f8cb51a9a3b94798d28115d93b9695786fc9a9b27bc4f489e126064c1c4f64cb5aaee00a431e8aaf255e0bac16683af20c218fc69c8cf50e5e14a43b38353196a432267ac4e309ce489c05b8efd03ae0b6265acddd2ab50ebeabb8029155e0bac1d7876f237e00a431e92af104e1dbc3b182a90d2218fc16686d1196a33d44fa91c91a9a0604297921699eb18fc413876f0ec61b4467a82a90c7a0de460781810bfe23ec335843b01c6178c6eec5511a1533d64ef9079138d2d8e6ee90da95bb497c4f643afaaee00a431e8aaf255e0bac31f8cf51a722d8c758890b130227e44a489c913ea27f457d93eb12c607bc1d783ab05760d0479880c5019a23cc1a9835d1f561dac3c092210d222b746f24b63a77e3d347584aaf805218f4772955d1dca00a431e956105d600a4772863f0c7a) (ReplayFast.packedGroup 6 0x4a762c9929ca4d71d849355181859e4602138c3a304e1002e13e800aa5a71e0c6198a7103e21df2920d01d0761459e1ac8199218d452624e85baa00b025404b83929feb15ec0cc85bc83e31a7c0f8860c9fdf1a745384e978d5207d497c422d8d0208b26edc0a7164935e6ac885fa9ab30c0470f8fa714112ff64f489af01e22caa54fd2f11466270496a8c988a8f286c63689b4875f1c7471984b884ab151c12a8515075e376cab043af8a8e095428a850301d200a439b8773281237f41d7956101760b640df85fd0bf6102c34483cb153d0ebe9af946525924b4a12acfef0a8e2ff412a87331bb6557a12ec3af143d09565fe854700521cdc28c8d7904ba35647f782ff04aa441a6accd590a8d09763b193670ece30c4369825c9af300a45fe8fef236a151c39b851917fe3c84a5382ff0602441c6778e972b0e205c6bc4cef949a271483e89dd2ae63ef25fecfef0a8e2ff467787332abd33be7fa854700521cdc28e8bfd19de40145689167037e4cba7fac5471fea2ff492093669feb3fbc8a487331fe945260148bfd10d6151c39b851d1e4233be9688cef283e27dc50f94ff13693c863b1876722a21b2412e4bfd8a8e00a428c87370a0613fc1f183df29061de49058f2101762ff40df81c30bfa17ec208866f0d1219743b58353229208c469c91072b13436c50189c92adb0d040f79521857623ca790cda11e421112a41c5470a3200a439b8ff58eda3fd2a38c5030d0217ec05d81bf17f93fd67f785470a0603a47fa83032ad93fd6968941f13ee244c4c4895113c6558c7fa4de38bf2378c1d34d59a00a49e460e8d589fdf00a42a38e431fde51c439c877917fe1cf428e80512a4227f45268a47290623a440b9587948a4204ac1cc7113a5548601485470e7a147472180510e723fbca38877917fe5484a53ca01140e27fc8408361294e458aa90c0290a8e1cf428e8e430e723fbca38877917fe3ec44fb8a21143e26d451494ff94460cc41ad819f106551c67f7854700521cf428e87390eda561ca909005097e4a4c5875167817a02ec5af9166a83f4c1c4fe92b513754d3e5f18a4ca513213c4dd52418052401456881bf05b202f405d8b5f23cf0fcc5874fef8a8e390ca4a92789e43117c2fc4c73899231ca70fc69b2b052d8e0ef85fd076e491a57dc4670bf12a760658a9c95bb14c470f486b95f6322241dc52f2481151e2a3883b15ba21ac0148b6313fe4ba45038a030d360d843a988e9102e3c847f78aa513913c861b08a030d361d4c473905314012d8e014854710762b744358b631fde41ec1b58f2114a22754902882b10523b8c58a8d429e430dac79086910d363b8c40a941e9e430cc47904fefab2a14ac5c34b6396c637e49bd90da9bf355a49bf92c914f6436c474866f20ea4a22435cadd00521dcc4358bff16ce0144840934f17b70144840837b1af2205ca228bdb09823fbc6fc508183be0bfc168823704660b0c1014fefa51235e61ad8331105a23a41c590db0ea60ab4337908097b728846da91e696cf14bc180873e95bb209c3b7876305523fbca52837885cb032c431880d16ce3a9c172483b907653fc2a38add17b6242c4c089ff12924ba450389df06c251c25edc331005235e45ed8917131a25544f28a3706aa436c7e7866f101a4e4e2fd8dbd838e0b726bcc331124625844cc8a2113d6295477293e900e626f47fa8fcf0a5e0c0c074880d05ba0b7c0e380bf0bf604840d3909497b70cc42d8802917b613046de89ef120e25144be89f30d3639d453d90db16ca271c474866f0cf619f42a8855f0f6217ec8fa8c330bd617b40e98d7911853c8653d8b6511ce15447904dbd805216c45ed84c106622b865708dbd06b601cc9c988ff91fe24f44ba94719f9e205c3d8860505e936f683d939313892f6e19889131312254451489e306aa28943a38fcf21b6115c406867d28e12b76a7f8add121626044ff894925d2281c4ef8a0106c236f256ec83b29fe2b745ed956895bb2b744f75569949e54fe92f8a5097b754fc8a2937f06b62f6c53d553f94be487c52b916317b72f6c4734b6396c62892a7fc83b0a8e3fbe014876f0e6e14ac4138763055246fc1bc8c0f0bf217ec9b49566907720ec2a34c898d0217e42fd93691fdd20ee014883b10d61dcc9b78c8913fe248c4b08999144227ac52a833106aa4abc4de94b98a5e1cda9b7ca1b13f2245c4c6895513ca28dc1988355255e3f3c4db88170a5e4654920c3030e7d479e9778daa9dcb0d6c9b74c898ee61ce439b852f060a2bec64489f7140e277c87089b099130cc4644835509823b9463688151762414c42789ec9dcb26bc4e288ff127a25d44df8dbdab123f3a644c9131312254451489e306aa26d40788ff490d71dcc8b4483b8ee6209c5c08ac522a21b24acc46eb90c6205c65183ab1a59151e883883b0dd632242a389f713fa4fac4fc8a0713ea280c2bc886a8a8f00a42a386eb19121de46de8c9528d936f63758fb11dc932262a386eb107600a45ff8c8913fa27e450385792ad22bbca9f4c89805220ec2a386eb19112dae50f8a1b14522824198835b0af255a46de88e711122084a5c90431d763f345b54c8997fe3b947d88a2d098232225ffc6810bf217ec9b481e103b247722a3c6eb17fe20ecab58ee5260e247c4ae8995145a27a45268a0f149213041ad85472482)) (q (ReplayFast.packedGroup 6 0x436c3aa855d0abe239c4108fcd25e60b8e3d38803037105ce2ba85b10b1a2a8c38f858b05b617a417182e502e601cc31f90db0cde17e49b494a914ae28c469a8a1282e72a8c51b897114be24cc4d4817285cb0b9431b886b276a28c4509875515de5002172ca5b0c6e21aa171c5750b62163455182db069a1c7c2c5858f0a563014570897300e623a4324880d05ca173c2e285cd066e436c33785f90bf60efc84283b7038e07740e9842b05c601ac01580bf0266058a47fc55d00610b9632482db1bea30349b7833705ca23fa570ca37065618f457052438b9e472a602c2db268614ac3b986430e7e12dc602871d0bf6005413a822503c5403e30290d29f3349a452d8e6f8d023012261c3f904be16342ba84c3144228bc4ff8fed14a9130e1fc825f0b1a162c2c78575098627e497491c9140e27dc73789f507a2490a737cf9914061a6c73787509f3342dc6024f4f860a1cfa262c4c10f6e20d43ed88e728023d3a261c3f904be16342ba85b115463e644c68a37122e25545b2835b065615742af897311d2239c40687b11042131426184cf1f9a0c4417187a303661e127f3c84f13893e6626083370f6e230441a87db1012239ca0090db0cde3d3c31e9392980b1dcc32184b718093d3e4b98a1899770b0c7a74aa39312244c514832b16ca0d6c86d897308ae239c410900e84bf0fe412f8aa319762882551c2db2ad62a8c7da4f4d837a199a551caa31e9a0b6c105871f1f3215d47f395912b2629245268d35141d3f9e16d91c12b264ad27a6caa30bd21c7c16d8f99041619147f3959110d63d345234fe785b64c7a7ccc9f71436287c514820b1fce0d6cac88b5114112a8e551942b2b323e627d3d46d06060d547d38ee3141e21b4a005599ab322f8c516559997c62574524891f132a05ca551d42b0b4616842ba8f990eda17a4acc8aa32b371b24aca829b0c6e3cd4611c71b18461c52551c76d0026005c00a8aa3118d5666acc8331196a0b2aacccbe329c950ae2d185a10e3e15d44fb92ef244232d451286d314360b6ca9c840f141250ac1e88871109229e4200866f07524fb4a028a98996b38a4aca425f84be32d44ff52218026005c91055958eda1b243b2425f84be0fe2ac8c531009a192473385ad031a060c6f7558b899e0b7a4e5ce75139554060098017002a23129a3c3031bad488600a88d49c531a049334d83898232fa470c6430a62364a12fcf9904be15d46c18e2911c213047a68835149221b4a0095231f4e0c0c9df4d8384be286ca9c8a0907a22894504840f05b60d549fd863f2a764882232c4650975097e16d956b0aea097c6c18fb509821ec47a688e912e629327dad43316c9360e2ba8a291312286c50f891316ca25cc86d835b0aa2115c2ad88e911ce1ec441084c9171a3f340948c330a9a1f4c245812b02ca16b212fc25f1b061db45518e289e9f191438a4e2985b638a4260943325c938a619888c11e9a20249444d838eda5264551cf351cad097e16d8aa304164c7c181958b05b6082c12f8e44954715d43b686371b26360c4708331098223047a68d9d10120f444278aa29b0718dc39c8a1b29323cd41818daa9ab7131c1e98d9c8f5314b40d285e087f30fe43d4478d8ace42521fcc25514a617a452c85ed0bd62814ac885b1146a289c4b689a5125e0fe452e8173844617b42f585e9207a0cac458855d006205cc404835b0f1905ce19584c100621e2461988090fb21ff43be881f10962c947da8f6722f605ca1fcc255140a564451a8a27098225b44d2892f00521a046ad8a612a02218c40683f91b0603342af84d49b070cac018855d16c90fe63408255140a00a4ac88d5b14c254044068a27134a24bc4b68ee5138608b416d82571b3249844ed83f910d614b425b8e28806330cc018877c9ab71a043b886bb0ed21c4c3329557096e4da2412c7d91f691ea612a8a27140a28d4260883510da1ea455a8721104a1ec419595910b62294c4b689a5125e0b6c3a28b65044619bc22b8d5b0dca4a0487e927d0f1230cc3ec87fd2a02360c0b983d508fe45ec3098fb527de06dc592417386561d145b284571e9e05cc1ac8b8c9b07130441a886d0e4220947878fb52851356e12a8a050656289c51a84c10e8a19bc3d8959114a6360c530835b1ab64d1a6c1ca5d065613044608b650aa2202442789c3106a21b42d8896d134a1d34aca8a171b0650027a7c58710fe221c3c1878b06ae3f326c1c83510da0f4427b81770f522ad45788d830c1e0a4c7a75595896e14b4971559385b64c1a2abc0cd0aae1352ac8c2552b0f292c5138f4d1409522638f9488a02f009480b52af86824aba3d0c6ad0f4146de81e91b6a81b0134a0652b98e9a4ae2812c095204955ce2d88000a28b1b948a255618d961dbc3b1858d0b2e1d940c780610c4201f4150866d24ce117c8c852ab85ee03d407992aaa02f39e480b51a99cf246a2825c0992095181601c8604a347025c8d14d4d8c0635328cdc02b2335264e2c0899295370f5454d4d5f87da357a812c02320494a9e7d392a6a9ff07bc82b400385b6000a0f8c5ed03e1303e2c78c0e9faf16847eb547789c251da9bdc4cd26f54a3600e928ca53f17a494f5483803a47ca906c59d241939a60328e68a28b180c8a2541f8a164ff2145c28b23e94f760c793dca81311ac3474c0d861a3032997c5892811) (ReplayFast.packedGroup 6 0x2dbc5249395259e28548ab8f531baa184427983ab02ee15dc5594f5f901a387e1a08be3251108f639180d31442278c11e8e1f105a223445b88e91ebe1a7434d8a292002346c50f85590ab60d0488a9017139a0aec8f08d8ea02f54d480b5115943e25444c489131412103c63c8b01033215ec2df501792a2262448989b5033e36541c9835f16013d7e50f823d1ebe27346549001190628a27afca1f190628a48008a1f1ebe26d43769535081d3d7e0cf89e312a2244c8008d1b25022d6493986ef0dda156c51183530566398c6fa914d02ca488270fc72301a6288411e880d202e28a470f8a090c7a278c1a08f5ea02f08f480b89e2a10b1bbc6a48392a02f29e4800c66f0ce2288c6fa8e351cde48827f6c67b0ab2346a7ecc19f270108f64f18a1f144a3f645149115144a3f641a08637101a08f4a978681272508f650f8a251fb228a464188e7116215647078a790f5a332c406857906822624489830d047a310e13482dc847b1e9c02e88031152214c33f85e92472262ca31823d07a6310a7ecc2f10eda45446d592210b461d9a7dcc1990b7d321e9e1878294ef321c53b8f0e9f4f13cc1ea83d31f330d84955410f833e3fd473180c9021e324a775c19f018245d2758ce6f1f7537d616b8df49cdf0b5464bc0890b46325c6fcc441083537d6369824d1d9a37ce220866c9b570dd4a8a4d2586ba52225ffc81710de311417a82f7284613ca5edd43311612d9e1b0931292c74d3c5144757887e52acaa744c58882093c04142e581ea03cc53942e384aa16342c782e313fe277c97489f7140e0b942ba89f914061a6c3a888e910de50044fa863d0a56205c64c89b106022d9c2e791cb009a026c4e442e584aa16342c587730c6e0b945b38bff00a2529a172c6430ead0b8e12a858d0b1615d417282e314aa0d6c5b290db0eaa154433788ef0f2a258c5289569215252a421d900103be3492171cdab12c609542ba84c50b1a25cc473882111d2205c2c5858f181a2f6c6f9898d122e496c5b290db0662088c7e682810aba0b8c1884df38aea16344b988e910de205c2f4871f0b1650046f98df9181a15d44b98df511cd37e631e863f061537d65b290db1dc6154433786e1215217ec0ec93649be7284c31e8df89bd74da4a544dab92c609542ba84c512e623a440b8bdb1fda436c638866f139e364631f907497b7151c758852f16c718fc58f496384aa16342c587730c6e2d9c3ab8bff17b51d5e3b9852b096e1cfc8da91c2898b09542c6858b0b1e13142f48a5b0eae41ec17f863f1ab241d45b180512b0242523abca5b0c6e3e645ff44c584aa163451486ff146e15d43ab907b0c7e2d8c26247578ee618dc5b3896285cb09542c6858b0b1e15d4483897d13d6278c7dd89f305020d6c6c885e90bda27b417289ef1e920cc45b290db0eae19f42ae855f11ce30cc41087fd1fb1364612a858d13e627942ba8fed13c5360e2aa8b211b22455a6acc1df197f0b445cdc23704660a641014aa3833e31b4409917481a7034ca584963997e2712175cccb0be9034e0699106842311cc80b40d384221c7c1fc80d313f2277c1758a0304aa15d44b140d384220fe45cd8aa31ab209544b5857501a617a46068fb1149a291c4b98ee311cd2a8e5cd8d5904aa168c2d085752a322a8c2f48fb1148e53941aa86d31dc63e9c40a9576993f0b440424aa3954648825cdc2550aea327c6ac80d30c6e4d0c83a8fb1149a2e6c4e94d599f72278a64fc5e904aa15d42d085a3193e32d62f48d59146232d492d4d598eda18dc430871f1ab232d418b89be9ab30c5c8cf4ccf9dc6205264fc9ed196a3eea108d10707f208444ef82eb04aa15d464f4963a7d6258c4fe4c9f93fa280c4fc92e927d6258e4b18cb72afa26c2175c9f913ee27f497482550aea4fac65b89b105d6281c31b957485d716842d1876d2b364722108c3f904220baa61fcccf16b9301617f8df289872af454a431799323304636421184aa08442ba83172a3213046ce83d12a450c5e261944f1a720c5c83c89ce862f55f418b44c3aa32130c5c38531062f130465f91c0842309541088fb90aea0c5c60283010c8637aa602c4c51f690c5e8e08d831f69084626183170c6e084218bc2550c8616842d1876d0e9a15d46029595062e004c00a8355007a00cc0108c3f24b53016935837916d70a6c570d3430e29130e98389e885d70fe44f184c301a728a412a857512e623a40698a251ab25262069ca1f04aa18dc5708bff0d0208b42fc85fb0b5a0efc1db81d903c20bac0c68183010601ac180853101a60482570ca290aea25cc474881729320c0463889cd2b222dac72244c384aa168c2d0922109862a8e57086d3144a286c1aa93fb154618fc0ef8a09081e3b8c2fe83d1108a380a570ca252a72331a551d49927f614c45c344c394361db46da949911c236aa1fcc17307f2130c2c68a05144e28d42608a530aea2a8c2f585ed14c20d6c195896d134a24bc86d8b6512e6115c2af88e911ce20344108fcd00612a8e7758a60898705ccac3425fab26292a0b9c3f90aea097c2c7858b0b1a130c0b989ff239217a42f585ed1402281c4fb89811216252416d82e514061a6c3a888e9101a0d0453c8223116243f422b803085cb39bc172486b993e27120b9c58d0b16163c2d88575154605cc49189990102295414093e916ca))) (q (q (ReplayFast.packedGroup 6 0x19bc169945918e2224a721d0a728164c7c182913f1c861a6c9224cd3a88e280a3bfc77f0ef23cd23bfd30711c21dfc83d479386021e4a3bfc0b10a3a1dfc470930704aa15d433188e9102e0c2c4768891214e502c98f855519a54c7e510956326754c1e05893070a322e1c98f877922194d664fe8a1f137627a4195884ea69f558c4da89e31fca27da98fc6491d514c1e47082550aea4c1c028863f256a4b445ae88e911de20343ca92e504564fac989cadf1a1a29e2983c779268d4ad631f82ff1ab149ae81285bea48b082c916c9f51dc227228e0c05f059144fe9f489bd13d63c544ff50ed9442288c4e6913f13c542665248a47250227a280ec253064d3e9e0488d3f8a9e34fc2a44f99948e4af475585be9ebf0d849c3898a9ea707743004f4b8912153a691c3611a453ac627f8503074a3a96048854e91c30b3c4704e9d89fe1e742a24e19853a08d21a8c27d06a12f06324873691c31de44708a2113c62894514869b06820d8462d87531c322b549a389b491c31de45e08a4513d2247c4ae8995149a23841b092af18b626ec9a3921c97832f049588be31cab27ac4e389ef0d3638d60f78c5c97831de40589347221a1464958855517c627bc7a489e1135e0d84252819f0ea62f042e04cf399e637bc2a64e1f887e15326f7c1352129374e3b68db49b0f2aa4a654c6398c62952692cdf51cde0052058c72301a60b3c0584d218d16374a68ec06700ca1a3a664c4c10aaa32da663c06503c22b4a631ca5f14b62774988914525fe225c6544bffa5fe26b25feca21198e2892219c6870876506ca548cf31a3a10cc2a7813b23792f6e2ff800f0bf52f56178876d22a2405c92d45539bea2cac1bb855324b52cae6fa914d047b39bc92d40b181622f6c4f240b1847a02c46644add9bea268c1bb80810aa7168436888fd087e154c3b149a39bea45342abce6f010102c639180d301621a442ab89e911c2293495a8a4905e21db456291510b465392470c6910d361a945248a470d0208b438786650cce5394433c2d70989155e39180d3016208f42ab886717c64452433c72301a61a443498be313da37d443385a11ca9219e6fa876b0ec60ddc7dd88fd087e154a2abc23d01624ac42aa84c10af22f8c7a4863726b1154e566810fa45a19b2058c0b111d2043c4f4872301a62db45268a7925123492087c72301a6155c08780b1116e08f470f89c7222a1b946548555273a19bc6fa8e351d61043e11e80b111d222dc446872301a6387c4be8945120e043c4f08553222a12942aa86ed0b823fd4669867b033a15dc096410f9c3e241c4a2823d01622234416872301a6155c88a9535135e15540cf85c10c26043c33e90988c270d7415983908aaf387c05888e90aa7320c4f944a3868217ec2fc83a9038e219c8ab412d894a2c0437940b1847a238430980b113e61b9440b812d0136271a096c4c110de27a42bc8c2913c218f427983c7165603a45fe8303009a14c46f78f4b0856318c1df808b097502c611e86130162332c1cd8a4d132a247c40b84c115363e62058cccb073608f4470861310de211c431872301a60c345b7812d01620f44a008e1129aa3a74308439b87a64d82058c4c110de41544318b6f0aae332c40b8c451bca0e6c2a980b109ae0314251926b03de434c4d444a393ba25e45ea439b898221bc82a886316de332c2698f530736470402c84a3203a49ac45e89dd112245f2096c23d10c62dbc665886f108e04b41e89401163a3844a6a86110aee43b2096c23d11c2184c39180d313460c34260886f20aa218c5b785571996211c40b8c451bca2b742a885530162135c05f812d2a6e28645eac57906c22ffa096c303009a564429885492552048a058cccb1bca13041cd84d1076239cc41b80f3025a02c256ecccb1bca18fc260886f20aa218c5b7881709a63d4c64983a90736348473980bf012a064c80e8f5f15ba22d41c28a19162a2f5495549a38f9649144318b6f10de205c26089c512ea15e47d3461391c208f4309886313d2455c1d485551926241c4be8ccb10de0e6c6c389c705763a944f083d12802384430885770af602944d14ea5938e2f5c31e81ef1d4a083a4b7c3d112dd34863be88371ce649042518d211179361e43189e922ae0ea42aa863f1b0d184e470872301a608f430992b594f24a263378671148e37d471a8e6f29c948e61d484048c27218c2aa8f53098221bc82a915716b6332c4238fed073647041e894d50c2547066f28e7287370f4c1cd860a9ebf203475282dc9a4b2924178876d22a2405ca7246eb93820bc43b69151202e467a309c86f098213cc2bb84f702ee218c7a9905516de332c55986eb1a4a184a470c23d098223847af89e913de27cc31b85551dbe320a7afc8e12381387e5f1823c991318dc7b848e18e46034c88a872301a63d7c665823d1c3e48e4524863711c2322490e8e5ca473218c5ad88630aaa455c7a983a9247226844ec926b9996320440b81ef188a184417a835d134d48e631b91e185aa3ae270fc80d1c3e08f27afc86f047a13047af91e113d227cc2bc8c290aaa320c4f088ed2a6a224465989aea3c33d7c8e0c817047a13045f1891f12ba2654526900fa01e2d9a7afc23d0e46034c7af911593de0bc43b691511f76405e2d1900186ee1d9a7afcccb10de211c43184c11ebe54d49a395370eda) (ReplayFast.packedGroup 6 0x1b8e340870e850b039c31b80b10ee60a143718705059e230a371c4b10c6e1dcc41d86e30ace0f2c5ef82c51c651b8e2f1938d0a910a1605880e7050a1b8c1678cba9a9f496ca8092210102467c89a93e299771c14652c6370ee6230e18287388e0b18dc3b994b88dc702c431b87731076014495a82e305862f3c2fa8567277517d6161863717be01ac65d81dd160a08c2171d25b244249a46f6919e850b18dc05887730116022439b90ed22661b8c2b385d117be1c4a073c0b10e46039c0b9c17305c5039e05882850796039c2b3853d11860b2e12490950cd50a1607385751bde0144382934d1a9e4b24a6088e910de332c14292b5194a17d426092c51a6a523a142cd4f269a0a146f88fe90e824ccc70282ca9be33e34a604def8162039c2c785750a5e1c1479080531a9e53046528def16660c049214def91d2332c98192812236275a382c2cf05aa33cc16b84410e092de613d85f908be01aa5b3d2a30ca52bde8fa8aa9237a37bc2a548c38aa20b3c1428a55146e1bfc50c8a5f257e296a142c2851d811c1646188d5118a007c0108033114e237401e88c90d360f44260836116ce181444d428591d2332c9dc40e781ce15441428b7881cf0a1416a91430a9204d42a28aa901ce02c40818705087a10dc76380e304f60b3c31f90b31be2014c0d4852f02461cc42ee4705918e231445388dd11920f447af428581620a142b383cb212a4f6412482d5087e110433382d7010a1b82142c285016110ce8a5838c850b47d455494610a920a1416a83250d122bda13dc5fd04f617e21bdc139047d039e058813901ce10cc876927906a61c141bd92c924891c1631f913307960774382527982720b5c08081910baa1522876d0ed227f0b5c16a8082a1db02240458df8886702c40738139086643b41bd92c9227e0d4c922c75311d2332c11f855111620b3c981513f82720b5c08081910a921764167910ca1db04e4045863f0e6e44cc2ec85650796347c0ee810103221c164ab85fc8867022c04486e108661c140d190951ede01aa073c0b10a5e022c0d2921702720b5c2978f2100a615242a782d50ace4da416780e71d721cc40934f2186063912382c08b01121b8421980e30bbe159c1e590951edd02c6058825d0b3a0954382851927620f7c16b82d506151c16058825d0b3a1c143b693ad1e421cda5afc08b155a39bc8a74705816209742ce825505aa49e468490ed227e1c145af8c9704891c16058825d0b3a095493c8d090e092d7e8a6832116bd44fe6fa8705a8121c12876c0b104ba167412a82d50c7e3aa4983805121da44fc046820305921ccca8d848d09223e9a89fc59d048a0dd46ec8767160a0a748ea50ed85aa022c64b95849c5f0a9c3364c2baa5e2882490c92712ca267454b470585aa0b3c0f185fb059a2a62185c043007e142212ec70504aa15d418580b1124230ac31b8793220e0974677ccef140d0976883825d16ba23a440b88ed112242042aa8e2f29e94206ac189fc9c5f067ca8f4c2b861624840588645163e377c17f851900a23562490c0b10e0a09542ba830b1242377c99e820b1d1a30ac4e44ddf8c8a3aa2490d2d11c5e2d74477879525ca15549a74705859e248418580b10e0a190c28c82d705aa393c1db8eb89ac3140c27f80f907be4f1a490c2cf1241333638e8713053a0b1a490d2d10e0a35844908e2f21da1c141b08be313d6271caa589ed03de1d4c6668c749243358438290ed1ac202c428e8921148a27a452385e91c8524863828d610aaa377c2ba8b5d11d2332c3f688b11241377e18580b10a3a49e427f8d090f3a153c09a806b08d6119c31b85f89ac30c2c6b080b081ff393c07f8dde9f4f4dd42a74eb1858608d2721c34106c22d1c5d888352b161d1a683c85909511c16185864501623aa43828a29149a4ac458f90810a320142382c0b10616191475487050a322e1c68383e30aea2d7471788ed11220d847218555227d390e4da89e31bd70d0456a43e389fe140c75883e31f4d341e28c8c89076e4f22382c0b106161914754805121021c144918961133228841b089bd255e27aa382c0b1061619147548051210238bc3828deb11da23bc44887951a0e15d49228e2e9a0f49e42a893070e66390c1b085c10722125c1568d069bd70c2c0588d611bd638ba983c4ff0a061e747524d6199121a049b4870f1ac2153c2a694ad18391c1618580b10c8a3aa402890810e0a38be50f891f12ba26544dd89e906c24aba382c30b01621c143228ea900a242046f588ed11de22443ca8e2f24f215d4922d13f06c215544da89e306823652717c5511c5e1a943f64e2f8aa20144721836107220ab47178234a27f16f4721c19f116226ba6f5c36127361d4c5f1954a91c32f7c2fc47059bae1914754805119121a049b4870f05aa1994101870504690c2e98388e120f64c1c05888e104aa15d433188e9102e334c18585190c7a4c7a3bfc42b0852118425d430b91c209542ba866311d2205c983830b01621dfc47588b91c8623bc3ca8ccb248a1a6c6f5931f059a09749b0866f2aaa44fa6f5c8e1260e1dfc12a85750cc623bc3ca92450d3623a440b830b016223ac45c8e431996166c27d825d26c219bc6f5913fa6ba4db48e7937c9bd70b446f5913ea6c3516437684a5277d4c7e3bc8736a48b29149f489d51f1226f289fc9092aaa)) (q (ReplayFast.packedGroup 6 0x3cac6848e4104a6432a13cc0e502021e342e380890272063c315858f10d6185c30e827903fe153477a8f5e8b8f18ac78d862b10d6006c00b8e490d8a0a642e3486b891e124c30b478d85aa03943128af702020394435877905ae0104724859f0f1a0f841db8909054d39262d69275158521ae07282cf15ee04042c4858f15860b5c02183a11d7217e433785751c9214bc4354e499e4221aa6f8c6cf049a19b416b844100850a6614e82990c3137b614f82a30c3121ae4358b5d11d221bc6f6954495ef0404072808d2986123c24986170c6637fa2eac8e716d9174665493e2883728dc55389c482030b5408042e395ee2892080c0e50c4a0b8c0728101011a2b646528545079607fc2a881dd1a0617ea080c2e301ca392431591350202007460f8015027234fa080c2e301ca392431591351a3e01042fa8f3b0ba2106c1d281008ba31dcc31582c10ba23062080c0e51c9218ac17191351a3e3cec89982cf0ee6185c561861d0d221b1409c81e51bfe1cdc0b985d5020206441a98c5b1be117462e88736a26b1ae44c782490d0a199a724c2d51c9144ce93a8dfc9c9303943128e4905c603941538d1f00863cec1d0827b079543b650a869514253926072862505c603944c786891c91347e09d8d1f15510b8e16a82e2997739042a44757a2361d4a171c0e505c618ac3ab86c3194a185c2a783eb2a0d1d5e1718cbb01ca18ac7c681390eae255c2a782d701060e9430b94830c3a3d7e31585fd0bf2086437c87388eaf0394315875701ca3d7c7c650b3887e1b345664d1faab2347a7d3c62501c93d7e09c8f5e9f1b2b0c0308ac70c313d7e072854f08823c6e16b804099770b8c16b80e50c563c6c361861707d632ea78dc2d505ae03943158f1b00823cec13c83a50836153c36281350c3215cc14c846b08c61c5a020c0410086187279dc5450a9204e456183a500853c6e16b8e490d72385449c8135167109e668480e50c56187430b86c5160a094c09c82cf04f129d61f58a749d9b005c00a830a9d83023404592dd0a89392616b90ed22de005c00a80431c910a9e30e8617054e1b7a724d271284937be1f0948295ef1a545114acb9e762932561c61d160a185a12ac63307e22b2c12a42e381ca189417182d505ae0c2c93a861d0c2e3e9ca4181fb091a110436f42e381ca18943bc82d70e720b8c0468ad91bde0f9479a8af715962b0a6f7c0e515fa14d49a38dfe85c7039431287790e720b5c3c68f3505c62b0e167830485c71de407282d70f1a3cd43128c051586342417194090bf617e40e983b726d50b8e16b90ed05aa0b8c0428d4f87c20edc4844ac385ae0394312854902720b8c0fd82d50a8a18741d280848f1b0394312873915fa14d418093470f1a007475c83b915851e361f8878d15a1329624684890c2d2b6630c84910c392b0e1e2932729051e36ab7861c84ab0fc4020861c81cb0394058876f04aa14ac78d4255816203942c68255104e1dbc9978ad90f1a454431b8ac30a5e364a56cc0e50162163412a882706ee0dd43b78763265e2b6402892b5194a353a56cc30115b11e3605880e50b1a0954413876f0ec64cbc3c6852f1586329624693d695870ddc1ba83531f7636ac92d8def233d1e362c688270ede1d8c39b863f059a176c24682d50a9e04ec90845db86ee0dd41a98fbb2636005c009808127c655b400f423f890617920b9c7730c8a20ea072c0b101ca162412a823f059e05ca11fc515225d05ce05880e50b1209542c48dfd05aa05cc1ef82d7008505ce2c48dfd0a2a3a743ce85510ace0f2c16593a881cb02c4391817301620394295823f0c862b9211fc2cf047d0e0645889ee847f08fc05880e50c7a0e042ed93a90aa20dec652837e8bb72b0c3c6444783de316a1c0c0b101ca18f411f85db07024ea42a8837b088e0dfa6f8ca29146e27cc4e28def86822a721c0c23f07022b0e15482a10cda11045a4478d86fe163c90793af07960dea2edc52b009a0c0c092837f011a176a382c017002a004c56145db8a561924026883b0606470c2ed91ca87030e0438280b0847f0e0405880e50c7a08fc3c6844785ae3b342d883b70bf209ec33783cb1d8e1a3c2ba84471bde21ae4f9834110d537be5ae88e910de1d143a1814f1bda244c4c483431f4137b653c89e520ca26ba679c9eb2976293a3c6c2d5164611041db8e490f1a33ca11fc0e501620e0411f82e305ae0b5457b43519a3a0d4257bc3dd076e021a11fc63d0a56163c09c82d70202064439b85d9047d1c1638282e30b162bda382c58f21d90e0605880e50c7a1c141c08ca585aa0b5c75c83b701090e0631e8381194a0b5c6f64af7887e2bdc2b382cb079537b68f083b719770b540434ca5802e00547dd92690102004c9f194a1003d2f3e0f788c38d36316a1c0c58f027243b41bd83cb070209ea382c63d016214ac02683030e0a022416b810325f51c1616481c304050396058872301ca05ca155c2390555171e3b9871b0b8e1cda2fac3cb1d8d039e3228ae481cb02c407380e50bea0b3c65245f581621c140734285803a3ae2072c0b1050a163c2c580e70c6e1dcc41d8051256a0b8c1618bcf0bea159c09a88c306520b5c39b80e50b96058a461c0e701620a143b986371076014495a858f0b160b8c5e988c290d728a451b886b13e5230e16187730c6e20ec38e85c72219) (ReplayFast.packedGroup 6 0xd4c492866f2b1132d60d6876f0eda268c02892b505a20aa439a82d315da45341fb890d112641e443b4aed85a60b4497e83f7121a3d4239ac9a305522bb42f486930e6a32d25ded1c1160a386240fd2fd06f201845de408f835a1db43b7859d0b42168c3ad808f103e333e31e911495cf14a45228a4913fa3c849df481f94ce14a440f891d09ca035406e82d9212a4fb240fca670a52353440f8f211e61299e29491c501be0c04a7d85290602299c007873c903f14a479086fc811f06b43b7859d0eb6378c0478a2d13fa26ec6368355199d023e0d6876f0eda16744d185750eb6378c48e8ff115ce06b43b7876d0b3a268c2d085a30eb6378c48e8ff100a2254c19890db0cde4fb43338239011e0d54188881f10524794813919f115e26b414f80b709ca18fc8ea4ae793f227fc4fa8ae71361378e2d0859d0aea06b43b6876f20ce18fc6f191158a4a46b26f1c1ad0ede1db42ce89a30aea168488a93251a9a4a8c3388355137e28c495e8de2a22b419c86bcd9d210b014495a5067809e435c292863d1fe2470c2b484ba9b3b14945c349a393822924519927914050aa64de89d5145e27fca489204835b06b4842897f1782367415490171bea0b5488a88270ece1d948a689a329ca15d42ce86910026467ca808017033e496c00f84a520ce22342df511585520b546fa9017210a25fc5e08d9d06a644543b186910da20204009919f2a02005c12288dd01e22a9c40c881b156a1f6c70851158aea16742d0858d27ba0204009919f24b65404a72801f15cf067c1e884a51cc234142df41ad855206b43b3876300521b4c39b8379030e150e2a785490ad6136c5bc41ad95ce42144bf8bc1055215d42d085a30b1a06b43b286910da64724040919f24b65404a7291e520ce20b20d6c58d210a25fc2d181ad222a0d345e0805105521d841bc82a105362474333866d249242542a180b702c546fe2a886ea845735741155115a10a42ee17f8dd6a10b36741549085202e37d416a90bb104e1d9c3b2914d134615d42ce8691002653949f180171656007c15d8af32a02018e1e884a500c542ee85d82a9210a367488a87630da2176a88ac5a10bb542ee16790859b3a0aa484291bf0052168c88a85a10eca51cc85d5115a10a46fc0148d9d05521d8488a51bf8e6e1ce42948304a22b44542948737059a42c427151159a720c1439c82cd216e555a842cd9d15ce0aa4168908521752b9e769859d0ec6143c573955ea1771d9c3b2914d0b461b4c040801327c6005ca2191c8a10b0aa416890850a4a1cdc01485a30ec20de448e84e309ca0eec9985085a5fa0aa416883f7121a0b4c7a84e57921247640424de381e22e526cec2a91702163491e8e56996b27e44e489f5248626c2375d0db29250aa615485a10ece1d8c24693d70dd525fe29490ba8dd70aa42d09151237d0aa615486eb0dba1d8c3b2951b0aea168c00b8013002a496c463837912fe14a485d8b330bb525fe04080170026005400f919f01e2465c57988c48dd725fc375852917ab18dc6c9497fa75a3b4a375d23d0dca0aa44bf8cb5202e2f543758081002e004c00a94e52a0203c44638021007a067c1e885e924864f8c6e99115172a0d4c1af87670aea13e47008d5b1b3a21bc264888d22222aca5cac2f7172a49ca65ac2a912fe378c65a8dd3210a1d9c2d1919f29ca496c8e4927986aa525a842c3790ec2061ca9d8d3e996b0aa46f1923d0c6e1ce418292790ece15d42d18081239232d4842527986f21d84a5250858102467ca80925b24864f8a6f1cac50eca168c1bc42a992fe0aa491e86c92b2a0a6c31b8c2299cf436c4fc497f8ac641842c6897e85530aa43b187652a360dd46f1852921762ccc6738d3928ee35dc2714de385360dd46f185250e6e1cec673864905d20c126f1c575210a4cbc86b42a985521d9c2ce8de30a52339c06a8b330e6e42ec79a83f7059a138c29e8e8b010a0b540df8d390bfe5344a324de395e60aa414e82a324f21d9c2ce83f70ece167497d932f05aa021431f83bb04f6378a997c051249318fc95a924905b14bee2ba90d7059e0b540428e8b0776150c29e84e9257f467419350d7a64a435c37e52a38aea167486d9324a4f30b5c842c2d3016e02f4a4a8dbe978314945e04dbfa8b613a26a6cd4d13d5339e39b82cd09cd1cd619887348dfb1bf4528473599ce19c439a89bd13aa291415d819f21091cd6673946d0e6a22dc6df89caa4e316845e34af38c7a2bca922d24307a21c7c624524387a207bc078901b18c944d63159134a4231b3c8d5520f87e22b0a1e2cad11d72078c03483c4a3c332941d28ac2a37b11046884b898d9e19b20abc54f0a8a055c5c44df181ca09e46f885a306ee37a4413901d85aa32ee09c83770b46022416785491976342480e51358d8248a26f8c0e50c4a37c272dc01d002a0fc436b8e5a9be30b5416b8df0922b0c0448a4df184f237c42d080e500822b0c1678017159e0e8430c913383f63ae27afc37524613cee36b808507c2185a6f8c2d71f4e37c2724d4af0f6539061ba915e9be30b5413c80e51a33010457b8f8d22be005a57bc6d507d6185a3c6c00b0e2d171e60f801484f30b5407281010f1a18ac43582790d723bbc2e382d7008211047958d190cc9171e6f8922884f303943c6862b059e04042e380890b1e0b5c0208279074a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54b269cc08b030e34fc2a7801d074a440a682c6d71b3530b66168623127133d636b91aa927316842d18e5b12720eec5de4cd3a7f227f2616c08f0b1a16842d18e5b056a334c2a88c2d19ea004c97b4cf5811e16346698551056a16842d18e5b185a0214169939e985b0eec3a1939f0cde30b2669c58d0b42168c72d8cf5018e5394a808013003e231c2528c7f011e334c6d14cf58dae16842d18e5b0b1a0ad4047853f07e2509405b80bd1b7d14fe00d83bb08960b6215ac2b50a7d31fe2d085a300f914fe29f862318fd29d653a801698ff023c63f8e4105aa0b5c67a85510ac6366c36a92f7192f023c64b4cf5859e0b5c04791430a9213a42718135064200b43b385230ef5325e00b877b202d31fe04785a10b46163472d82d7192e368c06394e52a0201f400f8c7f118d334e34894b4996b31cc81f4c97811e1634626c37527e92cae93584068a7f14fc57bc3bb05aa3c6a29fc53f1c822cac360876b06ee48a457b922905aa2efe16b8086965714fc3c6c2d50bf209eca048ec71e3514fe16a89388483489c2b4853f04820b0425c878d064d24e62c685a30b42023c13d85fd177a2b0c3fb81e3018e2b3c12ac1fb2505023e12a852524fe023a211c3e10845095604782550b3a2b5c7d183ef07da24e456e8de906fa18947c64adda416111469f80671a0124e6047859d1f460fb41f7850f05aa24e468f8e4e84ab023c12a86cb12722cac2d08add264e3a3a595c6cb1bd20f8c14583f112ee185c98082a5261d2b7612a8939011e1b2c2d085a3123a396c03e84e927aa02dca814939811e0ad636582d51bea0b5c4568939018e37e212ac08f056a189456e8b2b07762ef41f18d3f264e483c05e861d011209546ff4bbd8b42168c9074b2b84f617f491382e7037e13a4573c0b705b12b76047862505aa0b3c16b8041077609ec2fe85f91d72489c10c920309d2448c68e802c915f07ec30f47c9833a0e3215ac08f056a189415883bb09b64a6c05e804103862b64993861c856b023c16482b50c4a09ec2fc922709d21a3c22f93d48eb71dac0c38d3f0a9e0e9430b46fd86aa52447c445538dda32a47c543e38daa54aa164c76d1d010ad604782d50c4a0ac4167827b0e7214a416b8eb9244e4c743b6875b00a24a0c8c485a303f64702154c6c11589080e40f91ca835b067c4d840c78b42168c00b408f811e06b43b680c70b3a143c56b8b5f04060aa46b083e28553023c063859d15ae06b43b68b5f0406143c9838e9d14ce4eaa104d28113d5080e6fa88ad19ed031e667808f05aa06b43b6876f018e37d456e85530dfa22b410182d7059e5394a8088a3002e00f4010892507a2007c1a084a5041218fc90182c9233e1ccc0cf80f124f62e541d4835f0802408442184c91516212c479420985aa1bf46fa876f115a53943b682d7002e007c252855307a20b3c49288a302064f8c15d82a9115e14a440f91cb023e1cc405f8eb905be0ea47c740c7835a1db45738cf3035a1db43b78ae71a9a023c10492030f9229e494486710cfa19ec5188a13137e4af41e880f1056a2e542bb857b06ba24846298bbf018d1f264d08969125629245198a15259e295c4e0819f01e22e541ae835f14f219dc33c87c910361f6c707902b1cc11f2607882f903e62cac3e4886d22ea03044794b2ba0a6383c6398c3291e703c41e480f12106150e55982f8841306b43b6876f15ce35341a0808f00a62cac104852914f24a24338867d124e25944ce8a311426275c1e882bb03de23cc1a9835d06be150c6328e5d0d221a743b587af0f5615d47d98817207d150e44c88a1176220743ca82df05f247c405f8c4c841329e494486711462284c7558209137e150c4eb4b2b868226844b4892b149228cc9678a5713b217a463288991762414c3a38e0f1b320b7426484c70ab23da2573c2cf011d272e05f902c924b1bf46fa8fbb115b168436894fc9147004c00b802a903f06ac0ac92228dfb022c64b42b59f32341473042a983de011c10987f10ff22a2c57c82f512de0d4c5954209937e28c4509924313ad023e0478029055214a439e820915ae557408b83c122490826154808f005214a439e8303035a1db4533876f1a72207c5738341041227e44ff8a0313ea27241e882bb03de23cc1a9876b0d2241fa104c2a9011e00a4294873d060606b43b7876d14ce34e41a08ae7103e0ad4798864d19ea0ea437e89d514220aec90284a506aa48fc479882d0412430a37ec341139612941aa8e75139e0f442008845109a2ec44108795207a228a15ac34114a21bf41aa89d919a6193447a8815102e0ad45d88821105a228e16e88a305bd0aa604780290552143c8d6955c91470d0493992f3171a06740d988ac85530aa440fc08f0052445239ac3552391150e38f9002855301440478029035a1db465a82a90a861dac39a914f1c32153c8c1865d11451cd604781ad0052014415485430ed632d43b6876f0e6a4534a46473580a2353439a848d1aee151239ac029177a2c1436e80ef0e660a7405a8231206613922a1c543030e460c0ee87350d1217ea39ac95704f5150e97e837900c2207c14d8733046207748c1922726590aa665a81ad0ede1db44d1808f00520aa469c8735060a0d0439e89250da61b446f18e190a853d4626d827a9c3304c409b90952afe0b626f1d3e31cea4722492c76d0ed6) (q (ReplayFast.packedGroup 6 0x489c9d2835523ca20b440b86f705ea276c0f281db058a08c2466c02d2abe14442a285490f3a4d6a185c45b011e00b40778a8702c223341859226919b00b42a285491d3a1e749e8445b805a023c30a80b902c2233422d8acf01de023c2a2844b1a9a3684045837927fd116e0478615119a55340478615119a00b405c816101de15142a48a6328ee116c6d093f709ca022c240853912ae06ac680806b17be1c5c162870092af023c0168615119a2814077854901720584531947709ca14e42a2813302a24cdc95490db0e0219bc6d748cd8c2a023c01680b902c223342a89227198e4eca466c615011e00b405c816101de152409a895714c51856466802d01de2d7c30a80291822023c5678d398ef64d9a608c6150aa24b945afc08f0c2a233491380ef005a2a1c0b0830b85aa0b5c18583bb04f52a1e047877b1b362d7c3b38c11158e4edc24685090a223a92466ca87005a03bc46680290c2a2b3c8494c97858a076c11b4acf998e489a543c615292a23361678615192e023c913855101de00b44668161150e0eec49c82d72159233601684cd119a0d4c1ba8377159d2336047877b1199325e30a9227192e00b4047816104f5325e047802d099a1dec466835306ea0ddc1678acf951e1ca401c88d111ae233c46d8bb1156a2a2c3ca909926064fc4679834124e60bdc38281f505be36540a28199014a11bc77b48cd81de1d9a30ac0ef005a15142a4879d159e233430a80ef0a8a368497e93fe8c2b023c30a802d02c22ab4466c02d011e18540b080ef0a9204d44668957a286477c5ef893983ae17ea466c0ef0a8a152409a802d011e18540b08b788c2b00b407785450f3a152456788cd01de1514047877b0c2a24e4a17895706f124e601680ef0c2a023c2a48129089624e230ac02d011e233407785450a922aa409c92dd0c2a00542468d9a959f4f4474e48cd919a03bc2a2808d1b420224a9686c906ea1daa466c08d01de00b404786a98ef6494c3b1424183322c02077c58d0b4223342b484b9244e1544077808f005a168c0b086a919861b2416082410e2e281419890ae8d5303bc016808f02c216342d088cd0ad212e491382570ad6154435486c905822f7c38b46a98b1a168c2d0859d0aea031c040925b0026540400a94e507a2231c0108033007a1c9446788d91726413c448903f0d4e1aa47fa87aa848316342d086c906ea0902466c8cd01de16342d185a10b3a00b40478161192e330c5028a6325360eec1e184b926862b3a64bc0ef005a023c0b088cd0b3a1634556929b07760f0c2c685a30b4216742ba8c970102496c0099501002a53941e888c7004200f439285e911a2235c4678ab52a92413a64bc58d0b4212e4567866f17be04cc0428c2d85a251ea567c6c90e2e0b0403581332afe0212556c4e909c64f5429c80dd16f123362d1808f0b42233466180ef005a05842c6859d05aa298c77a83bb23a60212466c59d0b1a15d40168aad1dea4a6c8e9813507760f0c16a803d00d6231c46688dd118a008401988a704ae0f446e6872901ea233c5c9904f207e1a9caa04aad81de00b404781610b1a1674531c4e909c614e406e88e081df03bc2a8842105aa00b42ce85a107ee03bc29e8e8b0b1a168c30a8b23002524e6574872911a2235c4108ab528524c0a3add04f1505150619b89ea81df00b42ce858d0a8203bc16683bb253602f453186151a3a55fa077c08f005a16742c680ef017115062c6859d005a023c05c85411dea0eec8e982d50c2b231c00f88cd11ba231498488a68173296452e867101711506047802d0b3a1634077c44b0e52235c55a9547260502e650b8a3514b2292c52e809d14a500b6016859d017237a4077828b0c2a15043118f1f09b651c230ac02d017203bc2ce85410ac629aa2a0cde914fe1524aad81871ac23e32077c6cb0b3a3904a7e8aad00f902e6016859d01721b043118dd918021d6c7c640b9805a167449c86d50dae02e4567922701de323413d920b09b6140a077c02d12721b5436b80b90b3a2b3c91385511ac21854906854101de07848674acf8a8a15249fb8d99017a54b493a91b0817302e42ce82d505ae325c18549538b3a0f8a49cc02d01720ad62ce853e817316749e58b37283e02e40c283ef07da2b3c0218add26363762016c02d056a158c2c68b3714fe47d46f4818707e201844bb42b5805a1b2c49c82b50ad642c4535954f264e254a15ac02d056a24e46f4828b0d9629fcaad83f112a7358430b4939805a1b2c15a85a10b46247449c895307e250946b080b709d129ae365853e85b31b2c16c844107e225dc030829f22da1c1c33342d99712257c150916c805b0ad4616802d14d60b642b18c8d0a8929ae3608a6a85b300b461682b5011e341464685450a9e15ac91380bd1ac609ec04583bb264e0b646ff861c991b32946d085f91a3a2de2535c75b0ed60f8c7c6475b81161d6a29fc763011e1dea16cca6b010500b661682b5011e188c3148d61005a15ac2b485630a7e1b542b192271a2e19bc2ff87f703ae03bc05e82d88a7f023c682876b1a7237fc6468d631e961882016cd610c52188c61682b5011e15142a480bd2ab654b427484e30ed604c43488d99010610dc035853f0a4600b40f085ff0cde521c39288d71172436ca2c4d99803a06fca28845f0bfd35862f9800e9a9b151404680891b42) (ReplayFast.packedGroup 6 0x3bc0be85118da614fa24cc7ab208d0f5e2f58d5a848f08e4a2a42098e4a236444888cf1096235c55a89fd121625244fc8a0313be3aec1e88dcd209e30a480c8fe3094a1a7438f84c90b7e43f40b492d282fb023c07785a10b1a05f435d802d02c208246d19277140a14442ce85a3048e4d0c854827f23fd091e5298a17146a0f4450283f7048e0ea450289f1142e05849a183d7101e4c4a1ebc8490802125c38b830b852e199a123c90926860c2a104c02d0b3a16841eb83a90b4615d42dc891d0e4a235c10488490026540400a925b2a6e091a104c8cd01de16842d1808f005a16340be83d7075208242dc86bb02c2144424c89f521b619bc13f82d3118923362c6808f0b3a15d446c8891287e03bc2d085a3005a05f41eb83a9041224742dc86bb02c2144424c88cd21b6242c05689f8923b05f401680ef011e16342d086bb02c214441eb83a9093227fc2d180810b72082486d88cd8cde09fc9b245b9805a03bc2ce85a107ee243224cc5a30b4216742ba8df51a4a080406395010102496c01e8247804202b2104c3d7075203bc2d0858d02fa1aec016808f02c21444372859d0b4615d42668209119a247412394e52392004ca80801524b63eeca93803d004200cc1e88dcd0e521d147cd80a511a2235c46788d911b62e4c5d88849109622443ca8dc929662b7c20090191d7609a42dc8f6b2199091e3268281048e243c4c28a0b141e27844fa8729065623444678b9328f6459c6e48bb11042212ca5b8adf05be15641348f830f4e1e2440187d904b604ac9f742478d761c9446b88492a6e236c3ca88d9112223445d8947b0502091c75d8957122e25544fc89e520862b7c13490eb0f0629c424c83cf0801255e337872511b61e5446b884907a2100424b92e50e2e1d042dc82ad0725091e39288d7109254dc4688bb1123e28b44fe89e9048e40a456f844f066a09a47d0491d924625844cc8a11145e29144f589ff0a820204a3d87290cde234446788d91726372413f8bb11042212c448808515be406475d80a304d230cc3e994eb0ef92336854844b8cde51ea104c58d0b4616842ce85751bea031c10443d781de16842c6817d0d7600b404781610a2216741fb85a30aea2424225820907ad14462b592270ad214f470a84b908b719a41368716861709fc18543d782c22ab2185d1db010908266fa8d2529ca004ca80808124b63eec01e802100660f44394834111a2235c4678b9317622ad442582dd18521c7c3a2860f04d206c465a417d811e16742c6802d0aea03bc0be892f134a285c6d18a4b14a628d452e8df50da60f442528a0503b6101c20083a9287a0814104891d089508261aa89a5125e27c468585590ab640f43c190250f362e54078804883b70f444218adb1096413c614901909f21a74a6c417d82fa076c2d085a3011e16742c6877b05a20824063801304c10826077802d0da62bb43b241db811e16742c685a30b4215d4077802d1bea349406394e500265404040925b003e0f4425287251776235c2a888491c06112a0bec58d005a15d407781db061605f4104855104862eeca03417d8b3a163401680ef03b631f41858575075205f2104c08f0b3a163410494da8617243c50a898504df484c4fa420981de00b42d085a3011e16343bd81db04121d9427480dd2141082636991c92a623eea0edc58d0b4616842ce85751bea349406394e500265404040925b1f7600f40108033003e0f446e6872923fa12945dd88d7119e2364052814d0ab22ad4425904f112213cc80c869d0b7e1c7c0cc851082fb1c9446b88492a6e236c3ca88cf151623445d893e5015a28b451989f913ca31ac25290eb06aa0caca0740ad8e4a233c42588d7156a21241e88dcd203230a4200904f015a03d438f847720bd03be077802d03b6158c2a2879d283e03bc0ed85630a8a10bc59b8129005a023c1048a1714b2294c51a830b14ba1dc422d83d7096228146d0833106aa09bc18986c9104605f440b85e118da148c4e1430b8bd21a4c3388b671c8d082607781db0ac61514217802d061600a410492df119a116c25a84b11b4238ec663806a919b2ba44668927133a484c52b48cd95d254fc2f4872511a2233c0b78a8b0ce2229e5198c6d1381082618580ef03b6158c2a28b3704121dc422d84b11b4209bc364817d0bc2148c61e420981de076c18585630a8a10bc2d8802d099a229c291820915d2267452b89ed0e522ddc85588d111b2108433d8bb117465172104cae9041217a439288d111ae23642108bb102de21245d18fe90cee19e4a9b945c914f158c835947709c518562f486930ce24b6439245f587a203c462483c91c221c7c264869d0c1e2a9c2a1c35f156514465bb92d2861703bc0ed83d7059e0c2a1ebcb370272158c2a2877108b612d4258844525ba0dd41eb445b8ee22cdc2b192e30bc6148c9c6430b83b600b41858a4f124e26745188a1314ae27b4394834111a2235c4678f9b17622ad4545884b017e31148358523261626fc69780f11eaa1a741e4854286170c2c50a928113c10c2e07781db0ac62cdc09d85b1005a133418582570e4e234446b88db17622ad43ca930314f222c41a092810cee4014a08892b19fd08261048a50861717d416a8d87114e007c54288dc83b7116c0478615149603bc016830b2abe00a45028d390a2201444e188cd0aa2))) (q (q (ReplayFast.packedGroup 6 0x190431380f113b6294c97f81ef20350a8e01683c11c76023c52c8a5d09d24f5429f842f16f219c452986411b72526c4ed426d811e05f411a8a05149627c46ee802d078213a40478f6d0a4e270c05f84bc846b0b3c047817d1b4600b41e0826d05ae105411a927a82fb05f42a882a3059e1082151c2a302fa15449cf42a382fa00b41e085a30b42105c15182d724f6105629e9227005a0f045a4827b082a3a2a20bc17d0b46168411a82a38e0a3eea11ac02d0782149c273853d0b4616740478b49235a3a2c320841719c6080a0bec02d078216742ba8f6d09d2149c0be8e3b05464f54217853f16f2190439288cf151608d45188a4f137e4ab44eb42358e4a233c4258a8b11ae2ad446887ad046a29444988a32846b08d43388e051b7228bc4ff92c50e3e2a9c187865885470b3c0be409fa9ca496c04f919e82fb00b41e084e9017e3db42938fdb0a9a10bc29f826d02fa27b4a988a0082fb05f4151861513de0cdc50142a38a8227fa136c02d078213a47b685271fb61534151826c82fb05f459742a3811e1dec151426d8b46168401680c7002609b422242a3805a0f041ba849f05461d9229fc62719190b8631385fd1eea06ec29f4045808a1ca211acbff1379011646c8ba311a22ec4320822f046a071c02282e113ca31bc4d7449f85ae127a29fc6271eea44cc91744bd940a16745518a34893f138c27485271fb64afa1dec3a51c950e9e229844d0b7509be1f083a684db019c1de8e7682fb2ec416f941c81df0dd49f940ad93d22794a9989ae805b00b407780ad0d7605f4a92402d81de02b435d802d02fa09bc0148681045a3ad433385fb0e2e0a5c0de40ad84da158c016817d04de00a405680ef011e127c13680ef02fa09bcabc856314fe023c0568b3723ea281466186d326864e3a136c08f015a09bc502802d02fa00a4077826d093e15442b59227212a17ec0f093a2893f47d42a28549087604c409b806b212a24e446542b58ef61da2136c0ef04da29fc36888fd244d09b6077808f015a00b466182b507ee2434136856b244e4254a02426d805a05f4137802901de023c0568cc30da6385c5028549271e09b4337941284df02b4077808f1bea22b4104ce6f198502b60be80ef015a082435d9524841303bc0be80ad0ac647d459b802d04120b3c014826f0ac60b3c077817d0a8a10ec8fa8a7f166e127c369826c893f03bc2b18a7f02fa47d40478b8284db4e3c84a8133193d0826077817d015a158c8fa8b37005a0824014826d04df359c09b8689119909b6016817d041200a407780ad0ac6151453f826d0da619748e48fbb0bf61ca40e38be911a109b6056817d0ac615141048b37016a41ac29191a7005a00a40778a7f087647d42d884cd0a7e1c9446888d711b22ec44248ba32a6e09b4009801523923eec00f903d1a1625ec855426d8e4a233c4258a8b11ae2ad49c7866f21b6242c4fa8a0313f217d44d84209811e05f405680ef0ac647d453f8b37005a51346fa82d702723494124868919ee0204a80803d0042199c5a287270d22496c46b88cf07a2212455a884b209e3754308839b1a5e2af43ae84751c061b6a056c17d01de00b404780ad0d760584104826f04da1a041168f71198e385c2fd86670b86460c9c781bc84db022c19d856b244e15a470a8f1109721c5c1368a93079f0b4c041433ba3ea15142a4843b026238549f3426f81de02b435d802d011e05841048681045a3ad42fd86670e2e06f416188fa848b1a047a685fa841303bc0be892882af078477e40ad82fa03bc01685b90aae00a4056955f02ae022c25e8f51244d055e077817d005a023c122877b186102b6104808f01de05f42ab802d005216e40ab891d02ca1d3439288d7109254dc4ab80ad121e09bc50a40ad8c9a02b41d487f70bf902b639288d7109254dc19d8a331256292450192cf015a410c20085b3093e1d1c3a1833911550cee39288d7109254dc4678a8b1172298c19d8e7d17221294823840107a20f3c3d5869f06ce1bb48ca866f20e90cee39288d1207a235c42495371042247c4ae8a2d205202b423a84a10b0e21fc44387b50f061e2c8db833b02860d9c1894a6393fa34ec4fc4957805a155c63e491d8052496ca808013002a5394040801707a2007c252872511ae212420083a92a5a231613d92268aaf0b3c10444bda3ea15241f98185161d0fd65d085f882af05f4077802d14fe10fc0ab856907ea12f4713453f93d627fc2a08f5d1675082629f817d01de00b4047877b0aae1b4446282090ece0a2c0c583f316810826016817d0a7e03bc2ab86910c9a1c9446888d71762208445c88492a6e08244878a15141e27844fa94b7208e2d641958adf208615443e987fd0a9253ac0948b24841300b40be853f01de155c63e872511ae2124a9b88c502ca1a44014820921b64b94337855123ea15142a4843b026204dc03588cd9272020a104c72511ae22e44fe890b129227e450189df04123fb42bb8e0f02592316016817d0b7214fc07785570da200a48e48fbb0e5223445d893128aaf14fc047877b0b7205f43b48379030e545a29fc0ef0b7200b42ab853f0d221b446928e6f124a33dc00b80130066479ca8094e50e4a235c4678849156a2a2c425953724b623dc828839b1a5e15dc696455781de00b429f86d10aad14fe0be853e856b03bc36982b48b73) (ReplayFast.packedGroup 6 0x12941e68c79048216fa155cdb713f900be016859d0e4a236444888cf1516168c2d0826d141200bc05d895a84db189c56183e1252500be01689f7143e1b5c2ce85a30b4215d41fd8bbb094a14cc72d802f0aa216fc0c9835505a60bd446a81d583ca188494183a500a64f5408f408fa74e023c0ea8a5714a21ca4468859d0bd200b43a441d5805a167404785750e4a235c46788d9156a212c448943f03aa278c4f68907195e27ac4f2839b209e4be41ea90f883ab00b42ba859d0e4a2364448943f119e212c54588d1011e0a049408a23124e25945238a31149e3ffc78781d50c0e0bd462280f3291107562ce8a31005a45545114121957a13d2077c2ad0555023e04786d7189a03bc52e89f1140a0cac7ba81e503f6276c1aa952081df313436b808f005a16742d185a10aea189c7ba81e503f607f456183070e4e3cec4678a8b10960b84208840d016e02ec17a812306aa4d2205cc6971b11027e31a88ae811f023c01692bb24fa50ec9cf8a790e824dda047c59d0aea00b407786d717fa02e439492c111a2233c260884b19e6414c15f4045948a287c5079401145900be4da840f187100b6016802f008a16343b891ae808b027c913802f008a1aec2b58e151e22531409083cf04da00b401780450d76023c0ea809f244e15ac70a830b0aa20ad45b291c884db0b3c090c09f008a1544136812125c90c2e257843f08b50486494802e813f0114136802f0d760cec15a8a7f005a027ca77919f1c7e00548fa808f198633dc0218b0f24b600f4019802129ca07541de819f0e52236c3ca8121239252cc86d90431f7a1564791878306ae3eaa090c2cf013f011453f82b504da00bc35d833b1f76023c661854902521ca44688821013e472439a8b8c813f011453f808f056a09b401786bb0676330c7dd83411c7e47d400a8cf70e5223445d882df017e0b740e3802b00be00b40ea92290a9204d4090876b013e351a15ac02d005e0114236830b0ad60ad2185c02d07820c2a288c089011a3e346f4430b808a37d4044952d04db168c2d0859d0aea023c016802f03aa011435d826d0616368c063922919ee539400a88a31c960ef48cf80df0a4e207c08f43bd802a228c0cf872911b222442df84970782109a185c045005e0c2c136802d011e011401781d505a20ef41da9364877b0b446fa859d005a13a48ec8e5727aa3cec1de430ba44e14f473442b59c2a515a151c70b061509b601683c1005e011435d90b1056a0a8c2ce808f04da13a215ad50500590a8e2d185a10aea023c016802f03aa011493b8df51a4a0a8c06394e51146010c39484270852236424b8527112230e48cf4045856a0114016808f005e07545674045805a0f0415a802d008a1514047802f03aa38ec5bc42b5805a0f04047802d005e075446282b4897b12f42a7441786ee1daa090c1ab0a4e048215ac417008b01141e0802c8467013411841d58c5a0582022c04505a601142d085a30026006c00c81d50aa22c8c97241d5805e00b431c86c90036006416b84e901ae4f545ef84450c0201a4259924b03c5011601683c1008a38ec017802d02fb2f7c9524045805a0f042d185a10aea00bc016808f008a368c06394e5002a010c4518639084e125c25984450e52236444885bb0aa2153473b815309d101162d0802f005a18e48d68bd10bfa348413d85270cde489c2748fdb233a1534222801d03c6489c27480bf011e167402292e10e521d1446c8331174642e2022c02f05863f6c05f808f0b3a00b41ba832706120a7c02292e082435034056c307024100be017839f005900be01683c1005d027e1848232805f00bc0be80ad013e29ac91382cf056900be056809f03aa05f45359227005e0ad4151c8ad1cde004a017c17d015a027c5359227005a0a8c93d850d005e0ad6014827a805f023c0be80ad013e075491382570aa222b46928e6f233e249466194e5002e496c39480210066007c07888cf11b22a2c4488e0f154e3d641a990f3056a398c348802e854702b404f81d502fa29ac2b4802d0a4e0a8c01491ac854705f401688ad1a4a39bc15141d58a2205f20cbc6d31b3504f6184822e813f02b40be802d14fe47d42a285490876065ca778e3b23b23ba4274806b017e04f404f952d0106075477e409f811e04e404f8cc2827b02246fa813c832f105c056c17d032e02b429e92270ad642c484a8efd0da6559a277c66f0dd502b60cb817d015a38ec27493d50876055c035449f8c8248ea056c59d032e13a405f802d09c6149c04780ac873b00e47008954832f168c2d0859d0aea05f40478df51a4a368c063805f0026496ca728043007a00844bb81970ad6489c29e82ca832f05f46fa80810e4a23645d188cf10962a2c01684e309d2149c05f919f193239848ba84c9073a13bc1ea8197156509b605f80ad815a292c5028a351546270a056c72511b22e8c85c9531015905f6016839f005a0f0424f826d02fa00b429f8029118a152420a952c8a7f14fc31382d104de155e1698040893f00b41e0849e8a83189c13d44bd89120e9469f449f893e1544136939e893f05f420bd389005910568a781870ed50f760ec85fe8547005c8cd426d82fa09b404782d70d5200b41e082d507b909b601683c10c4e1e3211acd7d0a9105f6016808f0b3a0f040be8a5914ba08d41368c2513860a8c9138a3504f6)) (q (ReplayFast.packedGroup 6 0x2c8442588911b92455c3a38f830b76033c22683431cfd00be01685750b3a0a040178df50da6011407282412b2a0b6412f82e1272a2d92170c02d01ca09b43698fb113a60d5415a920484bf27f44a48981140627e49f58e8f078e3ffc436886f164222348a4825e85b300b402280e5005e0904aca8a2504da27346fa89f706621b4c1aa82bfa04e0ad6771882a84db18cc9084241805a039436985a30b42167415282a11f1a25dc33686311ae5011601685750b3a00bc6fa804501a6090432682872a321b9414082b5220e09b401d83d507a61c9446888cf11b22c84545889116de50fc8e342b593fa25244c089ff27d61ca446888d9056a2c8444883d507a2455c7fa85bb0f160e9c6834287943627dc19883550e521f7446888cf11b62084545884b0f2a3f34188831305ea06dc7b3828284830a0463e82410e4a234446788d9056a2c845458891007654641ea83d316de50fc8e3825f96de27f450193eb1ade455c7fa85bb074e398c12f903a8483286c51289f7035725444c4891306aa1cb44678a8b10960bd417b81f301e603d44d3904f09e61a7426391c6808b00b40178df5035652c40178241078e37d42ce8575005a0114136c2b50e49090636985a30b4216747778e5105b101163698df50b42167401689f706621ca43a288cf0cde2a2ca028667008a498414f8c0b07e106ae017802d0b3a37d42ba877b22da0a9493389770cde0f1c18c82b52af501165f88976805f1684016802f0d92011407295950eda18ac152829b1772187c6118413183101162ce802d008a54640d5859d005a0114069857504821c94468910704da291c7d88a0084db1304829425f8aaa35bc7fa8d4a8483244c4c48951143e288c97789f70e5208ee19888d1172620846e490db0cf219dc61988350fa61324639823b28a9011601680451496289c5f182cf13e10116016859d008a0846a1988b102d30b3c4f24045859e1ca40168575005e1b940d58211098201141fd828111a2233c46c8b21109622447ff8f0f20aa50fc120855522ae16ec2de83a708e612a40b48a80848313045229053148d0846489898912a2287c51192ef13c60d04394874511a2233c46d8b930cf219dc5d887951b921e243d38c330f7e201c46084c918e60b7416f81c901a2067c143404583561674140857504820114497896d149628d45298a170aaa5004437888d0e8e3fd41a191a8808b00b42ce82810aea011448b8955145a282ca19872511b222443a385bd068606648d44045848200b4017859d03561b942ba872911a2233c46c8b211096224415f80451ffe15548ab87430b76324c1d38db30cf20842120c02d0b3a06ac2ba8a271226262450d8a2325de288450483d10e52235c4678ab51516212c827860f1852406435382e0835700b42ce802f0d92168c2d085750c46307c5618619078e07940d5826d1e760b5c120830b056a1c9c12f89f08617289c1aa8a8e835716740178623005a16842d18ac3078e261c2ba9327061617f416782e70356563415a8729149628d466489c2861716842ce85a3005e188c5619327183e261c75c42b5919e212c7ff9518848328149748a8913f106ae029859d005a14cc2d185a1239606ac0a8815900ce056c926854d2a86256a017c02f005a039436b85a10b3a189474782410c3207ec0fe8eb9264e10442068f3b077e0ac405d80bd016e0c14a2d811f02b615ca120c02d01ca1b5c6f885a30b421674312826d1d1e2ef499391e10bf209ec68e940921bd00be01692cb0b3a00b401792c2824350cc3d9408f83be1ca4467884b258a0bf40268cbe805f023c01782db005a0a042ba812114461c944b2899d148e293c26088cf11b2212c44884f51ffe30a46b783d5048104862ce802f011e0b6c01682810aea048451289a112d229249788a510e4a17a446b88cf11b22ad4425889115e213d47ff8c291ade09061e9872511b22244467884b193203d40798a710f7620e40678c03074e0ec2090c59d005e023c14085750242130439288d111ae233c46c8b211172212c4488b6f09ea3ffc82a943f056a17a452280f506ae090215ac59d005e048401685750e4a233c42588d9112250fc4688b2116de235c55a88b9011e0a041858725119e212c7ff84c109ea23445908b6f11ae2ad415a835787f61c9446c8891119e212c46b88b909820b6c52292c51ade0d5c24e86971b121bcc4ea82ad03be190417e8b2886af130439288cf109613d407980f5193241547ff8a710f5e1eec41f80cf07b24034601430b898241547ff84f5008a03d415a82419ade284476d83cd048219d44cd4121805e00b42ba8a210d261d6c1ea83d30e4a262448988d7119e2ad4545884b152a04844c4891305c313242a192aa856b2bc41e984c2805f023c626802f140a29740168a270b3a28d42608a4b0b4616842ba826d0a66285c2528355062e270c17089db00a60aec15a81930b7e408c1c842e18c5233d215ac2d30206047c17491ca83ab3c5c500402f805a16746268725119e212c54586d70aea00bc5128a3314063ffc1e3835517f60bd2017c08f189a1b5c016859d0b4616842ba8725119e23645458891005e28b44fc826d0a66396c5058bbb094a15442df82d30326067c1aa88dd020626dc0ea82f4805f023c626802f0e4a233c42585750dae3ffc1e385a30b42188403093f48483) (ReplayFast.packedGroup 6 0x153c68481350c9e01aa0f8c045005e07c43688fd71b3507c6121837706a600b40178197008a043c0098017002a53940408021006600f4a57872903e2235c4678577156a2a2c1318d9b0d220aca131c02d1b561ca44688b2122ae0ea40b08f70848700bc022823b8ed6449c3b3410f9bd21b2c1bb876300fa10fc85988fd021d08462fc827b281104863d18c330f0a09fc0798f58817302e45254045805a01145258a270aaa49b4167802d008a292c5138555276502e60168079944e15544588b6513e20b3c5024045805a01e402280b902c2048498b9519035a104420741ad93ee0d5424e4121805a08440168079008a02e40b08121082206b20fbc35d03ea0bd20d6c40f148d06ae65d8139003a34fa090c02f02421b1c3b5802d144204842378a230e52235c55a8e9711b2224450f89511312244c01783530fba06ac2a88aa905aa46220d5c7470e863fd41a188e4824300b40cb901d244102e65128a3314ae4d04528404580f200b40cb802f0172546402286c10ed60d4c84f849d0e4a23443118d830a9215441214045944a26844958a49272a280c1aa8331234a011205cc1ab005e1b043b583530e52233c54586c117de3e12047c2cf13c501e6016802f0dca06b4392808f11a24cfc0149519164208ec03c8b6f133a484a047c02d011e0484518408f805a1c9446d879511b22244467884b1516235c55a88d1164206b4372877b04760f3c0fb8b6f011e2674523933901723fd4131835321ba3ce4159869f12420eb469642b3873634b2131c02f0ecd023e39288d116422dbc46b8ab511721a4c6748a85011e0f549448241a0961bb211dc263143d06b6372877b005a00bc3b187670d220d4c0d5849d0dca31dca8c872511a22c845b788d71172401c8e783d883571dec0178bc7032e405c0d640b987aa090203cc1ab0e4a07dc468823b00f2023e39288d711721a4c80384c10bd2233c4258ab515e20e6c54a8a8511a22c845b781f5157a0c2c78740798e4a23445908b6f11b61e54467884b1516235c45c882103ee13044cc89ff01720d541ab82f500f21a64159861303d643741d886f30b6e275409689eb011e284211dca450bd208ea0d5c9131312254450f8a2113ee1a4c17080790aee06aa207d34114890ef601d803722a625521d8d3f1065643ac5c694e111823e6c05382b30bde17c4539427f8f561df4079917a835b004c00a807d1a321a4431381ac848315dc7ff423ba2aa28b20fbc03b006e44f44aa41ad802a330ca7280172a02483c00f8725094a18a446b8ead27c5065e017802d032e03940d686250a2106b60cb802f035a00b407280890dae37c48af82a504821d8c0468add0a061cbc7c641ad811a00b40cb80e50dae00bc8af82a5011237c40fb4197832e00b45138a4b0aaa00bc0d6837524d906b63b3876b0d921dea0cbc725119e2a2c01783bd005a103c3698197047654646ec83530ec612a4014829b011a06b486d866f27161c5c7df8f3f182506b646c8891005e1b4c6ec8763095200b401493eb1a0627f414d8089011a09fc9c5871707623efc24b8c130b8203e40d644a98a221c1c9334197805e065c207446d922e26344fc92131465103e392840f077a00bc23680290d9200b411d95191bb20a6c1a9849d0502441c25488d109872084257c33124a912a646c8891119e2a2c46887ad13fa242c4a4898127d6280411187430bd2450433786770cf21c5c3c487a71866125c3e288030b8216ec0cc819f0f5603dc353847927060bea24ec913131227dc51183310e52234446787dd0e8a208454586770cf23edc189446d805a08ec1de9519081e1b246ec82a51f09103e01683bd005e341411d8d392a310ec604491bd01090cb61aa89fc847700bc01684ed065a08ec0698df506ea0ec4965423b865a00b401783bd005208ec20786c9220e116c2aa8b6508d911c60268d5888db441c39488d11642455c1d493411ee2280222dc4c113fa1ca41aa88d120a63b8c523440f805a00bc19683bd047600a42078a490823360c597440f8e4a23446c1872511a22c845b7899507b3484c4fe423b89da244c4c48951143e28844fb83550e520cc48d282870bd208ea1dec02f06ea0ec41de43d39b422de21dec02f07790f3e5228a51239e293a1dec37524b10ec6364876a874f2b4c0ee806a86af15ec8784263944628844c48913144a1c94338869311a2235c3d688b9156a1ecc9bb8db90dde1bb41cd85590ab6098c238879e865b13b4044808d005e0c668af8e410dae0a940fbc241246502e64678a8b11ae22e446883551b6e0bdc41a80f301ea17bc2f887810fde29c40fb849d01710c2e2bd878b14e220f4920912b0b662e64773412d8ce604b2170c72d11ae233c55a8a8b0736471a16cc32d0f05090600d8621018f0e94688402f805a16842d1802f018e017c009801500860904072913512ee007c72488c684bf189456142418b4616840178015018e004ca72859d24b600b42ba8da3048252bc0f8c02d2442020400a8013008600f40108033098200ac3948c2711a2235c46788d916422ad4425889122ae50047ff8f830b763fd41d4900d074e54041ea8497084e058400f8e73076207c47624241805e00b42d085a3002a031c009804300be25dca578241003e1b0463f42418026005491b4045898232f44588729184e234446788d91726)))) (q (q (q (ReplayFast.packedGroup 6 0x16c42378c8f0321080604781af8f6615443388745068200bc2c68ec1230106464898a21144a19c43498a850e4a235c45c824082d3023c36a802f0b1a1dac1a9846f01161dc401680450b6205a4511892712ca267452b8a3109821ca446888db16421e5486e922f032233ec50941918e52236c3ca8f39119e2a2c20b4169805e1dc40c88169146506460178771032215443d9853c83230114047808b040246240d7819109821b54017858d0ed60d4c23787710b621d3439488d1119e2c84545884b16de0ef41c389a107fa1f7407a80f3245e285467d91bb0f4630cc3c287b50b0e40621c3c04503221ca446887b30aba2c84702838716de236c3ca88cf1516130436a802f0b1a1dac1a9846f0b622ddc9f884178f061f7c20b442fa096363a20bd3f107fa03d40788b011a790ff66568bf705f5064636a802f0b1a1dac1a9808b0ee216c401689131312289433887290e962ddc46b88b90f6615447d082012312113c917928d1b1e2732047c02f0ee200b4022858d011e1b7420b80fda442496c0098017002a02049a088c6811f0114299808f0a7628c2047c02d005e1dc4022853306ee04e4047858d0ed61a4429d872911ae22e421785490c4e18a42a885d9142603f4388819107fa4bd229dc02f0ee208d429d85510a7b22c416789ee8a7704e489d802e846b04e4017858d0469023e5118a250ce21d141a0808e8a6700bc3b88013002e0054463801f0ce21d141a091808a2307c4277cac7091a4edc587854f0a2e0242254c3ef07b110be017858d0ee20d5e646854e808b00bc2c6804503aa12740168357085e289c52c8a3514a6281426085e90f62208c92f8a5d0d921da41a984ae893b4e5c5cf442f86ae00bc2c6804503aa00a421784a914ae1b243b48dbb05361272254c02d005e1634022835703aa00a421781ad095216c418c86c90ed20a6c38a866f2682339a254c9ff14a21b245b58768893b2f4c38a442f86ae00b4017858d008a07542d886e506310fd6338802f0b1a1eb43d98d711b710d5e017858d008a0dd43b341d58dae1d8a022c02f0ee2011452c8a5d0ce2521c01780450ee229741ab8a5882df00bc2c68549097a174c27f4045808a00bc3b883f503aa10440b783b1924e26741d84411965e280c1aa8821082105be3388c7d0bd22cbc017816f084210bc22dc55128dd103e489898928690756044808d005e16348af8d5f06a62b745d58b0f0a2e1ca446888d910422e8c3c88411081e26740ea4411805e16342578a02881f19c47028a7925260cc44ef43f5808a00b40178771011216341ba8e4105ae376434883d9078e0fd4511892712ca267452b8a4f0e4e234446b8b13176222e42f585ed04462d6416789ed068223fc45843f5805e1dc42c68e41011201141ba82d707b20f1c6ec869107ea29442f48b1287eb022402282d707b20f1c1fa802f0ee2163472082cf19e50fd63948b1119d10f66017858d1ec22c3a022c02f0ee2011452c8a5d0ce2521c02283ad94b200bc3b88a5d06af0b3c9ab4045808a00b401787710b620d5c18cc46d063231f4260872511a22c845b783ad079f267452b83b1a42628021d6c725119e212c46b8ab5117223442f487491c8e19c434986ed15e2412a1abc02f0ee20d5c5198a3102d34a040b44357805a00bc2d88771008a0c641ab8691059e1ca4467884b077a23445908b6f1516235c55a88b9176213041408cf3075a267452b89ed188a47f4782839b1bca2d6406287850242269c3d7867b23f2413a1d6c2cf191e17a4679435786ea00bc2c6876a80ef130464785eb0bda048403b950a8633244c5118a21144a19c43938a850d26065e46b9077156a30ec8254045805e0224046858d063100be022802d01ca18941ab86cb0c32065c6ff802d008a03941ab86cb1be200bc6f4828b032e0de4312861903f2020c7e882d30aa2342449b84ef0ccd0d5e0178045005a03941548df10c4a32342a2854f11a600b402280e50c4a323401785450a9e3424a04813115f601aa185c63319290b86634958c85670e941f840b98fb613da022c045017106ae3468716808b00bc02281ab0476011401781ab056637643b386c70ef50ace01793d705aa10f45df42878c46185a11dc399298d06ae0d5802f032e01140f88e6f04760a2c0c58187161e15249499494848b420452241ab808a00bc0cb81f1048637643b382450dba1c0c37c81ab005200b4143920d168213fc9fb80fb030a14ec2a484270aa2013c83a92e4850f00b40178045032e07c412187671bb2091436e81ab035a1be401483f507be2b7469f8503026e146c021872905a223445d892e50aaa4d62122c045005e065c0f891290487062c0c384bd161d07c60098ecc835701140cb802f005a347c0d58ecc808b00bc016804503e2091406986cb0ec6090c143877a848701140f8802f005a09140698de905160d4c3658763140a065c3bd8ee3048620545f94287887e2b2447e895f126e186213fd03d26a246da122c045005a07c4326802f2a3209fc1228029220e1044a1c845b0d762922122c04503e2065c01786cb0ec61dec311824484ff287c14389f706aa5062131c7291dc62342121c6cb0c5a18bc38383f10cce25dc0e0c1c103fd08f650f89e31fca26d20f8c045032e00bc01681f1048608220f8c045032e00bc01681f1047a090e368843f14fa) (ReplayFast.packedGroup 6 0x213c4048a8b18d603a45d592d0848728a451b8c1523661cf415882cc847737c452142358836271440b882d1b29082607289fa835f00b44fd419186c247dc0c3c8171f9d06160e18ad90c321b3c32e81679e560052087c4ff0a0a16942d380bb007e33dc369894a81fb1b4436583f2811f42542ff81e103b2477422e806a80ef4dc4930404582d63faa017c5ef106900b6016802f008a03946f8858d0ede209c0ea909f008a00bc2c6802d01ca0aa4ab0862506ad0116022818500ee023c017858d008a36040c3802d0ec61d9c36986bb19860ddc01483f913e206bca1e408f80ee023c502804506aa043c07e8167032203a440a8c6a81fb00bc3b88077011e043ca1e858d005203f46618a05005a01141fc89f1035e1dac84f8d8d0a9106be6079074821f01dc017808f140a1dc452e804506aa1b2c0c8882b240a276c40a920881fb01dc017808f140a0114369858d0ed64d0c933408f80ee01146fa820880ef0114017858d021e30bc022810f011e00bc2c68d8101fa061c016952900ed06b6342893b0e2901de51289a112d224ac5198a5114060d5403b40fd805e1634a9480fc811f0114087802f0b1a36040478187805e16345cf849d03e2062c0c381ae811f06b4017858d1b0200b404741af97562c3c2a785130f3906b637280fc821f01140878185811a061404583792299061621f86d1005e1634566898f0a9e5314a83416f802e33720b0d0e302c241da087c02f0ee2011407e810f02de104203bc72911a2233c3ee88211516212c5b28fcd0aba01da0b7c02d005e1dc407e808f02ce03a40b7835518d6064440a416f805a00bc3b880fd011e059c2078727119e2a2c017858d2416110407482f706a6376436991c901f606144d885491016174c9d089de82cf00bc2c68bab161e144c2e991f507e5023e326872711b61e544678a8b11a22084047833106aa40f46db8c6b0fba0c4418981b701560a0a047c40f121625244c089f9011e27fa0b0c45508ae44aa087c045005e1dc407e858d1bd21b2c1a9810f04c6280a087c045021e00bc3b880fd005e16346f483530d96098c016802f0b1a103c6f4828b06a61ca44678a8b05ea0bdc0f280e912ee2eac28b89b110164a4c4ef410f805e01143b880fd021d04de3149074821f00bc2c68de905160d4c3658729119e2a2c17a81e5246503f6017858d005a37d40878d251cde488400b8cf70026020401e80210066007c0218b0f24b6023e5bb8136808b03f4022808f02c2454452e4161808a03f4045802f0b1a05845cf84ef0ec50586047802d144e296402280fd24e2058451a40fd81fa05bc0478a59005e1dc452e80450116163411d813b07b212a41e38a5307ea226467440fd811e00b45138a59005e1dc452e8a3501fa058652986930bd2130433887b1114a06ba0a0c16702823e9207ec02f0b1a011436a876b25fa023c1d64045811e0114017858d198603f40b08243173d05860478045198603f480b8a05005a289c51a84c114b2058452985e90f62208c017858d06aa12ba0b0c08f008a330c07e9017140a2964017858d0ec61b0499540fd811e2964017877114ba19c4a43808f005e0114661877114ba08d452c408f805e163404780fd02c206b41cc8762835b03f4017858d011e0584938802d0b6254f418c4161811e0114017858d02c22e7c12181f082c303f40b081ad14010e1e2b383cb02d30774569416181fa023c022816102d227e40d6c355165e0646017858d098505a6017858d0ece00b40d6909f09821ca4468802f0b1a15242a89053297d058607e808f005e16343b186c108da0114016808f01fa00bc2c6876706a61d8c360872902d2234450188210e920cc41c390da81fb023c022802f0b1a405c07e8b9f0a221d8a07ec0fd011e011480b841724e2058452b8b77149e295c0168a23146226744b28927026f1ca4467884b1516064207ec045005a023c07e8137202e0ec40b08729079e23420b0c02f0b1a058425886c70e261c6c13b83cb0bc615142a4815108690f3e978905314a10ec6016808124b64d0491042418cee19e43d141af805e163471c40fd805a405c09b81af01f904de80b802f0b1a49c43b18767002e004c00a86910d82007c394867111ae22e47c686290ba1023e022802f0ee2023c09b8a57076200bc0b7858d027604e40f883d9092212243938dd928de233c1a985d31f8504de0478045048205bc01787710b1a04dc20a823b03e104de0b7802f0ee216344a981f1030a04dc5879275082219c46164241811e00bc2c6804502de04e40f8813b07b21224a37855107d2010c3b8824111620b444f74241805e0f642448fd4811f00bc3b8808f0482249c1e74417802e004c00a88c68483023c0178771048227e492f8a3287fb129c3764241811e09040178771005a280c19887290e8a23444108a030e920f8e1aa83878ca20c42120c08f008a090401785b10ee200b418c4241848200bc2c683e2848300b40b4c6710e8a1ca45bb83450662235c46789f7121625244c091c925d222e44258165040230cc0b4869723f23704376416996021eac34c9436811f05a40478a4f005a288c518802f0ee2295c39288cf10962a2c4ce8965124e2ddc0c8c191040319ec87b4191844601da047c169005e1dc40478a2f14661c941fa88d0811f05a4100808f005e1dc452885e9005a)) (q (ReplayFast.packedGroup 6 0x49a41b0817324b600540098017016a007c312863d0102362ca80402b85ca3eec05a8017002a004c01582ff0c7e4702172c17324b61d7493482e529ca005c00a8013007a00ac010803319ee16ac3c68191017e467c181852f024516ae3ae9269002a004c00b80b5003e4f8c1b0911b22fe1d4a280cd970c210b963ae82e52a0200540098017016a007c93485ab01021a6c28045ab8c620102280d26905ca54042d8850102e6496c05a8015002e004c021802b09822354292863d0efd14060b9925b0af20b943a888e910de54042d8817324b602d400a80170026010c015863d0efe14c464c919e85cb05cc92d80150026005c05a801f05ca02043ae86db24d10b9600a8013002e0b94449863300810b9600a8013002e02d400f817324b621cc01692690af245fc757875082e700540098017230a1d6c0098015002e010c12f40b5802e005400980b5230a0b9205ac015002e004c021802b02e654043a594e50c86496c1f987ef0a4a48f4214926910e6207c05a8017002a004c0158cf709c2461c2fa919e816b005c00a8013007a0084019854909ca02fc05a82cf0f3d0b960b995010c86005400b8013008600ac3a58cf715c6146407285011b2616aa101c75d24d105ce00b8015002600ac3f79185100e467c29482e5112605cc10142e58fde004c00a8017230a496c02185a901020f4431b875d24d20d840f782e518ca228440e82f485cb07bc1e88017002a004c01e802100661c7c2f685e90bd6434c20b881910361a045b08ab50fb617ec30884f7222e071c79682e4900f005400b8013008616a404087ef230a496c40387bb27c5201e322875d24d21fbc00b8015002600f401080330bea53943b985210e7e0bfc0c88fba84070c0c10147f7858a0eba3f7c015002e004c02185a90eb51f163158eee8f7707bc078924519820be23a5c52b0e951e7e7dd878d86c210623bdc361068254823aec02d1b511d6e0728da88e97190c84347498c4e187a263c6891edd00be263802e8e3b1c7439d47358c6e32248d684ba8e3b1cf432287788b8f03cc55e86110c1e1a7c77940f98aaa28a201fc0fb01f2171c01f44fd89fa06345614711805a28322a1c2d1097e49d42a143998a1e0c041cc80df21810a9e1f38cdb1ffa121c15347079d1e47a430e470593f20bd440b88e917951c0e0ad81a88dff0eec274800b0bfd1be64c8802d1351023e16982d1059e393c1dd808f1ec91bae15d84a5008e067c2e0888d111e2f5c42388b91972101c3048ffa8db71a6c36d85790e3e34d236ecd6120c11b6e8eb8b1c8dab3a3c1f68fd30c4a267c0dd821907891aa6290906a865f205c33942d9865e0b6233aceef0d7246443324673937631b44fe465985c2293451b89c5292e281a327c9f90beb3f745f24397808e067c3e58817108e044c0f384071df63b5c0758397108117961d090c48ba300b451c45b991d223b4477886311221e545ad82230e8616f42e094dd07221144791857d0afe30cc4ac8cd713a116765778ffe8aaf1bfc016860685c30d8483e42ab929e28aa063c2d1018d0406a7c8a4c818f155c2ce83ed0aae16741d08d370bca18ac2fc86f91f0a07fc0f2866f0eda0f1c2e88773018e413418089670b72040417085e50c56155c2ce83a10bf21be47c287730555167631582870b3a4312063c5e50ee618ac2ab85f50ba214d4399876d003634dc2fc90c500a619bc5ef86f901b60b3c7c281ff0112259c081811d0326031c64d8e6b055616f44448b1516ba185686d8a068c0f0fa450e45f5876e0f8469b90c48ba317943b9876d0aae18ac6638997077601ac2fc894301c238ec1d686f90a1e14a42748e6b1d1e15441e385d116b917962ab862b192a1ce486283a11af5174647488ed10de22442e1894f09f1170e4db8cb3145916e65218a2b143a26e41f4836129cd16de60682f48b67067c4da45ad811a0b1a2d4c2870d86097a2abc62b0aad168e5b688e9102e315a2d0c8f9022916766da86f920e90aae0f2862b003a0e841f083eb1a6e17e475a89d303fe2f7c140829918321db42ce82cf055516765268361027e283c516899512ba247c40a8817164220b447491fb16ba2e146e38e6b14e238ec3c18a1f098233ea2c6c645163d15de25d8ba10116481a2b9c837107a1eac02e847d173114f66918b5c845714f42ba8ad701d24b942a88da5017e14ec90c8b4b045514f6287853d017e52542724543831a13fa29fcd5d13e514f629d8b5d11d22034115453b90522c54416881716ba3b6490c44a98952481a299c32b1e2630da288d21f05ed13be74f8fe48977143c6508ad68953022c0c68ba11f4502ce273927b0166006c56b94530a090a0e1418a42893b03945214489999621bc40b85f488df24e4035446d83c201aa22ec23b140d10d6214842d090612ec2318ff0883717c441a44198682404a20acca911c629ea208cca50889066e1c5838d055e066a207c9371c5d0fe60c683f287eb0f841db842687e716a401685ac82ab00b40aa43e9898228aa1ecc01b02050f3e24384930bc90eb692383bb07590ec61e08942875b38ec521439981c20c042949225024d0d5e38f924285170c642fc808d053a0a2c38943198bf238cc38e828b88323ad2141c26322260392131ca4304f241f417f89f314520c0c4e28a0706562a7451b89f3138a28a413c8a070656) (ReplayFast.packedGroup 6 0xd0488d84170ea6071c348899e882f0d8491f43cf8c7e4a2a0d4c1a9079e121c20b4ab383522ab60c09216955301cc4d841a9a42e019c0d44aa38b4a3c3254ac5e9147903fe00e801b0a320f7c27f8505031a03fa439c63f1d524ad417f8872951f039450e4a8983f22baa543c2d324ea47ca540c62b0ee614540638f4e94ff0f448488c2894fb1c7c50689d11372490c51d4a6baac628a2277cc6513a10c6617089f9145a26dc4f284ef16b90a2e18c828b0bf5056e28c863107ce3fe424984fc80cf485c033815b1d85298e31c8d20942300b44e845ed8bda20d24dec9d913923bb44eb49a7942a284ca3f87989197067c465498f9be2279a4bdc9e513ce15e401689f292ef00b44f3495f80a208da4a9c091191a0f2c2a5423785fe077c09b823704ee254a4adc5152641255e39e87390a2a1de24a9c1df217d01f603e84fe8eff146431e8cdb07ce3f4c243877e92970fb4949493b803a565a498c9fd1362272437589f4925b063c1f94929843232aa145c28b04ea0b1a492c2d105a6020a48ecc211999243e20592b6921b0f1c65548c98b2e23221f5ceb90e720c1478c8707078a0fac99348ff83ca0a1247ec3010a5e0ac2471c7670eca453c46ec49307e5235615d833106b62dc45d948d38d023a6a466c6331d51232e84e8d549193166401047b785ae020a05cc0b90f6d231e00e8e9091831484572446f940e534450388c1138a342c2a884e501ba035423748c1940e0cdc2fd81c71182277439b911514320b6c16e880f16c2082c462c7731766297a460ca07118217e42fd83c3077607740e9806b0106035c81748c1a9a2281a45dc2d505ae020c1dd85f9212a290c2b58441211522be16a8eb905ae0eec04148ad95ee3ae235fc73d0e76190c3bc428595b21874748932705091af635e86bf004100ae4168f39044600aa22fc6670cda117c22148a58ec61d946d6818f0041228e294830101be048a449c3ef10d63e8a237c4e31eca0f0c84a846f119121fe1dd94c5244e46ca121c5510486290a021c2bb1b1e19bc02148778e66098a439c8bb00a121065e4884090cf37c450e48418ece48c441cc5a7004120de5268d5514bd209e4f0940113c9208e290870b09ca3d9440fc0d7010512662bf8498900f47d455480828dc70eec2fe422d845a1a0437186650cce219c010436d8d620db43a9449f8782127a3f7c3ed0f3f13fc2c884fd8a0a13f427f470b8ada4942377c5fb0bf207841e1806a8dbf03842b784e4896b0b4c25a4683938a1a544df454390d62b0a25ac543096919d6365834b12ed116646b88cf11722c5422c44c58c322b6436f44b585a24cd222cc4590dde24b222cc6ef14bd0ad601091e12149021e4e28a37145203c465840858d2a2972041c083010e0214010411d8d02047431786b90e261c5415682b508b212d215aca0705c20ad473244b58d7218bc08e871505861c4c332848100421ae4332866705ae131433a411d823a1dda22cc4590cc9047631786b9023a1c2c3cf8683096a1c5a3cfc11d0e1618bc4c388070cde345c317870b130e201c3428e150d72185c3cf87ef00411e7e3cf8a43101704c42a648078d721c5c2eb85cd0962008419d86748fdf5184521470b8e160b1435c8807058600847168a42823b18bc35c87ef0586047401084b10e2619bc386d0db140e29e4110c2cf13e5047635c862f0c321fbc16182c503f2087c1108a6103ca1ae439488d1119e2ec4545880b0cde385438681a3234227cc08e8d1b146e154400685e2823b14fc17c80bf01d203c408e89c490171ae4403c665231a290a3f7c62f0d721a0438a479fa31a46423aec52f22591b0e36286c300411d6e2278d8e8eb328dc3a5c02d14551c0e4ff8c6d13791ad60168a3e846700b4520413d846604f2306d3d5256615322f5c51f1ed916ae3488e30816b14b402680b488cf416480844178e0617721a5c9370cd9010617e804d0c82077c1688d590bfa0b4c1db80408027169c2d28012862f489ca8742e5806e00e417c42618042165c617420396c2212465c8e1d080907c631e890507822bcc8da842d0bae3fc20bac5fb0bf2086426d84670d6905ce374839282df4bf43b284930ecd05063ac869b147d026e23484e28103143c1f386311aea01f6733877e80bf27d450583171365012e0168a3a8087397c7938efa8043080c1b08020807b1574019c6770e8500ae10087828043007c6618725119e2c5400980810ea61a4403e4013803e330c00993e30eba49a439688cf1516026a00bc8cf151607bc46b8ab50c1a0be417a81750bd61844640884b16c234bc07880f3134e1df402581ec8027080c1b0802b1726007c00a8017002600f401080331f9e3eec02182cf04c1010e0b9804301021ac401588cf162a2e143aa88db0f2a2a2c468882103e2005c00a8013007a00cc02f8877066243fc1c683130f0e0b940a0405f80562e4c00b8015002600f401080331f9e3eec4678b150eaa15d40b7841703e253941a5805e85cb2a2c553416f8056233c58a83610f32458c0b780430101017e4c78872808700ac4678b15002a005c009804300be18bc6a1861e83e3007c6618725198a15d42bc81f124b505ce00f8b19198502d625b8647085500ae00f87251985007e3ae926906c200540098017016a007c021802b27c605cc3838bcf010105ce01593e30eba))) (q (q (ReplayFast.packedGroup 6 0x126210ec92508820dcc1f694ad043a2e2218bd0ab062d0f563bc8afc86d3342c4f943678ef23c621a5c43f0d9a0d2c56c407fa42201fa18bcc6913c5058650389f513fa1b6c4fc415188961a24330801b01d7021c49240d785a2020a00dc01b003200b400a86810b62198484a813f0cde035c01c815101d6058448b8a37131a28d451789f90e4e1a6c46b88cf175e22e458a91f9040240f455740eb944e27dc5148913131203ac51041618cde1a0484a813f005a198400c80150036035c01c81510b6213040b08a61125e26945028a530d3607d418b875111d223ac43788b92802080481e878310ae1bb454d84a6862f2694497802d14c2160c2c0824b8f5609fa0b0c4c10e52234446b88cf164222e44258b6f02c2281c37c8a55040240f413f87830f6a215c18b91f90b0e05dc27b8a9104950c5e7ff940107aa092e30483fc82c31ca44688b2116de233c58a84c1007204bc0b089ff13324174100903d13363a0c6e241618e52233c260812f11a22c8442588d7156a22e401c869b163633ac80381610dda05e414887ab10aa34bc25341519256054206bc01b003200b400a86810cc2425409f866f01ae24ac4b481519342297c5128a5d14a2280c3a28743067215746198727119e2c541b68a330bce3a0c6e287aa826704cc04140d7802a035c51080150cc227fc00c8a53212a04fc100903d1506248c4cc8961005a295458a8a8b02a21a8474182f482a300b453d8a5481af00b400c85b10cc2425409f866f01ae289c4fb8a2912262624075c69b20ee1d0c81e906e81af19bc3409095027e00b4330801901d605444b88a610df224cc39388d701ae2ad41b4836704fe1eac34e907702cf11cc308415186d6035a075c90b1302281450387270d36235c4678baf08b22ad458a905b0e8a08043088ecf0ea5035e17a881d11b61c9c4618a608037006434483cb005a425434386810b1251842a481510eea439200ac681005a006434483cb0b62198484a813f0d0e19bc00d80d702ce10fc32e824b002a0a040fe831709da162414786210a92038c1688255078e05442ef851726c64e4485387270e8a234446b88cf25422ec445c8849162a2a2c10090ff081e03ac74a89c913ea21444ef40eba7ca00dc0758483130227244fa89df008e335420283ab2231120e744807323f225f43c3440f955226ba18bc01503fa0074919424b82ce1a248c6416780361a0401680190d120f2c330909504960c5c336893702ce162c2a581510c42120c3ba85e2862f006c3668c0f0029092e1258b8881af006c34483cb212a518406b880b030b1edc00a40d78d120f2ca30801b003a463432e801503fa035c271850b2465035e6b0818480371a241e58661212a006c1cf9461010e020c09980d70a9a13a484b918d1ac2483a043c44107760c5a00dc0190d120f2c330801b010647d4220909b0aea162420786cf010e24246b0861e810f19840168681078e021c5308a05144e28d42ce8972810f19bc3948ce70fea50b200dc6890796518484a81330a9200642a6865d0d021984337801b0c52521c01685890aea04cc39388cf162a212c1699391260a13043a28c990652021c0d38e2a810f3934043401b82660f2c2a4858f0b1215d4010802d1586095416983c726c64e443fa8e3c80331a241e58661212a228c00c801b02661524a3088230b12163c072862505a6483c8b880b70b9e0d340b148a38d120f2c451808323ea110484d882301ca18946f68b8891470b4422547b7a46a2e22225c661089511be23789f28cc31edc84a866f0e8a04d43378661031e345c70f802116fa2d22330c3290cde0c9c3308d170a991ede84a8135167217822f3c4c1025d178616a87b688470edc211407f80421b3403f42cd8b6209e635a92d482f74a44947401791ae233c00b8ab51516212ca7f8c6501ea1c7c7d9817b1c161eba0bfc27916ce09e40bf8a3f059a14a413c8a51173e27bc51f8b11005a487c52f89a112d224ac3bc81870e7e07bc18189d88b2f17842f3859701c50e0606e856b09c905fe29484e30aa22e7c1c04103860214a40298ced114605fc1cc82d302050e661cc8ce0830f061c17a42d78d6a297a13cc27913de23f416b86b50ef12e7e5338a3e84f309e451282d70d6a1de451f852916231ad452f89a112d224ac835853d817e1e3213cc4cd05b60b5c35a8a5f0ef228fc29782791622510216bc2d707d72bf49a386251e6a14a443083eb1d420a1216bc6b505ad0e66180851d238a0e642ec8cec85af0b5c312879285af147452f88cd28820b5416b927509fe14142ba80e90a792e663eb8fce89fb09e444993c907da13f25c8c8b10f1a15447bd4b83803a0fb438345ab8c620f9c2d58bc496e3063c7c64b6b8a3a3c825b3c0e5147d2b7652f85b115b92d7e072873d005a1cec36e8be08d7f149435f4b598c8a1cf25a2d177207d2cde287858c813b296c04e8a5e96531de47694b258d86187a591c36113e52c4e2948b118606444a587c3030a5e444a0adc15b17892bee295912c95e3186410f871a95df0394576c0c70c662bae3bc8c9495d32b2c53d89fc950f0b44543453d8a7a297a572c3ed0c2d027650c809d14a92b7651992d501e214f20eac767178e0754567c37700412b3679a89b895931a6c62e4ac78c06271c4f98f491c692af61b08c5b03de274220bc3610576) (ReplayFast.packedGroup 6 0x82610484c109da277c047890b130225242af855d13f600b450382e10bca3f3c5cc81e50362203440b886f0c323a446228691072a04843a98e9f06791b662c08b748cc70f9c9fe420993f600b450389df011e242c4c0894905c2061c5cc92af03ca071c4d886190d221d4c88d89c9060629a2047c08f0411048e26a80bf06024a9c091819301d244142e041618c7a2f42047c16113fe198c50186d9011e1c142928905078218f48da84348e0b27f44e481ef13ea040c49889b10aa2011c3dd819f197227e43fc90f51b49023e3318a0302c2272436c89ff03de14840f889f5020626c402387bb197227e43f88adb0dbe4bfc0478a008db327fc0b089c90cc6280c4ef81af2942281a331c161139227fc31b86630eda48f46c98ed313ea14a439889f88cc705844e486d913be1d843b989fd05c2281c31b89ff03de1cd42928905078246d464484290e0a28041e38663172d1cd60b089c90db2277c3b0877313fa0b8450389ff03de27d408189b10e0a011c0cf850f0cc64db439a80e918be0bea3b0c63713fe05844e48ed315e627e44fa81030e631eec4d846d993fe05844e481ef0bcb281c485898112920b840c341618c7e17944fc850f02c2280c6c9822b140d05860b082ff13be464c18189b113fe06bc50382e10d362b543a945e582c20bfc4ef83030bc915be2fa856e8bcb26c44858981129206442b741618c7e375c5aa89f902c21db43b98a070db227f20b0c63f16aa27e46eb890513ea27fc4858981140605844fe876f0bca281c4d8869b16da12244744161920a06bc2768a0302c227fa36cc5e50db11bb65da8fa28db317d44d8466d8af223a45a2422b8a1e377c2c68645166a08aa331c8a1156a207447582fb0cbb3b645ae4609ab1e2f6a0b0c5b102c117ce294873c8bcb27ec181890b1302252401680e50bb6281c29489df0e3a14f435445db94ce03922e3c0e30116121484645a188fe0a243d5459d8a322e1c0278f1d19b618c41f3807d0b9a37f22ccc55d279a44aa2cbc223007a30cc8ac91010ea5161e2bf914b0b7915be0d78a068a0342543774499810613a2241c52308b313947b280d487fb168426a43f981ea171a18cc74d06310ad600e82b487ef00b4a8843d98bea290a1e7c01d0bc90a8e00e83ce853b0a7415143799a2a178206cc6cb0cc9020e06c808281ab0354041413b8276020a05ec0bd010502de05b8082817702ec04140a38146020a1b9c1930bbd0d2e06e856f17e90c7e337808704c2043c18f825d28f50c7e64d8742824f021c130866f02bd043e06b863f04c2021c84a86870d02049c18f8ea90a1e02cc1dd84bb021e2ca42b790970aee481c2ca8fa2821f42d4087431f81ae480c13080870d124254337831f05a60b5449f431f81ae049c1308087212a04fc340866f147e28e4515891b1322279c51d8959141a0aac4dc8341033e122468d8b95105a22342ac835f0726444458041a3a4f227ea0c1c8bb08dd057e53c89e6824f18fc88a411f82fe270202fc08700be290a07ec0871485035e02f866f0d02098453c80d3958e27aa00fc01f1486019e0698abd1475007e49589691342297c0bf89ef1382487c9578a248027004c800801e80bf019c02f8261010e19bc64d8cf080cf333c04390950d0e019c287894309760eec05d9185021e07148c880fd0cd9019e84a808704c2019c06b852901ba014c337815f023e049c9548731115e0d348df816282bf425404380d70a52037491140d7945629f450689d11476423c4dc406780be098404390950d0219bc57980d700a6019c3b387650aea1a44368865d11ba0fdc1fc81831d16047c8848a2b0bc2068c53e815e8347278485589f482bf28ec1e8904f0a0222d463d921c823f0374294811e80cf0984337947b04c21a042ed86d10ec6122c18f866c80bf098484a86870d021dbc02f915b0ade14845798305034e165a02fc25d04961dbc04390950d0e1a040b7805f034e14bc79a805300ce165c2c988c90b321d840af82a10cda047c1ec844280bf098412e824b0ede021c84a86870d0219bc886851500be172c0d187630da60de2169c56f1045017e3a685570ede05bc29580e3194e017c86d8a3b136227243dd89f884c3021c167866f21b627ea12ec76f04960ddc1ba826084971dbc3b387650da623220a8c5df0e66178a06bc50f1da617cc4a140d38d3628ea043c689005a19840a8844b010e034c075825c81a71a24330844b010e03ac1698625043a00b434081510ef20fac39b85351a9e035a043c0d3010e00b4225868102a21984344866f01d60b4c168808306e615d4125834b0e4a294c52e8a611496289c50b855517850d2e1db86d88497233c58a87430cc603e607c8a4c81a7021c0aa844b005a1a040a886610d12425433780d301d6092c0ec85fd07521ca446888cf16422c54966874328924ae2125c44b05a60544330802d0d121a04041844106e625ac4b38e5281a700b452980d314ba29845258a351c760f0436d8a16810f19843379487005a1a04330946b089605443308689212a19bc12589fd18d227dc0438e3b078208746b093850696483a125c66f0d02054433087290e8615444678a8b162a112c344909506d63a2453d90ff1d2a2e1417a85751c1600dc0f291f5049638ec10e8d6107823a42125d4bd07fa247c4ca824b143d0ff663489131312)) (q (ReplayFast.packedGroup 6 0x189436091231d1e086499385fc81c7308407149098a2a00b4515802d147614ac0168a0d07a214543a685210aae14bc016892d10ea207438880810a5e00b449f471192121d3428a85210aae14ac297802d0e22227c3ed8a2b147628341e8892d855613da390d0ef14651c46025837706ea00843b788c90ec61b1c243825d12120d4c295852f0a4214543888a3314a228944e08a150f762fac4ec90bb26051c4629589090a2a012c1ba876f11921d8c12e8691005a1c443908a0a8e2314ac48485150096097401685210a5e1d342ab83530e2224b4527898b10ea2074985492d9c8e28ea390ca3b14562cb451e404b8a2a14ac297876f04961d2c3908909125a1d9c2ba802d009628fc1558a3d232e283244cc6e5010200b48c9893111325072498ce05144522661aa8a9d1371097e1428899011a02240fe920f04be0e8475c48999d460a12390c72112611c4629587108e431c843a5824b0e9a145429085570a5614bc016896b1316414c44c8e471419262e5098d2b137d25ae4369053147924c6498804a92b70c2c49d91f292631dbc4984721805a28fc125802d147a256c01687211475256e3b78b568e431d2c28a85210a5e1c824a4c9b901962872390c5e90e9a155c0168721103a020449fcc6d137124b63b782f1125924c6918892d91921d9a3a5c5150e9524263b781d51ebe232247cc6c711872b3c3b342bda2960af2219c3650865228e007906090ab00b451e48398b4a20e2428c6791bc2458c7c9898a9017031c18244bd827612f23dbc529177112163b681d5090a22923cbc7711b5a23243b142bd857a0e42030c6c300c2187a2cdc59f0b3600823b0c361030d1cc6105808081f7141427f80fb0a8500fe1f683ef007d030e2c180c28d5f1a743738c87203d122e5ec86af22410bb6314815484131abc586408f869222143a34081811e189404041af891624b2040c2ed0e6208240d78957140e0b844d8808113ee023c485898112924abc4ef870585fe2e0c4924209835e02044fb82ed13f24e6497487311406082450382e11dbe1c12176c2ed13be2184180873d0a5e1cc40d787788e6b360c44547318412023c344c0c725c915ce290912c89d73554101888e810302044ef82ed841222c2040c08f010208a658980eb922a040a040c08f0102031c501852104520bfc4e486252642281c170856f0cde03ac3448cfd140103ae1148081011e031c312856f05da17f41e1868f01d627ea176c52105da07842fb856d09d515be2fd86ef03c20764169439786be06541c8408184520bfc8da808f0102031c5014081936227f40cf89c90412023c37282bb0ade27e404089f5008e355444688950f962f5c3ca8113171e32e2114c08f123227d40638a030ae627f425289b1041208a44e486332372143c4fc81af140e45f42bc888d111221bc58a8e6119060f1c62c42298ae626c40d7808f123227d40638a03140e27f4252808f0c06242c4a482e10bea3e241148397105915ce047853d8a420ac2104c53d041227dc4858981129215cc3b78a070e62277c3c680bf0d5227ea398c53d011e08244fb85210aa21cc48e284b48e6308244fb853d0a4207c429e8573011e08244fb8521237227248968a0305761dbc17085b1121626044fa810313624e6402389fb20d6418405f83a902221f343e58849105a3bec87391fb09423e822b9c08f041227dc29e852115f914f610489f7011e15cc50180c713f600b429e850f0e6114f62b98a0313f600b4503820913ee023c06389df0aa2242c4c089490a7a1392398c9f9140e277c4858981129214a40c889b08c9f14a47be457393fa06bc503855b0ab215ca2bfc5251cf515ce3a686e5041227dc047857313ea18c4292931e8ae727f410489f7011e129411487310ae62c4c294857f043a023c1fd922d094a27246c7866f0d461a444858981129229c43c18625056235042fd8257060206ec0f1457f87f6023c10489f70ae62c4c4e482bb112a1e542bf45738e6208244fb89fd0e9a1b9404789b10ae618cc594864e8ae712941fd890b130225244e4922d1b1e011c3518735112a213410e84070ae60eca39ac2bb0f2a1d046284731841227dc11489fd094a15444858981129222dc45e88bf108e22443ca821d16021cc44d8819f0b7e15d42bc89f923663e8c1d48f428e630fec2bfc08f041227dc589874d05c2040c5f389de84530fec4fe86a1045248b445a86a10afa1e5a114c9fd0afa12943a686e5011e18cc5898b29136227e40cf8993045108262aa8208843b15fc7dc4209899a023c4fe8209018e280c10e8631122a14ac99082e1140e27ec33189f925d24e6438288e9102e21bc17a8e1d09ed1c1648589811292371c8e690e914e235ac015421d93ea023c4fe8209018e280c26687050a2a46e44e4862511fa256c3f789b1140e2b44170820303c223ac4fd821d0f322802382c08f13fa08240638705237218cc297895e8e0b27d44fc84cd011e27f410480c71406272415d862511fa24ec4d880470e0a1cc45d98213038e07945688e250bf91cc604789c90c4a23f44d880470ff22be420283c70e0d1c16047820913fa031c50189c90c4a23f44d882030f9a011c2688c6e8407011c5b082031d4e2eca2f2c4d711f20442104c08f0c4a277c4fe890b1302252410489f90a2a256c50389fb175603a41708d6b1f9d) (ReplayFast.packedGroup 6 0x28f46f88081299e213c8558bb11056176232ec6950cba1fb434a84110616291c32e8d030add19a65d38cb88cbb104434a830b099a197433486b516ee1a4a35ac13f068a1d1433786ee8d2726744938fa08cd319ec3a282cf1b7519762a886950616291c32e85b8832b0d940ca92728cbb4184a8486a88bb31ba433d867d02e641cc0ca892086171d3434185b10d2a4b243a684110ef20c2c4eb873706c217d47c48a3110623c7405e88911d56354a185c74d0b621de434a92c908220c2c7a38be305c63b4c2fa8a308b7328fc34a8a3c8823189420845958bea2b2a29ecdf102a1104696484110b2200b429e4591a28a295229eca3b0a231a4c51e4411a5920b5a19dc85514b50c5e28a8dfd0a0a1654ab2426d8c4a17e210bc837143102f628a850f0a3214742888c9b1be2020405880f90aa218cc1b58aef017a0a8c6008eb5042e1a4453d88e911de20343ca93590aaa08f210bc26d130e18cc60080210b363e14572899f2806085c2a587170d161042136c63304da1ae4600859b0676008205ecc9b15de52f405e8c9b1be2020499c8671062e334a05ecc9b1be202c42a8826d0b361524a9d928d0179144664d8df1010202c41058fa7150d113635c8666888f0d1c81b82dc887337c42238439102e37c40168a5f0682047c5248511243e2b7456a865c888f14845884439805a297c4d0892b12d2487c7e744158d6a02044d0892b12d2047c52f835b1dca3f3c20c8a25102e1444a428107146614ec61b43ef89ce0f161dd892484bb097417742d981a200146ed425d8dfe2492116c623183617820d4c9c7016627c40d489eb0e52233c5458c7113be279c01689f304ba39547b18691045909ce46488c2835302cc4f889e703522cfc4d7802d23ee27ca0d4c9e5016627c44e389e7005a27cc12e8691164626bc0d4827313c23d0428989ef24ae27a2139c69112fa241c4a280470e5a235c46788db16c22124545879521a6382c87d8c4f03ca18841e383ed080e10142f08477089a277c53882d9033506a64f389e5016627c44e3802d13e609743488b23135e06a47e989e08353279c4f281a90dca00b44f9897d128a011c39688cf11b22c545d1827313da1ab435587550aea4bb42818fd90f0d09ce5458b15005a27cc301897d128a193470590fb0d6506a64f7925713d22a345d540b3860a271c059827313ca25dc4f98b2303521a444f383c51e8e0fbc0408df110fe17821f7c9f3041614547718b46878b0c148268a810a1e0c7e10582eb9be20202139c9af04e6278c4bb89af13e617d429e89e884e709cc4f080f1008e1334260897713e62c8c4f38df1010231ac40c881b102e2d843ed88e909ee1d4c1e386910c42185c0f2862b197227ba139c63112321cf44f185190a5627944f4897b199102ce05980e513cd02ce4e3830513d607bc4d7890513c2011c3dd89e50a1e02cc5aa84bb0c6e03a44f78cb929fe1fc212ec74d04972c8c58c41a9860a26bc3a68b23138e092c0d489ef0ea623bc3ca8f8913d21454158424b8e9a2c8c4e3844713d506a618289af0e9a2c8c540904d13d2143c0cf875313c6082c2aa80811be216e20b7c1dd0461054686d808082332d9404040e38a2a007c599830101c6471406f85d9254d038e00f851516660c040bf804b1e4223f4ac0805301ca0b3c040907b01a6049c0d480e303b20784a89806b08720464348869b0cd227541988239122104665b688ef0f2a48144e840e382fe007c28a8f2111fa039402580d3024e17fc492936914da0e84a0d8dfd0b221b82069cc632592274451d82bb147a50dc44b8d6c803f05fc28a8f2101a61cdc00f879f0fde0fbc0718151023215442e2856d0a06544c49c866f05aa35fc04041198096145439e87ef0f3e0fbc7908da50232037406a85950e16008449c81fd0cde0b546a080810d2229e44e3841513e5054606985151e42007c3f783c5037e2b4208cc5150a0604640a8401f8a2a012c0b7801f0b123a742b180e4803f22bc00f40d38a2a3c84069817e847f09cc19340d38496012c31280d30a2a08fc45885511eca1782125c04b0c4a039400f423f810241ec0398331293906a65fc850282df020483d807301a5012e3b7804b225e4c8439d863d035205bc5a18119047d05be3b781a9009644bc0bf9571264218f431f8afd005a092c0b78a3b2502278444c89c682df05bc42a424b82de0bac518416f8ede012c990863d15fa44bc12e824b063e05bc933874a85d71dbc0d4957113ca012c897928102fd08fe2c984ff047e485a0d4c04b264218f43b78afd225e06a412e824b063e4bf493388c9156506a602593210c7a1dbc57e912f05d6164c3908711229e06a2390c04b0ede4852175c76f00962bf40168a3b00964c8431f802d13a2012c990863f0ede2bf48978721146228cc8a382bb286e0bac45b472180964c8431e802d141a1da442a804b264218fc31e876f15fa44bc01689090102084453e8691163a226444f87db0e4124261e88769156d22667bb8e468ed31dbc0258afd005a2a5451d469f8d3e3fba3a5c8c90042022c55647118ed24bf455942118eca1d8c1ba88c8809724243a580c72ac21c44025852b0a4214543b790710c4a256c97e8f8d16e2038c9938181042205423a5c9092ac21c4402585150a4214ac297876f005a41c497e8305125a1d2c44c8a3e925b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178483d41138dca0274089801508b6290c6f88bdb00ee249222dc3ad0e1607841f785ff0776020a00ac6e5013a017c00a8a42822727cc1a08bd313ba0aec372809d0226116c5218df10d5237c42b190a901a9116e4f9834108b611be5ed8a4288b7071c170923e82270bcc4f9834113ba128c50c89c5022617fc0e388c50fe62ec416e4113938a044c11d835787761782089c3a913e60d04251811314524da484488b1146e116c52141138dca0274089846e85e713dc29082f2867728dc1ab833a89ef144428a84f68a23128c50c8511138a277451b855726a603c4312907104060c144388c4b12b50cee51b83d103de312443a881d0675144629784f795fa1272251c63d22d213dc3b984a3013913de295851113e607c427b866f21b6105a27bd57d138a18c42fd81d90e0e0f1c1f38a370aae03c427b8875103a31b422e45118c620d044ee8afb14be0aec288808105c2436c686923e8a232bec04e8631117608ea251c05f0c7a2f4424e44438cce19ac246844289330d6c53d807311de271c3ca8e98883b1dcc8b94415a09222c20afc09d02fe105426680bb2a6a034c48a85110ce214f40af40d381ca034a20ac415083a027405d8531093207c44828303094614461b089ed0eae275a251c905060614c40bf928103e2027493f8e54893305fc511867121b6020453c957d131d10761748a1e882b16c41748a1d0a620f5407244118a560a0a04eca5b14be027494089f285e71cdc089c6dd1485027652d8a5f0ce2044c514809d0a4202ec5b189dd195222fc3ca84a2813b044c5148a4d05e62714174809d0766286452f89dd094a011c05d8a5b0ce231ec45b8847080e0f1c20483a9199628a420886250829104605d8a1914b6297c3388c7b116e332c2088415883a2952208cc8d0bfa09b413d8e8b03b2502424c43b38c7e2baa04ec11314520bcc1748a19138a296c52f8671149a26a449980bb13e64d7c87e8e0f0e861544521855900ba20f41d989dd0c7e2ca451b809d191a2bdc30684e8876712940238c7b27b60eca179ca5f14b619c417983011e510bce0898a290a520ac45af8a4285d31de457941a3875209b2089c4cd034502ee07681130096068c076811300961a4420882e9082a02ec52d928113e6148458f89dd05e620b4251d205082f0b3c04042f38096148439e8301138a205c19d81e50c31068e11d937e822702ec076875902261054076841103460bcc20b87790afe325486444178346105c17f82e9005a16520afc67102bd105e20a8113005a0ba448c8c9b0d05068e076841705d2044c05d84150d2214440d18a470ce2436c0408f750ba20b540ff41a3882a044c32e891505d210440d186930cde19c47f484a314451a4e0d18511005a26aa0d1c1130346105232ec113082a068c32e4683805a1ecc51e465d8a2200b417480bb01da28e40168c9b0aae1a4432e857508fe1dac37c891b12b228f44dc82ab143a0d4c34c8d6b0d25197665b89b88ba3023404483f31c81144608980bb082a03b420887790afe1cdc298823b0cb1068e292927e822702ec089802d14560ba420a8113005a068c2e8851083470ba4089802d147228f44dc81a32502176616789e68ba32c4c08185958616279a2c8cd9f16fe26e2288ca3d19361eca21cc047033e12945d18af91122045477d8d55017e319a089c0ed143210e44ee85110822044c4e28529263d044e17482bb159602ec0768a37033e011c07881130f9a22e49888c78887314440768415162610e44e24511817610541ea877907d614d221cc0ed262202ec51b841508221a445218e8f250632341e381e51c0215d46fd8742882f28444ee433b988e28da179c5d1159502ee20a84110d222b9405d9071056214543bc85e116aa00b464d8420817702ec28841fd8d222b949498e8e8177104405d8417082a1a44572861903fa2b5c41c81fb124a0c120fec50f01761054208869115ca4f24040861903ca00b417480e903fa50840fc89d105760d541798817105a39920fec50f082a10443488ae52792020419d82e91b4a15443388d7e8177105c19d841508221a4457282e901da10e42888ed30c3207f456b81c3017507f62e2929d212e07ec0fe80830609144620884150d222b94747861925261b5221cc7791da603e43d944178a3a1a4420a833b08222b94174867121b64f24040433b81da0cea20ac2e901da16440168a3b05d203b42c8802d0a210c2e9408a3c85d30b5c076c2e901da295c96486911a82079435a874d243e020417a90db0662205c7c842e98b721d3420884150e6e1de439e830b1e8e0ba435444158e9a03b408f850f0a421654519430b81da105421c85b881db1d3420880ed06160b8c29487370cba1de2185c695099a176420b8a3101da0c2c34182db0d6a50c2341c74d08224f047a3465d81da1a544ce892712ca4b243a6869111fa35047a381e50ec1105e34a85d913ae133407692c90e9a10443c984171e8d17660768b6b01da1a545188f210617133407686950e9a1044298852f21da2b2c99c84a50e6a45f2076c695259210441858a470bb203b44eb91b905d714ac4af40ed8d2a1d34341865d05c6267449389650d421a8c1b08693102e088c10080ed16ee2482076c0ed147a3a5417546b59be216e2349c2bb105a00ac1cb8a708bb3197417186950e9a1a0c35086a31e8e) (ReplayFast.packedGroup 6 0x3e477484e9184a28dc05f9533138905b60218a1902da03e45b28a07116208820b6c66f126a2f440aa8a428087298452f870d0cde4c440d189f308de19f4338867b0cde293439288d91122235c4248b61117212944d4893312e2071c0ef81e113ba0aec7708043041e1a4414989c503ca290c0d480f917761704357816d08fe1ada0d4c0df07f61994913843f09d24a1c99383a91ac228dc200861f07a229520d1ca610e4a23445d883411b7a11ba0afc08717b5052e1678a06828f158c1bd4115828e052c08a40fd86d2281a03bc67710a1003e5ed807701fa00b40df80b709ce1de4007873681fb143c07e816117b6563c21f807707e214a4040843b005a057c0de865900e606a40f081d9034506f60e981dd034701ac099918282bf2f6cac7843f00ee00b44b383f3037a199c370862520e218749c28219060903f6016877881a7070c0af863d002a02cc03980811be2034c09381a281a7070c0af8305009e005407e852b0562034a0e1c15f009e00540e180ed03b603946f881e301020b8453d88e911de205c3ca88a7066238141c582bb13ad076e0e1815f009e076c0f180d381a628fa0f1c63d054d076e0af8a3f002a013c0e180fd0b6203b41fd81db06c21d4c47588b913a228ac48d8a3d0b0219c415d904b0de1076e0e1801516ba28f44e888eb117203b43388ca881fb03b431e87791936017c3038e6b16ba23a4431886f01fa2a7c3d98a46838718f40c682cf02be035c31e85f903b6039402780810386199c248848716ca10ac2958c9a83b7039413894a8838702040728239147e0cc448889d082bf18f40af81c3122a035c07285fb0bf20efc1db82cf0886563c0de808d04e1070e0af863d03b60d9c0e184ad10d632941f286cd0929070e0ed815f02fe18f40e18d411d6e00540f1808105c201cc19882bf138d078e6f882d504e2447c0ff41c383b618f40e183e102fe1a442f0801501020cc424c41c38e0e070c30e41db82be18f406b80e5034717ec2fc88fb077e0edc22140fd8ea223a4476886f1122170c2de85bb09e6125c1e384270752134c2d9405f8c7a2d3a00ac05f0c7a068c04e80fd0bf617e41db83bf002a0ba407c81db13e623ec68580811be2110a0edc05f0c7a03f42fc81bb876e249207ec1a301fa02720d1c05f0c7a068c4f982430a4a0f0448283ad236a2f7c2168da7096611b20d1c05f002a10544b1418d9bde24920c1c4630849017e0d189f30306271400a8a1900be27740ed80c70c4a297c04e818d075a14020d1c9dd1432060c4e28047002a293402f81a31452155c065819f01f20ff20d1c1a3216e06ea0d1c1a3013a18dc3f88a8b094506ee0d1809d0c6e296c4ee8183138a0b6c50c8047002a293402f8a37135224cc4b884bf109a0cec52a826d050a3be41d483bb03ca06ec0e38fad03c6083412b82751b8616a4707816514f20abc47244bf8346027431b881d094727740c189c505b6017c51b8a190f7603c452a88ff05f1068e4ee8183138a0b6c50c804700be12fc33781a3109a1fec0ed8625050a17ec0f292008347060c4e28015149a286402f8a3713ba128c52f84a512de068c77d44a393ba28640c189c5008e017c2518a36897f277450c8183138a011c00a805f146e12fc57c84f70947128c91c8c8889ef293452f84a5148625bc77d80870347068c52a44bf85b6286400a8a4d117a12fc52f8a4318f6021c3488f3717b512fe4ee8183138a0b6c02f8a190d02234c47d86670d72076a251c3c707a21f1452a445b88721fe20edc33b14a9060e00a845b020627cc0ed933d0a5218dc1a0818309462f7c1c08a42894717ec2fc83bb07861d1c2a88a4325360e0409d81d783ae01aa0c1c45b03b6040c4f989dd00be14a451b8a1903061a044698a55038e23ec0f783d1094622ca0edc01508b6040c4ee805f149a286451b89a91266297c04e84a5097e29540f783d101ae13dc2ff8bdb075239ac0ed840089ef277415d81c711f6083c3338bd70d2222dc77044bf813a116c08185290305128e333889d101d116e02f801504861274179c77907d5090e00a82f2842f037c1f7405f80a6017c10b8a290732005499e824300be147431284fd1485090e029805f042e28a41cc89f309da22c42a882432366369408bc1170975085e266823b002a133407c811880bf017c00a89dd042e0bce5268a292562031c24e4217938a286452f818d949a03e43758a5502271894275405f8a1e271450c89dd02260f1c10b8a5503de06344a1805f0c6e238202fc9dd008e00545268a5f013a129402f84070bfe21340e38bdc831b085c089818d0aee369210bc50f002a2bf43bc880b0561063608983c713ba143c00a818d0c6e1cf418280c714aa0b3c677418d8aa20ea450c89c5008e1014424888f042d044e28785051f46063425f40158226005452f824f8c6e2302089c01514be1dcc0898bb90939044e24e89dd0946286429789c5008e14542ab8a371452005452f862b018e27cc06582851d6e0ea407885e4802b128c17981130a4217242e9872f002a17e49b485451485044e22d89f3216e044c16a824f0dca027425184f70c4a35e413644f7893a093e372809d08b6044c0c1805f037e093a0c1c6250305093e089801d0dca02745ed85ff078613dc127844289ef1b942fd862520f5116e089801d0dca00540ec85fb0c4a)) (q (ReplayFast.packedGroup 6 0x354521801b2a1903565218015014e293400d84e5017e05c450394a30876110406a89c5033e14cc4f980e100d60bfc0b680fc81ab299c1c080d5069a385403582c503a105c6053801502e227140d1c3030e3905c600d80a709ca00540538105003616347ed814b8a9a11042f040a7829627cc0538014829704ac2948a4d099a30544e28143a4f2052a095c96313e6290c00a801b01ca37c40638633013a484449284411e560ad207cc3d101e22a2c42582f918920f24a6991392aa1029e4b18529138a133460a850f014e2864526863f068249e411a8a0706be03e445d809c81f327141ec801b24f2281c1a082db126626a40628a5501f214fc16e80bf038e13a4095929b026a2b4a07cc3d110122044545884b17463bac47940c595ee42dc13640a78a4a03e4685845c8063144c331400997be1a34927400585b600240538005041616c45d8833705be2fa44ee81c9066625c40138003034642ac3a38457029a1e24455887902e215842f78030800b03141028be9004e068c410833721561d1c13484570f121f640d48143000a06cca7440c597620cdc19a8746814f029cab980c4814f0cdc3a38bb1040a0cd485583370e8e115c5f48269004e068c41087890fb2029a0d4cbe910424bcc0d9814282e32fa401390ab066e1d1c22b8269034630cc00482db106a082c76e8f06814f050c00281b3014e0c420a1cbe9215609a419b874708ae068c0138f9682571a045ed40c597d242ac13483370e8e115c013800303462ec416f83351156078c8558821106a0dac32892f2815f1af433340a7862a0dbc09540038006133419b80090e8e42ac22b90fd03462ec416d8be9004e029c102820b066a3c1a053cbe9066e1d1c87e8e05104202ba001c0090dca43f419b8e050e8e20845f480a71452000c057c0af02864fbc0ff81b31f2a1ffa057c02721560cdc3a3845721fa38140d188210f121e9c0da87d90fd6200c41a81cd03fe02bc06240a797d2009c19b8e05034620845d8827f0fa61ff40ff80a705bd03160d9944a814f042419b87472156208426780c5106a04ac0b892f3171a06a40dc4009834620845d88337005a0024855874708ae2c0c56f82df066a09a43c487a70fb2200c51f8e0503fe029c095807506b2096c97941ff866e0c4c9f7828d04b5002600483370e8e42ac22b86e5034620845d8883516060cd422383e31155002619b87472156115c00485b103462ec456f8b0305be0cd413481e3899e3e820edc96d125e29ca004c02d004a068c5d8833721561d1c33784570aa2326c520891b1472383c0ed8671048219e451f87bd0fd230cc56f82df038e3be451d9053017e133444180a907520f0427280d1141a0414394853911ae13b442484cb001245740e641db805a28e470783370e8e326c51e81db12360cdc3a390ab08ae19bc0d1882117622b7c16f8ecb04d202a41e183bb1866110c3e9824683b700b419b87471472383c48d80251482326c26690ab08ae068c4108bb1106a2b7c16f8ecb088e06d41d483c10f4e1e8c4558a0d10061ef439384a516160b620dac26924c606d20e1c2630e7d00960e1802d0002009468580bd146e2ec419b81db0a4214a452692791389076e51480f90a5e3f9a0e1cd0b00020094521804b1472326c2878529145606f693c89b882d321ac5b8402597624c4c0008bb1066e18fc312801502d2012c16f87471396326a000c0250dca22c4410835b171a050c53c84570cde3f340d18bb1066e2c0c56f82df0f4e071c454867f1df2000426684cf01ca4d1451d400194f220841ad8fcd1162115c0d18b8d02862ec458187a715be4bcc3f581b3039a081402e887b116220841ad8b8d028629e422b80010b6215820d4c0750255009653c88b108ae20841ad8b8d02863f340d1833717624bcc16f80250f4e1fac56f81b3000607320d1c6f9034626240d489a5012e025419b835b11620e3c2a88829162a06f405f8532837b36944c68bcb132a1aa44c841a997620cdc6fb81a313120cdc37c87470aa2139427483a90e5206a446b89951092147c48141a98e52235c46c88491122240c73c850d0af226320d1cd0b0df242ac037806d00aa20845d8833706d60b7c9798b8d018a133c09588350fb220040dc4175805a25620b6c02d002a14945ac40fd8c8a299c0288c968037006c07e8169805a05540b6801481fb05a4016801b01fa05d4072809d244e021c0ee8bda82eb00b42a88043079607740d140fd805a297c2a8801500860f2c3d98d0314b62f6c49c81e107ee03f20b4c02d003629542a8816914c205d44f98cc70796489c5268a290e52235c5b08d0317522f6c4ee81c703de083c5d683831f8105a6016801502d203920bac02d05b61544191401b805a154400d81bd0645006e01680150c7e05d41e58563070e077404e801b17b505d601680150c7e06a45268175219205a6913856b02d105d60168a4d0352005431f8779013a0f54838808702ea4ac42928a28835300b400a81a915d906f60168a61035215440218623198e489c39488d11642340c5ed85f9026e07641d492cd183647cc1f38c1c835315441e581e10347340c5ed4183a2de00820b6c63f02a9040627084db07dd020e28692851dd2139c4a1804f010601ac1ef81828087010c50c816d03460f0408041a394c2293439288d9174629e44f987430aa2) (ReplayFast.packedGroup 6 0xd429091b90371074601d8095073906e665c89408197026404a8955012e024c4b089690ae6257401b803b0af2186c27c409783722514065893d12a20254049896107d6025c4b4877317c6257204bc0cb127a06e44a28039012e2574025852f12e23c843bd8940812f1b940498961019624f404a83eb0b62025a0dcc09312c2032c49e83fb007200d406388fd12d225740d489410576084c57f8e7c83530c04158862510c223f406382371a6e41d40ef82cf02364da4234903900de1de433a868e81970fec0828051012a25544a884c10126258431280cb128a031c11b89691282080c43890548197130401a8037019604443e3884b20a9043628a912c812f05d43bc409592b2024c4b08039006e00b44b88095012e168a04ac94505ca20540128081012a37c204bc62503f9024e0498955021a025c01c803b037217a44b281270352184434881c312e21a6c4b4863711a62cd438a87390e6e089414541c38eca1d8c9338838837306a49e941b3807200dc59f8c56812f025c086c96d007200dc8314097812e02660ba8970812f026404b874d1282024c4aa8039007604344b48637166a082c04081a9172e25940938f7111a623ec33583a30bc106a6450881d05c9043601c80350076043204cc097128200e401a8037013225c43b68969034732e482b87f08133025c4a08039006a00ec04c895d0ee625a4086c69b0c2222843fd8cb88133180c4ac80e514ce24f401c803706c20bec40b882d1f92105a04bc09312aa180c04b88731289025e04989550c0602540728958812b143c17288b1102a0d042a88bb11eb5024e4ac8037007600b44b8809312da02544ae85791b950256049896d006e00ec04a894d073e44f44a84095807200dc01d872511ae233c55a884b0c1e1c7c69440938c06024c07286a9017e158c04a947d128a0b945a58d5c812b039435480bf007200d401b910b1279024e016897112ba186c016897112ba15e401b803b09f101c64bd89e880df17f41d08ad080db326c02cc8b113cd015e02a8023006a2a5a02ac1a9134a070c4c880e5036601541cf898480ab26440d489a5038603940d9906107521aa405f81a3012e2634036806f00ae01c402a80591336024c04a809907a2100c42687d101e204320d9c6f90346025c4c685f51329068e0e181a9134a25d40d181c3035226944c885db12fa14a41a081b313961d1a0d9c341200a2edc6ae4097812e25e40d489a503660bfc4be830312ea0d040dc882d101a0b7c42780bf131235dc6d241b38352269404b897903a207fc28781b30e3907fe0e181a9034626920e8c1a9134a025c4bc85151c89070e37c874d012e25e40d489a50c66070c4be8c95018e1de40d489a5012e25e40e1897d018e18cc58f852f05d5070e37c81c3131a06a44d2809712f202541b09273172a20ac078800112ea260458981d083871be404b89790352269431981c3132a145458f897d03fe262429d81b883ff1be40d489a5012e25e40e189950a2a18cc58f897d0e9a02542668991175637c407482e11729070e04b89790352269431981c3163e25f40dc8341105a1d1c40685510aaa3d6c4c441c38b621be43a681a9134a025c4bc850f13122bb45f1897c82db14341d841438ee21e5c6d686c704e5027632081df180e249204bc0970352269204bc143134201b4037805700e2015402c809d1336025c04c816d116e1bcc34d86f883730d0480241a381ca26420a1c14312fa06e4416816d97ae01b4037805700e2015402c809d27be266a0a1c341200a20b44238bd7013a29e433788b102da3cbc0e381431b4d05b62a8841d1fe2039464d409d813a25f40b689a5068229e480281c3105a071c706416d813a25f404b80930132068c4d0872702da235c46d81c711722d843ca86f50de6084c802866f0d22079419585ff0c4226041d085e0834702744be81a3216e3be20d1c1a3013b0274167898103fe269406389a10176025c04a8355200e35241c841ff859e260404b809506aa2e2c1c841e387da0c5a0e8cdf11321070e337903083531ca446d879527e20d8437c41438752240a04ec09d028626940d489a10d023be40e3816c8353025c04c816d0e4e071c46b85fb117237420a1c1a9018e26840a181b9a00a0cc4167898083671d3437c41a9834602742fd80871321068e0e3897d012e02541a083930fae20b20b8c681089905b63938b091e5d050e04e8097012620b44178bd71172084c59e900681fb199c38a81ad052e0b1a04ec6250c4e261431189a1134a025c04980990e56235c45c8b6110923cbc20481c7075237442ff401b800a2cba00ac09d002a03f4208801a813b006c00a81430ee602740b689f304c236420b6c01b01fa00540b689c50a5e0a0a0b6c01b02860d0407e80150c7e1dcc43b8957146e28a411d8a0721564224521866f075209b4072414381fa050c838849c8287005400d863f1076271407e81430a2a28dc0788a2914320bfc4f9834118a9050e0e18014825717e42fd83c303a60774169806a81fb290c06ac01b0a4203f400c80d481fb005400d8563014e2f6a06ad12f0139029e0e981dd1045006e00a80a701aa006c319931e803704ac06a809d014e005431f810f0bf617e40e981dd07760f0c035881f09ca006c52140d58256005405381a3002a29344e280d5166e050c51b40d5814e))) (q (q (ReplayFast.packedGroup 6 0x2184670863701f228fa009c04b00aa004c31b8127066201b45158ed319361d1a036c01300aa049c0258a3900da06f2093c08105e223e43b1406d8096004c31b8d9310c214a403640b9993622c2031c12715f9004e05c8a3b00c6012c51c80b9002626e40cf80550ece28ec1a98a3f055604b44e890bb172a279a096cf89070e20a2009c013147a28ec2f4804b14724d1c79a89d102fe283205ccafd0172049e28e83ea817301543b381d5010241c457e862506a6012c51c8a3f137202e4515850f143a3c5438289e68173067c55386fd102e274441690bb186e279a02ac0550c4a05a45ab8013017628fc02a8afd20e218940b48575147a012c51c872312361d9442088dd14560fac0b2894f137202e485d89e714ee28746cf8591111a223c3e5886f1172314c73083cd025902e64dc89d1060a1bf420b4055947615d402581270c6e015402f88390b4a1b24aca829b184501560258a390c6e364c0098a3d0bd2246c51583f1141a0f440d789d11ba64d1c4f389b9055601547008341033e02e41eb888903e61d141ec84c903fa08ca0d7ca2b03de1eec53f89b90a52181a093c013147a28ec2f4804b147228fc05d806311c60d4c09389d1070e47444148a0d1f122b32093c063145628fc0098a3d009628e4391863f268e42ec39b89b90556279c53b91971b3e2872031c013017628fc51e85e9009628e402f8a0d23a2274431f8ed3239e2872009c2b9024e28ec0258a3900c6070c02f8c310da61aec5068839002628fc3b383cb01020d4c64d8331119606ba15cc62507de3602031ca2b009628e451d806317021d8c3b38a3f0da20df41bb8081066249e40d7ce7513724d1c4e84063824e28ec515804b147215d40d786910d7628fc1f88a0d07a21294031904f05760ae444488431d762caa1f8ca2b14722bcc79a8a1d199226e20d7c765035e19921f7c16922d90226046808907e50f8e4d98a0b24f2283a1efc4a90975003644981f903f600340108f0315ad0f662ad85bc82ff05fc05d91d087ab2a6410bc529042d0d3e1a7809687971bb456b43bf810e18221ccc3990a1e12d21dec9b716fe282a1d8ca49141e36dc4dd89d3008e19a2049c09313c90eb64dd91f714590df61f98021272e1d9a12ec0df05fa077c12e4347999a0ebc2d684b884ef0bb495a416f84ee05ba183c1f9118d06ae03281ab04ea2b4a176c1df23720bfc69b84df04b9094e07087a500d508fe31c8f728397535c4f94085817602120c5c1cb068e2cea0c0c93312461a94493415596ba0052042c08514b1049689f81250cc2051e54990a90492489a092c3bb003a051c0928139059e05540c0918282ab09ec176815483030074044922704a613a463090ca828f04e404482d5028e489c8c18f2b06ae13a489f8437088201ac129815d2195051e1ab82d50272051c167827b0c7e055668785ff04fa08fa0a3c02d028e04e40c7837d0a9209ec2a886250c7a18dc27890b1059e22c498641258272063c8c1835704f605540c78139230604941ab827b05da139c2a482cf031606040a383070a821c0426d85410a710c1e5a083ed0bc1049609c818f0a92460c16784dd09c209ec0aa8627075a0bb4029830702490eb609c85490ad63df42f042338cf219dc04b419d84664b1a0ccc19d03322bd404b43a387b228e21cfca3b185228321cec67314590e3e3818a2e867f0cfc3e4438795162a921c0c263102e0afa1bdd0e113cd0da60d9809681f328ac4e8869b03de3a4c44d405580aa03e20edc05503b506d602a81b486cf01544554035806a0154a7b407780aa01da1acc03500aa435219dc03500aa1a7a19ac055006a1682199c055006a19b20c3c03500aa061a191c055006a2e6200bc03500aa005a18bc03500aa165a18ac03500aa2e42015c05500550bae02a803507f10b9601a80550f190b6601a80550831066e01a80550335064602a803503210b4e02a8488824300d402a812084ff015413f424180aa0902096c03500aa04b2163c03518e50afe01a8055201d0ad601a80551dc90a9e01a94ec852f00d402a9468851b015401a8786851700d402a9158850b015401a84aa85070154302427380aa00d4359426380aa00d47e7425b806a0154880425780aa484a123c0551e2d090e01a91a2847700d44c1423980aa3e4a11ac0551f41089601a8e62844300d402a8e70841b00d402a8faa840b00d43c041ff806a1e120fec0350ef9074601a805514e106e601a80550f5d06ce02a80350f55068e01a80550f1501ee01a805500f505d602a878881f701543d3405d80aa0172065c0550f45026602a8782812f0154619409580aa00d43d040938bea26ba03fd41514a900ee31a807e80731c7c2774035813200d40d9896c806f18d41f3851b01f500d601b895d006a212c04a803b12a900de01a8a8b007200dc0258c5712e100d604a8955007200dc01a895d05f2205c474817517ca25c201dc037007613e42bc8098806b1fc40498961012e253404a8039006a16c4025852b12e2032c4a280c7170e06e44b440cb80aa0d844148039006e23c486988b114f22e5440d814923c6115c3ed83bd1f41025e0658097012625840e8893d1626250401c8035006e068a0e8c17512e2025c04a8955006a00ec08281d10aea15e44ac895d20c2158c35483a9080a21343fd8f9f0196025c04989610072) (ReplayFast.packedGroup 6 0x2040078fb4824715e406b8014824315d4518811386f239ac3b3876306ee1b441be40d98aea036406b8e6b002a15e431b82cd022619bc3388a310c4a0de4014411382a20b3400a85791cd637c43128a2f0d360b3400a857905d218fc5058553139e29e445e897b0872085c4db40d981b218dc089411ba89a1a141bc4113945a15d45248625148a035c7358df105d218fc50789d31132291c087837881b315d406b8e6b0c4a00a206bc02d0025032632384b3085902a60548a430026290439488cf15162c541b287550ea605dc34882fb03ca07bc7c28a3a8153004c5208729044616c452188db0f2a233c58a88d7109228ac48d80a90aea1614146888711020abc55083630fc620fc51d91fb072201740d0855d051e1d0c506845107b502a60098a410e523314521409d86863c8c3a2407d80263af202ac6a103a1014e8d983df1b49004e009872300aa0054025876d000e279c0298a0d0c7a55f404e804f0072367c1e084348073004c02a80150eda027400389e700a62834abe804f0c7a012c054873300720ea406b40399236004c02a8015009628e43b68a3f000e279c0298a0d2afa26e404e89d11936287405481130e660aec027819f0c7a4a5c26984d90efe01f40648a3b078e00e444f88a111221e5406c874682270aec0cf886916421e544458eb320e603661cb86130b820d0c11240d784f617e421680d718421a3a06bc5f9085a10a43438ff28153015400a804b1472014c5068a1d0c7a33645158d8300a6283431e8cd91456015400a804b1472001c4f3957d1372004c64d809d13a21db451f82bb033e246c415888b1d6641cc2e08ff50686184c112409d800e279c029809d1419014e00389e707f6014c10b805101524ad40098055002a1db451f80a91476012c51c800713ce014c10b89b913a2011c15d81ef08b6084a054c055002a012c51c800713ce014c10b89b907f60144009876d147e189411b89d1008e080c3e68c3507320aaa029c3fb000e279c0098055002a1db451f804b1472326c03389d100a626e437581131475014e0098055002a1db451f800713ce0fec03389d10576012c64d8a390f6628f425280a90c4a28ec06b805326d217fc0e381ef041e1fc43fc8a8b11221d1c17a83850b81014e0098055002a1db400389e707f6019c51f89d10096326c51c87b3147a02a431280d714761cbc0298a1d094a19943488ee1116e218c0f791d10e3e048a054c01300aa00543b68a3f000e279c1fd804b193628e43d98a3d143a1e4c51582610bf20ea49b48ca301b2219446f8a3a80cf18fc15182ff03be2d8c0bf805102360bbc4928d910bfa09f41dc82610d1d001e0098055002a1db451f80071456018c02a8015009602e2003c0671372004c02a801506821db451f804b1472246c3a390fd1c1e15442ac8c9b0aaa480c29489d11eca001c41692050bc20202003c1750f7e0d04406881710de357416e8c4501a2072400380a90241019e0098055002a0d043b68a3f009628e448d8105033e2f8c50e806714560aac5ca835d06be1d1c87e8a791c1e1564112866f0132058410681d1141a16fc1e6888d10de420a033c055002a012c51c801317c628743b68a3f00c7143c1a08747061629e42a8866f09c636947b283c30886071405b4055923601544e88067147e0d8403180c713ce04b688d81870ea607943488f8480c7019c51f863700c601544e88a3b035e06a43c9812c835f018c02a89d1042e04b20d4c0130e9a018c0338a3f0ee628e41b08a2b179623a44378e6b1936181c458839f2afa279a033c06700261d34372877900c6246c348869b1476189447e861913ce0794036c361030d019e009874d0dca1de402a806700c601544e888fd293e279a031c01300aa018c3b98a3f00ce01544e8801300c61dcc51f82bb13721d3448d862500da28740698a0d008e080c3e6882f11d63d141008361072e47ec5c291cd06d101b603185210562189402a89d100261dcc51f82bb06c20c1403680f98dbe1402036ca3f147a02ec85e879880c71d34009877900da03e4063806313cd03e603689b900aa274451d80f9025b279c48d812786c207bc0c340f980261d343bc8637074628ac5aa892505ce1b8a036ca39143a326c5f1812713cd015631f805500da0a8c07c89e705fe077c096805102fe031c5cd417f83be18fc17f8237173504b607c89e716c6077c0368a1d00aa283431f874d0026246c75481a90a5e28ac3038a3b14721de47358c2916a22a6c4698c6910de0d8c51e8679066503e60368a1d01f23c842978be3147103e6036891b12920b92036c05524060144031827713cd018e4dc891b03220c545154055923654d404e89e705ca02fc56089488027018c51d80551372004c00a806d147e18dc39c80f913ce0bfc4e8812d14560e8c3dd841d141904b60368a3f0c6e004c00a805501f2279c39b80bd024f2d9420b40f99372246c0c882e514563b4c4a4406d802600540318a3b00aa26e41b0869b0ea623a440b8aa513a242ec6f589e680c701544dc8013002a18948388afd00c628ac2fa8a3922e214845068a1d0c0e0dec06382ff12b628fc4e883c704063612031cafd0a2a28e43128ed3143a017c506907100aa26e464d8be313ce031c17f8a3f09d6274202ac05500c628ea02acf35268e2744009801506c2246c0f7818713ce)) (q (ReplayFast.packedGroup 6 0x6b60258121025a480c1278341002a06bc4e0921f035906be025801506820484127812d24064a041b089bf035b2b5496d4025804a41b2096c121049e012c00a8073010203b600980b386ae4182033cf7f05c9001e0038012806332941594003825a02cc0188003009600542668067035a23f4312893b0e0e0f1c07689c1243e06bc51f92f1146637c40038c490102295c43792ea835f04b400180b311fa00c431284cd12761c1c03781e1035d03b60598031035a1894266812d00ce24ec383806f03c2000c47e80ed035f004c28a8625000e2eac2c4895281db00c40d6862501661334096806712761c1c03781c7000623f402580150b6203b450589b7139e2ecc10182bb008e1fe441788eb15f20e5c5b68b5d239a1f3c14640ed8006012c01880b3035a23f4266812d002a13040098df1000e020417080ed14f623a443188170f6248645b7930b04fe17c42f780f303f904b605984cd010d03663338e070e3102ce00980030062133407280d91be20204312804b002a04b459a80e300e602ca096c62504bd036600184cd1be2020407286250062012c00a80d90ee61d7459a8e81025a1a440d7412d8c4a4a0c747821900dd03662668df10006464c0408031000e012c00a80bb0baa0094a0e4031899a000c02580150a56240489780d32a6a036400980e51be200c4040812d035f2db447488e7102e00944f28c6d135d04b634880ed2506112c10c8bda81b32e1c06940d78a56012c5c38b9d01a5000e06b800280c336b455188391185017e06380d88007133400180131be203942aa8689099a017c0018013000e37c46484007800e039202fc4cd0242133402f80d300be1334063820b02ee020202fc003002a1334a9a805f00c202c600980b101ca031c049406197c6000a02fd535002a000c2aa877900be301445880928007133448f800300c204b44f480d7002a034ca9a81ae825b035c0018061099a0ecc0694061899a01844f48087818e0482030c0030c86018428c8d93002a0d8448f82db05ca061c55d95350b564872030c1ad00261334062802d1be200540638081038627a2003cdf1010e0efc9b4826c8007247c266800713d2000c4dd80d7002a004c6f881bc8007035c00a81c50a3a001c4f4891f06c2390c0c38283148a001c0018a4913d2247c0e08061002a071446689d306c204b20e2c00713d2133406280131be202040e1c0251cd901863b6806107d507060038003149213340e080610a6a2f520e0c4cd02ee00544f489bb123e06f615a8080800f283c26681ad018e03643128a4913a6004c0168df1002a1de4040886112b626ec03781c711a9000e4f486e5123e13340d68007005a37c400a8779010241c4001882b1fee274c18181af95760b920d6c4cd024106a623384610b8d05fe312820282230bdc409811082ef37c4009415b82b606820b0c6a303d6316a0adc07b0fc10546253805d10b104860728012806300c407240b18c7a056c058411b853e0702030c76d0c561b045dc811b158a2a8c2d384fb00c1046e3b68b5682270b5431288ac818b031400940d983be18cc58f82370bfa0bb420f8066818b03640168779002a031404081130236031c0388025102a239c8698a7b03ca1a44941411b81b200b43bc81130c8a0314040801501ca47bc08d8071004a205441583ad02464c5208dc11301b200b43bc864501ca47bc86b4113818a0204016801501b21de40a8820b018e4b5c638881510420d6c2ba84ae818b03640168779002a37c408992d70c56031c0628070822700b400a836101b21de46f881130242458c31b82cf00e205fc88d85f306060542089c57505aa201c1678551116201c206cc575022605840908b811cd60364040811b1be103660b08121022615d45c08e6b002a0c341ad80d90d22217c26188e681b3044c2ba816102422e0400a835b1cd6036439181a902a236d4038802502ee205441588e701ca4b5c74a8db721fe2e144bf850703ea06e41d682e50f86048c8f28abe8353044c2ba816102422e04198801501b205dc96b88f5055a2b820bbc30d1a6606b449b934308990586009816102a2044c016801506c205dc03880c726324b5a0bbc02d002a0d840b081510226036416d911b02ee458c96b87390f6e0c120bbc02d063d0586009802d002a0584040835b022636d406c817701622bf4838934702fe14d43a98691050e104c5784177802600b400a816101020d6c0898db501b22f044bf873902fe1d4c8b1869125ae265c1438e8715e10586009802d002a044c6da864d01b215d46f88125178225fc1b08161011a05dc0bf916325ae2bdc0bd82d514ea12f20bfc36111d2205c1d6812312f637ac4db4177891a15142a892270ad2340c3fb416186c2014432680210586308c34886c3160a1d4c5b9823111d220240e38817116625ec1d6415193a6048c4e7411382c2044c0a8400f810e003a0b0c11301b215d4009816102420b5468b880682c3004c01680151be21cdc29294df25aa058439b81231ef21a541b092810ea625ec4768c950872273a0b0c013005a4b5494082cf13d1048652381231461044e06c85750cde04845248671148e1ce439b85fb0bf2044c0b0802d001e563c058936901a6103449441618aea05da090c66f01b215d41668671024628c409085fb0bf205840bbce6b0ec6563c368827082c3) (ReplayFast.packedGroup 6 0x13342d8891b04461d4c5ae8b8500460d0c02484ed1b8e16640568027052644c2024c013148202342668a3f0e52233c58a88db0f2a005c1b0822300460d0c5c28b5d0e9a16c448d80a900b2025c04c87b5100a161403a82bc80470e343a2838b0e8e478c0da8242802f004c520808d0e52233c54588d11042246c5218223028228340678497002e28ac030805913f60cc41aa8c6b1f9a0c4c022809701562bd200bc7710026290404687290046246c00b8d511475005e26088cf1096235c42488d107a22a4400b85ed1892100420380f307560124102879a819f290c3b8801314821ca446d87950046033a0a0ca430ee2004c520872911b61e5401184b7019f033c1988b6506aa0e342a89178811b16c40098a41123605044f38341167622c43a2808d1f3505060c78a3f0282290c10a81a0831f004c52087270282290c06785b112360cc45b28355031d065e5c982628283050403e836112362e4c13185d8831f236c0c78795231d05060098a4106c216c448d89fb02820cc439388d1031e20847e641438662050c4fd418f8fba386c11a4143868217620a0cb6513f503be32081ac815b004c5208a2b12360fa411182128047008c0c7408d829a115c13482348047004c0118a41119202340cb8729015a033e0a189fa815b236c3ca88cf15162344410835501dd008e48d8013148215d41018a2b147e008c506872d119e235c55a80cf1476212c5458197015a26e411d8bf71cc1033e425901907a2413c27c869d05d502b62ba8197040628fc0a08a431192008c05685230026290448d825713f6084416a85c508b102b65068a2b0026290439688cf1096406446b8b6111a22c84140891b143a181c83287f519620e7c1e383cd01ea03cc12a81b90c4227443de81ff03ca0aec65c820f07fe072406740238282290c0cb808d0046147c7b685c50ec9008e0a080131482246c51f8a43032e01f412389fb119e212c4688b21040628ac2ba8a1d0c0e41943fa8cb113720f1c074852d042217342e7826113a2008c26a80bf059e02b2130c52d009a190421542078e2a173438b40ef866236dc732831103ca03ba101c593031f290c0a0c57506c2080a046c1970aea004c5208353031e081c04682a5054209841378a430b5e2c1c66f81410b7228ec937845e84df098451f820706ea08544fd4261832e081c130875f0b2628ac1ba89fb054a0a6c7c28e29147628f42f4826f141a0f4455b89d10c762b82137c4b70c721c6a130c57514860d4c101c0130405081e0c788c906fd065e34885b10026290448d82611486164c4648a2b0d921b5c3698a3f147628f43388a85032e1c9a0c3c341040e061a130c6910aea2c5c03e417982f20a44146425f8caa195c2f7844908f20d3c218423b85560be211bd05d046306cc13f406194861dc4030422586be074210dc2fd0c8211c210cc30d00fa27ec00288d080b3157402c855d16ca068210ac02d0026290448d8256819f135ca1380ce84271ca4467812f0b320da2106c3e70a110806100862717a207f410990950cde127c10642138402178410942039d7e1d52100c627078207f410185fd07c2080410d8caa842707f41e08d37093e189c5e885410406502457387e68407189c5e881fd17be127c337820307c2083640f8d170fcd080e0fe8627078217f45e8828719561bec71141fd8c4e06340fe4201a52a0f043138bd107ea09bc240846483fb189c1e085fd037e3ae20fac073138d07b635c8716839f0d5c55841c58c8a47ba0dac91b143a157404c419383261d12022c8db0f2a233c545835f008a0e320c9c0131482246c3a081931676279c12b81a1859e27ea0c9ca1d0abe246c2ae867d01961fa40098a410046073c0da91fd099e29ba0b5c6e90676042e1c5816b0725009e46d8795119e2c54145809701321d4c19a87df1a79008e0e282bb0e4e236c3ca81fd11ae22e40138b610046233c4258fa9193615440fa900b1b1232a404b8099092e1d043ef88570726064c0b581a104022ebc0858a4303da11cc24d8fff141a28ac2c985130bbd07b60f681b28403215c11d847503db0a4478084a682170aec39388db0f2a235c45c81fd03ea32a43a0839302d6009c5b08023201602643ef8fa90342064ca1b8a3d012e3624467884b175e290c0f68607143613cc27a8473021606cc1488cb883db125c1a98c9b0aa2164c2ef8de90a2628ec504849b008e07b40d941fd868a51d20fac72711ae22e401382bb16c2008c1af81f4804f19ec3ad40238046009c10a41f5852a0d4c0fa81b316ee025a0faca1d193611fc34e86a108fa1a5c51d8a430fea28f46f48593145507167d4872711ae22e446d879505760e2c3a08ca91b1e11dc227839121ce3ce44678a8b123610bc04c87df008a1c9c46b8b61057606840e282931e01071637384770e8a06cc1a18096838743ec1ac40a591a22ec416f88db0f2a233c545833d05ee365406580a51ead07061b08b070b6a2d720dec6390782147c25b81af085a077402741af8a3e05562b68f6c825b236444888cf162a161a07fc10f00062a3c07f812d018a35dc029412d80062a3c0aa88e9101a22c42a884e5017e357207fc10f01fe031409680811aee138c1da85e081ff043c00a86490e6e1de411580ff0bc106b60ee8f7280671564019412d83860052087c121025a06b431f810f0255)))) (q (q (q (ReplayFast.packedGroup 6 0x414005808100be079456c86190c3a1a4436586cf002a082c0108a7b270a23a41f688170739017e0008a490052274c00580811b6e012e40b921a80530094000800b01021c8c31f8003143e143c58f832d13d200145a380ad005a364c0318a48804b050c0008a2d003204140058081002a03144b9832f11d1007e0058730803300044dd8003143e009400c801f1056291407589d30006287c294800b01024814524862b1b26082a012c0011376000c50f85290606050c38e401f8002180c0058019102a091200cc0011376000c50f800b0102001410b89e8800f000c000800b0102001c50f80e51f522d92003c0010286039a000c0030032001c00089e300be0482000c00700060064489810f00022c3c4da4001801602040258015000220ac40a833106b60e3474a810705c9001e0058081009600540018019139a001c4f1810f000220ac7fb8a25003e1d744da401f800600640058081139a001c4f1804b002a00044158ff7144a1074504835b06620e2c157838d11ce21b40878913032a043450d8b8506460b640dc81c90182041c1e481fe800f0064001800b01020cc400f80d7004a289470280071445009600c8086803f000c00c89cd0032000c025800b01020cc400a801f2ae21dcc5128e7511fa288200fca1b06620d6c4898547136a205440b8821105a23a486d8b651f9a2e146e380ec8033002c040804b002a148400c85730ee6019c39b873b004a0c04170801f00a6205c47489730aea00a40094053801602048cc8e951e165112012c00b23261d1400c87730a421cdc337809a803300640098521001641ac2b19061014e057ca3b40198a42012c00a800b010201cc00c944103ea4b9c4f6801320d6158c0af8f65037e02da00cc02500160204025801506b603540298019023e2854023811f0a4228fc078906b017e0442029c2170096005400580810a4226b40299485102e23a407c89bc80a71b744e84019842e13b400580810662012c00a835b204e20b44148817162a46646368eed0c4a033c00980190add009606a80250026038c4e7808514650096290800b0102012c00a9441004a273c4e38001221d009600580810096005406a802513ca012c00a800b01024b9c02989ec810b148400580810096005436f83310e46409c73a88290a7628bc58a862514f6140404240e38a42158c7b280e30b1224947ef40ed88ae066a06ac521009600540f88201021e3952029c01f0a2a038c06a86df0e1614040ab86250202014a06ac00b0102012c00a80732326271c4f0840f13de011c15d835b071620b44148bd7162a32e453d81e50d2235047a4401f8ee62d4c5ce857301aa007a073c00b0102039c081820a81cf014c06ac55100160462033c52101cd012631f8ed2803f143c27291b3022e014a005c723001600360a180ac80170d8406a88e911de203440b879501da05dc167800b11620d0488d82f5160622cc19e81870aa22b540f982bf039a019c0248f788017002c1b0801f001a27ac7f4824f022503b6001886701da0d8406a8a7911d20b3c40b8361003e00344f5811393d22a940499203138d0356001874d001a007c00592db27362d7412780c4819f085c4df40b3a9c62e5a04dc8a30025007e0bb850f0bc200741dd8f651286033c10b92031d7218f431b801f016601a404d83d48167480c10b85510ae200b405980d4819f143c2f083bb09ce250c1678f7c816700344588e54811315ac009400d859e00340898176801b05dc17681770112050c10081770a1e18cc589800b00a202cc2b981e3001a04ac04d816f0d1d02ce0bb86331da6143c3bc899709fa2bdc4a3408982ee18cc05987370a4202240a38015018a05dca33881721a60794941815d0d8502260bb863301661cdc29080c50afe0c1c589800b191a033c0448014819f05dc39b8521001617440ea8af702d221ac1f9826d0312033a044c0510e9a2d74474881721a6079494184c51d22344c044816f28123b1c00940b3824a004c0598176824b18cc0bb8013005a04943bc8af7130e29d42f041478c561b04154876d05e22294242926505921c6c247821f0c3d002e005817681ef278c17b833f1e7a365406887c101ed002e16a81470276002a0a3c1470cde345c167800b077613a427181530c9d0576092801282971de40a1c02d0025050684580128017050c0a085e1059e052c32f832700160eec27484e302ba193a0a5c5e1028f051c00941438286052c009409b88d6026a0a5c24d049204949138021064a428a0a1c0131be617820a0c321028104ee09d80128283004c092802d06fe44740a59227298a2d22067ce1306a20c9a05cc081140902b600a8a6080b30d0445887290e8a156c2ac88cf172619e458a8263013238241b1805880fb1a0433392a500eb1994768929880470d6c121838901320964188401786b62c1c2da89728027008c0098a41002e28e448d83310e521d1403e845716c9008e03a80228153149c5a6407d86aa234446788db10422a2c3ca8c6b06220c4c1c6838b04b202ac0cc407580ea0d0410c89fb00fa23445d88a79011b19bc0e74075802e02e202cc0590afa0742030c0051cd901664678b15012a1d42024c2c70fc9009e33c9034802f050c00b40238bb227ea00bc747002e02342668192802f28fc00b836100262904046872911b61e544678a8b162a) (ReplayFast.packedGroup 6 0x3bd409041619dda27e208ec11d02c105f61ae8224814b236c3ca833f014904ee089817b1cb204ea0bdc0f10cc905a60af80ed23ba004c0638189030903dea0d8021021a031a032c0f700ca05a202ac6a300a9057e366815e82ef2c542f38dc703a1045e08b812082df41a40634169825203dc0b0c107018d057e07b866482bb03e42f5413d82760482094c0ff020201aa067d36916f101b6088810d0241017e03682cf00bd031608b80c481370e947c340818aea048202fc081003e02e41aa805f000a20ac473814300c202b41319163101a061a040c0b9027a009404d866f019e04cc77c81430662017c00785e906aa02b48b1874711d2239c2a880811042040c18981290241033e09981df00ce02e402f815d019e24920aec355001e021440b88e90286458c05641458206140a067c66f019d04f6337813300da04f431180d1124904f6036866f0266003c5d4806703de050c007805f015a01e40008ab880db017c099801f00e6003433c80610cde0d8403682e50646098c0e381b1102e3be40078833154a05140e687e90481026e04d800c819f188c1e785f8814718a436281fb0586187c38b80cf0bf1026e051809b00c600942aa813c82a718ec6d7413d8e8e0b3c039409b814600940318555013504e60028ec881a30eec2fc40a38e9a018c02f80610cde04cc33c86770092051c2a887410ab6032c04b87bd0146067c068801f027204f2068c063033e1d3402f80d1017e13a41e0803902a60b740e38ef9027b04f40074153833e20445d88891105635940ca8d9502970d8c0d940d180c20b92051c4cd00be018400c814b003e028c00785e9188223a43d894f305c9028e952874d0092133403089970c463be42fc83af077609d41a381d301460344172414b8e9a012402f825d0272019c007800100f236c20a3c147059e026a09cc201026e04e20a3c0730e8d04e677c89970c4604e209ec079106504e60f08346826b4d54519413380be19c402541318bd21a9c58640e5826203940be4131837a06bc346823e81e703cc102412b834e04042ef412581f2031a091c25502f5019603282ca8027153400941218a92004a08fc1330025047621e8012823315a400941178262004a089c1350025044609c8012821f167c009410d8b1e004a083c58b0025040e2c480128203159c00940ff8aca004a07cc563002503de21f801281e3110400940ed8876004a00ec01d07da47ca075c361070103a61b8816081cf18ec1d340e58a4e0d2a071c6270845035e31383f4810f050c04340d5979a0182069c8f700c1033e1d0890e818f151400940c58a96004a060c59b002502f62a780128177012c0318ffb007102de0248712800300047c040b180020672053c00103b5010e0008042813700049364093800204f2043c0010239021600086f68103000478440798002462a039c001063501c6000877480cf00044ed40638002292a030c001125d017e0008a5880a70004184404b80022972024c0010eed00e60008a168063000429c402d800228d2014c0010a6d00960008a26803f00044f840198002270a00ac0010c95003e0008a528017000403c8a4a800f00c430b400380021dd40d440018e4600340058081000225cc00388e88003000c00080c4800f0054003800b102e434c0f2880d003202041958355001e000c0008973063223bc00f879522c1006600c8015001602045f6800511cd007e31f83031b7a08ba00ac0070006279400080710016003c00c801f002a072c0498cd111d2480ca9a81e510de278c4138fff121a27aa00fc00712ed000e0a1801500160204170801f09da001c00c80032326278c489800505b2205441588e721fe03da00fc01f0002050c00787790091007e0a1800b0102001c000820b00020054001800b0102001c00f89e3000a0d6c41588e7047a25cc062851d221d007e0128b13002a002c115801e804b002c00380190242050c00a800f038a007c287853b01fe33e200fc007003200040058081018a0184049400f8002050c00f8007804a003c003802d2109001e0a1800f005a001c014402d805a003c6ce8120805b0b6c00c8001009600b400a8ccf016100b6016923d0071012e0a1800105d2034a014c001018a005400582e1187e014a012c00f0bb6004a007c00f003200040058081000600940148a1b018a08a40638331136e28cc1de88950f2a3acc17689ce8053189406381430002002c04087790e6e02f45b24025922a0094063859c804b000c0078001143615fc063814a801f004c01680c7001e000427682f2801f00b400a80190246002c040897311d2205c276800f001602040018546801f004c0168015001608a427680190002020417680c7001e07f405d885f11de1e544d183e3279e520200cc001004a292400580810052274c00c810500be28b4025867280bf1c8c006800b01020004196802913a60094524801900be018c0f2806714f623a4475881705ee03a4571817f141d019e3488d4080c700040148019004a2924005808100be0cb408285ab0761017e522921d1591009600080290006287c012805f199e001a02fc02900be0064082880a80bf050c0008003143e017c522802913a6006435f8a0f000e1eec516405f80520004005808100be031c164820a80bf18940008a490016020402f925f148d017e00080290032)) (q (ReplayFast.packedGroup 6 0x34c01889ea806720cc2a883728063277c0058727119e2c54545836d03a500060058031015a01cc000808700be1d12000c07301ca00e4007801f00c203e42d880b9069a0d6c00282d91056211447380bf17ce10cc53d84e505120d64000852307a202340194031801613342d88031126627cc1a087470e4e23445d8800514f2281c22b808714b619e40474031801600c439388cf162a03e45ae82d50aea120c090809b0279021e07c806d0d021af40bd85e080b703e42858103037100c600580e5099a16c437280870e4e234446788db10422c543ca8031120e277c8c992e50e8a0d6c86384570fba008c1c5403180621934468800513fe016c4fc408d8c7603e43408f7102a603441e180e7103e047c0f584e4810f002c07c80e50a16425c08180bf05c2021c0468153012a27ac7e089c6812b464c7cd408d97be0564384408781f2142c0818483037100ce340806701ca00e407c80191fc20ea427485ff1fb623ec05781208063234446b8005156a27fc4fa89f926f22cb4500400b8062018c00f81db0062018c056801f00c2002c3118095017201e419181c71dfe17f40ff8ad2806300c40528a4c806300c404390c8806300c4005862300b2021c4f9933d06822cec01980fa810f002c0188059010e1ca44678b93162a06740d4808d0069021e0058031045a065c746403180624324018804900161ca44688623010e025c0fa89e319ca279204bc8d91122233c58a8c01130e030401081650222067409085510e861d1c792866f04d622c44f1831701b227b2043d2e50192155404b40318016265c073803113e6021c1a087450e5219bc4688d31000a07fc50340318016265c0738089040203bc39488cf162a045c0be8030822f1ca44678b1511a2032400281f081df265c07380890c4603ba07dc1c715a503be60089870182045c010405982e223ec77f40338c4607fc0fe400b8066002c01992d1014a1b9401980590e52236444888cf162a234459086e50aaa31a45ad812d0e8e3c941358be313d6088c550831703660d9c3dc84551c6e134c26c819f29e1016639488d11762278c48988b114f2383c1a080590ab2310c1b34097800a27da019c03300c2007c056800f012e049c033409780c602b404a80b901de07ca04ac00506b6239c5e58096811b383c04a40338dca02340198a55149a24cc4f989dd06821c9c3a388d111ae233c2a8855b0ab22ec455a884b14f219bc07d8a370316296c94f8233038228641e88131063a06cc0f4857b058e30a20e0c3c10c723dcc27481c7017e322a0c5ca7912661b94326844706cd03ee4688a79119e2a2c46b8ab5176229544ee83410e8e15444999015143222cc0c5804503920d9c09880fa82fb01240e04033806602964f4891f038900ce046820b02fa1c9c02488cf162a07044678b1517262d740ce8035006602944f540338066233c58a88d7156a17a435291630c162c8c97c8e0f174a0a4411c4035806a27b20e0c07d0d221d442ba813b037f06fc2f0417da32607044fe416d811201aa052ce0f149e02565d280330129023602480a5011a27cc4f489e51bce1a4403e8f62811b1ca44688bb101a600141a08a79011a281a069c7291726034c01a40ef8c761a0407740a58c7602944f989eb0e4a233c58a80c906ae31047b889ec819327a44ef9193002e4b92052c04901921334372816d14aa29344998a190e4a0d0459d81d51162235c3a282690ab22ad404c80a506ce04c40be416d832e18ec39488cf162a2d742ba80ef17be044c044812081df03442f040c98c760f04286901502da2f7c0778f7300d60324113825083ff044c044801283fb1ca44688bb10bf217f45ef81c701122aac2744191805a064400c40d9a1a203620f9c05f14f1036635c916f0cca07cc76880d8812f3824030800514f60d6c4b98815105611fc7f282d91e7a088204ac095012d052e12d8e210365025670480950ea21d4c2be814a80b722c453c8457119e2c548b28dc71542074442d885d0cfe016c2b0408f811e08d20e0c1c10e8d060e0af818283eb1ca40ce810e83e71c4c7688664832f0b84394819d032d07c6a3c8b5c830f0d840c341e38d72199c31684b703c61c5c14e8e0683d7058c2e5812083270dac87f819283c712dc316871283c347340e741518e52235c45c88d11642233c26085e702a23a140e741db97c60092066c3490abe033459341d586923e743a3413b8226385409d41d389da27cc2d88b2321fe0d620e7c729119e212c58a80c3042500fe01f8144839703c409e41c58e52043e5c98034807700ec31a83e7021e150a04dc3bb1879024604d814080772a24106803b01223c0c0dfc0f1017906f604880bc8373031c090879d277906d61488f008363278c26089e481f7026407d817d03a21fac17a81eb039906be35c8f84835b32cc00c41a993d225ec5ae41a183ca3e120cec0d3120d06665b78916832b0b8c9b9416180862ba49f08195190a05820cac279282d02be08680ae8327436413940d98c5e03620bbc5130c4e0f9c3cf4151a1c60542017ca5714664bc439488d1119e2c5454590d9005d03d608184fe81e7160c07a8cb0805f05dc4959219083600bc079418f902a1a444108fc4827704ec08886bc8063044c00984e909c6037401841899812031a0c2ca5f06b6280a0bfc9c5140e31b451b40138026) (ReplayFast.packedGroup 6 0x6a43a987550056091c3488f470aea278c4ef84c705aa04942b681ca803b002c00d8001028618a44f789f30e4e233c58a91cd11b61e5448384ed16461d4c3ee8f39170a1d5434882550246351492e8165000f001c146401b8286000439388d114f219bc5d883410e8e1544069801d001601c4021801b14524c440c1815f1fce04340d280f70f523ccc2f1401d8286007406984cd0682000449980430b621d1c0ea8b770e8a19ec11a401d81a6000416b400b82860004005801d00c2007c039804b001e02b434d807901d60b9409c87530e8e133c05c8ad50aa2009400c82d509050076000801d13e6295452f89330e520d0446b88cf11b601143a38b3b03aa22e455a8a8b0f2a43f453c81f70cf6008406580991bca1fa40e881cd03de059c6c4402182e605ac0a4809880170004021802100c2007c039804b001e1a6c03c80eb05ca1d4c3a380bf099e2b542a8802500321f54000804b0d36018c039801f005a02c436d8c830e8e00e447688ef001622443ca8019226e29e2010c00100860076069800113d62c8c58d89ee8023291c3388a48801715447e340098e5a23645d188d716c200440238009022a1d1c0a4814d182d00264678b150db2011c00580090132233c58a88d716c201540e8875320b606d2004c72911b22e8c2c18008802319f415b874504ce397a005c67b09421d0c229932880133ebc5bd4007802207448228098800b160c1b787548003050c0058001000e018400f80ad000a007401f8190800b001c00f80b9000a205405680090032002c01094850059008600f80b9000a205403080210a160ad401240219f960512004c0070016000400f802102ca02e400288e7105602b431185b1020a00c4004802d004a1304066835b17ce25cc01a8a7a809b188c0b7861e8043001c01080b8806b49cc19a91ea804300043618007003e001440a80ad03420282003c0010c46002c01a803f000e0434088802100da02f407c809680430444086808b096e01b407f810102522f7c05e8021009e078c06b84448043188c16281dd03da36843004007807e188c361804d000e03e4080812917be023c04a8020800f013402886c3003a188c043802100a6023402c80070242031c08983d2811b07ec75840878c4612c408380870242265c08981ab00d501363618623096e023425b86c30c46024402780d714c601640d5806b0226050402681208123080436180930042028c04f868117be1a2c0484093a456041c08e81f9027900fe3118009007e0434088809300da02f404bc101019d024e25b852d01c6178201fc0090c461b0c01f808f0042024c080812917be025616087150bae1c5a049c6c30c46008400e8087000f024c00381408127188c5ef8299040d023e31184b1020e021c046c1ab0251021e09080c70226033a01fc6c30012188c25b852d01c600fc53181ab00b204a4035812b028201360838444807f14b425b8623016a01341f2842d004207ec05182c30bee024a00ec623007e00742f0403f8c4600fc600810302ee261c010811100da02f4080812926d22f7c7a9403f81f2142c57b84e2806b021c000800b0b621b940cb890713be00d48c9835b007e1334394874511b61f743ca92e523c6019622b8234807f0d6c4f2890713c61664394874511a2233c46d87dd16421e5401f91e306cd00ce019872c807f212c58a802713ca241c4f181b1278a030c109836b1de100d631185b109da00c44d78729119e2c5454589df06d643640e14009932e03e4291800909ca3be424180dd03ad00c628b80308067233c5459484806300fc3cf4001800200cc030801f015a003c0128031005a130407540318066007c018800b011a07ca019c0310002002c0198a55145227cc1a080350aae1ca4458874511a21544032905314b50196337806501ee1c3c0788021021a0b5409e403580162cbc08189f311621544090813b14b62ec429f84cf20a500ce0008033120e278c4f5803513ca06c439488d1119e236c5908b1510961e549e280c31542084c1a187451646478a01ac0330062002c0468f63049500ce000800b011e00cc01a8923149e288451783410b321ca43a288cf172619e42f38296806b16c437280350e4e0d0446888d7119e236c5908bb1156a2c543ca8199021229e44588aa10866115c03b8a3106ce02542f3809d020a056a01ac5b11226288c394834111a22ec453c88b1174a115c4428234806700cc3948923021d00ce005808f00620c3400080330e5213b42d88034812b26fc1b3826919a900d6468810911b61e544678b1511ae2ad43d68bb117262d741a08a79154210cc8048359051a00d43a7847908f617a45d282330166196a019c4ed0b6230ac9778a23068200cc5048727175e235c46788db156a2c543ca8209154210cc1464033820612dc289836100661d1a047c03100161a04032870f004222c42a8806c811b04ec08181be806300c4056808793e6006e00d8a068063000400585b10062007c007802501720014473882b066e018408482b506b629ec219838d170a1ac40ad4031806200040059193010e241c4f189eb13be27940d8835b0e521f743a288cf11b62c543ca836d23c6073a043c5b10036464c97489ff121627e44fb85990e52522c54d874511a2233c46d8b930abe0a5c134826517622c543ca809d19aa042c550815a8063))) (q (q (ReplayFast.packedGroup 6 0x2d7434886ad0aea01340f285b70686006a009c7450e521d0c46c8ba311ae21245b0800b000e54742d8879121b6053c31186e513ea27dc4e489b10686157402e885922d60ea426885fd182e071c1c48e5e802300043118045026e34dc0ef82e117be4da4037803317de2c92004c001000e001400586230056011433781371a4e4da400481290e5223444678821162a2a2c17081891266281c52d8a29004e0cc433b82f7062641040ba88248013012448e8346800b0014017801326fe4c8c3a291ed1b750016017801326224d2c2108741000a005c00840058002002c009802f000e19bc09b8727084215443a0934b2622233c58a8973134e236c3ca88d9174651f4001945f0f2204d40028581006a19c400489d6806b00dc52b89d90cf206140cd402f800200bc84a80e101120f14274402f8002002c01a83c5005d004e000800b0c460114015899700d6038404484e907760b44009403b8002040c4a5803b124a142407881bc807700044a5851701e9008600081030042031a01bc67b0cee295a017c00102ae094c0b684e88057188c0228171126e06ba001c0010a164a1c84b800309c5007e005860314be064c50140078286002c100801f00761c9c4678b15000e23449bf8b21004a10840ca855f006e25cc01f81350e824dec0978583005600ba01fc03b0016080400f80410e4e233c58a88d116420094003842126fe06542af803702c216c41fd8745007e4c8a020c001000e007c005813705c219bc3948745119e36ec58a937f0f324c8a01dc00b003e3f4c34881771aae010a003c0010016189c003818c806f002c100801f140e011c50140078002002c17080370402007c09b80410cde425409f872911a2233c5908b1515160094a8e932302fe16c45c28047239a001c00282310a8d00de0008627150e00dc01d404793ee27e49748b7703c100fe19c814f0e52233c58a88d10f5a00fc34a8c9d0f320c3c12f403f944628c40a889d6806b01a408c8168803f050c00f84b7001600d401f804f0002035c492403f8002007c25b800b007e14b43378bdf01c6069c06d81010e8a0ca40b182d1023d00fe000800b007e1ca44678a8b162a00d4027801f096e18b40bb817f14c6011406b82d116ba01ac094811f010100fe005862d007e01166638000807f000400f852d001600d40f184b714c6349c77c80e300d607640948013823e004a01ac00b000206ec69b403382520434062401f82860004005862d05c200d401f872911a2233c46d8b21162a1e54012951d006619bc09b8d27198e298c00f83a900d64b3476a813f170a0cc41198433029500fe005862d07ce3f4c30e869103ca1ca44678b1515162db42db8a06806b0804005403383e2281a00fc62d0d7205c43408f7102361d2420580b68017050c005401d96d20002006c00101be02a2005c00b28d6002c63e800b05c22c6c501892b0039002e0008033001629544998a0714520b847e089dd10fa296c39485e90662234446787dd10422a2c86d831105ea08cc0db82a6801700cc01a89ff14420114527800b145e355c394859901e61aac356800d004e266a005c035003e16c4276800a806b011400f85b1006600d406a803e808b35a40008681007b05ec49240358e4e233c58a88d7156a23443d68b21003e16c4019803f006a2cc48b286a50bd231d48b1858326e60e6c14881a3007a4f1442980770862194a01fc72711ae233c55a8b15166200d42f48c7522c6122c0bc4035a76a2804493801c803f00cca668033009200d41708727119e2c54545951d16da458c3378691007e0114122801f0aaa1d1c6dd80750ccd01165d48000807f00cc02480350e4e233c58a8b6d0d22547433782e122c62a2c31c803f048a007c2aa874701fa36ea01fc001006a21f410d87272a3a23645d188cf162a235c55a8791008e28044fb8aa1044601da019c001007e057407c947d00b61ca44678a8b02fe000401f80f928fa057402d8729119e2a2c58a84cd0dca011443e82e1071e2db48b1955326f200cc4df40458e5223645d1879111b61e542d8804513fe4fa44ea94bf21b600348fd8064808b1ca446c8ba30f22233c58a88d710920114023c35b003901162d889c9136227d44fc8dc71542011c1e89165050900fe000803f14aa281c52682e10f1e3f044e2825d13b900fe01a82e100921c9c4678b150ea61a4403e93790302007201ac9ff148a0cc400b8b648057381411b8a22804b0664489402181e2249200fca2114d64cea00ecb1b0e4e2d9446788db001a2c543ca90db22c6478c22b8366803727e497489f70446371c109400d86b61f72003c36b162a2a2c003897280171ca446789ff06d62c54545807f000f43645c290ff05190006003800d0e9a0004003804b003e0184005860300f20b94131880d102e061c4148b1514f222c487e91cd170a43fc33d814d06d1001e00d800b0002050c4f989ef120e1c9c46788db162a1e548e6801d138e0aec00389e51b8e1b6403d87e1004208044f08b2300121f745e58d3c8043006c00389e5000227bc0a189f30e4e233c58a91cd120e278c0d8822316ee073a003c01b000227bc00e89c70576050c4f98727119e2c548e688db0f2a241c2768b230fba3ce45c287550722452c003401d8002006c4f7814313e61c9c4678b15239a2e4c483801d13ca371c36c81d11646) (ReplayFast.packedGroup 4 0x1e434d875311d223b4477884711221e542048d53043a3594309855b00ad003600280210782147c099801702a900060108005004a003400c80670782018c33781330002005c009802d190623b447788910f2a009c3a08eb2804b0084002804a8043001c0028021004900a686d80070171009601280b880430084003802a8043050c0104027800a02c40d680628043001c00280b9004e001405680b906b60cc400786810042019c04281ef031e316a013c005004b017c86d4023800a0182000c3dd0001008643e8000803f2994000401b84ba000200bc1570001004e041800080232494000400b826e0002004c1df000100160028007859e0002002c143000e00140048727119e2c5446b88b900e2002c991951d0e861d1430a8551002236ec34a8799070650da008c02116ba15d4063800101da3ccc9b485e30bba055ca64802880170004005800500121c9c46d8795119e2c5446888210cde04dc008842126fe00dc9a58741032a41041ad89bd07160e3474c892b00450046005800500121c9c4678a8b162a2344590864d002251ac00f803b16da19f401286a304ae006a008c0010cde002439388cf162a010c5b686910079002600380050016188c01580450012547409487290e8a23444678dbb16422c545458011002600c4012861516da)) (q (ReplayFast.packedGroup 3 0x2e1487f80ab014e0e540084001800e001405c83310e8a0004337800a80030014014800d028600840028001000619bc09980090bfe4da433294a90926000c0009369018e00142a881468007000c006c143000a0094007806703de2b2405640038c82007400f866f076e001486d85e1017100060028029004219bc0018001001a005406880108003050c0128021000a019c15d800f015a01e434d8001070e22d405d40038cde006c00e8013028600840028023004a00e400c800f015a01e434d875311d20b4c01680f90005004e002866f001217fc1d4801d0072006c00c806302860014012819f094a19ec33e800f015a) (ReplayFast.packedGroup 1 0xe050c01280050172000403380ad06d60cc490280e9105a20ac414881710422c540f38c6b1b9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470943 : (runProg 6 (evenMask 217) (s2470943,get4 s2470943 0) p2470943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h45 h52 h58 h59 h61 h62 h64 h91 h105 h113 h114 h122 h123 h125 h190
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u190 := negOk (f:=f) (i:=190) (fun eq => h190 ((endpointIff z 61 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2470943 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3522,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z948 u91 91),Z4085,(R Z948 u91 91),(R Z948 u91 91)⟩,(R (R Z1820 u44 44) u52 52),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u71 Z303 71),Z3753,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1110,(R u71 Z1988 71),(R u114 Z2780 114)⟩,⟨⟨(R Z524 u91 91),Z3904,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1417,(R Z2218 u105 105),Z2892⟩,⟨⟨(R u71 Z720 71),Z3987,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1586 u91 91),Z2399,Z3319⟩⟩,⟨⟨⟨Z35,Z3591,Z35,Z35⟩,⟨Z983,Z4117,Z983,Z983⟩,Z1841,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3792,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1150 71),Z2023,Z2814⟩,⟨⟨Z576,Z3924,Z576,Z576⟩,(R u89 Z1466 89),Z2261,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z761,Z4007,Z761,Z761⟩,(R u65 Z1670 65),Z2422,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3651,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,(R Z4137 u45 45),Z1032,Z1032⟩,Z1895,(R u114 Z2689 114)⟩,⟨⟨Z424,Z3833,Z424,Z424⟩,Z1193,(R u57 Z2067 57),Z2837⟩,⟨⟨(R u6 Z635 6),Z3945,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u62 (R u32 Z1494 32) 62),Z2311,(R u62 Z3178 62)⟩,⟨⟨(R u65 Z830 65),Z4028,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u114 Z1733 114),(R (R Z2461 u44 44) u64 64),Z3424⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3708,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1069 6),Z4166,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u70 Z1944 70),Z2736⟩,⟨⟨Z466,Z3875,Z466,Z466⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),Z2161,Z2857⟩,⟨⟨(R u70 Z679 70),Z3967,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 (R u27 Z1541 27) 32),(R Z2351 u45 45),Z3257⟩,⟨⟨(R u114 Z889 114),Z4051,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1775,Z2484,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3563,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z954,Z4102,Z954,Z954⟩,(R (R Z1825 u44 44) u52 52),Z2613⟩,⟨⟨(R u71 Z311 71),Z3758,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1120 7),(R u71 Z1997 71),(R u114 Z2786 114)⟩,⟨⟨Z529,Z3908,Z529,Z529⟩,(R (R Z1424 u91 91) u96 96),(R (R Z2222 u105 105) u123 123),Z2899⟩,⟨⟨(R u71 Z727 71),Z3993,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1601 32),Z2409,Z3327⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3614,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z992,Z4122,Z992,Z992⟩,Z1849,(R u114 Z2677 114)⟩,⟨⟨(R u1 Z377 1),Z3816,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1156 71),Z2034,Z2819⟩,⟨⟨Z580,Z3930,Z580,Z580⟩,Z1481,Z2265,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z786 u96 96),Z4013,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1693,Z2430,Z3380⟩⟩,⟨⟨⟨Z162,Z3656,Z162,Z162⟩,⟨Z1039,Z4143,Z1039,Z1039⟩,(R u6 Z1914 6),Z2693⟩,⟨⟨Z434,Z3840,Z434,Z434⟩,(R Z1213 u96 96),(R u57 Z2080 57),Z2841⟩,⟨⟨(R u6 Z648 6),Z3951,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u62 Z1500 62),(R (R Z2325 u105 105) u125 125),(R (R (R u62 (R Z3182 u61 61) 62) u64 64) u190 190)⟩,⟨⟨Z847,Z4034,Z847,Z847⟩,Z1748,Z2467,Z3433⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3715,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1076 6),(R u70 Z1950 70),(R Z2750 u125 125)⟩,⟨⟨Z474,Z3883,Z474,Z474⟩,(R u89 Z1298 89),(R (R Z2168 u105 105) u122 122),Z2863⟩,⟨⟨(R u7 Z691 7),Z3971,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1546 27),Z2360,(R Z3261 u125 125)⟩,⟨⟨Z902,Z4055,Z902,Z902⟩,Z1783,(R u57 Z2499 57),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z975 u28 28) u52 52),Z4107,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1829,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z315,Z3762,Z315,Z315⟩,(R u7 Z1127 7),(R u71 Z2003 71),Z2806⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3916,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R (R Z1450 u25 25) u61 61),Z2253,Z2904⟩,⟨⟨Z735,(R Z3997 u45 45),Z735,Z735⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2413,Z3335⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3618,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1000,Z4127,Z1000,Z1000⟩,(R (R Z1874 u5 5) u45 45),Z2681⟩,⟨⟨(R Z391 u25 25),Z3824,(R Z391 u25 25),(R Z391 u25 25)⟩,Z1170,Z2045,Z2824⟩,⟨⟨Z610,Z3934,Z610,Z610⟩,(R u62 (R u32 Z1485 32) 62),Z2269,Z3096⟩,⟨⟨(R u1 Z795 1),Z4018,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1716 u50 50),Z2435,Z3386⟩⟩,⟨⟨⟨Z189,Z3665,Z189,Z189⟩,⟨(R Z1051 u69 69),Z4154,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u6 Z1921 6),Z2707⟩,⟨⟨Z443,Z3859,Z443,Z443⟩,(R u121 (R u89 Z1251 89) 121),Z2135,Z2846⟩,⟨⟨(R u70 Z661 70),Z3957,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1533 u96 96) u126 126),Z2329,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z872,(R Z4039 u45 45),Z872,Z872⟩,Z1754,Z2472,Z3439⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3721,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1091 70),(R u7 Z1962 7),(R u62 Z2755 62)⟩,⟨⟨(R u27 Z484 27),Z3895,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u27 Z1339 27),Z2188,(R Z2883 u64 64)⟩,⟨⟨(R u7 Z700 7),Z3977,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u27 Z1552 27),(R Z2379 u126 126),Z3298⟩,⟨⟨Z911,Z4060,Z911,Z911⟩,Z1794,(R u57 Z2506 57),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3577,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z979,Z4112,Z979,Z979⟩,Z1836,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3786,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1142 71),Z2016,Z2810⟩,⟨⟨Z559,Z3920,Z559,Z559⟩,Z1457,Z2257,Z2909⟩,⟨⟨(R u32 Z749 32),Z4003,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u1 Z1649 1),Z2418,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3633,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1004,(R Z4132 u45 45),Z1004,Z1004⟩,Z1884,(R u114 Z2685 114)⟩,⟨⟨(R u65 Z405 65),Z3829,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1178 32),Z2059,Z2833⟩,⟨⟨Z622,Z3941,Z622,Z622⟩,(R u62 Z1490 62),Z2274,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z811 1),(R Z4023 u45 45),(R u1 Z811 1),(R u1 Z811 1)⟩,(R u114 Z1725 114),Z2450,Z3412⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3696,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1060 6),Z4159,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u70 Z1935 70),(R Z2725 u61 61)⟩,⟨⟨Z457,Z3863,Z457,Z457⟩,(R (R u89 Z1263 89) u91 91),(R (R Z2143 u44 44) u58 58),Z2853⟩,⟨⟨(R u70 Z670 70),(R Z3961 u45 45),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1537 32),(R u62 Z2343 62),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u114 Z880 114),Z4044,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1769,Z2477,Z3446⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3746,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1100 70),(R u7 Z1973 7),(R u62 Z2762 62)⟩,⟨⟨Z504,Z3900,Z504,Z504⟩,(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),(R (R Z2195 u44 44) u59 59),Z2887⟩,⟨⟨(R u7 Z706 7),Z3981,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1581 u91 91) u96 96),Z2388,(R (R Z3314 u96 96) u126 126)⟩,⟨⟨Z928,Z4080,Z928,Z928⟩,Z1798,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3524,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z950 u91 91),Z4086,(R Z950 u91 91),(R Z950 u91 91)⟩,(R Z1821 u44 44),Z2594⟩,⟨⟨(R u71 Z308 71),Z3754,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1113 7),(R u71 Z1991 71),Z2782⟩,⟨⟨(R Z526 u91 91),Z3905,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1421,(R (R Z2219 u105 105) u123 123),Z2893⟩,⟨⟨(R u71 Z721 71),Z3988,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1589 32),Z2401,Z3320⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3593,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z986,Z4118,Z986,Z986⟩,Z1846,(R u114 Z2674 114)⟩,⟨⟨Z368,Z3803,Z368,Z368⟩,(R u71 Z1152 71),Z2025,Z2815⟩,⟨⟨Z577,Z3927,Z577,Z577⟩,Z1468,Z2262,Z3052⟩,⟨⟨Z769,Z4008,Z769,Z769⟩,(R u65 Z1673 65),Z2424,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3652,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1034,(R Z4139 u45 45),Z1034,Z1034⟩,(R Z1900 u69 69),Z2690⟩,⟨⟨Z425,Z3835,Z425,Z425⟩,Z1196,(R u57 Z2072 57),Z2838⟩,⟨⟨(R u6 Z642 6),Z3946,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u62 (R u32 Z1496 32) 62),Z2317,(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨⟨(R u89 (R u65 Z832 65) 89),Z4029,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,(R u114 Z1736 114),Z2463,Z3425⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3710,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1071 6),(R u70 Z1946 70),Z2742⟩,⟨⟨Z468,Z3880,Z468,Z468⟩,(R (R Z1294 u25 25) u58 58),(R (R Z2164 u105 105) u122 122),Z2858⟩,⟨⟨Z682,Z3968,Z682,Z682⟩,(R u32 Z1543 32),Z2356,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z892,Z4052,Z892,Z892⟩,Z1777,Z2485,Z3475⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3564,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z957,Z4103,Z957,Z957⟩,Z1826,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z312 71),Z3759,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1122 7),(R u71 Z1999 71),(R u114 Z2791 114)⟩,⟨⟨Z532,Z3911,Z532,Z532⟩,(R (R Z1426 u91 91) u96 96),Z2250,Z2900⟩,⟨⟨(R u71 Z729 71),Z3994,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2410,Z3328⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3615,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z997,(R Z4123 u45 45),Z997,Z997⟩,Z1850,Z2678⟩,⟨⟨(R u1 Z379 1),Z3817,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1158,Z2035,Z2820⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3931,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u32 Z1482 32),Z2266,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z789 u96 96),Z4014,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1695,Z2432,Z3382⟩⟩,⟨⟨⟨Z163,Z3658,Z163,Z163⟩,⟨Z1043,Z4144,Z1043,Z1043⟩,(R u6 Z1915 6),Z2698⟩,⟨⟨Z437,Z3841,Z437,Z437⟩,(R Z1214 u96 96),(R Z2086 u45 45),Z2843⟩,⟨⟨(R u6 Z650 6),Z3952,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1512,(R Z2326 u125 125),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨⟨Z856,Z4036,Z856,Z856⟩,Z1749,Z2468,Z3434⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3716,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1077 6),(R u70 Z1951 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u27 Z477 27),Z3884,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u89 Z1303 89),(R Z2169 u122 122),Z2875⟩,⟨⟨(R u7 Z694 7),Z3972,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u27 Z1547 27),Z2362,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u27 Z903 27),Z4057,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1784,(R u57 Z2502 57),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z976 u28 28) u52 52),Z4108,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1830,(R Z2620 u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3763,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1129 7),(R u71 Z2004 71),Z2807⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3917,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R Z1451 u25 25) u61 61),Z2254,Z2906⟩,⟨⟨Z739,(R Z3998 u45 45),Z739,Z739⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2414,Z3337⟩⟩,⟨⟨⟨Z88,Z3619,Z88,Z88⟩,⟨Z1001,Z4128,Z1001,Z1001⟩,Z1879,Z2682⟩,⟨⟨(R u65 Z396 65),Z3825,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1172 32),Z2049,Z2829⟩,⟨⟨Z613,Z3937,Z613,Z613⟩,Z1486,Z2270,Z3097⟩,⟨⟨(R u1 Z798 1),Z4020,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1718 u50 50),Z2437,Z3388⟩⟩,⟨⟨⟨Z190,Z3670,Z190,Z190⟩,⟨(R Z1053 u69 69),Z4155,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u6 Z1923 6),(R Z2721 u61 61)⟩,⟨⟨Z448,Z3860,Z448,Z448⟩,(R u121 (R u89 Z1252 89) 121),(R (R Z2138 u44 44) u58 58),Z2847⟩,⟨⟨(R u70 Z664 70),Z3958,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1534,Z2340,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u114 Z875 114),Z4040,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1760,Z2473,Z3441⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3722,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1093 70),(R u7 Z1965 7),Z2756⟩,⟨⟨(R u27 Z490 27),Z3896,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R u27 (R Z1343 u25 25) 27) u28 28),(R (R Z2191 u44 44) u59 59),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 Z701 7),Z3978,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u27 Z1553 27),(R Z2381 u126 126),Z3307⟩,⟨⟨(R u27 Z913 27),Z4062,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1795,(R u114 Z2579 114),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3578,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,Z4113,Z980,Z980⟩,Z1837,(R Z2643 u113 113)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3787,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1144 71),Z2017,Z2811⟩,⟨⟨Z568,(R Z3921 u45 45),Z568,Z568⟩,(R u89 Z1459 89),Z2258,Z2910⟩,⟨⟨(R u32 Z751 32),Z4004,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u1 Z1650 1),Z2419,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3635,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1022,(R Z4134 u45 45),Z1022,Z1022⟩,Z1886,(R u114 Z2686 114)⟩,⟨⟨(R u89 (R u65 Z408 65) 89),Z3830,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,(R u32 Z1181 32),Z2060,Z2834⟩,⟨⟨Z625,Z3942,Z625,Z625⟩,(R u62 Z1491 62),Z2275,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u65 Z821 65),Z4024,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u114 Z1727 114),(R (R Z2456 u44 44) u64 64),Z3413⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3697,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1063 6),Z4161,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u70 Z1938 70),(R Z2726 u61 61)⟩,⟨⟨Z459,Z3864,Z459,Z459⟩,Z1269,Z2154,Z2854⟩,⟨⟨(R u70 Z674 70),(R Z3962 u45 45),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1538 32),(R u62 Z2345 62),Z3245⟩,⟨⟨Z882,Z4045,Z882,Z882⟩,Z1772,Z2481,Z3467⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3749,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1102 70),(R u7 Z1976 7),(R u62 Z2767 62)⟩,⟨⟨Z507,Z3901,Z507,Z507⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2201,Z2888⟩,⟨⟨Z709,Z3982,Z709,Z709⟩,(R (R Z1582 u91 91) u96 96),Z2389,(R (R Z3316 u96 96) u126 126)⟩,⟨⟨Z931,(R Z4081 u45 45),Z931,Z931⟩,Z1799,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z951,Z4087,Z951,Z951⟩,(R (R Z1823 u44 44) u52 52),Z2607⟩,⟨⟨(R u71 Z309 71),Z3756,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1116 7),(R u71 Z1993 71),Z2783⟩,⟨⟨Z527,Z3906,Z527,Z527⟩,(R (R Z1422 u91 91) u96 96),(R (R Z2220 u105 105) u123 123),Z2894⟩,⟨⟨(R u71 Z723 71),Z3991,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1590 32),(R Z2404 u45 45),Z3321⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3596,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z988,Z4119,Z988,Z988⟩,Z1847,(R u114 Z2675 114)⟩,⟨⟨(R u1 Z370 1),Z3805,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1153 71),Z2028,Z2817⟩,⟨⟨Z578,Z3928,Z578,Z578⟩,(R u89 Z1471 89),Z2263,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z772,Z4009,Z772,Z772⟩,(R u65 Z1679 65),Z2425,Z3376⟩⟩,⟨⟨⟨Z141,Z3653,Z141,Z141⟩,⟨Z1035,Z4141,Z1035,Z1035⟩,(R Z1901 u69 69),Z2691⟩,⟨⟨Z431,Z3837,Z431,Z431⟩,Z1202,(R u57 Z2074 57),Z2839⟩,⟨⟨(R u6 Z644 6),Z3947,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u62 (R u32 Z1497 32) 62),(R (R Z2323 u105 105) u125 125),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨⟨(R u89 (R u65 Z835 65) 89),Z4031,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,Z1741,Z2464,Z3427⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3712,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1073 6),(R u70 Z1947 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z471,Z3881,Z471,Z471⟩,(R (R Z1295 u28 28) u58 58),(R (R Z2166 u105 105) u122 122),Z2859⟩,⟨⟨Z686,Z3969,Z686,Z686⟩,(R u32 Z1544 32),Z2357,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z898,Z4053,Z898,Z898⟩,Z1778,Z2486,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z972 u28 28),(R Z4104 u45 45),(R Z972 u28 28),(R Z972 u28 28)⟩,Z1827,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 Z313 71),Z3760,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1124 7),(R u71 Z2000 71),(R u114 Z2792 114)⟩,⟨⟨(R Z549 u44 44),Z3912,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1428,Z2251,Z2901⟩,⟨⟨(R u71 Z730 71),Z3995,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2411,Z3331⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3616,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z998,Z4124,Z998,Z998⟩,Z1851,Z2679⟩,⟨⟨(R u1 Z383 1),Z3821,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1163,Z2042,Z2821⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3932,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R u32 Z1483 32),Z2267,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z790 u96 96),Z4015,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1698,Z2433,Z3384⟩⟩,⟨⟨⟨Z187,Z3660,Z187,Z187⟩,⟨Z1045,Z4146,Z1045,Z1045⟩,(R u6 Z1918 6),Z2700⟩,⟨⟨Z440,Z3854,Z440,Z440⟩,(R Z1215 u96 96),Z2117,Z2844⟩,⟨⟨(R u6 Z651 6),Z3955,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1529 u96 96) u126 126),(R (R Z2327 u105 105) u125 125),Z3211⟩,⟨⟨(R Z868 u50 50),Z4037,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1751,Z2469,Z3436⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3718,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1086 70),Z1952,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u27 Z480 27),Z3885,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1309,Z2170,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z695 7),Z3973,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1549,Z2366,Z3295⟩,⟨⟨Z905,Z4058,Z905,Z905⟩,Z1786,(R u57 Z2503 57),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z977 u28 28) u52 52),Z4109,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1833,Z2626⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3764,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1130 7),Z2005,Z2808⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3918,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1453 u25 25) u61 61),Z2255,Z2907⟩,⟨⟨(R u32 Z745 32),Z3999,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1640,Z2415,Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3620,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,Z4129,Z1002,Z1002⟩,Z1880,Z2683⟩,⟨⟨(R u65 Z399 65),Z3826,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1174 32),Z2051,Z2830⟩,⟨⟨Z616,Z3938,Z616,Z616⟩,Z1487,Z2271,Z3098⟩,⟨⟨(R u1 Z802 1),Z4021,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1721,Z2439,Z3390⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3689,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1055 u69 69),Z4157,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u6 Z1924 6),(R Z2722 u61 61)⟩,⟨⟨Z451,Z3861,Z451,Z451⟩,(R u121 (R u89 Z1260 89) 121),(R (R Z2140 u44 44) u58 58),Z2849⟩,⟨⟨(R u70 Z667 70),Z3959,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 (R u27 Z1535 27) 32),(R u62 Z2341 62),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z876,Z4042,Z876,Z876⟩,Z1763,Z2474,Z3443⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3724,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1095 70),(R u7 Z1967 7),Z2757⟩,⟨⟨(R u27 Z493 27),Z3897,(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),(R (R Z2193 u44 44) u59 59),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 Z703 7),Z3979,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1575,Z2382,(R (R Z3312 u96 96) u126 126)⟩,⟨⟨(R u27 Z916 27),Z4078,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1796,(R u114 Z2583 114),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3579,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z981,(R Z4114 u45 45),Z981,Z981⟩,Z1839,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3789,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1146 71),Z2019,Z2812⟩,⟨⟨Z574,(R Z3922 u45 45),Z574,Z574⟩,(R u89 Z1460 89),Z2259,Z2911⟩,⟨⟨(R u32 Z755 32),Z4005,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u1 Z1655 1),Z2420,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3641,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1025 u5 5),(R Z4135 u45 45),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1889,(R u114 Z2687 114)⟩,⟨⟨(R u89 (R u65 Z411 65) 89),Z3831,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,Z1186,Z2061,Z2835⟩,⟨⟨(R Z627 u69 69),Z3943,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1492 32),Z2304,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u65 Z824 65),Z4026,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1730,(R (R Z2458 u44 44) u64 64),Z3415⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3701,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1065 6),Z4162,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u70 Z1940 70),Z2729⟩,⟨⟨Z460,Z3866,Z460,Z460⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),Z2156,Z2855⟩,⟨⟨(R u70 Z676 70),Z3963,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 (R u27 Z1539 27) 32),(R u62 Z2346 62),Z3246⟩,⟨⟨(R u114 Z884 114),Z4047,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1773,Z2482,Z3469⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3750,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1103 70),(R u7 Z1977 7),(R u62 Z2768 62)⟩,⟨⟨Z513,Z3902,Z513,Z513⟩,Z1415,Z2214,Z2890⟩,⟨⟨(R u71 Z714 71),Z3983,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1583 u91 91) u96 96),Z2390,Z3317⟩,⟨⟨Z937,Z4082,Z937,Z937⟩,Z1800,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3550,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z952,Z4089,Z952,Z952⟩,(R (R Z1824 u44 44) u52 52),Z2610⟩,⟨⟨(R u71 Z310 71),Z3757,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1118 7),(R u71 Z1994 71),(R u114 Z2785 114)⟩,⟨⟨Z528,Z3907,Z528,Z528⟩,(R (R Z1423 u91 91) u96 96),(R Z2221 u123 123),Z2896⟩,⟨⟨(R u71 Z726 71),Z3992,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1595 32),(R Z2406 u45 45),Z3324⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3613,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z989,Z4120,Z989,Z989⟩,Z1848,(R u114 Z2676 114)⟩,⟨⟨(R u1 Z373 1),Z3811,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1155 71),Z2033,Z2818⟩,⟨⟨Z579,Z3929,Z579,Z579⟩,(R Z1478 u125 125),Z2264,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z778,Z4010,Z778,Z778⟩,(R (R Z1687 u105 105) u113 113),Z2427,Z3378⟩⟩,⟨⟨⟨Z161,Z3654,Z161,Z161⟩,⟨Z1037,Z4142,Z1037,Z1037⟩,Z1905,Z2692⟩,⟨⟨Z433,Z3839,Z433,Z433⟩,(R Z1210 u96 96),(R u57 Z2078 57),Z2840⟩,⟨⟨(R u6 Z647 6),Z3948,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u62 Z1499 62),(R Z2324 u105 105),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨⟨Z845,Z4032,Z845,Z845⟩,Z1746,Z2466,Z3432⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3713,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1074 6),(R u70 Z1949 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z472,Z3882,Z472,Z472⟩,(R u89 Z1297 89),(R (R Z2167 u105 105) u122 122),Z2862⟩,⟨⟨(R u7 Z688 7),Z3970,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u27 Z1545 27),Z2359,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u27 Z900 27),(R Z4054 u45 45),(R u27 Z900 27),(R u27 Z900 27)⟩,Z1780,Z2487,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z973 u28 28) u52 52),Z4105,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1828,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3761,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1126 7),(R u71 Z2002 71),(R Z2803 u126 126)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3915,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1430,Z2252,Z2903⟩,⟨⟨(R u71 Z732 71),Z3996,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R u32 Z1611 32) u64 64),Z2412,Z3333⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3617,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z999,Z4126,Z999,Z999⟩,Z1852,Z2680⟩,⟨⟨(R u1 Z386 1),Z3823,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u32 Z1168 32),Z2043,Z2823⟩,⟨⟨(R (R Z605 u5 5) u45 45),Z3933,(R (R Z605 u5 5) u45 45),(R (R Z605 u5 5) u45 45)⟩,(R u32 Z1484 32),Z2268,Z3095⟩,⟨⟨Z792,Z4016,Z792,Z792⟩,Z1704,Z2434,Z3385⟩⟩,⟨⟨⟨Z188,Z3661,Z188,Z188⟩,⟨Z1048,Z4153,Z1048,Z1048⟩,(R u6 Z1920 6),Z2704⟩,⟨⟨Z442,Z3858,Z442,Z442⟩,(R u121 (R u89 Z1249 89) 121),Z2124,Z2845⟩,⟨⟨(R u6 Z653 6),Z3956,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1530 u96 96) u126 126),(R (R Z2328 u105 105) u125 125),Z3231⟩,⟨⟨(R Z871 u50 50),Z4038,(R Z871 u50 50),(R Z871 u50 50)⟩,Z1752,Z2471,Z3437⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3719,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1089 70),Z1958,Z2753⟩,⟨⟨Z481,Z3886,Z481,Z481⟩,(R Z1321 u122 122),Z2185,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z697 7),Z3974,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1550,Z2368,Z3296⟩,⟨⟨(R u27 Z907 27),Z4059,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1789,(R u57 Z2505 57),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z978,Z4110,Z978,Z978⟩,Z1835,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3784,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1139 71),Z2011,Z2809⟩,⟨⟨Z556,Z3919,Z556,Z556⟩,(R (R Z1454 u25 25) u61 61),Z2256,Z2908⟩,⟨⟨Z746,Z4000,Z746,Z746⟩,(R u1 Z1644 1),Z2416,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3632,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1003,Z4131,Z1003,Z1003⟩,Z1883,(R u114 Z2684 114)⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z3828,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,Z1176,Z2054,Z2832⟩,⟨⟨Z619,Z3940,Z619,Z619⟩,(R u62 Z1488 62),Z2273,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u1 Z804 1),Z4022,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u114 Z1722 114),Z2444,Z3405⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3690,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1057,Z4158,Z1057,Z1057⟩,(R u6 Z1925 6),(R Z2724 u61 61)⟩,⟨⟨Z454,Z3862,Z454,Z454⟩,(R u121 (R u89 Z1261 89) 121),(R (R Z2141 u44 44) u58 58),Z2850⟩,⟨⟨(R u70 Z668 70),Z3960,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1536 32),Z2342,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u114 Z878 114),Z4043,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1768,Z2475,Z3445⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3743,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1099 70),(R u7 Z1968 7),(R u62 Z2761 62)⟩,⟨⟨Z496,Z3899,Z496,Z496⟩,(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),(R (R Z2194 u44 44) u59 59),Z2886⟩,⟨⟨(R u7 Z704 7),Z3980,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1576,Z2387,(R (R Z3313 u96 96) u126 126)⟩,⟨⟨Z921,Z4079,Z921,Z921⟩,Z1797,(R u114 Z2586 114),Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3589,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z982,Z4115,Z982,Z982⟩,Z1840,(R Z2645 u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3791,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1148 71),Z2022,Z2813⟩,⟨⟨Z575,Z3923,Z575,Z575⟩,(R u89 Z1465 89),Z2260,(R u57 Z2926 57)⟩,⟨⟨(R u32 Z758 32),Z4006,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u1 Z1656 1),Z2421,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3645,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1027 u5 5),(R Z4136 u45 45),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1892,(R u114 Z2688 114)⟩,⟨⟨Z421,Z3832,Z421,Z421⟩,Z1190,Z2063,Z2836⟩,⟨⟨Z633,Z3944,Z633,Z633⟩,(R u32 Z1493 32),Z2306,(R Z3104 u122 122)⟩,⟨⟨(R u89 (R u65 Z826 65) 89),Z4027,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,(R u114 Z1731 114),(R (R Z2460 u44 44) u64 64),Z3417⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3707,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1067 6),Z4164,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u70 Z1941 70),Z2730⟩,⟨⟨Z463,Z3868,Z463,Z463⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),Z2158,Z2856⟩,⟨⟨(R u70 Z677 70),Z3964,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 (R u27 Z1540 27) 32),(R u62 Z2348 62),Z3247⟩,⟨⟨(R u114 Z886 114),Z4049,(R u114 Z886 114),(R u114 Z886 114)⟩,Z1774,Z2483,Z3470⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3752,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1105,(R u7 Z1978 7),(R Z2776 u50 50)⟩,⟨⟨(R Z521 u91 91),Z3903,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1416,(R (R Z2217 u105 105) u123 123),Z2891⟩,⟨⟨(R u71 Z717 71),Z3984,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1585 u91 91) u96 96),Z2392,Z3318⟩,⟨⟨(R Z945 u91 91),Z4084,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1803,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3521⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470943 ok2470943)
