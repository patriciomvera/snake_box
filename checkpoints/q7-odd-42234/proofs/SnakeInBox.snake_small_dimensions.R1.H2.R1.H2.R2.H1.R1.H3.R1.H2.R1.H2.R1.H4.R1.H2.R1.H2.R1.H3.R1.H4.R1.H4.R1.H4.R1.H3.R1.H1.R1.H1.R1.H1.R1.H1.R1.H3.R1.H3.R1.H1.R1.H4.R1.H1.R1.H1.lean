import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s2438848 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 126459138850916) (lf 286739) (lf 286739)) (lf 1433647) (lf 14027448519) (lf 1859795)) (node (lf 954848893111279762) (lf 136901614280873) (lf 122610379350227) (lf 3260685)) (node (lf 10805829787) (lf 8523341871) (lf 1876069) (lf 3391829)) (node (lf 56628003282983) (lf 127007083520195) (lf 61030076801067) (lf 119856968712216))) (node (node (lf 630813) (lf 12819226791) (lf 14027432137) (lf 136904768684216)) (node (lf 119307280490633) (lf 105016045559979) (lf 121510733455517) (lf 3490073)) (node (lf 270361) (lf 4228358193) (lf 13208364209916567371814) (lf 3391845)) (node (lf 10920940892388331929608) (lf 119311039013063) (lf 8389435469) (lf 139649252048936))) (node (node (lf 3422724115) (lf 417827) (lf 46734814781461) (lf 141304358887647)) (node (lf 120407060603027) (lf 4094124061) (lf 69825364451407) (lf 3375413)) (node (lf 12013887651) (lf 13624729795) (lf 57731273498665) (lf 3359091)) (node (lf 10994520702001000833058) (lf 12175256455500821782594) (lf 16040943823) (lf 126456320278586))) (node (node (lf 46732801122323) (lf 101716973740197) (lf 990910679573102740) (lf 3219847)) (node (lf 12684861595) (lf 139100906021037) (lf 6778806307) (lf 3375425)) (node (lf 125905424130211) (lf 125907840311491) (lf 136904835915945) (lf 3391869)) (node (lf 1417261) (lf 630853) (lf 16040927441) (lf 126458065109076)))) (node (node (node (node (lf 1335443) (lf 139653278580836) (lf 1335443) (lf 1335443)) (lf 3154468903) (lf 14966972619) (lf 2039929)) (node (lf 2080579607) (lf 136351858458792) (lf 121510733439131) (lf 3211535)) (node (lf 10671579287) (lf 8523341883) (lf 128108474425541) (lf 3539285)) (node (lf 96218610196643) (lf 126457260597442) (lf 131407411765419) (lf 138548666662936))) (node (node (lf 1679533) (lf 1450033) (lf 5704933443) (lf 141304224522429)) (node (lf 7969822190145161576596) (lf 103916399583387) (lf 139103053717661) (lf 3277083)) (node (lf 2617548835) (lf 1441185969645944864) (lf 128108608643271) (lf 3359079)) (node (lf 101716705222823) (lf 114912455598217) (lf 1957999) (lf 1474612))) (node (node (lf 10134659219) (lf 12148170915) (lf 1531270608053633044) (lf 140754603065534)) (node (lf 120409073901723) (lf 68723570860085) (lf 140202699612319) (lf 3506485)) (node (lf 29139809902627) (lf 8338874188302428700867) (lf 66527500738633) (lf 3539315)) (node (lf 102815948431523) (lf 120410282221763) (lf 16040911023) (lf 139650460008506))) (node (node (lf 10182981046451145187346) (lf 101716973625493) (lf 136903761928345) (lf 3416479)) (node (lf 14832378013) (lf 851282596235411612) (lf 7181459523) (lf 3547567)) (node (lf 99517413531813) (lf 125908377215173) (lf 15638241449) (lf 3539325)) (node (lf 368683) (lf 14027432133) (lf 17248886961) (lf 139652204838996)))) (node (node (node (node (lf 40134926082057) (lf 139653412798566) (lf 40134926082057) (lf 40134926082057)) (lf 7449600047) (lf 16040845519) (lf 25233924200)) (node (lf 10604445847) (lf 34638710399019) (lf 120410684874907) (lf 3326223)) (node (lf 14966579351) (lf 8523341855) (lf 127558718603428) (lf 3318163)) (node (lf 95668787273890) (lf 40136939708425) (lf 130857655943338) (lf 116559507521576))) (node (node (lf 148439304618014) (lf 11879702697) (lf 12470404363979179180050) (lf 16980345020)) (node (lf 1269787) (lf 102816351084699) (lf 1135028616763637916) (lf 3522857)) (node (lf 6644129827) (lf 4765294659) (lf 1071984270166999238) (lf 3391851)) (node (lf 128104447385737) (lf 119311039013001) (lf 69826438324303) (lf 136351522422836))) (node (node (lf 10403111059) (lf 837768498751226002) (lf 121510599237781) (lf 141304359002361)) (node (lf 981886983818403986) (lf 4094074909) (lf 139652943691934) (lf 3424567)) (node (lf 29140078370853) (lf 55531042021443) (lf 15638257893) (lf 3424633)) (node (lf 129204361715875) (lf 129206509461699) (lf 131407411994831) (lf 126457259802696))) (node (node (lf 99516339626131) (lf 828761849185206420) (lf 136354006106264) (lf 3547567)) (node (lf 8117414157133615939732) (lf 1135011022027194524) (lf 15369789635) (lf 3457353)) (node (lf 810742502202319010) (lf 1026937276696404162) (lf 16712016073) (lf 3441023)) (node (lf 499757) (lf 1695823) (lf 130857454665904) (lf 1917034)))) (node (node (node (node (lf 11275534473) (lf 138555109113976) (lf 11275534473) (lf 11275534473)) (lf 16040468655) (lf 5436448841) (lf 136904835801273)) (node (lf 18143619751945) (lf 11584834534455804051482) (lf 990912328639266970) (lf 3211543)) (node (lf 2214846489) (lf 139650796044462) (lf 1892455) (lf 3440993)) (node (lf 1384489) (lf 12101532530700077006856) (lf 7181475917) (lf 126455112319016))) (node (node (lf 13825851550) (lf 434227) (lf 14698569923) (lf 210015244632158)) (node (lf 10404368998033204142098) (lf 846779546229620890) (lf 8523604059) (lf 3178801)) (node (lf 15235063971) (lf 6644392003) (lf 1071983720075411622) (lf 3285391)) (node (lf 8560118005452542083208) (lf 8560262138234951729288) (lf 13503516619794991923246) (lf 116560715481146))) (node (node (lf 14161240211) (lf 1387141674136125476) (lf 8117540287063797563540) (lf 141304291885304)) (node (lf 4093911069) (lf 68723570810909) (lf 1859683) (lf 3391803)) (node (lf 10773132750418941878306) (lf 11953940561512800755778) (lf 16712016103) (lf 3539321)) (node (lf 1053937981860438178) (lf 1053955576194228418) (lf 140203773452495) (lf 139651399532616))) (node (node (lf 117108525703317) (lf 170428463464470) (lf 1558297154224275482) (lf 3227913)) (node (lf 2080595991) (lf 8523341883) (lf 15504007331) (lf 3211601)) (node (lf 1026919682631073957) (lf 56629748359235) (lf 9150634525732254580904) (lf 98966247473176)) (node (lf 11879686309) (lf 6375989319) (lf 811091) (lf 125358956118106))))) (node (node (node (node (node (lf 548883) (lf 128658162139236) (lf 548883) (lf 548883)) (lf 3288719403) (lf 14966989007) (lf 1859763)) (node (lf 954862087519248530) (lf 136901614280857) (lf 122610379350219) (lf 3293453)) (node (lf 10805829783) (lf 8523341855) (lf 6778806341) (lf 3424597)) (node (lf 6912548903) (lf 127007486189767) (lf 13355938164155175485482) (lf 125354526933016))) (node (node (lf 147339658756124) (lf 16040452263) (lf 114912791199944) (lf 1153058409375531192)) (node (lf 119309428007061) (lf 105016045559963) (lf 139103053766861) (lf 3162395)) (node (lf 10805821596) (lf 4094042145) (lf 13208337187768711561254) (lf 3424613)) (node (lf 10920940892388331913224) (lf 114912455614601) (lf 8389435437) (lf 102266661453876))) (node (node (lf 5570207763) (lf 417811) (lf 186922681647172) (lf 141304358756543)) (node (lf 120409073885339) (lf 8389107771) (lf 69825364451359) (lf 3391797)) (node (lf 15235113123) (lf 15235342531) (lf 66527500755017) (lf 3391859)) (node (lf 10994736874783114616866) (lf 12175328513094859710530) (lf 16040943791) (lf 128655343566906))) (node (node (lf 46732801155093) (lf 101716973740181) (lf 136903762026697) (lf 3227907)) (node (lf 14832345243) (lf 139100906021021) (lf 7181492323) (lf 3408193)) (node (lf 99517413499043) (lf 125908377182403) (lf 128108608430249) (lf 3416479)) (node (lf 3288703019) (lf 14027432139) (lf 16040927409) (lf 128657088397396)))) (node (node (node (node (lf 1597587) (lf 128658296356966) (lf 1597587) (lf 1597587)) (lf 7449468971) (lf 16040714443) (lf 25233924200)) (node (lf 1252017190694215698) (lf 136351858458776) (lf 121510733373595) (lf 3244303)) (node (lf 12819095707) (lf 69823216705583) (lf 125909316706469) (lf 3391835)) (node (lf 127004935774371) (lf 126457663258823) (lf 129207851638955) (lf 139648178307096))) (node (node (lf 13691617436) (lf 3288719401) (lf 5704933395) (lf 17181941980)) (node (lf 7969822186296669536392) (lf 105015911276715) (lf 1135028616763703500) (lf 3178789)) (node (lf 2885984291) (lf 175926021586976) (lf 128108608643239) (lf 3424615)) (node (lf 97318121824393) (lf 128107668906181) (lf 69826438324327) (lf 125356405981236))) (node (node (lf 10403094675) (lf 12148170899) (lf 186922681532436) (lf 140754602934462)) (node (lf 120409073868947) (lf 68723570860077) (lf 139652943790286) (lf 3522869)) (node (lf 55528088969251) (lf 1613893) (lf 66527500738601) (lf 3252619)) (node (lf 129204227498147) (lf 129206375243971) (lf 17114718415) (lf 116561655005256))) (node (node (lf 10182981059645553156114) (lf 103915996881045) (lf 136354006204616) (lf 3449251)) (node (lf 12684861589) (lf 1135011022429913260) (lf 7181459491) (lf 3342661)) (node (lf 125905692598437) (lf 125908377247941) (lf 136904835899593) (lf 3359103)) (node (lf 3288703013) (lf 14832771277) (lf 15638077617) (lf 1785946)))) (node (node (node (node (lf 145138219417609) (lf 136355146301546) (lf 145138219417609) (lf 145138219417609)) (lf 11879702699) (lf 8781650092566125297862) (lf 25233924200)) (node (lf 10604437650) (lf 33539064487963) (lf 999920078253867210) (lf 3195157)) (node (lf 14966841503) (lf 140200551866543) (lf 1044961022799544484) (lf 3342687)) (node (lf 126455112851618) (lf 44535120453641) (lf 129207784521898) (lf 1376296))) (node (node (lf 1433759) (lf 11879686313) (lf 14698586323) (lf 140754468700348)) (node (lf 50031738724379) (lf 855787295844221098) (lf 1135028616360984732) (lf 3195179)) (node (lf 11208532131) (lf 5033730115) (lf 1071984270166999206) (lf 3195245)) (node (lf 128105521160329) (lf 8560262142083443769540) (lf 69826438324271) (lf 138550545711156))) (node (node (lf 12013723795) (lf 1482805) (lf 119311307415701) (lf 17249067261)) (node (lf 2214830107) (lf 8389107765) (lf 23623090256) (lf 3473719)) (node (lf 55528357437477) (lf 46734412161093) (lf 136904835916005) (lf 3449251)) (node (lf 129205167055019) (lf 129207314800843) (lf 131407411994799) (lf 128656283091016))) (node (node (lf 117108525670547) (lf 846776247694688404) (lf 1794139) (lf 3383707)) (node (lf 1302559) (lf 1564735) (lf 15369789603) (lf 3195211)) (node (lf 1026915284316102818) (lf 1026937276964839618) (lf 16712016041) (lf 3473791)) (node (lf 11879686315) (lf 6376005711) (lf 140753461969072) (lf 2031736)))) (node (node (node (node (lf 13423018121) (lf 139654620758136) (lf 13423018121) (lf 13423018121)) (lf 11745452199) (lf 1513254010252525640) (lf 140754200363224)) (node (lf 1261025489527685140) (lf 11584825526706189451290) (lf 999919527894007962) (lf 3227927)) (node (lf 2214846489) (lf 139650796044446) (lf 61029942616163) (lf 3490145)) (node (lf 26940786663461) (lf 114912455614661) (lf 7181475885) (lf 128654135607336))) (node (node (lf 1204243) (lf 3959857203) (lf 14698569875) (lf 210015244632126)) (node (lf 102815008792731) (lf 855786745484361882) (lf 6376087583) (lf 3244337)) (node (lf 11476983971) (lf 13356277955) (lf 1908841) (lf 3309935)) (node (lf 8560118009301034107016) (lf 8560262142083443769480) (lf 13503584176538449985582) (lf 1523770))) (node (node (lf 7748434236364146507923) (lf 1387141674136125460) (lf 990910679573217428) (lf 3162371)) (node (lf 4093878293) (lf 103916399665325) (lf 6913040483) (lf 3440955)) (node (lf 10773348923201055662114) (lf 117111478853827) (lf 15638257865) (lf 3187075)) (node (lf 1053944579064430763) (lf 1679437) (lf 140203773452463) (lf 1736788))) (node (node (lf 117110136316053) (lf 170427658059798) (lf 1558297154224209946) (lf 3178765)) (node (lf 6375596059) (lf 516143) (lf 15772442819) (lf 3244369)) (node (lf 1368103) (lf 56630151028807) (lf 1925227) (lf 102264782405656)) (node (lf 12685025453) (lf 7449731143) (lf 811059) (lf 128657491050586))))) (node (node (node (node (node (lf 548899) (lf 136354743648356) (lf 548899) (lf 548899)) (lf 3288719399) (lf 16040730831) (lf 1728691)) (node (lf 954862087519273109) (lf 136901614182553) (lf 122610379350171) (lf 3326221)) (node (lf 12819112095) (lf 4228341807) (lf 6778560549) (lf 3473749)) (node (lf 6912532515) (lf 127007486173379) (lf 131407411962059) (lf 128653061865496))) (node (node (lf 1417373) (lf 16040583343) (lf 1728595) (lf 2072701)) (node (lf 6789122479188201341064) (lf 103916399648939) (lf 139103053766813) (lf 3195163)) (node (lf 10805821592) (lf 175926021685296) (lf 13208364209916567142438) (lf 3457381)) (node (lf 101716168335525) (lf 119311039013061) (lf 1639368545190641708) (lf 109963242962996))) (node (node (lf 1812127763) (lf 3959840787) (lf 186922681647124) (lf 140203773386943)) (node (lf 102815008776339) (lf 33539064504365) (lf 12913288357382577569822) (lf 3424565)) (node (lf 8338730055520019054755) (lf 14161633475) (lf 66527500754985) (lf 3424627)) (node (lf 102816082665643) (lf 120410416455883) (lf 17114718439) (lf 136351925076026))) (node (node (lf 46732801187861) (lf 103916265447589) (lf 119311307448473) (lf 3260675)) (node (lf 10805813397) (lf 139100905971885) (lf 6913024067) (lf 3440961)) (node (lf 125905692565667) (lf 117111747322053) (lf 16712016101) (lf 3441021)) (node (lf 3020251173) (lf 13758980293) (lf 17248936145) (lf 136353669906516)))) (node (node (node (node (lf 1597603) (lf 136354877866086) (lf 1597603) (lf 1597603)) (lf 4228243495) (lf 14966972615) (lf 25233924200)) (node (lf 87421443301523) (lf 136351858360472) (lf 122610245066907) (lf 3260687)) (node (lf 14966579355) (lf 69823216705567) (lf 128108474179749) (lf 3440987)) (node (lf 127005338443943) (lf 126457663250626) (lf 130857656139978) (lf 102265856147496))) (node (node (lf 647199) (lf 1369121227842879528) (lf 6107586627) (lf 17181941948)) (node (lf 7969822190145161576584) (lf 105015911276699) (lf 995415378645057692) (lf 3227941)) (node (lf 2886000675) (lf 175925887369248) (lf 128108608413863) (lf 3457383)) (node (lf 101716705222821) (lf 119310502109321) (lf 61030076833871) (lf 126455917625396))) (node (node (lf 12013707411) (lf 12550824099) (lf 121510330785941) (lf 1153061708313116862)) (node (lf 837756402579759250) (lf 68723570860061) (lf 122610177917086) (lf 3359031)) (node (lf 29140078338083) (lf 46734143692867) (lf 57731139051561) (lf 3375481)) (node (lf 129205167038635) (lf 129207314784459) (lf 17114718383) (lf 1638472))) (node (node (lf 99516071190675) (lf 846777897163571364) (lf 119311240331416) (lf 3482023)) (node (lf 14832345237) (lf 1135011022429913244) (lf 15504023779) (lf 3227975)) (node (lf 125906229469349) (lf 954875284611965122) (lf 136904835899561) (lf 3383707)) (node (lf 401453) (lf 14832738501) (lf 140753462165712) (lf 1867876)))) (node (node (node (node (lf 145140366901257) (lf 138554169589866) (lf 145140366901257) (lf 145140366901257)) (lf 11879702695) (lf 1712209) (lf 141303956185305)) (node (lf 1253401) (lf 94902964506261946789871642) (lf 999920078253867162) (lf 3227925)) (node (lf 8191210140627843104918) (lf 140200551866527) (lf 125909249589412) (lf 3375457)) (node (lf 126455515512999) (lf 44535120437257) (lf 1071985919098699946) (lf 119858042454056))) (node (node (lf 1695903) (lf 97318457409704) (lf 14295916739) (lf 2089087)) (node (lf 50031738740763) (lf 855787295844221082) (lf 1826911) (lf 3260715)) (node (lf 11476967587) (lf 6644342851) (lf 1044962122311188646) (lf 3244397)) (node (lf 6789194545579406164104) (lf 7969930299079227113608) (lf 69826438291535) (lf 139650057355316))) (node (node (lf 14161207443) (lf 33538661834773) (lf 121510330671253) (lf 17249067257)) (node (lf 1946378261) (lf 8389107757) (lf 23623090208) (lf 3522871)) (node (lf 55528894308389) (lf 55531042054213) (lf 128108608659657) (lf 3473785)) (node (lf 129205167022243) (lf 129207314768067) (lf 140203773485263) (lf 136352864600136))) (node (node (lf 117110136283283) (lf 846777897163456660) (lf 52232909905947) (lf 3178761)) (node (lf 2214846491) (lf 516155) (lf 15772475619) (lf 3342667)) (node (lf 1026919682362613922) (lf 1026937276964864197) (lf 15638012073) (lf 3506559)) (node (lf 11611234469) (lf 7449747535) (lf 1153052362061512880) (lf 2064508)))) (node (node (node (node (lf 13423149193) (lf 139654889193596) (lf 13423149193) (lf 13423149193)) (lf 12819226795) (lf 14027448525) (lf 140754200363192)) (node (lf 1261025489527685128) (lf 11584834533905444192282) (lf 121510733455565) (lf 3277079)) (node (lf 270367) (lf 139650795946142) (lf 61029808365607) (lf 3514795)) (node (lf 10920940892388331929636) (lf 119310502125765) (lf 8389484621) (lf 136350717116456))) (node (node (lf 1543675923) (lf 3557187619) (lf 981901281160872082) (lf 210015244501054)) (node (lf 120407194837147) (lf 1548349) (lf 8523604047) (lf 3260721)) (node (lf 12013854883) (lf 13624713411) (lf 66527500755045) (lf 3342703)) (node (lf 1400875) (lf 8560262142083443753096) (lf 16040943847) (lf 119859250413626))) (node (node (lf 1220629) (lf 1387137825643986964) (lf 972894631594852500) (lf 3187075)) (node (lf 10805813403) (lf 103916399665309) (lf 7181475939) (lf 3522875)) (node (lf 95119098552483) (lf 125907571876035) (lf 15638257833) (lf 3219847)) (node (lf 1053944578930204834) (lf 630859) (lf 9372022478413690945710) (lf 119860995244116))) (node (node (lf 117110136348821) (lf 170428463366166) (lf 1558295504352788506) (lf 3195149)) (node (lf 6375596055) (lf 516127) (lf 15772442787) (lf 3342673)) (node (lf 2751782947) (lf 1468216364308684866) (lf 7449960491) (lf 116558433779736)) (node (lf 12684992677) (lf 7449862223) (lf 679987) (lf 136354072559706))))) (node (node (node (node (node (lf 141841429446674) (lf 138553766936676) (lf 141841429446674) (lf 141841429446674)) (lf 4228259887) (lf 13893198023) (lf 15168323762)) (node (lf 1237015) (lf 101716906541208) (lf 121510733439179) (lf 3162383)) (node (lf 14966595743) (lf 4228341791) (lf 13134550210374361710628) (lf 3490133)) (node (lf 6912598055) (lf 113263121064130) (lf 131407411962027) (lf 136349643374616))) (node (node (lf 1679517) (lf 8781505959783715651750) (lf 6107603027) (lf 25502392380)) (node (lf 7969714099905612644488) (lf 103916399648923) (lf 139103053717709) (lf 3244315)) (node (lf 10805805208) (lf 175926021685280) (lf 13208364209366475784230) (lf 3539301)) (node (lf 128104447402149) (lf 128107132035269) (lf 1639378441197944876) (lf 116560312827956))) (node (node (lf 5570224147) (lf 12550840499) (lf 1531270608053633044) (lf 140754603065566)) (node (lf 120407194820755) (lf 33539064504349) (lf 140202699612367) (lf 3473717)) (node (lf 1351717) (lf 15235375299) (lf 57731273269289) (lf 3506547)) (node (lf 129204361732267) (lf 129206509478091) (lf 16040911055) (lf 138550948364346))) (node (node (lf 10182836931263069331474) (lf 103916265447573) (lf 136903762026649) (lf 3350935)) (node (lf 12684894365) (lf 139100905971869) (lf 6913024035) (lf 3522881)) (node (lf 125906229436579) (lf 125907840344261) (lf 15638241481) (lf 3506557)) (node (lf 4094009387) (lf 14832738507) (lf 17248886993) (lf 138552693194836)))) (node (node (node (node (lf 13020446866) (lf 138553901154406) (lf 13020446866) (lf 13020446866)) (lf 7449468967) (lf 16040714439) (lf 3080313)) (node (lf 10201784466) (lf 1531963) (lf 122610245001371) (lf 3293455)) (node (lf 12819095703) (lf 8523341871) (lf 127558718603460) (lf 3490139)) (node (lf 127005338427555) (lf 1646665) (lf 130857656139946) (lf 109962437656616))) (node (node (lf 647215) (lf 11879702701) (lf 6107586579) (lf 140754468700348)) (node (lf 7969822190145161560200) (lf 105015911211163) (lf 1135028616763703452) (lf 3457321)) (node (lf 6644097059) (lf 1597507) (lf 131407143297191) (lf 3539303)) (node (lf 128105521160357) (lf 128106595131529) (lf 61030076833839) (lf 128654940913716))) (node (node (lf 14161191059) (lf 12550824083) (lf 121510599237829) (lf 140203706269886)) (node (lf 981871590655615122) (lf 4094074925) (lf 139652943790238) (lf 3408183)) (node (lf 55528894275619) (lf 55530236715075) (lf 66527500509225) (lf 3408249)) (node (lf 102816082649251) (lf 120410416439491) (lf 140203773485287) (lf 125357748158536))) (node (node (lf 117108257235091) (lf 846777897163571348) (lf 136354006204568) (lf 3514795)) (node (lf 14832607389) (lf 1135011022429847708) (lf 15772459235) (lf 3342663)) (node (lf 125906229502117) (lf 1026932878649893058) (lf 128108474212521) (lf 3408255)) (node (lf 368677) (lf 990906280989769924) (lf 140753462165680) (lf 1884262)))) (node (node (node (node (lf 110512261243017) (lf 139653681234026) (lf 110512261243017) (lf 110512261243017)) (lf 12819243183) (lf 5436465225) (lf 141303956185273)) (node (lf 18143619768341) (lf 11584834534455804051498) (lf 999920078253801626) (lf 3277077)) (node (lf 1318945) (lf 105015844126878) (lf 127558718357668) (lf 3408225)) (node (lf 126455515504802) (lf 12101532530700077023300) (lf 8389484645) (lf 125355600674856))) (node (node (lf 1695919) (lf 1466419) (lf 14295916691) (lf 69826438225983)) (node (lf 10404224882845128286226) (lf 855787295844155546) (lf 6376087631) (lf 3309867)) (node (lf 12013838499) (lf 5570617411) (lf 1071984270166769830) (lf 3342701)) (node (lf 8560081976655523119240) (lf 8560226109437932765320) (lf 69826438291503) (lf 109963645616186))) (node (node (lf 12013756563) (lf 33538661720085) (lf 990910679573217476) (lf 17249050873)) (node (lf 4093878299) (lf 8389107741) (lf 23622975520) (lf 3359035)) (node (lf 55528894341157) (lf 55531042086981) (lf 128108608659625) (lf 3506553)) (node (lf 837765199746654370) (lf 981897982156300482) (lf 140203773485231) (lf 138551887888456))) (node (node (lf 99516339658901) (lf 170428463464486) (lf 1558297154224275530) (lf 3211529)) (node (lf 6375612447) (lf 4228341791) (lf 15504007363) (lf 3178833)) (node (lf 1026919682631049378) (lf 1630279) (lf 136904835670185) (lf 3539327)) (node (lf 12684992683) (lf 6375989323) (lf 140753059315888) (lf 2080894)))) (node (node (node (lf 368669) (lf 16040452267) (lf 14027448521) (lf 140754200232120)) (node (lf 1261025489527668744) (lf 105016045559987) (lf 139103053766869) (lf 3424537)) (node (lf 270365) (lf 1144019321196232862) (lf 13208364209916567371846) (lf 3375461)) (node (lf 10920940888539839889416) (lf 128106595147973) (lf 8389484589) (lf 138549740404776))) (node (node (lf 1812111379) (lf 483379) (lf 1744981) (lf 1720444884026638398)) (node (lf 102814874558611) (lf 4094124085) (lf 8523603999) (lf 3309873)) (node (lf 15235080355) (lf 15235326147) (lf 57731273498697) (lf 3482023)) (node (lf 58827831861283) (lf 1663051) (lf 17114718443) (lf 125356808634426))) (node (node (lf 46731190509587) (lf 11363464594523139899412) (lf 990909030104334484) (lf 3195139)) (node (lf 10537361557) (lf 139100906021045) (lf 6778806339) (lf 3350935)) (node (lf 99517145063587) (lf 117111747289283) (lf 136904835915977) (lf 3375485)) (node (lf 1053944579064422562) (lf 663629) (lf 17248936169) (lf 125358553464916))) (node (node (lf 810733705035423890) (lf 101716973658265) (lf 12765570287405265141786) (lf 3244301)) (node (lf 6375858207) (lf 1040447) (lf 8634112179769926238370) (lf 3277139)) (node (lf 56627600613411) (lf 113812943986883) (lf 7181459531) (lf 1245208)) (node (lf 846773498580123812) (lf 14027448523) (lf 203416228479026) (lf 138553095848026))))))
set_option maxRecDepth 524288 in
private def p2438848 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13524f7c4e30b56264236ac6e90da9225e44b896493db1d4c3b8863a93d713bc287489789b6225a4b9c00b00a225ca4f4c58b0575279e02b80cc92f325e42c647518ea21d4c3b8890a93cb194c4f1c5c50c8d278648b863c93bf094430349dd8c1a1d3c3b0c7630ec224024edc2bd117d276612388fa93af22f436349d58972274e4c2861293a30efc2c649cf848e181a4e6c24b0c0d272e2b388208e0f1d4c3a8860e8d931c1c364825a939315241aa866f8cde110a21ec009001a10f2345c68b006122f645e860a938f13b44e2c5510a1d270e09084d691c7238c26a49c185be25c238dc71d0e3526fe00580cb12e526f62df864e937718141ea849b056221124dcc6030b1926de4178258936b0b2431349b38866181a4d8c5a90be5256626d8958935f189c0aa87690d9609624d6c07b015d26ae48286269353245c31c49a78c4e269645d871690e313f443849a3847209624d0c2f30c91267e03a8272933b0a2403d828c93372604303499982aa141a4cbc5870575265633987149327018c12e4991830614824c7c7710da31d4c368498d8ee2262e3a9872a913f055412c889f10ed22ae4558444931313d42c649878c1e26163a686738ce61dac47f4983857e0a624c0c009001613fa335c1210c1e1354335875092ff0af4313497d824213524bdc23904b525e62d4851e91271524449887692ef0af4318497585021872416c5ff105a18424b9c3d9093525c6329862c92df0be44b6c121064d25ae329862a8dcf0c9c338c6710dcd25a62d5851e924b04844924967847e09e24b2c53d0c15258e29d860a92c316ac290495f8a96182a4aec27703360c924adc2f504f125660c1852292af01742254955885210ac4204953907a09e24a8c5590cae18724a7c6570c55253624f862a8cbf1d7432f494b82420cb24a4c11f108f211c0184947847209e24a2c58307ba0f024a1c5ab1215220e08e82fd06551ca6441872892830afc193493f84760afc12c493d884e110a33dc67b004524ee16988c4927322f4307465d80c6111232dc65d0cb516e601885b90d1e1c4439d42ed867a0f941b942eb85da009417549378866125249ac4db09ba20342de881292671d7c339876b106d24c61f4850e925f17240c7853290eb21d41eb492d87da0db2495c3ed06e524a62e485f4924f13b428949258022027a491c9230fa215343cc49238a7e15043c74849894a2122490c3830a61247e2ad8532923b12d447f491b86ba144a48cc1610e0313cc28846698e0219a438b84d4922f1dc439fc8dd0c151bc639f86f0922b13b4287491382ce1442488c53305ea05ec13b490f91461d3a337c7070c1a19bc3ab490d83fa00aa485c2ff0c75242626c817b0a65241e141861c920b22643af49038b7e21aa480c2d30c4d23fe17f863c915f05b445748fd85ca18b247dc4ef0c0d23e60b685690d2313bc28843f587e60fd2333c0310cce1a4247bc6030b1d23d62da863891e70b7c31848f181960aea358c6710d6120be417862691df1dac339871f0a0d23b6015836b0a2920be41786c491d720bc38143ad875a145a474c4db0a45239e2ec864691cb135431c88e391321c52470c221007119ae335871891bf1b0c37143f587ea18e2361c7630d851c862a186108dc31d8c39046a18e3a1a82293c5ab0a4d1b36366876d0dc1237633587508d471d6c35148a18aee228246dc1130639236631e83fd0c75235e12382b491ab00c405c86890d4b1d7435248d391a21b0244dc60f113618f2468c6730ed618f2467c2df056923361358514919705b42b7851091930dac01546c78586189a357c6c7033e19b633686ae918f171432448c5917e183a461c4a70c55230630888bf8c4e22f63a788bb8ec61d8245cc6690ec2189a45bc5590c3522d625c863c910b22140cf48b385be18b2458c16d0a211b2e33886ca915f15a428848ab91561c02456c6c3115719a4454c74f0c1d229e33787068e4b111c382c7250e7e1c12452c7070d931c7436448a38ec61c02450c2810c41025e1698096913f213c363489d86d2145a44dc74d11331db43b548978a3e21ee43d874c912b141c449c85d0c210dee1bd851e912318ec447c76b0ce622363a6860e8daf19cc36b4885910a1aba445c5530c351bb63a586ec9113138c2ff488789da2082442c66d0eaa1842441c6730e9a184242dc85b0d85220635486b58e721ad243fc23b0592096243ec2390306097429186c110f71db4394487987da00aa43bc3550a0d21d61f3862a812f08e43b587710ce619ac36086e10da2096c193809704f121ce207886c90e307542ca486f8316158429a486d844a00e2435c6550c8d21a60e782ba90cf1814153849490cb071415b48638696110a430c4f30c0d217e2e586530c8d2176390885b8ec61d3a42cc6d30e5b1cfc396485780ba111242ac0530c0d214e15a8113092921460658494909f19b4392484d86aa110a425c06108892126251802a908f1a24330c0230cc219f232dc65b000d211627d83d50b25210e0328841800e008c32d875b0cf520fe13b883d8e9a20ee3b686cc90730f4c2638492906f0c2431d4835879e0d22419c185030e001c018865f0eba1a22418c689006120be3358764905b1d043b6874c90570cfc19e858c90530964413c1470a2920961b185149047057c138482186d2143a40fc07b08b9) (q (ReplayFast.packedGroup 6 0x1b64368823b08e618b415e825b0532018403180b90d4e1a6c57e4ab38f262be431c4a8b88d22aca46fc42909d21a32352c06312da237c12d41e589fa072c2c7402f8eee19c43b786d90ee21b1415f82f908e6282c16281e5005d0b1615f811d064d0796162823b03ca2a2a017c7710d8a0b1c3bb86710ede1b6411d82f9057e1a94192829904b600bc01f86bd81721aa435e822c858f08ec1638b1580ca096a352c7770ce21dbc36c87710d8a08ec17c82bf05320a5c12d8325007e02e410186a49627096c06a829896230f742c14b0f8e22163a586c4ef0a292c2e27685510a212c2630780d38e9e1d6436186d90ce208ec17c82bf01a52c1e4ae8b070fe92b3e3bb86710ede1b643b886c504760be415f8ace960f25343ed48d584162352069c25b05320c944b68327007e034c11580690d2a1a2a566c03f15992c162048a0c960716cc31d4b018aa6143a571c23b15c511062fc84410a0d1c0e1aa870295ff10a4215865a95fb022c13c4afb885e198a57cc7710eee1b14368867105f20afc1928a0b03362a9257bc54f0f9d2bd62d5883695e713a4578c42d0e152bbe0a3893e95db16ac4d44aeb8832134a574c34b0a1d2b9e498842295cb18344064ae3858a2b860a882588ee71cb43b9883695bf28bc3154add8e36134a56dc6e90afe11da56cc0ef09592b5e0c88ad5826614424c7ca8d0612060c4c7495d92ba1fda569c1470a2125764ae87a8931f263c5524ad183062a924aec23b154e25743c94acf84b60a644b6832701a600fc07a8acd817201a4565c6950d4d2b261848278958f103c1c34ac589da154c2984ac38aaa143a560c43506c60d2255fc4010845257654687710eee1b14368867105f20afc4ae8a0a957b0c341858846957722b439c4ab980d2001c34b4ab78ab2187255ac771047e1a32559c55f0c352ac611c870a911b1a144464aaf8c1e1fca556c69b0d152aae1ab844291a70be446987388d4b1a944184aa990621a4c0334739857e1ce2553c7f709721faa552c23f04ed2a8e0e385908777100c20683ba95430e941d585f0953f087c1118144953b063c29c4a9b83aa163a54cc4090b192a5e2ad8530952b04440484a93881a0e324b0c4e312c12a4608680cc951f205c2cb8808951b0c2431e4a8b86120a5a4acc8090f4225644084a8980661342267c4fd0492181a265c4cf006a132a543c43509f6181a542c11101252a0e27b853095030924303813904d929fe1378275049205ca510c45d01da115a3b6c24b086e181a3b1c1f30b1d1d26004824b0e911d762c785150e2304d4388475382aa21fa3a5c4830b191d2603a874784e209bc0fe81728e8b118c3a0c55f0c411ce611d815504b11cce1ea83488e3b15ac310471183ea05c236fc23f05ea060c13b86cd0649008e36f802280631c4401846818e721a02332c7390cc9001e39c80068d7b1ce435e46638e96198a356c74b0d591a6e3a5869a8d2b1d2c34a46798e9619e2387c75d0e651bce3ae86f28d671d7435946938eba1a4a346c7530d191c2e3b18a208dd31d8c38546d98ec61b62342c76d0d091b7637486dc8dff1c7438745ff8e9217fa347c7470bfd1a363a285fe8d0b1d042ff44318dfe10c2018c68f00611a06346803080471a14011467f8cfe008a332c6810045001e33280068cc7198c003489f8a9a227a4cdc057133525ce21d8972937f10ec4df4a2b89b628aa536c4ef14d9149e27185268c470a143114a57850a295a467c247119d24be27c892e90df13e4437417783ea05da506c3e5141929f607784b314f700a4178488987a6124a3a1c7630e86222253cc3d30b1929de2f784050bed29d61e984f50ba21632539c3d3082529c6187863a94df005c05746c58ea61b12398c16b0a211a263b187308cfb00c4344875d0cfa167c2ce802294db16341f2850e94d7043415a4a69839a0aca343c6870061299e1f6851485b30b643134a658422083c13b4a638622298625f863c8d07008c388868294bf0d042c6465f8cbe001a47bc8f705652976103820504ed188e2bb84690c4505de09a817694b7005c0524a59827a04ec159439d873a143a52bc01708d202b252ac4690c41294e0fa82b294a3165c3f14a4f830a139c2904a4d86ce145a525c5ab0c7129260e682b6948f07541594a45848e0aca521c35d0a1d290620a85f0947f15b430e4a3d883e17c251dc4210be128e63b88638946f0d9c28749f18436163a4cdc05913350c6e11f830905310c6618d8033063127b63b2871913e2189a395c9ed0e5528d61c38401081e17c2519c21f03b128c642d8258945f12a4253802a945b009c01482e8945714f4306887b0a4528a6138826d01d60202513c2c30f85289611f8a2385ea09da4bac57312e928863a185fe943f05842884a1d8b9a286e1898648909b109c4264a198aca145a50bc1fb05d1285618b8a13842e17ba508c317141f085c2f94345892a125c1a283d88eb7136c26e880a8d0f1d6c3434a0d867a0f62505c23b04b11c1622187050a0d216642c8276941319443234a078242265426a4a058caa186a501c1d50b2528062de85308e071d4c38184428ed71d7c3b6876b121527fe475844293fb1d4c38149fb87aa16324fcc5cf0c8d1c8e3a987228d3f1d4c34f49f78b16126a4ccc4db0a8226624bcc37712f127d62ef858c93e716a448549f181b2) (ReplayFast.packedGroup 6 0x18f25ccc03f016d2e5e2b48516972b10cc22f4a618992124a162c2f705890c361868a6097270cac06c83249723053c5834b8f82ae0b3c12c4b8d861e299431d4b8b83a6163a4d8c2ff04ed140e451870b0a06110a383c113021a0ada355c121064e1c1c372415995fe1aac0ac44e18a6a17240c841a189b6060c55286d30cda1bc439681a10732148411484151361137e26f84e10cb522961aa887704ba17e445246c98d92112a5c4c2850c3d210626f84e110812e1e05780ab0206048a5c2c5cf0c912e0e01b83169703042c24d4b7f881212625bec10702452dee03d826e96f30b94173802a90f318b431582e505ce21e25bbc62d0c561444077890c95bf0b8456f4b75884e19725b9c70b0d9d2dc6116832c84130bd43e441c1856a07dc15d412d841204b40e04b6f8bf60962500c4f514012db6270823d0e152dae3308b6496d313dc5b3c4f9001d2d961fc80ff10612d8e13c820d04f52d8622d845d01de23225afc56711392d762de8532938b0dac4e244c1898218e25adc42708f12d66024807e96af018c59448a790b6096a2bec6db0ee20a5c2be863a8dbb1b743b4468f914e1a3a5aac39f06760dba5a9c341080e0e1a452c8a5088d067e0aa819e8dfb008c37e4ac389da2b0a5a8c2f9164e18f25a7c5590c412d3616686269693048419544e789ce05fc2904b23867a2c761f2836e959f2b3c3d44b13892a25dc22f48878aaa221a567c01f0fed1d4e596875289d313a42d24a67824201a2469c4ef14ce13bc28a85110bbe159c415836c8e3b00f404543078866127c22d4149860e20c2017c4690e39007e3c9802f059208ec469830916461f6c4da875f0dae226414c863d11b218ec07d823b0ebe1b5c14b820b05321d9436280310d0220c435b86a9003e10ac58380b902922c72566c5110a2a15ac1b648d3805e0b2411d843f11a612e425f8309159e2c4c4da87650ebe1b1436b825b159a0a62567cacf13692d0e2198aa6959f1da44c7c6711669234e21f830916462b3c31e40d3936a2694269402f81a600bc32b87f48e8311a43a047fd897223fa35acb430925034e01780d30c4a1962163c7110b25034e4c780d3111e1f943ce876f0dd21dc44fe823b0d6a0b1c3fe84270e1611dc26c83bf0afe234c40988050b261c4443185148d6b034c4c7888f0f3a1f9423986b4931f034c21f898f09722b3a4c7c0d316921e745a6898f10192d363ce87710d8a0afc4698a0b100a051c5854b4b857e25b25a4c88f01a52a3627e860681a7034c5464b47821a016a5a1c10d093125de06f804b00fd034e06987f28fbb037c22f479583062032069c7f50c1e1d3c36c84b9096a1f7411d80d30f2a127c49b80b105f225da069c60f097a12fc3ee843f01a52b8e184883d8a8a060c306883d154925de4bb82988fbb2b8c54682c789721e543ee82c70ff92c262d48b4295c72a3411d84bf097a2b8c3ce87910c1e0c2441b8ab30e9e1d3445186c310762ab45528a6500c61974418825d02522c1a571c4bd097e2b8c584830916312b8e25e84bf15c62c2658487e495c712f425f8473061220dc15f8ae2963308ec58c4b45852e2d0e0de858e964f2c9c3b74b41859607a414b4b3f861a0c2c4184ac9847e2b2259ec2f9166900be01787a8967701cc0784b398a8a060c41fc83f0c192cde1f18422966b0b0c4b64b338c1e2cc63a78b2791761b1a017c7f7164e00bc1848b230fd52cbe07480ae964712e45914b27964e1fda596c6cb0ed226d2595c4db0a82141a594c8ad04b52c9e239802f06122c8c589823b059212fc25e89b50eca1d7c36286d71132096c14c82970c7600fc46a4b258db20a62589c23b05920b643b2875f0d8a1b5c5894b238c7a16043b74b218e9e160645d89b484bf119c3bf41c382922102098c6a90171007e11d87650ebe1b1434686d705320a5c09885810386007c0a880b900c2097a58fc58103852c76032825e909710ac42543f5897a0fd2017c02f0f51017e3438831160e22ac221835706a219ec02f865e96372c1c337402f805e1fd2583c4290856197a4aec13b03ad0b1e307874f0d860be4163893e805f2c1c4ae802f0fed2c6615f86a495f311a457c433586aa153422185f910ed0b1e307874d113218f425e84bf0c761d3c36182c70db2228c0a4823b15662c642148443066a1c2a58cc0070cc61aa434580b904160a7258bc6870cf60d5c2254ab38856018445548df91ba1b6a017c473156600bc46f84bf097a0be435a863b04760afc3528ae384762b8c360883b0dae09e4556804505312b8e11d82c704b601845568ae30d9d2ab613c8a65155a022a571c6d90532235414b48df88e61ad454643f587ea134a35ac7710d8a2b8c163823b0eee19c43b786d905f20afc162832505320a5c505825b045604ac03080b90d4e1aa433186b511be070a017c23b08e61e7417c82bf005e183c31d863d0e9e12fc25e86c30db20b1c12d8299052e018446a4ab38f262acc58c8b1b096a18dc14785a9047618b431582bd145a129450582e90d8207ec0fb86d7053202c458b87ed0bde17cc2ac857108460ffc24d8591084a1d6c3424b1b8f262c6431682bd141619cc3604b19851e18b431584a505d218b40fd81550b522c5c3f64881817222040e14b178aca17ba57ec4dd0fe12be62b5861a956720dc55984bf05f21dc436282c70ede))) (q (q (ReplayFast.packedGroup 6 0x319a68bc1cb0b25091612286849a2b173c3274d1399ce181a688c24b001d343e301827099f713b40c58cfa9a1b13b429885390aae0642685c16d0aae1442684c16904e9341e27685570a65341611081909a07194c66a49ff86aa27fa680ccd30fe11c962e6872499ff0d8c278850e99fb1174510807e94a31f9c52887de8d5b17143564cfb8aae14d267cc4f90a7233de2e385c9007121b6208811310d933d62cb880099e70f5464b4cf18baa193a677c401070d33b60b3827099d7007423580aa99d308c42f84ce784963396124800e99c716442c6814303ad16c62d985b099c317a40ff4cdd99ba125266fc433126e337624980c3079a00aa66dc43919b310ec0074a6985c229a266bc4630ae2281266ac62d0c56129c5bc4ac78a662b1c29a4cd38b2e1fb20e8c1d100713346302816305ca09ca661c7f705f2226a173ccd105ca0b9c6614cd18c0a09cc2268630999f0ae408580ce999b16ac3f74ccb8c4e1fd2664c631198f0b8c662c2e10055330e30088ec9983194c4b58cbf8c5a0b845174cbd8b2e1fd265dc26d133a09ca65cc5970fe116e631d88d90b71300e0f88c02996f033c015810b05c232d60e482b299670abc6484cb18b8232be2e18038995b170401c4cab80de308a654cca90f2e15144004ca98a7a152c3cc4833885210ac4194ca7894212740154ca58c0a10d421b82711947057c0074ca180f6039c0748b7b0c0a116a64fc4f3001d32762638a6b899200e2430c1fd01de0bba393c6030c022184278800e8d6305b41384541822629aa190c1830a82136c0aa85070e3e1c9c41d86b10d9609dc0ce832104b1326e4c68c169933127424c4c978b26163410f81d6992716346498590992b16fc2c685910c92324e27e8c91843a075a647c4a316f218b2646c0ed04dd322e0c185470a452d1e301860102222d1a644c40706820f5a643c00d07a20762642c24f190709340074c818bb6193a626c109189931fe2a8853298fb15542994c7b81860ae263cc1cd0b1d2e662d587ae81f711f423b80fb173131de2e5864698eb08bc2f94c7382f6305a638c10f00b531be2f68c6d87fe2cda635c08d001d31a60f9823498cf062c0dc4c6583fa0aca631c90511fd31862d5872a98bf0f541c34c5d8b2e1eaa62dc5970f5d316611f87a298af0f9c1ec4c558f7e05543c64c53821e0c5a628c49b0926038c0664c4f804a12ca626c0510199312e3bc832d0f45210e214814f108519a6176849b0926038c1f684b28cbb0484334865c989303ac1784c47843a163a622c22300712e865d0877e803f094c00f44af81be00aa255c4ab004e12ba5edc5fb17b5007e31a801e9533104454c496989c625a220bc5c9082d2a7627c8a9c940713f45014ac189e22b024aec21b12b92f2e09a8bca9243248401c4c4380de016a417c82f134531061a58516987f00240b38a28987b0b4c4d14c3b832214d261cc24d0c0d252608e8948986f241c2364c35801201fa357c0110d5e264a619c43d0c0d30c603d8c2f84fe09c2616c46718570a143104c2985fe2f5a613c13d0321309609a81729847119422d4c2180f609ca537c27f08ca01ec537432d85ea2cd2103c327065a081c116491f8b8a247a60fc5b70c76083460b49db93b6182a60ec00b00fd306e2338b4e98330f7c26b4c1789b61482395c2ff09b615040c1872b0a413056065893698270b5c313435386a6110a608c05d1155303e0e188fe93a3274423b45038aa618721acc50306b1303621c860690a310ec4284c0b82ce09ca604c3010b6e18ea574c8ff0ee227f4574844291d723ac5704c0787aa124a602c23f12b5046e08d84d4871b0d0c1c64c0383da0c92600c0cb05712ffe164825a97fb12d44e94bfb80de11c237ec6fd08350216234846301092fe609088e297ef0cfc1b94bf5819612625f9c33f06dd015602a885497e309040be89b097df0e1c2984bed815a02bc024809297d701ec22d4a4585be291258ec82b16392fa63e489ef0f852f9e123826d17cb0b6c16e802a97c714ec3484be18626175c3274bdf85020a0c00c46ff8dfe1dd257dc42d15f52f76170862c96df1c8c3628b6f0a0d105e2ae818d0a65036657584d309aa105c06c884697b72edc120866297b3008c39b85a496ff10cc5bf893697af08e413b4bd58fde2b443dd4bd381de038c15b4bd188ca029a5e7c3e507ad2f3607080cc913712e444d4bcb83ea075a5e4c239146328c43064b2d89ea173c29c490f84de09cc140817281ef03dc04d4447921e111a43fcb2d10fd229627a85d317151c9632986488a9b15341aa872502aa22942fd8876978f16ac31d4bc5882a08a42f84bc3974217f432e4bc189262efe208858c977b1754263864e9777193c2ef864a977322ec3714205841a08141924bb7848610ac38543f389ae0fcc20d4bb585be09ca5d9c657116d2b862138444859f0b3c57041eb859e09640f583249763063429b46ad8aba14ca0adc6ad02b52ebe11a85f2975b089418e4b1583a60c4c15d41c385a60bfc11c87710eee066e36286d10ce2096413b819b05a60c920a8c15103850b461688b1492830bd44a04bab8206024a5d4c3510cc52e9e329864a97430b4c5d04ba58c3e186c2b9828697470b4c11c8ba180c62e7e12d86c5173b1d9448048a582aa15344524b9b960e20c22d8c5b10d0d0c46188827901fa) (ReplayFast.packedGroup 6 0x36bc6c7836c963b2c740bc88ef1af2362c18f817911de35e46c58b1d086620e401c4d7b8866124c24a8b231ae635ba58ec17911de35e46c58433044a284458e83ab074e116c6b989371af60c626dcc8051b6f141c6dac6e11a6935e61768d79142200e466d8493153210445fb80291925363e0148c96942308945518c9291df05e4477850d142236d46c74d9590a236ac2494d8f9b2a363c18e4db5806e087410b8cdb141a2fd424c800f0546030c1b08dac9b6700e42048bf588762fd26cac313193a0c4c6c788511b5636524cfc24b133d36c640a880f13de1e7a5f4c7c117d21e326d7c3e5067a0db25eacbd50f25284650883189b5b07fc0154b8396321e22508cb830c8a363c2638d9f0c8628426c7c035141a35e2592cb250e9d260e11d89829aef2b3c3e44d27857e2d5a5c1c17919b61254249810b17062832477cd87086635dc0bc8d1f019636ac24984b5054618c406182af1b160bcc1a58dad063a2eb46938217001e0cec1af833f005607fc6c78539028e14ec2b98a8f0eb618f44778d809b5b0c4c6ca4dab867a003a62acc550f452e665cc87ac9b530cec1c34d779aee0c626d3c8150b56203a6d2cd9f0be6185432c4d779b0e347c0858d77098e19143218d9f1b47283c01c4da184fe09ba6cfc3a707d2108a6bbcd871a3e042c6b9843309260f9419e8d769b3b17a42ba817505d607fa6cdc809102e13746a64d97855a181a6c3cd8705da05e466d849901960ab46cb800e9b331b444a34d97867e181a6c3c1791b0e0bb46bc831f05da365601c8d89898e336c2494bcd979a18c26c3c2ed02f2336c6c384929ae7012c6b94d87842e08946c185f30c860c626c1c3a707d20dd25a4c8951b01185e013802905dd05e65a481791b1600e46c38d831b12185a6c1c4f30a1a360a30bcd87169205e46c580390626347c15186310866283424984b5049a085c11282f30696365469e86170a7615cc6b24a8185a61eaa30bc00d0c2e15c42f983e906dd185e30b8a809b2b361c0bc8d1f054618c42198b49141a124c6c580390626364e1798d8e9b2305740ff4d8f8a7634da6c3cb4902f2362c01c821d044a10cc6c384f306d20dac2c78a0d092600e418c8217044a190c6c6c4230be5362e089810b126d361e6c38d8989fa311a6c3c03302f210cc00680091a3e03346b980271aef35bc1b74179969200346bb817909e614346c180390192044c24b8a0d079a36162b3836c9b0709341108d5b839e051269dc313073f0c5401c41799aee2d24006834b06e60bb41b88029073e34ec2b8811300720c4c0e788e1049a356c4798d83028a15d40bc4d838c0218c415184989ab714ec1798a031a6d34ee501824d05e634ec24b849301920abc300803911c208941898145153a051c2b88d5a9b031e5c4008803178e26344f74d7d92be1e826bbcb491aee159c6be4c47844a311a6bfc7a110222ce440d4d7d969235dc1d3800d06e60bb46bc80271afa0c626adc53b1ab535f600480cd092e00e46bdc217044a190c2f94d77801a0dc41b684f30a1a009c1f28d771af3044c08584969aef002401c88e1019a087424c8605028935d63df85970f8535ce06f80cc9ae32b3c3e34d6f8756116a6b6c5391ad304f43034b499692359e01b8035062d111e223860a9a7f138c2904d37896a35825a4c037049a34dc5bf82af169213cc28685690aa234fa5a4cd3716fe0a8c3188433001a0bcc1a5853b169215c42ac836f00520f941f48a031a62124c25a8d67028e2a3c6b4875b0e4635ae28387ec9acf10cc2498411096a280c5bf82a30c6209346b34d698ee218f26b3c5590ae600dc179853b046a17cc30b826d1acb2a3c31e87710e461fb43fa8d638eb6355628385970f5e05543cd4b499a6e2dfc151863105e614ec6aa8b49096a10245018d61951e27846af4b499a6e2dfc1518d550866003429d8493078a0f4c20583ff06de0eac2ad8b489ab72a3c6ad8d5e969318c4179845b0cb217cc1148a8f1abe2d246af86130e9a237444c8d61102a2f1c4074d618c7635642cb8b9d0f5d2d2603d8b490c25357e40988050b2e20625a4c74d0eb222643388b491abb2f1c3f74b4996921e126adc75b0c1a1d3c3a686e11132141c31d8d59900616ac4004d5596fe030c2198035001a34c41e2836f07560ebc2ba802b0246116c4ce8bed12ee058c5f34d37806e00d46aa8d370639355e40d866f0fd134de2b384c70b9634da6aac00d05da34c46a14d4d9a9a1ed26a9c60b10092a3e547881c9a63131c2e58d309aa322544034d4f912a20226a6c81b0f4220240aa88949a9708d46a4c6590be5351e140826c9a8b201c407879f0f660c8611c83208eb71d6c40184e31001350e01b8d41806a0c7269fc195028934f627c86069a77125c15186309a7308e459c4d378a1a13cc126800d06da0f941f4849708260abc1c4852d028934d63a78d338c161fca698c49308660dcc1b883e9073e104a697c3a507d20db2696c0c301d60ae2695c02b1a530f342c64c7b97ca31ea084c10f02120aea693c2210639301e084805101251ca629e8729182d0c1621c8c0682930c140a44d258302348e2d785209a430d5437088a30b32210e43b884b0896210c2214bb5848e2ed268fc43316fe283424c4b2988be01745944d1d8be617b410981f30ad208d268dc4431a33109c3f54c6782be)) (q (ReplayFast.packedGroup 6 0x10162ad85c516460dbc1b886490c9e009c0148c990bd2132426380cd13ce002401c81dd044e14ac303429f9b0e189c2cb8a2683671b4446e8613154a1f120bcc5eb0aca06cc2f58dbb08720cfc0bc8de9194e32b46d1833b067a101418e8573042e181c6c5829e880b0c4c6f18c0f10d6101401c4de98bd605e41f68dcd8ae20dd26ddc5eb02f20fb439f4d8b848e37a239fc5650ae20dba2f5cd8b036610e46568da30bd614340bc873f10920b846dc8971063936e610e821703fd1cfe2f5817907da06cc6c5833d067610e46568da306c61cfc21c83131bc600e42018d518936038c2594cad867e0cf421c8593188e20ac157849b022636ea607c313181d17ae6c5833f067a06cc0bc8cad194e37940bc8cad093e0d2c0d98d8b067a0cec653835b0872368c2f5873f8cb2373418e45eb887214ec1898de3007217ac2f3840311ce126c2bc875b055e0a8c0ff814702d236e46a8873f112a1d946a7c9010f5532b66c5833f067a06cc0bc8cad1092353c6f2c1cd0b25353e65681b302f221241f683750aea156c6c18d8b06760cf421c834b1b460b846f1853b063a0bcc10e821703fe051c5a488051036204c3ce8c6110192d263ad8b491a9d32b60d98d8b067a0cfc21c8cad1b2f365c24d4d93882600e2656c1b31b160cf419d8d831bc60cfc0898d93188e32b44154de386260c5401c84c70b96104a6c5c17907da362c6e3c5690aea0dba6d1c1131b452bf657e87ec9b7f202c69c879a9aff1ed411c8d7e9b1705e46df849f0366378c28685091b8e329c21986591b9a0c7401a80c9022637946c54deb913235743f84dcd806e37326f1c17907da0dbc1d38dc71b7e329c24f8455086606cc32c8a0f1bc60c7408780c90226368c6f386071bca37a612681749bcf180c27e8dc29bcb0734303858f0bc60a7a6f1cca71bc3091c5f28d4d03ea058c6efc2b91bbb032c0074dc79b7e371c21981b31bb714246eccc850c0d371e0bc8dbf0366128418a81230626329c24f845507da0bcc1a5836f075e37640fe81f50aea371c123826f05720a346038bd09bb30c5418982f31a9a371a539c4c70baa29ca6e3c53b0ab615d46a28dc7039a16fc6ebc59107a600e26e3c7f30c161d3c3708d6310021e5c69c87aa9a9b091c6a64dbf82f22f76496892a863f2f74424429f85560a7c0ff41b3863236fc18f850902f2371c2b281b29b8f120c322858c8d571f144da87b0836705e46df8b1d063e14246238dc706d21154227849f1bae3764179853b062e314c3558105014e06cc0544dd99b7e0c7c2848c4705e614ec00e86ab0512314c0554dd782f236fc58e8dc7063e10cc2848d10963b10e458e4dd583ee18b2688c607099e344258ec00b07aa2c726e6cd9f141d36fe18c8dbf098e367c3218113141e0c5a6dfc1791b9a002c21c8dbe9ba31f8c6e887e88d931f143d882c90d91374e46e8d328d931f943e287870f62018c11d86c89ba32f1c3f04dcf81da03bc1394dcd82f20c7c2848dc70a1a3732477c8ef10793736653849f094210cc6d18317006e087410b8a0d03fe126c175876d0199372e4f3849a9b8f0c7c0bc892d8ace24b2477c62715a21d9218fc31f02f223bc2418a111b8d372662a88949b8f044c18b48ef91de0c6269acacf0f751b7616489b50dba0a5a355cd350f8e20643d98789057e1aaa69acd350ef61f143d182d30d5534d61618627117634d26e1c05b001d23be0bc831f11de0fb42df882b06e6127c2df886b0ab615d4179853b107a2b443b28dc30c1a1d3441d8bd4907b1f1c4078819107a1e7a6e1c6c70f89361e36387be95a31b4446e860d0f8a1e74568880c91df0fb44778374941f089450748ef88662c8c6c3836e863f0c6418f84c71b3e23ba54cc0a7050d0c7e18f843302f22a640058dbf867a2c7254cc31f0866368c0bc83ed06de2a6418b4da3806a042c6c5ca0d09352a660bc831f094210cc01b8033141a126c066855b13350c7e0bc83ed05da24ac5fb800b08720c7c54c849b063210e4006800b0c8618b469bcb7913bd2a660bc83ed06ea24ac6c182ed05e614ec54c8d8b0ae234da6c5c179125610e41768d8780162c7618f849a9533002c18f8439093623be08986430c8a131c6d1431f81c6042c066417982f223bc18f8b1d0a12311c54c83631b16361c6d9800e9b0f10cc49b82ad11f52a664778b1d0a12311c18f81791532044c6d98d8706ba003a6c3ca9902260c7c4778b1d0a12311c6d78dbe953323bc58e831f1532159c6d74d4d97ca09ca58ecd871b160c7c6e18b1d1b6623bc0bc8d4d06b6003a6a6cb2310da3242607c4c700712c766e184b51b0e10cc18f88ef02f20bcc1a582250626087462388a5163a324426c860301960f3459182b907562f9422d807300560b842b8853b0aea35146a6881b0f62303c3ce4d4d8c1a1d3444c863d1a993716428800e9b8705e4477831f10a20c140074dc18b7e163a6dfcc911b77104401c4c918b1a164430082af09312c76112882b001d2a6624984970c020abc2c9431f963a36ec6c588ef0a12311c18f8dbb1b1623bc58e8509188e05e46488a990c8619142c78d9f03ae07cc2f94c91988e24dc44480cd004a32442c785bf063d36ee4778b1d0a12311c6dd8a991b7b044c01c4dbb91de2c742848179060a159c6bc48898876222401c4d8f8216003c21d84949af3) (ReplayFast.packedGroup 6 0x15442b3804d0a1a14241a5853b1b5e0db46bc858d0b2616a42e081d102821ad42128d57088e34d26d6c149017a16246d64d999b321dc25e0c3d317812efe1e98bbe9bff26a43fb4da5892a12642638a0c8517006c14581b4809b1b940264795936a1eea372c4c90f2906ce01c80c100af3164015404d80ae01fc28485bf1b4a10cc41c830706d215a400e85510a76181c007804d0496014c22d828908e2029408b8df90f8a1e7440687b103060bd44a081b30dc937e6309874d1076379a02bc07f1b4a0da42198d1f1ae6116c284805708e137ce14480a480af15a400e8d730c0e279c02b80dd180e0294672cce50511379e3dd82f517a936966d28dd7884a0d2c29d87f30cde1f6a6e4c0c1001d369603f85090ace36bc1b68499004e279c30348a7914e1832024c049001d1d1e1468746843f163410f85929b3b20dc3df4d7d8bae2a8a6bdc25b0f5535d60ae81449ac31f1c41b881c9a2f048c5e84c598bae071c2c74a61818e003a495c64f0b0a124a364c2491a7916162058a0c8a5707dc13941db9af6347c22d84c91ae501fe0ed807f0a5625ac49586c91b8e15d401483e51bde1ad4658858492571804219862b05da27d2364c1db15ca01fc295896b0c5618c42ef86c906ca21765bc8d348d9314ac1b982ed0052124c35a858599c600dc268407f83b60d2c29d807f0c021094302843306e60dc417680290ab615d42c68593192e16fc09a85a910ba355c223c61704e601742c287c5088e1ee22c2c83706122b443b8430789fa07442c7407f860e076c1a5853b00fe0fb44958455194e0dbc6e383a70ab6298436485a918b21614688885c98b3313400780c7093612d40888d7d0496016a626c4fd1a2d1b265308659029217cc0f981f903f6163c3018de704e6021c56786c90f89298632c8cb10be607cc1178dd680ff0c1c0ed807f1b8e15d4013802907ca0dc46f7849916921ad45488009196216440eb845b006e08c46d244978d6a0f340198149126e044402d84971a95052605e80c718b101fe18381db15ca0ebc1d5853b029229842d486b505da161422d899d00fe12d46888d7c80ff125406f804b189a04040568d1100fd29860a481db15ca156c1d383ab060e29841b28d6108b5298601983730052352a0a4c1db1962076c572855b060e0eac0bc853b02920d9422d8b4907a635d427e858b14c200e40c9802b045e089a0a4c83d06960dcc1768027092612642c68a91096a02c426c803b029223fc3b78df30f7535f656787c513521f226b0c34b0a76358442ecacf0f8a1efc3c68c550f82183442e8b2a9aeb163c0e88d75038e00e26bac9810055358603e807518b3125c0154b498926378c24c4ae5964615e446fc5bd13110c1e0ed830707da2d541b783a714e616fc4958ca70f2a13242418aa300711e560bc8bba8d931014309874f0e9a1b8441d895b0f7e1e3462a8b2b0f81125e0f2800e860f1e541d5817903b616fc32483070c0627d42c782ed0282116c026800e860f05e40ed8bbb099216fc32487950aea0c1c1d5883d075e14ec30384d909fa29845be8ae505122fb424b836508b600ac6b98d9d0b16126224bc34b05da164424c81bd01621b24307874f0db2101446f84971b912b96572845b164b01d40074ae586e60bb40148617093205cc6b9827294c3009c1b9845b130301cc007495985ea2ce23cac17903b60c1c2df853b16460dbc1b885790b1a164424c8a610c0606f40588d7308b611c430b8da10fe6182c3a786d9080a1eec24bc2f50539101611c8c58860f156c27a8b85164627d20edc34b0a7610141838601084a1814219843b12560dcc1b88d8305da009c014855b0aea256431882bd03b6125c25a8d57130223fc3b888dd15ca182c0c1879c83b702c40668033001e076c5928195130205140a38b490f2a1e725a4c75b169222546f849818fe6182c3aa872d0fe225843f749598052009c4ac84b51ae9256624b80cd0bbb00d401985dd1a950c1e6b0852b1bf235f41d5830706e60bb424c80271522156c4c080570c0d052640487c9103620443d087e9047e060c308874f0eaa1d34370870b0e5a20ec283842912b2305c13b814b0cbe0fec0a443079a3e0c1c6f1c10d1ae535f66b0852b1bf212d4202853b16460dbc24c80270c6202c454882bd1afa15744cd4d7d964a23fc3b8876f11ba1b64309831b0f892c9640487c9103635f411f82f5164935d66ba8a8e9ac310146b08de29bfb1fb465c87f49bf716ac2cb880e9aeb357c305874d113237dc6ba863c9ac314ec54784b51ac237a46bac3091ae92eae0578749175602aa6fcc4931af60bb26fbc7c7101e2bd440a4df58f7e1f0c62a84dd0a0d37ce36c82c3063537c617c87be9bc710146f7855b0aea20f429d829f0eca1d7c4c588dd11322a3c5f48de31ab220da6f7cb2306de0fb42494ded8c1a1d543a6872d10762fa41848bd49bd30be43e345eb85f21f0a202c53b080a10cc495837112d6156c2ba85eb1079354e0aa87b2880b10144b5852b893e24aa202c52b0aea05e4202883d0a76354a41ec7c705ea20f26a9c29f0eca23746a98de38b2e36ee409895f0f3535ee2498d7b006a283264cc4ff028600e409f85cd0c9217a411348df8f7e20143d5823b0586182c46f829a8bd7334c4098a27118114ae0bc840516460dbc1b8802707da3264530899b0199)))) (q (q (ReplayFast.packedGroup 6 0x1340bc8a4711a12a7e6e383e51971291e1268a4691a30844026817911a128e61b8800e90cf14342848211027e01340bc886711a209340ea8a590289234665c848f0dca0ad2433c509042204fc2ee804d02f2178c247848d11f61b96127800e8bc712641548592891b093424643718992093c0658b151b6508462ee849307ca371c108813f009a177466e81cd092a032424983d302f2178c15988f71b160dc22f1c85110ce07f400784fd15362a7c01c4211809a04fc2ee8cdd039a14242c7850d04220dc62f181fe842304fc02685dd10ce23ea09fcc99027e352c6ad85dd009a05e41a5853b194612d458284990d6a351437281990aea371c1b883db0c622b7c15e82a90bbe17a40c4803907e21fdc3f9875b0c161d343ac889911a219c43f6889503de18e410883030d0e211c35c811f040d06260c482268dcb35146518c99027e356c1d5853b0c6212d41a582bd1b361b943d888130f3a201451c880c8dcb184c3a786e10eb626a43728b990a0e05543cc85ab0f3535166ad8dfc9947326409f804d1a9609346ad85dd075605e41a5853b1bde354c2ba81c905660af41708a8f194635142cb8868827f01342ee8d4b075605e46c0896b1b4a030c1268c9d0b9a073c15982f1045e089c09f86069b0317740bc892a999b12d466687f69ab701342ee85091872352a6a9c493092a0f94061802a9a9717740268d95160a32e2698c0c905752b962ad855d15c932e65fa800e9933177402685510ab62c8c5fa89e7001d21a640988030f5e21a43cd4b6f881a104429c49e789f230e22eecb6f0866279c2ee4b6f8aca177251cc1550b562dbc51c41a7834e089a427c75b0fda213c65c8a539aa61e7a434c155179117762198dd6891b075415d43ab809a05e4123848d07560fb422a8ca717ca294c6a643ab891a10cc02682470bba21a464c83ab08a618641b782710c0e00a409c857302e532662ee8559091a10cc22d8075001e1774026848d11e610cc43481790ae237bc5918c99140615cc29d8c61951e3184651c2ff1b01326621986b508b601d412384c70c0e003c5018c9890d3091c70945dd809a12342ee83ab08a634c45918bf51946003c21988689947091c2bc8ca30af230bc2384d318a1a2f761b58d4c8bbb1234219845b009a177403a800f10d3091c69e45dd891a10cc22d8075001e0134246843302f223cc5f5845b00fa01d45ee886907ca124c25a8365003615e435a85dd140634c4657ca8f0a76274e4e987f290d3091c5f2886900552f7612385090a1a0dac4768be510d30acc0e4800e8bbb091c0af8039039e062411882b304ce06d2246cbdd10d20dc42b8886906e2156c434804d1b060dc40bc8df10a7615d424685dc8e3f32bc40946e5900a35644d445dd91e60d2c5fa8373001e280c014871f140623cc2ee86e50c02124c2688411006e352a372c8f31406177432c834b0fda2a3c12386e5006e352c2088e110cd11b9601c8d5b153e08542f9448d90d205e40268df117ea003c50182471a621b942468c99139d213e6db87ec8e3f1d6c0a387ed151e141c38f884f11321d547088493096a18e46fd8dba9c2310946af866f1c21388660f884698c31fbc3c98c610fe138463f0879118c21f8a434c5650a1a2c2c4344d5b9ab600e2434c04d02f237c4123853b10d238443fb87f31c3f1fbc305874d1132250c3f84e1197ea280c00748698dca142402681790c0e123666d8bbb098e123443480389c0f16fc6954df1848e0f941768be50a1a0acc46b8d4d019612bc0e48daa83af37c46c0404d809a15640268e07086624b470885710e7e2c8c013802907da124c24c86b515221344004899b006e17040eb4a89806e2a2270ecd591b3921765478e1910b9075e0eb85909c3710cc5a4845a9c3326343b88777131619c45f48d330b2e0c246c04e17931a207270ac0351ae5384e28486069c2305e402686551776383e32484c9098e38362e680389c171b04704c83b1bed381e026892d13cf15c41b8492d8aca01320e8c27304da0a0c040407f8c0a126435a89e6809b01fc02681d1093e24b20e8c07f0aa20742702c6c71c071d94700c6d11bed37fe3a789d79176374a499c9330d8d23be4eb87ba83a301fc29d81d10f8a20642b482c305ea23ba6fbc18314490746026807f03a21154286853b0ad220f4305874f117625fc6e9827304ea33961258ce49ba7189c6d6c2c305a61e8a0e8c3ed0a1a14ec25987f30f76182c3fa874f117626d43d48ce71b9d013603f8551009a074403f8dad10361dce409880d0b561f1429d85690ee61e726d6c04d03a214ec3fb8d5d8c161d3444c885d8fe21eec17c8d5c83a301fc02681d10ad218ac318850913ea0f9442e41d1809a01fc29d81d10aa215a46d6498d9b6226346fb487b959e21ec3094dad8fee37b43f94d578f8a204c3ce880d0b561dce3b989ee95c71f0c571879a9a671f0c40a8b3d0f093336699874d113218e466687f0995f230440a45eb8c7a17ac2d58cae90f721ec5f44caf85f21f020e8cd5700fe14240e88433178201346cf8cae9aaf01fc28481d108662f041b5804d0a1a367c2b485510066065421986b50a7619646bc85a90bc616246d68937096a355a6d6c0c71b5a003c1758249028932be65786591af334742c74d579aae111c6e987709aaf37fc40d4447906e1eea0e8c07f0ad2) (q (ReplayFast.packedGroup 6 0x1c444f9858e81b3047406c499988ae117c03d8470925b091c21980090196214403a850d093a05bc6a64905893a3532469c1c1194d213e1e7800e8fab0f3c01c46af8052313a334c7f70fe614ec70f45dd94663472286c49b07ce2f941d5c8d7057208740ec4375901a1f943ce87d50f621e1c11c81830d5d0dce3ac867118050bb6407879f103234e43d941dd83fa0bc20d0c1fd056d01360088559009901fe21c80390192126a026c07f03ba127c00883ed009a06820eec011009a2b946fe41d7827e20520d0c55b06e901362a88011802201340d0807e82f3075c4044011809a0eac03f83ed002214340bc81dd06ea0dcc1a5853b054e194c2ba864d10f216a433441df85c225c20eec04d07560bb403f83ed06e610e4008850d0936002c25281dd019a00cc4248bf703be21140fb85dc83bf0dd42ba8373001a0d2c29d875b03be36d469a887916f233840a38d6a83bb01341d582ed00fe0fb41b984390022143424d80c910920b841ba8d8316aa05e42ba81dd0c5919a66da86690c161d54396873e8cd320343ce880513321ec20eec5df03ba27a2286c04d075601fc1f6837308720044334450985a61ec20d0c3ed03410eae03f83ed009a0684026807f109e0eac496850d001a0cf4424800b094a10e4008849b019a00cc28488d31baa2112284c50d0a12077c1f689df1a6e338443c48658612082242ec01d1be5213e1d5853b0fea23bc3f9473f8f261fbc3f881831a7d0eae286804d002201fc1f685671b5e0db421c833b0936038c064802b07560b8431685e70bbe077467043ab809a01fc1f685671b5e00441b684391aa104fe48087ae809b00440bc8bbb009a01fc2b28573093e14ec09f8c60867f353412381f5147104fe02685650ae22c8c2198011093602c403f83ed0ae62fcc39f849f194e115441588451bca16a40de81f703ea0cfc13987f5046e0eac4328447027d0eae313875f11321b5c223829b0f910cfe6b88d771ba6241422342a78b7e20aa026c179009a00445dd41dd838a364a026c07f093e0774653853b009a37f419f833d105637942d487f30c1a1d3c3a688bb113235842238627027f0b0c3e4404d80fe127c0ee83ed02f20d2c29d804d0756371c4278ca7039a04fc30184fd1bba07020eec43306c6376c026413f994e164c245813e834315946e640a783ee164a008c1dd02f2004432a8e0e802301fc0ee856507da15c41ba849f194e1154250844f0e7e002c2b9801d0ab212140bc834b0a7600440d08a8516fa029c42e41a1896a0a9c0e0401180fe07742b283ed0ae20dd46538455089e15cc00e8bf30e7e1564241834b0a7620ac4228bbf13ea16a40e684d10222041c05389d310121f6440887a10f9208243c580110341274e22388658ee21c7e3688de68bd7182c704874c874f0b8443241dd874e01fc0ee8849098e13243298d9f0072173463a43a7896a14ec4e987f683bb01fc1f685eb096603bc07480ed074e07742428179069614ec5e083750ab615d43fa87ed1b6a1c7c46b8d629783002c29d850d06ba15a4235801d0fea2f045e68275150a3266053828c979b1fcc45ec8bd1ba52f063fa8d4d17331fcc305874f11762b7e48087a89523182c45f87f48bd7077403f849f06c637f41d3c1dd067e01fc241853b10562efc10f85a9074e00e22eec9f50c590e9e26484b50fee26a43f941dd80fe05e402683ed03ba36141b941dd890a329c09fc13f0dca070209fc24d03920aea03fc13f08720cf403f849283b7119c5f5407f83ba253c09f833d067e08442ee81dd0ae215cc2ac8565096a10e4006800b069614ec0ed8375004e00a430b807f152205cc6d28a8f03a20e9c56787710e4637d20edc179027e0cf40ee833f042217742ac85730aca14ec0ed84670c2a383c42e41db83ba04fc21c833d067e08442ee85590ae6159425a834b0a76076c547875b03ae23fc4c687711c321c8c5f58d548bbb07744a781dd0aca04fc21c833d0d6a17ac19f82110ab215cc25a85dc8bd7131c24b80388bbb0d2c29d8607054f091c54782ff1ac9077609f833d0872124c09f833d0872002c15381dd09321ad45e641dd8bba131c09f8439067a1ad401c800d067e0844153800b09322a4401281dd02f214ec2f58a278fda1fd438fc597144e1c7a468c2f50f7d17ae2e6800d0aa215a432485e911a10e9e2f58638854f0e9c09f833f067a10e424c82a70c612a7e318835f19890e9e09f8439067a1264061833f0422177435a84c7074e00e24f4c9e919c10e9e1d38dfc854f0a9c30343a786c200ac0e2850d074d28e65f282b293d3362c15948d18326089a433c403082217ca2eec13f067a0cfc10885dd096a04fc19e833f042232ba2eec53b0aa233321d3c22f03fe0a9c709421188721ad45e0821f007104fe09f85dd074e04fc4a78210892f195450e4211842201341d585dd027e125c5828499018629ec39f4497842217740268179092e36546a9824d1969125e5828cb9049a0acc0a1c1430c0d084609f85dd04220e9e24983e50e7d08460bc804d13d204fc2b2804d0ae22c8c65c413f82f2013409f821113d22a7c4688179009a04fc10889e910ce32642ee8579074e125a4f4ca03091e123224bc4971972178e301848f13d1125e2f183e505da331c51c85e3091e1b9415d81cd03a6162401580eb001e125c6d948d1827e) (ReplayFast.packedGroup 6 0x5fc002818102a6203c1b98b330f810dce084857902fe00140c08153101e14ec305874f1176168c3a688990f1a0c044d44181879a10841b2849d07dd054e29d88270a76245c29d860b009a04242bc817f000a14ec4c682ff11ba0dcc0a98acf1ae22e743d141538af60b2c3aa872d03021d3c4e68789071e054a4e6c8bb1353168440d498d8e9e22ec17f878d82fe001425a863b0b5226343c68ca7039a163c301895f057a189c176498d896a2f94123895f0f1b30543c68cde92bf257c6534985959e1efa4afc1cd0b22122c15c4959879a108425183ee92970f3421083ee90f72de43184005800a139a42dcbe5048e1dce15a82b30186204a002c1090af21dcc3f780050f25017e25f84bd10621a4c3ac86710e9a22643a788a310b2017c0108001071e019c58b48598c7616dc41886870cc21ae41168b92800b14ec30680050fb50e3e3ab871b024230620a9c4bf0eaa1cb40c084bd10621c3c2d340058a760e3c002874f0eaa1cb43ac86710cda228c0a98c02904f1e7c305881f8e9e1d543a688bb0b421cb444c8c1f0b46206a002c53b071e0012399c4fb0e6500163aa872d0302136c3a788a3097a12fc02f80050d15206e25e84bf1062304c3304181830216dc60b4813839a00aa3c6c1cd03ca2114007477382121fb2376c84919b919e61e683ee800b1bb400244e7930a258a0f6c1f5184905fe3b987f082a712fc25e86370602139c02f868b02a607b40f886790346252c00a405f897e017a002c00502fe0df42914773821215e43b9879910021e3417f863d0ee223744af478d90020e3c29d860b0e9a1d5c44c871b05fe18ec46c85b30b3212fc2d886f70836166c423811f09ad0cde1fc833706f91dce29d86130e9a22644a1475d8b3604b22c1c12d0b0517ae42d893e84f701d45ca410984f6206c08485ea8db71d7436d45eb902215a43d087c90a7617aa3aec1fd09de059c5bc83cd192d1b6e0b788490c61148641b87b884f709ec00881090a421b6c277851502de059c4248c970c620f345bc46db8db604243b946db821215a429d8dec8a4309ec0848569002214ec29084ef0a2a2c3c315862d03fa2122290c87b10250b2e23282c98866207a13dc10900220b2c277827b0a4220743e484ef00221ed411d82c90a2a206c3da853b028e28c2290c51502de148213dc01104f60b2c277851502de0424290c167192e0f54290457d886601f44e94521801e10ec4e6427b82120b2c2b4853b04f620643d887c504760b24277830915a21b6c3b88297161218ea13dc109059615a4008853b0c261d3444c852104f61f02290c4ef0afa20da13dc4050c261d3c361874d10761d5439684ef0f1a1e8c0c18b3904f60c3c290857d8b521d72290c9a90a42139c2928b6509ca197c01e882704b90b2e084856905961f2440887a1103608fc4ac42cb821215a429d898d021215a429d857c85230b2c166829116222af22becd570c161d543a688dd0e5a22645f48af515c6202c11f83090afa1d3444c823f10761d3c36c830916820b3442c4ae393de2b8a57ac79915ea1e6a42cc80b0b3a08fc18888370b6219ea409c405101a204c3ce87c513de060c184885898eb0bfc40d4c65994e24da627c4f309e2180c29d800f01960ad415e8a910fe5300645d8cca973315a429d8b991776131c27886030e4e032c0e082b505e2009c0778ac187b22fd2320cdb310a112264278038883b013428a8ac1009a14542448569021214ec388864102e2093420e81dd01860aec5ccc2f317320bb220ec24d009a107415c85e70186181c015849107dd19062b48711021207e40fe8165177e064c4278d3b03422eec600810d0c82089c01c484f909e3622600c1a1177604344338bf7943a00e25e6c4c718ed17765e682b48913042402685150bba1224560c24702ce336c30344898ad21c445608171194e093453e848905712b062b4871103fa05943578bf7177e10cc3218313062a003c3038039055a0f3c24d45dd809a14542b48109158205bc0b38c0117ca0fac2ee8c4f06260c5411a85f318c3172c01c4c4f848e2f3415d4c01848e0eac244c4890c0d2b062b481090e222b040b88ca714fa107612682b90566030c1898d3b005608d42e5841d0be52b062b48711021207e40fe81650d5e2efc5fb8313062a003c01c85cb079e17cc2008ac097ef06845e6c48517752c3e27785690bbe2c3a18fc31f0c552f060648038977f093c6004b8b91e605bc4244b559b7e1eba572c8dd12c5274e653845e8a1b091c065850d10a119a621c85e1892a124c06183c900550dd6065885103820ad424d8ca701de0f9c2594109809a15a4334810909de2b9427789e9147200e40648375091a12021bac2f31afd042633484ef147227a42b4804d021200e40648113091a178412388d703820dd22f0c113090314540d0c711034205c21bac2dd17ca34ac1e685e107de120430341098cd213bc2b38569009a14ec4e98ae509de27a451c80390a2a032427781470e2221142c98b55079a05c40158b8b049a12346968cdf0212041442e837497171c445aa81710056093407782b896ab07f40b286e50571274e33484ef009a274c572c51502ce091c66d88fa93a7274c3344a398b862e2a4e9c53b0ad201344e94a3394fa0ada4f9cc6502e1274e305874d1132274a4f4c3d30b8216324e9c4ef0a2a))) (q (q (ReplayFast.packedGroup 6 0x15d404c805f0c02109431586310e16177c4fa858f079a07dc43d802b05c6101202fc60b09b61d3444c87550e5a12d42bd862502ba124c07f805f079a18ec28f8c1710f6148410687a911262d940ab80218d261c3c0104099809a15d429d88490132180424389f51baa164a07fc4b509260f3443d860b00be136c0ae874f0db215ec312863707fa16dc25f80ff112607bc340866710621a5c39b802081ff125405887b913061e9a04cc60b00be12d426d815d0eaa1cb43a6889905b2026431d851f182e03fc10683f90a420d54449866f02522e6a04cc8490af616a431b83fd0b6e079425f884903c2136c30587550de21d3431284730d02199c41886970e6e00843dc800f007602643d3823b0d0a10c41a78379072e10642d340999092078425187590ce21d3444c819916f205a4125826d04fe21641c7877c8043136c30587550e9e1d5c38d86f111460d54449866f0896169c2158b070042106460c814f07320264033405f896a136c0ae87550e5a1d3c36c874d0af61f2c3db84bd097e017c24983cd10f61e9411d868506e618dc185851f0cce1bbc19b4373892a0b36058898280bf1edc3a68899109220dc0f084bf097a136c3aa872d0e9e1b843a686250b6e199c41886ef0e6e017c3d2823b0d0a0cdc58388e90252141c1f085a680bf16dc31b81e10332094c02f415d961e1bb4170823302b90a462118a0e81ef1fcc07b84e684af0d5437088a3108503de07b87f282bb07345df815c81ef042400285750a7611cc12b875b0522095c084875b000a15d429d847301ee203c40a87d71b4e182c07ec74f0eaa1d34344872d113225844b48bc7041a0fe45b283790d661bcc4a283090eb903de1668257000a258c008853b01ee165c2d1853b0e9a22643aa872d0e9e22ec40587c30b42307c25e84bf169a211a07bc74d11321d54396874f1176165c40585a1183e03f465380f70f5e168c1b940f783322e5402e807b0b4603da07ec59701fa07843a688990eaa1cb43a788bb10161ebc2d08c1f06e712f425f837281fb00a40f0819902d2353402e807b0b2e03de3ac86710eae1a843a6889910160bfc3c285a111b2216407e80f6859b095c084875b000a15d429d8473059a0a464008d590f9e200c403860b0e9e1d543a688bb0d121cb444c896112d22f1c10683f906f22d9435986f30c4e167c2ce82910782160a166c25702121d6c00285750a76258c3aa874d09221cb444c880f102a1f5c3f3896112d22f1c4498355059912462cb881f10150b36106812916362d9212bc2cd04ae042429d8490859b0b3402682570af612d40028575033214ec44b8735101e1f5c3f384db112607bc4bc82530ce925e63f387d7101e136c449860b0e9e07bc3aa872d0db20d543e38473097a12fc33781318bfa10ac0ac81290256305c31b85b7053a0a5c34080d70261225e2198ca718ca124c1e684af17291cd629d860b04ae14ec59887348e5313f44f48729007106be0768dcf035e09ba3d1c00d09f633ca39ac81f0f811ca62e18306859b095c084853b059a1246403860b0e9e22ec6c342cd859a1fd216cc4fb07aa25e41a442cd84ae1cd40f080050a761244305874f0eaa1d3445d872d1132189c2d084bd097e0b644da82cd1c421eb216cc7a305b21f02248c53b02d2182c3a788bb12fe267c2198233009a14ec39484fb07aa0d242c683770b52225c2484735896a1fd429d860b0e9e22ec3578305000a08cc01485750e5210ec24a8493018e0f4c6588ae28e5325fc0aec00f02ba072c0ff4675901e1f5c3f387b309b60d54449860b0cde053c3a78755085610a43318aff11461bc439a86750896169c0318abc8027004c1cc44918d8e1f021bac6c70f6d095e08482570fd90a2e1e68a0284af12d400285750a76095c4c68a310516203c4ee87ac851712d44c681cd0e5212d44c68a31046607340148433161e003c065824f06ea2efc24d81fd07a619642118a0f166601bc0cb828a85b30b6471042578a7600142ba84b50c161d3c37088a311761d5439682570e9a22645878ad119ba12440ea8cd889231814300858f0b2616a4248863b05e60aea568c4b5161e2b440ea81d319b22e4c25983cd1bba126a5c9c0ed0186126c1e9800f1667093c1ba8c7100712b4625a8b0f16662b442594b33818603bc15c8b17977e320a588c441079a164a587c4fb07aa27a451c807e961300ac5f280ed04e92bd6646802a95c7108c6a44ad1879a16442c985c10b862f04300849a8883091c63d802a84af1abc518830510a22b443e887e1101e1eb41aa84430c4e112c12b844095a3073400784fd049a07946ba85a918e51ca627e815d049a07940a285a902f61ca255ec01307be0e62518c2db046607340b481fe82a707340f2884502a5274e11c868c939b20bc00789a989f627ea417c4fd15351e36127837482ff1e7440287b102aa2064284882e800b00143f94153977e003a002c153021215e40bf800503021e3424f887b199226124c6cca719bd1e36084853b02a61e3448bc7ab0c1a1d3c45d8901100d1e3629d810902a605fc002804d0af20b2c30587590ce21d3444c874f11761e0c4038181167a1efc42d82f30f1a18f20a9c1090af205fc002818102a6127c026863110f62e54075802b05c234d2413cca7086615f403e8d6e82a7054c273437385b2211a0a9c1090af2) (ReplayFast.packedGroup 6 0xd3c4b541af8ca606ba1b9c129000a16fc1b984e6835f0c4c0d743738b7e0dcc1cb86410b4e030c24486888c8316fc53e88f70913074c64e8bba872f0c4c18a86430e522c3c1cb8641001d0e5e53e800f0876093c3038601019627dc5df415d82520014244815d109225aa0aec1290a76184c3a788bb02ba0e5a2bec6130e9e22ec1cbcdd31079057609484890af2013400283970ca62564424815c872f04a424480050b7e0e5c2d380c30d0a15f426385dd000a1a142be84c9098e16fc32185e30d13163c30182ba8d0b1ca418a848c8bc7074c01c4397800a16fc53e839709cd177669d8648872f00142df85e3004e0f341458e070b22180430183970bb9178e002802b0186178c5dd857d062a1ca22f1c64309061dcc30189f48afb00145dd8d3b07a6336c24d4489800a16fc1bc84890ca62f343238649099215f4241896a8afb284401c4489800a0de42df81e502ea0bac2448bcd0c8e19242648db90071122600286af06f20bac2df81e502ea33840e38c9d060a2eec0078d8f11110de600283738b7e07342c7859107a634ec0dac5e3177504a6094853b009a0dcc30581b504c700942be41b58aea01342198005036a00a41e6849d0b4e0de20dac433005626641198a310b7e07943a6883b0866160c0da82bd03ee21142c78591001e180c241848b00ea016c4de808705e622fc4b387c6836b05a40f281ff038e065c0da8273049617844dc41b580f601d400d800f036a098c5434373825215e40c08373104e00aa1b9c005025215e402681810b7e07941b986890912191c5e686848d1310cc22f827b0bc22d22244c0050b7e07940268489177a2eec342c4c90ceb120c6be8038891315e416580050c862c74007828d0e910dce0f2824710b62f941b9895f06260c5424443c1878200aa319c4390e6504a600285830a7604a41fc44418e9e22ec36387ba82a714ec6fc4129825200142df824702a6009c01280c310b6110458a83151922075432085e187aa003a0a9c129000a169c51881528b4f01342df802b079a19e464885e70c91054e094804d000a16fc2bc894b00562f940a94129800a04a42c1c65303dd139e50e8649035f2f341cf4129800a04a42bc81af08610dd61ba87d6895f1fd4248cb350f7510c629d83f98c160ed63a788bb07331eec36387f4835f091c1cc80ef035d0e6635785bf1c0e12cc30084fd079a16440e98399062a0e5c177cbcd007104a635780050b7e15d41778129076a03b407784310b1e30941468274876b1abc00284b3076a0f061e68c94825315d4357800502520fe41da8027051a2c221dac5e70aea0064357804d000a16fc70384b30c0213f427d83cd0b220e5c5dd8a9308de0ed2177c575000a0f0435787a30b7e0bbc07680ef14fe10c42c78c2519ca09ca218c60309fa05cc6e742ef8d5e1e8c70382ef0c0613f40b98273083301b400743c1800a15d4357812907820fe61238dcf0d5e16fc2598421143a2eba1e0c5750d5e04a412380050b7e373c70384b30c0213f41e6859103a60e5c1cccbbd14d62eea1cbc6431966126a1bec149055e0c5a122c07904890de65a48b9486e707345df433788ca115a12bc4a30c5509162198c22841b0f3466341ef991e18aa0a2c1d5028907a63bd86c70f1106264be878a80d3010c03441598be62cdc2c8413188ca2faa096c67b15fe091432d412982e604e409a8b10800b00143fb41098bbe18b207ec24d057103de10985f28133087415a405f84761a12010c1c50565004e2e18aa2800b1fcc002853b17f9001602f80050aea042429d801300423564305874d11323672010c53b051e182c40187cf1ab220043ad84730e9e1d543a686890e5a22644b0896914962f1c10683f906f22d9435986f3128a07a409640138a76017c6ae87ef01ee14ec08480050aea017c00988510042026407e8433126e124c31580c90bbe17a431882e1198e0aa415185e1078a003c0c4803881fb2bb43ad87e31126182c3a787570e3607bc47987af15d6095a04cc53b15da1f4a010c53b021200142ba805f0eb611cc305874d0f9a37ac31b80fd0fe1004e3ad819908e6128c424849f03c2182c3a6889906e638743a6883b11321d3c312819908e602640098a4b0c7a23d43e987e30f86008459f409983321f4440587e10b320d5444982570cde05642fe81291361004e3a688990eaa1cb419b837d0eaa1cb4378874f06aa224c33780990bfa1b643e18013097a12fc129813086e7182c3a688990eaa1cb43a786890eb60a3c1b988011ab21f3c401863b1a7e147c52584bd041a0de45b286b30de604b44a243738eae1c6c3a688990e9e228c1cc837314961f4c3f18aeb06aa224c12b844b028e0e5c3d7439991461f4440587e10b320d5444982570896051c3d6839780ba35321b9c7550e5a1d3444c833706e60df604c87e286e71d543a786f111460d54449844b0cde051c02e85fd176a004c04cc5ab01f9004e451835508961ebc12b80630132106433b8012866f1f4c3e58bc712d2258425e84bf041a199c377837d066e0d44337405f80be1fca1a7c8490906121407f415d998e18ca07fc2e1039a379430182b880bf139c02f87f281331b843858b910a0d017e08480f7000a1fb425a805f009a10cc24f8937092618c4182862b172a0f342ef84af02920b846b9405f8fde136c29d860b0e9e)) (q (ReplayFast.packedGroup 6 0x30aa45fcdd30b571d7c44c85ab0fed209e41387da913f359c327489781e2041409241378c0e04dc288402f850a00ba444c083140a11a443bc6550c961ebc041861d10d6172c2e68903062e042c43b82618caa192c041861d10d6172c48182610c02220621d84391226003a130c10b1b46125424d83e707b213c430382610a2521de14383cf0c0210ec21c8a1f001d0f3e24a849b07ce0f6439983ce90b31da4338832c8f5f1ebc3fa4857847e2dcc6fb4847853e1c7c3b247af8f5e14fe4818d0081bf2ad447f40818096037c040412d8a7e04b2421c2370bfa215c13747af8f5e200e3dd88030fed1ebe3d787bb10860a0c1428ace9087020c31047af8f5e1eea413c7a904762e843fa478d8f9a1fb429f878c903f20746f48b828f5f1fdc3d7846910071fd418487d38d8e1da44c7877e8f5f1fdc3f787db06121fd43e687ed0a7e0b0c096478587d617da30ac5470f2d020e0028179010610cc4a6849f0c2a1e12041c0050ae6020a30cc99b0e65020e3d78179000a1f4c50486510c9608942b8837d003a25ac25184a5062e314c082810b0e66020c40186191531200e30f80a508d91cce005843b0e66126a3e9c0050ae61f4a347c68f08851f4e69a87af800a05e40f7c65703dd1d761248c3e82f31fbc002817912061d7440e87c90ae61ebc3e3c7650d8d1ebe70087a08ebb1fd40bc800512061d742b985650ae21eec00e8acf0f4a1e4c3bf8b3d0d9b1b346fb47a580f60a0c2338baa8f471e4c3d4823b113d1e6e099800e8ebb00142b8875d0f7614ec3e6878d85860be409687da8ebb00142b285730f2e1efc7018d8682f300143ae85730a7605e470b45ab8fe216ac22341798fe214ec00285650ae61d742cb81788f0b013422b47738fee16ac3f8475d800a15cc2b2853b0caa191c2d4872f8eba1eec3fa873f0e5e1b54218859705b11d764058cf5101d121e424848718991cd60b285148e67102c1ec4689919a18c2218c80b1bee1e6a20ec1210f090f3e00684f113bd080e01a800b079e033424d40f5864a0c9c10180f511010146028897309360f9c24a4307860a1abc3d141b3860e06cc00740ad820a043c05641b5879a0522002c0050fe501ce6fb880c8023194c4a6400580e6001400881df0862131c264841d036a00e220ec41d17ee001220ec00503be190c627841c8863001403980110e6610c4002841d0c0213c42798b990d12003a399c4ef0b7e2f84587858f06e6075401c8723862a003c387c43b0f1910c600281df000a10c420e8005086213c42798b99125a003a218c4ef0b7e163c0e6898c86e713bc4f4401180e6159c0028011098e1324218865312d625c442484a303f6108c70685f2835f13bc2df81af06e635e2008c0730ace004400284310ca60df44b589710cea212425181fb03fa108c28a85f30c0213c42e68bbb00720f645c046f382de329c4cc457d8f820b0c2be46f187ce126a377c937172a042c6b941b583a617341898a39036a16421b8cc9d0b9a0c4c4e683710d67093c35e4397843a1644241862a86fb194c1cb412d89b6189c3b287230b421d7c36b89fd06aa21dc221844b0b4617f42148299052e0354095812c82a70b0c36c8b4480e71fcc3f68073000a0df43f88153197a323c4b5415382a61bbc039853b0d661fc2377c1df00091ace35987f483bf25ac0ef88488ddb08e459446bd890a234a359c597122d1a4e00583d88d132144357850c8d0b0de440a87af0cf30b4c434437d800a194c0398dfc86f3334c3fa41d783ae32f46a7880682a70de42ba815286f300141be8379129a14ec039875b12d621240f088fd0fda182c3a787db0fe21ea469087cc8ceb00d401b85cb062e1932320c00b001a0d1c4ef457d847e0a62273c60b07831d3c45d829e86fb0014329837992c61d3c45d87f500e60a7a16ccdf70f2d0a563e387b3034f0afc11d8b2882eb20bc007415d886604a624a8d7308bd01ce0ae8073129a0de4002812902ba01cc0d385a70992131c0d785bf009a0a542ba80390e5205d417582110866003c16c867507810b6617585bf1b72192214ac579084617cc1188038834f00141cb807382ba013409480050b7e194c2f3837905d6139c2bc8295098e132432187290b4e084433c8039001e069c01580731729069e2f48641038e069a14ac3790bce0574219804d000a16fc14a8305092a19e42be42958a760de42738129000a182c3aa872d0e9e1b0c2bc81990ca60bac2f3815d086601342df8473194e12740f081e50d0a0df4344880f100e1f1c3d984db057e08ec49f82d9028e003c670803b037a2eec07987590ce21d3441d874f0db20bcc1928327052a297408f86bc8d1314ec094837911790df621985bf007229cc1e989e90686164424d837d17791a160ae8ca70a760de409480050c161d3c361865305d619040a389d70f8e24fc3d94675818201cc22c80f108ca0492320c1c719c1169e26484c70cea329a2bec1491ae62e52273c0050ca604a41bc85750a7615f2244c5bf131a2f840e68591137a0f4c1cf437982ba10cc0028379194e33741b8821109920fe6394800e86e70e5c2638422835f009c01483c082bb05742ba80050b7e0dcc0d78bcd12d6212425182331b1906be0d78430872f16fc323421189f60f541084373800a14ec0d7834f8ca60fe20d7c0050b7e0dcc32981af0c9a) (ReplayFast.packedGroup 6 0xd843b8876f0da222ec4d88c130bfa0ca433f436185fe298c47f8831103619843b4811f05ae1b9a134c7ef0fda1f6c1238199146209a2194c9fd0d1a090e221824304822ea2134c4db0b42168c13487710ede27f445d8bb70c4e304c15e867f121e017419484490d1a0d445ed43298da217f42148663030a26c2134c2ff0c76236453188ff0b6e206c41880310ed2198435f8671023e0b5c194408d8c1204b41e781ef048e13bc2b28373130a0a2c51c89b50a2200e40648361001e10ec4e6808d04d227721b0c361195a216a4efc65512e9170612186628517091c27e81d51472163c2e0803901920ae41458be4939b032c21d8247006a02344ee826b177e15044e649dd819610ec02d8a9513790236036808d00b5274e0f6817303fa2efa4e6c0cb0876091c66e870f09360a841e68af4828b13bc123816702891436123850d01962a541d5826700b526d60b785108f5f2f9401580c307551dae2778b8b0a2a013428843cf8c1204b42e183ce8d4b245c01c43cf8f521fbc35287f7079e1fd448082d30eca1b143b5877309de15943d7476b8fea1dac48049a1838207621e7c3cf0d4926162b289ea922f132418a864a90db34ec43688f5807205d60ba824f01962c52436c0c9091a00cc26488470e45219623485771855211e1ea807e82eb175c0e9817509f6210e1ea85948d4b182409686a5063f195c18f4827849e15040e08c4900b51a963d487f50d4a1fdc3ed87ef0fda240426d87650ebe27f43688899178608e417f878d14c609e431d88d9008e2ab240fc6390b5220ba40ac4fb18191e3648089d30ec91a96304812d0b87125c32a8bcd14d6195424b85ab873e192a1ddc56d116104b609687f2835f048408f8066825b1eec09681ae872f228c45d870b12fe210a183c32d0efd06be1838397077612d40d744318ae229520d7c1af0fe90e5e1cb83bb83de1ea21cbc655060e132426387a912ea0e5c1dd88f50aca1fb21ddc3070ae2131c2648655077618bc01c43bb90da28521cbc655072e1fd41dd85bf0c920c5c0acc217043a05621ddc501053e1d94368859708610e5e32a8571072e16fc50a8648872f1fd42808846825b04b43f94197872e1c920b0c9d30ee104b62e1812d0fde1eec35284e309b6094c0b083cf0eb626142b9819682c3094c5678573103e0eec3c681610b5626d440a478d900e1e34404481f84a6209a352c4c9098e138c26c80390fe2311c317412d825a1fba317c6550b9a1922311ce0b0e710eee23480170aee0eec2688111020e295a2ffc285147d0ec64d1825b029e2ae2096c7bb0b861f6c09684b504a61a94567857307621fd432b8623122e18aa1d8c23b04a6207c567865710ca15cc2ff87f70c5e23fc15e87770ce20ec2352c5c3025a1a941e787f48d4b170c09687db04a61a943ca87f511121fb43d1c7cd057e1e8a352c6550992131c4d0823b057e00e43bf872505e61a924d0c23b0f1200e415f86a50b9a268245fc1fb0be50f3e32b8565079e186a444c6570ae622223cac57108d22812096c7bb096a04b40d7cb510fed04b645f87db0caa16fc32489cd035e273417982c30f2a1fb43b2812d0d8a1f3439c86230f25273611d8ba0835f2be40d748bf84a622fc32a8d010aca187411d87db0f2a1d945d086d1050a379a17bc2f71305271600b8d1681a30024068447d884e11f2379c4330de526f60658b328dbb08ec36e40d1996e03424cdc16d17c50eae12383aa931f13e46b646758ca619d219fc029067d25e62718d2492b708e44ad4245894209120bac5d702e925ce58e830492df044c6074967886e32aa4b1c4ed18f9258621b8c4290cb0a3c432473589e61cd24afc40d070d25661248cec929f00dc643494b89da27124a2c33d179d24b608e84d48b5f16bc0c38d3e865308b419445c3860e1fca243cdff0c1d0ec64b7877e832f195c3158917125a195c315862d109207bc48b81fb0bde170c2fb81fd0c3a186c14383b1036e065c24384fd1ad10f3e32b862d04ae18ac278884903fa07ec50c8d2f0bed0c1e183865701060f3c4a78917125b11a430d491789462124316891383f6186236ac2330c3317dc53b8422879f0c1c0f78405079e020c3dd886503de195c4a78acf0bff1f6c42482330c5a17bc15e85a90f521fdc31d87710d8a096c031877e879f0c1c0f7837d0106194430e8a090c960894179831702160f3c300842504ae186414285fe84af095c5bb45ff8eb610142ff86d517a918663dd87db0f522c643bf40b98d4602e21e7cbcd06fa18ac24d83cf094618641ec800d068e34dc4b848d38d8e2ee459e42c782ce1c020b0c161058d21de0b682810e0206e60dd81b90462065a3d7cad313450b1e277850f0a2236bc16343078fea1fbc3dd80830f5e0c1c43b88d30d8e1d943688df71225234e27788d2860f0c1c43b87af01061eec56788bf02c313bc28785111b5e05ac0b08c9691d313bc47448f5940a195461b487790ee23d2489c8b10f2521de0418655120e21da47ac3070f5e21dc041890310d619542e685cb0c96187418b828502160f3c300843b08722b9c007851102ca08d42fb48e98a22143c6d788cd843e2f2c2c94889850a1872183c3070f75216642c86c6860f020c3d78889119a234c277850f0a220d740b38cd909de0c1c68948d38b561b1a466c7bb1112020c567882708d2))))) (q (q (q (ReplayFast.packedGroup 6 0x211c03f49a189da0d8c30486e50c0d01fe3878def164601fa423c1d1098e132458289a11b52275c27b84ed108e32e20e8c43314361c3c2e2864f062a00e40e889e70926214453549e7807210cc65389e714f519e62cb867894f7003c065849b07fe101c29b819114e708cc2f841d189ee0742535c9cd09f2213a50dc159098e13244d089150b8a286c01c865314ae09762198999172a115c02e847100de003c27b8607082e08dc6af860f0e9e1b0c12e8a5d900e2a046bd425d84ba152e2a4854b0f1d0976309874f0d8629743d98a5304b9297662d82d3114d295e653849d14ab08bc4eec4230be1056666b8158922f131c26489be80ff13dc0e8807e908f12745f9804d13ad05660ac89170caa15642e289dd0c8e192426483170442211c40d491782b219545e685c5122e286e50d8038947f091c6a682db03ea0ae251cc64f02160d8424d8a1f86822a0a44fc5d9113d287627b83869423195455b49fb89da2c02423c53709ee257a397c5c510d51c8e219800b049e032c391809110a2114402d46a5862a032451441598caa0562322c2d3108d1906037845c8593119c14182c9009a18822e1c4631141096620287650ed21b14338825918950a46591859082f318cc13d800e82b3170c0bc8cd70b7e19245e6815913f505e65e6817884c3119c5c4417985221a941308467140a25341488a6b02f109862e18291086627ec13089df0e5e185618b86450216126c320836084c30a444fd86150aca187414382610e5f29ac3254261862e19141304615852227ec2d4894d19ae185439749fb90d6192426483168523335c50e85cd0c5e085c14885ef086617cc026842308be0f8c5a44291893a0a4212cc2d304b109a6231826893bb131c47349bf870e275a1b6c5110a1e05c4014836c8ba727341a089d685df174c2ca42038936124c0718202827f04fc1778655122d0bbe09f8655092e0bba4d5c00d00720e1c2ed8a9c8e830a0c3a049a189f2093401c8d3b0bb62772439c5db001e0e04541470f862632020e8c5d9070a14c209fc08d03a204fc27b84f909ea1c3c0648113063d209e11a85f08e1f023409f84f509f2180c0e88b6901962a2429746f1937a29f4560452f863a12ca18fc033001e093c25942f1935618e209fc1d1096a02342ac831f0bc204fc126892f0072044c2a089dd057a16a43fb89bf0c7104fe04681d10ab2178418f8cdb139e04fc2de8c791a56030c178852f13f6003a178c81b05e200e209fc08d19b6273c18f81d10de200cc064852f001e04fc1a086b50d5e29f40ec8706827f02340e886f10192044c18f855919b6273c29785e1096a14c429a8a110b5205ec24c8b0516022a3c31c87710ede1b4445d813f18521eca378c55909a2178620684110a6114be0888113104d12ce4d082ba85e3174c0e9859510ee178210cc219042a14ca0e8c08d063e074430084f909ea2da4065885103ae126c3578037078a12ca0ebc0cb0de221420e8c08d0ab20bc4387892f1a8221cc04685590e1e24bc126800d063e0bc4179881b0192075c51c8387143e07445f282db084208d451f852f0be128fe15e85330b5228cc3fb41d1849a002415c813503a2009c6e78344943f0024140815f143d28e612685590a6214d42d4813302760ae415e8511151e28ce31d89bf98021dba0ebc70f05e20c7c126808d0ab2206c0648873001a0bcc4df82b9026a04ec29a8533070e16a45198a8f0c761dbc45d81d6946700342ac8a37159926fe53e8345137b009c53d48738e1e02342de882e8e1f02342ac8cdb0e1e171c4e6853109360e146ee470f863e0bc4046855910361c3c6d18b011bf91c3e18f808d0ab227a4046870f103512ce25981d901de2efa395c1c905711bc637889be8e1f0324395800f08761c3a40dc9d711c221cc299470f939e125424d8a7d07ce0f54259800f01da093c04c89bc85e30c7c387808d0ab22da41788035006e171c4c289210a620e14007824d0316156442d8a3485e30c7c387808d0ab2206c006824d125e277401c85bd0192070415a82bb026a04ec29a838705e2009c077834485e30bc450f82831453023c0938114943f10c4514481b863e1c3c04685591036003c21c8a1f14220d0403f849b0b92030c29984b3042a0fac2f84a1f8926125406489d7142b0d040074a11863e1abc04685590a6a14c400785c9188a10e40ec80c9139e28ca41ac385106927de11c87aa9037206c452803893bb14cc0c7813b1a6200e24ebc535188a14c24e6c40b080e14c24c2c533081e14d2491c407076523c658b809890ef093c478461592461f3c30a880090b708d40f981fb0565211e11c8b9e90371cac064870f091a003a395c033006a211a373c8ff13ae1dba304c4f31871026604c82b88b6b17dc2f68219046915de45d813e8a4f093454644498f062e8c3d5413f9202317409f442982f6051c0db43cf8ada21da1b0c49b18ae1252198c6310792331a194c33b0a1d09a62bb861a811b182409685c3011a1fc413487f519a61f6c13487f50fee02343f887ef09c6182409683cf048e0bfc5e387710ede27f4368898b11762edc3138c130b3a167c15e867f0cf60ca43c9818317e2149c3318aff0662110a194c16d1a8d09a60f783ce811b1fdc3f787db079e182409681ef0fea02343f684db051609a43c985a30e56060c2d085b50b6e) (q (ReplayFast.packedGroup 6 0x11940048722839f0c5406481c083672f940e74137848e1af207ac341152501fe09b85bf00fe03d41ba8083036613bc1b98ae70b1e06f628885f104262f2a0d9c159036604dc07a837d103216fc1ba87c500fe020c2198805037a00d40be8487194e12743d886ab08461d942f886c504661ce43ce41bd82b206cc09b80f506fa20642df83750f8a01fc04181d1194e127415383d3040616443d881bd177a0bcc36e42a794aa00e20e8c159026e03d4219830503a106ce07a813700fe05642df800507fe121c29484ef06e627ac4da8a6d054e06cc6324487886600d40be8ca7093a079421185f103e607ec0fc8845090d14a61ff8375026e16fc07a8633194e15f4101c1e5086600dc1e98203001e16444dc8075179614aa0bec30502f90ffe09b85bf00fe0564002837507fe13bc1b98ae70a22163c2f88bcb04621c421ffc3ff06ea14a43a588bc8afb0dd403f8159000a00e409b85bf01ea15f4327463388660c146f7815c8afb10cc4b982171bde1bbc24e89dc8a530ffc1ba807f0fa21eb43e088010a922c8430541d19bde07421ffc13701ea0df43fa4375826e03d4244431782de2c320dac433162505f624981b5092903d60ac87f300fe04dc0ac800506ea03d418b817d0c150c5e3a585430a8a13bc458878e82fb05643a6883b086604dc26384c900fe00441ff83750d0a16fc00285290c661ca4007824b00ea116c23883171bcd03d61ba813700fe1f4407a860b0a9e15243cc899b100103d6008807f101e04dc0ac84c70b7e001429483ff0c6613243428375096a15ec21984730e9e1d343ac88dd0db220ec33889ed0e52003c01d824b00ea116c23883170f321f0416182f5047e2a940be857d168203d414b468580fe04dc0ac84c70b7e0014294821086eb04dc03f80110c661fbc3fa86850c1e1d3c45d83748d0b150c45e46338992131c47a43ff826e131c2df807f02b2001429484c907fd14a6653849d0906108c22cc59103e617c21ffc38b0c660746394800f086607445ca431780f63684617861702da0dba14ac16f0a2d04de0ac81370fe5077618b892a826f0ffc03f813703ba020c14a8459127214a22bbc23302d206ea294cca7053e189c4da816f09e613c415e8487933e003a22cc295093e1fd21ffc295093e0774151c4870fe9077614a849d194e12840ac81dd089e1154151824717ca0cfc51f8d4d04de0c5460381690246007464c42a3852a07740ac849f093a329c09b807f086600141518363019a0f0600780cb03ae1ccc24d83ff0be207cc0fd8bbe83bb056414a849f194e128403f800503ba37f4379851683bb01fc0ac80050546143c28b84f103ba07d45df8c9e85471fd430785770e9d0a561518295086604dc2498a0d1ace24aa14ac159002210cc4cc807f000a0a8c22c82950782183a151c07f02b20014219813709260a8c2198b231b2a03346a942a3886604dc2498529092a03243ea885100fe056400282a3193e143a151c159002210cc4cc8137092614a424a80c90186214403f8c610d0a0bcc15182af00720f14427802b0e0208cc6c8474b8a7a150c3e747018fda0bb42cb8b548d0b04dc32745d3805618c40fe85108a5310cc09b8493006e2834019815d04bb1734189864e826f01fc0ac8005098e04dc24e8423194e32742e6825c826f01fc0ac800508660bbc22c8d1f06c60dac26484c70072131c21185cd0be208bc01580c10e4e04dc007445988662e5422b847100de105e393850e85df00446fe425d845e17c20e7c24d0072073c69d82b2819b059438040c7900a20643ce87c50ea61ec2052c0c706c101fe06685cf09ea01fc0528d1512e627a41c38b2d0a622384110855d0216163c63281cb0321029606685cf09ea01fc0ac84c7099232743a5841704ba029448b425d8b9e13d412e83d5070e27c4596425d89ea0bbc4fa821d170903362e2825d019a01fc21984590c9e227c29484f7103514a63278317113e08841c3853688b300d451c425d8aa21a1210ac5e90c15033606685510a5103362e284c9098e1a1401c8a570992131c2e28685007205640088539135601fc05283870a6e085412e836f07d217c2052c01d0866002c27b85d315062d2424c833b08b203346038999051211c406e80a48d0b00440ac807f0a76289a2f4c74f11760a7c3fa45398bb606342998a1d0a6d14a6276891506c6245a0e2c6130e9a20ec512407f80fe13d42e78175193a29e41cf8d1480ff0564219807f0a7617142a8855d038a1c3c5dd89e50c8e0c5402685e9194e1274359853909f214a4245800f0d0a01d451f479b950219e633c8c5a8bcf189c40387b314a62f22294c5290bce364a29cc5c5038a01fc5dd83150e1e157421980390f36101c29c898f03211e6e0e2807f177610cc6cb46b389ee20d401c45e98866124c24a885101860a8c15787d50072003c20383c519f200ac3cd8ce0838b01fc21984c7099226ac2f48ca70906071401c852d86261acc00741c58b8a13dc4b78c9d038a08bc113804d0a5a0d222f4c4c9098e26ac03f85e9007225ac0ac8433001e093c0658bf5009a02641ec8999137917a64b5807f0aba15442e2815912de327446385e9009a10cc4cc84f70a76181c11b8847091e0d0429c821b056e357c15e8869165231743d9484789ee0d2424c852d0562089a0e8cbfb08ad01fe21981d11342) (ReplayFast.packedGroup 6 0x374072802701d233ac24c86931509031e3e287c30f7e1edc62a84dd112502a63f287b90fbe1e9c55d879080a70c4c3928a510512014c3f887f50b2e1122029c01d08d62fb409180dd01ca039c6758053056901fe2ae853880a7014c542405b89da258c2aa818f13ae336c1c08d1280af158c5d840219b52143a009c849090a0e9a008c057194e00842df81e5135202a403f818108660044063800f0292092c03a805b021e193a008c057194e00842df81e51352004c054815900fe004424480c7001e04a432782f3020a314c07a81708253193c179810518a603d4307874f0eb222ec33884af03d103d6232806f0bd1031e010815900fe0ea400980570b7e329c01c841f07a61162060c4f51241015e21980211072004c05485bf02fa00e2009c0a902b201fc1d48021030216fc0088433006605d407a80c10942329c09180571352004c0e3822f0e52136430184ef0916003c32782f3018e01d402d8091059629bc1a5883d0fe6183c654874f0dc222ec6c38507028e25fc4cf40c785d607fc0a380c712c2021c094860f0f621f1443f8818825310144a940c782e20244307805b0e9e01743618336818301fc06384330152125401083050b7e05d40198d73030210cc22d82a701820fe207ac033006e345427a881a818f00840ba8033086604a4054cc9d0042031c21980a900fe04c40ac8021075206042df84cf01ea0d6c007824b00ea116c15380c10ddd03d621984cf02ea01fc22f827b02f22d2443980f48153008464e80a9018f329c2418012815305643f984c900fe00840d3835b039e049400880a905d607240e880c7001e13f40b241d180fe00840d3801101520bac1b4834b030200ac0e38c5903fe136427a81470fda1fbc29e8894839f259c1fc41c9830208bc394802b001e091409280c6834f00842d380a902b210cc0d3416585d6183c3a786c3066e0174078848f043d031e0608b3a81530dc4010405180160722010c051018e329c24e807f00420d6c22a8de10151058e654860c8043031c653805102b201fc1d4829502b200441ff807f00a20b2c063849d194e05641d4824717ca073c01080390b96091c5f280210072107c0b18d4d03f217c20b1c45103ae0ef2063c0c70866124c0b28a0d006a00dc0ee81590866014403f80c709260594506841f0b0a0d941d482471b2a354c5f2816314e632ea0b2c05100fe05641d4801104f6105c6fe40d3883e17b2054c36902c9014603f805106d20bba028c051018e056403f83a90866034c65380a9019a143c28b84f103f2003c0e485cb147907260528038815302a40b241718f621f1440c87870d562ee45a54165802205641ff41378406126a054c0c70152056403f83a9086606d428b8821194e12740b284f1078102a602880c702b201fc1d480a904b212840b881370b961a9401c413782b201fc1d480c704b205c4054805100220d1c09b4171802201fc21981d102e104de65383a90072107c5398019076e0e0c1bf800f049a07246af8ca9026e0af43cd82b305e60bb212cc051018e10cc249849501920964205803884b301fc0ac83a9018e014421984950186032424980a90072107c1e2840700560edc0ebca73003102a6063815900fe0ea4219846502e202a40648315068e126c32582030bca0eca0b8c1d7019605c424d40a9818e01fc0ac83a900a2119412c84a1002202a21a3c3150c9d02a623281230072107c1de83b3002e0ddc1c183470512017404980a8868f1d6c6af860f0e9e1b0c1ba8ca90cf21ecc4078a5310fa1e7a12cc43309261254064803902e3107c491405182b20044063807f075210cc01b803301a612846538171068e002c02883611ae60dcc1ff8ac30a2e051c0b5883d04b2374a1b9c12308ca121a1a3c17101a612740198037018e056403f83a9086631441ec83470a1e05640b8801107fd05c6063825c826f183c654874f1176179a069c373018f056403f8529098e132401c80d30b9a2c1406384ff026e12d400881710c6513fe1b28d1f17ea386c06082a7805608bc5504171818e0564008807f01a60da426384c90072173425a83a9086604c46538137045e1a142f840c782b214a426384c9007205c4004800b0a5a12d4008863302e212845be80110a52002426384c90072002c2968ca701a6115403f83690b9a12d40ac83a90866031c27f8855054d031e2be852b018d15f6117818d0afa14da295c22f0c1e2904295457d873617c21d4c55b00090a9e1b2802b045e2f441d783a90be105c626384c90a5200e403f80d306ca347c060802b045e1b7458285cd1542386a069c52900fe0bbc2b380d3054e09ea069c15900fe14a41778567098e132401c85cd0016002425a801102e2329c296822f0be210542be80d282e301fc2b385cd0016002421986dd172a2d241ec85170052108467481708ddf2a5402d40d38f621f1406988188dbb002c00880cb17ea093c18982b5137a0f62294c07f0a520bba342c4150a56183c40c84d3134a0a7a319c7f30c1e1d3c45d866b03d104de18981368bd302a45e88017051115f6307852b95ba1d5a294c5670e4e20821ffc3ff1abd121e4e2828901510ffe2f4860e86eb27dc52e4373836a01fa19bc4050f521eec5ff87f4834f1fcc3dd81a70f510a9e14a8ca68407101c1a08360836b10cc19b81b480430c4c01041d180fe))) (q (q (ReplayFast.packedGroup 6 0x9bc3a082bd04bb269c0f5425996a21eea127ca010b7a20bc50a858c82a7306c3a2801b0ab2054c6338577169e2544508824f096a2a9c3fa8ca70fee097c46982590f75093e60d8a1103bf1fdc4ca81ea82a7306c50881530fee2a9c3f5824f03d5054e60d855912a22844091815303be16a42de825d09ee26cc12382010fee18ec3bb867106f234ca12ec4330e9209720efc4330e92077c12ec6c9001d077e219800d09ee2a0c299833b070a098c0ef81971366091c6e5415382461d243a2855902a6287c5b389cd17dd054e091874516461d2460d8951142216a42e385c90b7a0a5418c825d00ba2e54245848302a600e214ac7490529097612e87f6852b10cc13ecb69139d097622387710eee1a7c3388d3304ba165c3c18b3d0f7d09763c4879f124a1f5a12cc6691b89095e25a872e845f1ff4213822e849f1c54122c8990ff908f609084b911c61ff2110c4f51a2105961108165027e048c1018aa70fda1f6c3bf87f70e8223fc3e6822f8e061dc2110c165027e2a9c09084d50e2a226447f87f683df195c459416582461564117822103de08043dd8aa70fee08fc06f88ff15fa1dc43b785bd0da20592110c22f04421d04401422f8402085410187bb03de1fd446987db0fea1eec10a85fd08560e644998b510eca12f425f86d115590886091822105062544113c7ed0fb61f344ff8398844311b45d98802843b1dfc3fb821791a61eea10ac7f70022080a104c2b90566042c5d642039a321f6a100c2ff041107fe55287ba83d31fe43ff85970ff5048e09181671615048e276855903d2048c1948ac48247048c0f441eb92fa1dfa0f4c4ed0ab20eec0f4861b03d607fc231820083ff33bc1c381ff03222612100c55909da0eec0f481eb0c36241c1ce846c83ff086449441eb89da138402d41e98ab213b4007876d0496181c21d8655084a2a9c27687db15d21fda0f2c0370469077e0198190824713b42ac850f0b9222c419d8c3a8203070462482b481cf039c080812283bb23fc17f8d9883af1dc436889b083a3093439541cf88ce10dc32041c989be13a20dfcb6d047a16940d9c4eb0e15069e526802a8337180c3028348832f133400884d0831f3464222418d82ce060621a8437001d02be03e828308ce3284057417d82aa1c142a6806100ca21020bcc2d305fe24045ce819b0ed105de277851502de059c64b83e7005505d624f84b90f7905c63b185ee82cb1c2c484827682b3173432341298bb6191a029c1bf052d004e2b384228023014c008808d002604a44f14153806a023c5148115004e03a41a2412d86820e1a094c65500a5032e5658066818f03241b0405b89da154429840538022014c06580c7025a29d402980cb00260044063812d1a2a25cc17985cf09ea1f1402d823f06fa20640a981590d9e2442063c1290196031a0acc4f50b9e156c2ae83870b1e2cb409d8190829317ac30740cb80a6004c008812910da17541e9887119b6362424d86af0186032c015800f09f634a2094c01306fa014e3f98053018e04a40088053000a016c31a84730fb61fd43f887ef0c1e138c3a7874d0eae1d6449d88bb176e20ec38d86710f52189c6098247057a0b542ce867f004619ec34d8713029200e41f885cb02b21a1c26282fb030e19ac045827c82b304744418bc509ad05260648315056904a602980c700a61fd43f8893b0f52165c3f6855109da22044e7405f83ea0762029c0530022017c0ef812c80bf1fc4029805b002600443ed87ef0b06001427187a90c1e08e43a7874d0eb21b0c41d867105a2077c3dd812905ea288c02f87ed03d606142cc8954825319d42c1865304ae18045d386150c8d03d62768d0a80b7004402d808d0bb6004c435405b80b61fca06cc7e112ca1f7a02dc0d900b6031a06ec4ed18fd0366009825c80ff14440b5802a80b7004c02985cd000a194c50985cd0ca61932029c9e500271324263803900a6004c3178011011a13d42eb84c9098e088410e881b165a16542af8c5e80a71fcc009805302ea031a029c5d70ca6065a009c0110b9a004c046862f0caa156450940138022014c002805b002604b403f80c792720e6203fc0110fb61eec3f785830f52101415f860f05ea2d5c3a7874d16721dfc361883b0f26005c49f8bd7046210a2009c7f30026016c02980050fe21fd449d87a919a601fc26484c70e4e28dc4da81b30f5d016e3f9805b0b06014c10084b50fde1f343fa85430c161d3c3ab88bb0e36189c26a82d501b102a63a587d10a92200202dc0530022016c09682a300a600142e686530bde085c392405b8fe6004c02bc8a90f521d843fa40138626004c4b540538b9a132426380530aa213b4497881b0e4a015c02d887301520ed45574057898e1324029855109da00844eb405380a6160c02b83a9125e21cc1ff807f8b9a0c4c065887711ae084c51d8be480af014c2c184c700fe015c06388050f2e1f3c403854f09cd031e6af854b0429015e3f687f106261c9465e4053898e014c1d4892f10e602a402b87bb0fda1fcc3d48abb0f25015e2e68231031a015c06381b7074617c2063c5cd02ee089c32185ee8153002c00883130196093c39286f10131014e00884c9098e26ac66d807f00a6004405480c7080a0a2406e87f101ea20143d58d270f0503d626e87a30f51037600e801108d613242638bed0246) (ReplayFast.packedGroup 6 0x23a081c76d150e003a055c2c700e209ba03ac0ed145e127c03a81f504b1019667d8d0c80c326dc3b2806500c227f4346835309ca0542049c07b0506119c00e80af135a02ac08181cf01261e94125836b16f6243413841cf81560a0c23389ad0206073c04943799bca329a1bbc6bb040d0c2e019830a814f222c2ff855309da2be42338907014e2b54010437588ce187a1b9c2d3047226ba1b8c11310350db603d8b8686930bfc3da40a58866029424d8dab19f90ca60288dfc864314cc0d485f4814b10ec005803501490b661408822859f03ac0fe826b05d104a632588e702520e7a13ec651049d094615c809903b1093e65f862a845f1594502420385e6192a0bcc23902f107fe4758900835b17542eb803882fb12e4525405182fa014432b8cd480a31f6c02881ef02f9067e18a818e80a308bc101819f00a215640d6865704c6063c0ff85bf0eb61fb41aa827d0d1d08be02885710f99080e02885710f9a0ca43f5817d040608bc3fb420383de0ca402885590ae606b440488010f7e1fe412782d8833f0ca4101865700a215c42ac81ad0a7615cc12887ed0f9a1e4c3f787bb1bee067c66a87a8833f1b4c396866d0d9e1b8426d8183191605540cf8391165505f60d687ed02fa094402885590ae61eec3d487930c461fba0bec7db00a215c43e681ad0fda014419482030ae60d5468d87090d9605f43d483210f2505f60288355065215642b9853b0cae1eb43cc8239059e05f41ed8348865301442ac8657129a0232128c657065218b20ffc6490226191a0c7c039032e1734435413d8f9208ec3da408582261922028c0850cae18ac31680ef0c3a186c0c7802b16f2331c0fd85f70bde29dc2d4861908d2118c1d08349011a28042e4853500a204f43038cdb10de0a1a09ec13d04a101460bd80110876014410084b50fee18fc3b886d103fd021632b862b0c5a03bc300861b031e00ac5bc81fb0bee17bc53b861908c602141d08349011a280467b85c916d22d1c028418f8cae03bc01484a707d616d40c7897505d106b632b856506da1874315862d01de07ec01583ed07d628640d685b486db159432b85f70c3618ac316878501de186401583a503fa28621b0c567146d089609e822486b301dc597434d8226065a1a4c62b15b218b2127c6d1049d05de459862b0c5a21e4077817680e301c40074347926216d2053c4ed0a1e18741438a8b014e0db41c28da8868b10440cb414191e202640a086e4813f10340888038813b003427c8ac680d7027404f803d00d500864c280210a690d0612382b882c3058447f433b87da117219bc07901de116a194ccc70cae230a055c467050601ec055418f827e12ac32b818e86170ae4159810b0639063e3ed818f061604fc25581ef04061ea432e877e861704fc44484aa85df2fe43fe4225887a34f20c7c4b5027e12ac0c786470c96089418a885f00710bb611c899281fb075407e42eb8b6e0c2c31d42d189ca2bc2165c5110a1e05bc46442a78b7a13d42f883e30b1902f605e849885470e0c54b429f89ea2d7214ac55d032109f611f87ba826704cc0c8427b8bf22b6a131cd670c921044325425f945e11346684259848e0b7c6678a4484ab0a842c8424f8ee21ff210ec0290b6901b6140806c839315cc31041bf8bde08742f640a789da1384562406781de13ec1f6833d014e00aa001c8bb1146109c313844303e2036c1f0867b0cca008c34b86eb0e6e093c001806704aa06fc0e4870a8007000c0208358849f228c213844307c21ba41aa834d0b4a06fc0338041007e1c2c2bf847c837f228c22183e1109606fc32d423d800600fc23e8b5b044f0fdc1e1422187da12c210ec423005208d20a9c1530fee156409185c50caa17bc680890309ea2e142f082191b79054e03681230c6a059410e81530fd9087631a828305022d0c25c87eb0efe234c3dd8247139e34f427a84f7001e087416d850c82a718d4036862502ca054c141855918c6189c2cb82bd11fe1dc43ba86d10e3608f427a85bd0a6605ec110820103fd0886231806d0502048c2ac824f048e002403a8437043a117422d890f07da082e01284b083d312d433941538ab2048c03682810c6a05940a9820b050607a4110892f09f200341238635139e2d0c563813b044e00d41c385310b52082415e82f0844f04ec123831d14b20aec16e80ce83d310dc0f484f5139d07a6113862503d212e447f87750e36165c11ec41d09a9089e3c1823d0ff1088631a8165001e10d413e81528417091c21989cf1a7a082c3b788bb0c4e0af45b4821d93a6267a105c433139e091c69e82ff09ee10cc31e84b51bde2d9c03a89d3120a09ea0a9c06d0c6a059414181530866082c0918559053e280427a85bd14be0882105c7690ce21dfc31a82010921054e036828302a61e043bd84b916a1054e50384b911a61ef2036c1530fb6284412c895100da1fd4091815304a6087404a87410fee1fb425f84bd0f9a0e643dd822706aa1d943af82f9058617f421589fd11321b5c41b8299052e112c06a820b155108764a88a110fea087412cc06d02a628440c7c13f154d01b60a987db14221fdc4a8818f13fa1d941cc8559024625443fa89fd0eca189c15e824704de228c38b87ed03d632f4036824f8fe22da4127418f824625440a987f50fda0964123813f1a36063c1aa805d0f9a)) (q (ReplayFast.packedGroup 6 0x5663258647062a172c0ac41d1800a10cc4c68527196207344d480cf0b22377c63688be81a3129c517849f198e03440e8435386d20d4c4e543bd8c02116a1acc57508420ef200bc01704fe0d641e144b38d9a0cb2240c2d70cc101b60368d00875b326c31d41b98ad62284140816d0b861d741d681b8889b1c444f941b982da15b414080f503710f163dd8497078a191a211c9f906e22e120cdc19b19090ee601b8033032d0e361b483b9077a10041c68820837f195443581bf080617b2144c46705060a221e4c4a7145e18a448943878ade11321bcc07b145e18a416943318302117a12fc25f03010b6601b85cb104d082e014820a85a709fc684428980f60b4c4ac818083cb00dc01989be83af31ac6e141a586c632120acc19702b200e20a1c07b04fe329409841058b6a18640f28422813b02740c040cd8f9a151c3f740c783ae1ff205ec4ed142219542e281a500b61004190409d83160272056c16d172d02961678514809b13c42798418800b01342198005093e0cc435a4005800a013421983d509f60de435a4005800a37f2026c0c9014a24dc24f8c65002232140e0804d039a0c2c16d810f0866149c6e1805d09a102960268c850866044c08886bd017a1ad2026c433190a00d4063811301920aec0a182d8800b10cc0268005014a02b205ec0c9056a07041e6848d017a00aa052c0a5108a08440e68ca6814b0d8c278800d009a001406480330966091c2878387090101360648033086618240268ca718ca1ad408980a508be02b41e483d5005607640758706815b182412582d8814b10cc1b1824b1a3d01360648433009a0d8c642824b1b460702026c4330c12032402681c10c06091c287856d0901013621981130aca139a002c1130866029402684e7000a10cc08980c918ca029402684e7070e117449b84e5021e0414561885d01590136064811318ca043c219804d06c632140668dc2815b113c5618470814b0324089893718ca1394219845108aa139c0028555014a0e1c00e82890159029621980c9126e11442508c35183a092c05244e7806a143c4f584f1018d139624e8a3f02de2f9c4ce845505ce0e1c289428b85162f940e68ddd068104762cf859d0cf502e608f811d017219ea270c3cb0b19137e24787ee89a31fd41d9c6450f510c6e2b282ca82f31ea43c981790fe90c262a58af70f2d0a7650183e7082108d62f98a0f0469079e2ba83b2804f009c21440478db208fc41b88ff06122b245c6831107fa2ab40188047008a1adc385831b053a079c58f435b99ce1814232807b06b502ae67380aa889b22740b58a2e86db189c23b847903e20f7406b8bd886a7180427984f10899090612085c0817707540e680c501760f2c015425798de1632036c06d050a2842036c56109ea173c1a987f500da095c0f5406d8e2e22ec480806d0f510d4e298836d06a5072614281c8899b0b9c22f44c98ade05b413686031236339a263c00f0055057e618815f03010d9e34884c7136a143c466836707ca36bc517887a898f1dac36d44c589ea084e2de81718b1e17bc0b8821304690d6e1ad845c89870f1c2c844c189de26d21f9c3f309a912be31382d70b421a0a110c28500f62dec5f582c908ba0cdc1104491934227ea247c4db0fd912262778dc086e317841b843038606163a20bc4f5082d121e2b982c9003615da242c34b12ad11f62a287a088d3321415c4459897624b2033c45b08ba019c1b742378c0608dc41440bd99b603bc07580bd07aa370a226c06f08b9104600684fd08510eee2ce83ba841b336c6ee8499041a1042224cbcb006e25121b3c4ef0d222334287894506ce0d7401b8bcb085110d642d85f087f310d422d845700f22a7a169c07b07f10186322890105a608e4030443d80de116a21dc363049510e60858008886f091c54d81028853163c2c9840b07ad107601b8033032e1c3a1a9ca0906e20d4a1b6c40d141102be1418467015e0db220bc5bd0b1d01c60388dc28823104404c84950932102401c44118192214a203c1ff0d0e16c426043f987f205bc5b0845d04de0d8c67343f987f209c21ffc3ff07ef28bc17283f687ff101c1ff868905cf13cc1734407831a117c1ffc36b10f50fde517816f07ee09cc1fcc603104a339a1fbca2f02de115428a873505cd0f7e567813f0f750f6607582b6834b13b42a985c50d5a2b140d28da9124d008656b8020878b172c2d543c384fe0db21e0c2d71181083e291820f0a3d0eee2cf8a4b178e2dac4b443b79bba370a09bcddd026d0916122875e876b119c45b43a9850e2ada094c6550252100c2ee43a7845a0caa1d2ccf711c214da1d1c28714210e7e02887f4836709040d9439d8972261a1ccc4d309aa0f7c4a440438086299a1c3c55700090c0e14f817112b907fe26183030c79018e03181fe8707133c592437f88ce3072173c4f1164908f623386208393119c0e4402d884e11e423b823d016e00b41e1418d831a0b9a1bec05d1b85036e06d844a8007228c0018ae086a71944324431f8302181a060c5cf01810b66062831e858f092416c425988721aca067c9bb190902fe2e78988801f02fc00740c5818a003a037c06f001d016602c800e809f013c007404b8096003a01dc03b001d002e00580ce811f002c04740098012033a125cc8511f5073e02e8ae082a30bfc40e405580aa) (ReplayFast.packedGroup 6 0xf6020803c8003236411f804700022ab20f1c2e70a162f720d1c60107ee0dac26640b9847e0bd43a7874d0eb21b6441d8671180a0a5c14c8327064a078c02280b8802b0cd41f980150646068a106c07b1b41080e31882bd1651044e27689e50226026a0f9c63111ee073451740d58b7e194c06a864883e305ec29d883e83cb13ec2c641c39686261a068c4a901a10706523848d021a038400441b5897e1d3444c883b171a16e204dc653118d022608c8089013506965f2836b0a2a059c1358330832b204c21440bb83a6073405d8039078e253c26341438b42198200bc465002e050a0a2c16d019e232a036c06d028a040a0c9c75f113218f43fb418f896a2a9c65381b482b300141088c851bba0aec5bf85e28247127c0918c85041904e60d28236825b13d42114019803215ac231838c8247127c108411b88ca0d4a089c55106e1035e433867481ab0c5418980390b96217c2048591054218b2069c18705f609da067c04d1a1d029e0ea8a47137a104204bc9cd025900f601e8278811b163c63485f280db064c0ca8223105d018e1df8a0280c300645ef86b0805f0184017865513be01b42b88063048e0564046854117ca0b6c21085b480c7018401789df00c6025c3dd4085920616fc32a8263010a063a04bc71f0f8d023632a81590ae2063c1a280d280db00bc32a8061087e01b41178565186d01b6680802f00c2195448185bf0c92044c0c789030806102432a85bf0c92277c2c8886703e608d2030c06100c600bc00887eb084e1ea426f878c80c301b4031802f00221fac21387ef0f5219543ca85ff0f9a01843c9406d8f521dfc0e1802e80c715640368063087e00bc68080110b9e13d404b80a70a6501b60918063011a0e8c0174063811a00bc00887eb00da03d43d480630efd01b6036802e812f004404b85330322309c619408d811a033c01740a7844a3412046c02f0caa00bc3978113005e02341898039014e10240e0408d8226359c0cb402f887e00bc3f5813f011a1fdc0b280b781061b9a017c1e50eea1c6c3b889fd0ede109c01784430aca1fdc45d84b9084e1ba423b83dd0c4e07c423c80d70a020d2c33d836d1432143c351827b027213c4346803b052602dc08d8002807f00fc06a80b6805f00bc3e687ed0fee00bc11887eb04521d9c38d875f0dae1d944fe843f027e08043dd820306aa0fd4485830d0886112c2fe842b05860a6414b80d511a908c60f282038ede22ec11482030fd508a621f8627011a04fc0b28dac84071fdc3b788bb1a0215ec31381f10dd2109c25c847708f20f7406b8bd90ee227f442687cc805f00bc3fb843f011a1fac25c88ff0ede1dd438d84d50242000a017c02f0fee189421f816502f107963fe87f6805f10fc101813f0fd600bc0f287f684071eec01787f70b021dbc0e8c08311fd00be21f802f011a05943d4402f8fd621943fb802f09720bbc3bc402f8fee1fac017843f02ca0a0421387ef0ffa1dbc2478396805f1fdc21f802f03a208a410187ea8453023409187a8840700bc25c87fd0ede1dd445d871b0c4e25f415e8779050213220f2c245120107465d1877e8387004403187ea838302fc680412781ca049a0dbc0c5056905763b786e90ee227f422280d508f100860f28020826f0f5c2c840cf8caa231a006c00d070a343204bc3b90c9d021e1248c0a8107020c0328655154d020e00887f701061eec0438573012e054c3d487610d9e1dbc614883702f616a414f8d070651025e043857301061eec0468c2d012e1ea43b086e3060d025e0438573011a30b42198083096a0a042e184870036329c1e78d01099e0c146328def14c20572043c0830f7600443c98acf02a638143f74083827e020c21980870fde156468089a11229021e00887f705fe04fc04187f1086600145e385970fda159430480870512091c4e7809109e20b9c1db40878f52025c0e1823d050a1e4a041c433000a12d44c68cb10a4e00a44d480cf051637743d481c112020bcc3b286d1128e1914043837c80cb12d404180650fe2240c55381370f7604fc30d846303a104de03287f1096a240c3fb828f026e16a45938446826f12d403287f112061fdc17c8083047e04dc3c989750f521d840db86cf0dc61dbc3f78ac9144a0c4446c81870d16191434d832d0e3904de03287f10586020c0db81370fdd06de14784f5060504de36f82290bdd019625a8137154e05643dd823f0586080c3f580650f261cbc3f784e31bee1b3c36c829908ea215a09bc0650f26020c00887f705fe04dc3d4861b02a61fbc5e38771131602344f784630a8e1f3209bc0110fee0bfc03287930106094c0e18137178e1fbc30e83b5050d04de00883de80cb0f0c00887f700ca1eec17c89750af6020c09b808d065213b444585030bfe025c236863b0b52016c1d08320826f0f0c00887f700ca1eec17c89750af6020c13482610c3a025c31d8bc70b520ca43f7894b00b613b455f832080cb0f0c00887f712ea15ec04184b5027e10cc002826904c20bfc0db80370462025c5e383290fde2684032860904b204da04bc2ff0f52025c3bf42318866102c2498ca7093a1b520dbc2ff003615ec01c82310bde33dc6228deb036e1b040a38c3d0f510f0e25a8aa7078a020c17a861d050a1f4a041c3c3154e12d42ac85710aca020c04681d11a010f0e25a85650a7d)))) (q (q (q (ReplayFast.packedGroup 6 0x96028802480c31dfc002821680ab015400287bb0f2601440e487f510b21dfa02fc005010901561cf8199000a1eec02a87a9012612cc3bf4055830600143dd85810d9e2892007c13500bd00260af8220800b00243f7800500a21fd4680800f0fee00d466b8565045e119c02887f50caa019424b8009000a1fc40f584e30e321c5c4c588bb12021ea44ef81bf0f2616a40668990806b014400dc0210fe9003e1cf81d10ede22ec56f8021000a34040048289001e170c00c400f800a340400480210512006c1e787cd03a21dc40048021000a34043f7898b000a18d401a8773001d00d62a38792804300bc3ed400f801200141238289001e01841e7873e801f01f4173831a8013003c01a80090aa6221c4fd836309da008201ac0050651009e1da83a8804b054c3fa400f80a21fd40028d0100121584443809d09220026004802f073d00261cf80090ab2171432a81290bd9002609f87eb0fee1ff43b788bb02ca24043d3400580a21fd401787db004e003c2d48005084a10cc3f58181091a02c4004827d0fee2d0c0124009804e00140c08433014e1fd4041800508661fac0138181091a02c40e08425001e16a4004864b0fee009631c876f0dd2018c23f4009804e00140c087f5010610cc3f5848d0162109450183bf08fe1ba438b800908ce07aa004c027000a060424684331406291c0708009006a25140c9800f08c2099c0884005801e149c0128005018a32c2002c025004e2a1c27d82b10b260cf40028bd30fb900160128a87056213ec2c9833d07960efc2938005048e02c410887eb001e16a4258827d0fee2a9c23d86ff0c710096013800f02022a1c293802501ca03a422e845f011e119c02a408f811e093a074c35f01fe00aa02ac463000a1fd404184fb00aa2a1c00785a9004e113c25883cb0336103c1c585cf0fee03a408540ed88b611741af84b081cb009c0078101004a2a1c123805d01ca3072002c0051089039654382470f52009c23380e50c8a1fd2072c24f07f2023e3148a49145d0096013800f020213ec293802501da01e4072815900aa0502012c027001e0404012833d0b122f4c22f4025801e16fc013800f020213ec012846700aa149c2c98005150e0a9410f85a90fee132c553808f01e203a608b88e4811f113c074819b022a103c01c40258a4e009c007810109f6164c002802508b628bc074808f028316fc085c4cb022a32c2047ca87048e003c04785bf0216187c088c5df0c41042e3fb828502f1040664289971bb103fe3018c85067a3792048c58d10560f2c510802a801f03fc00782b1190a180c013882f000a074c0e681810b1a20ac1e583d1005600e4510846700aa042c265811501d2039422f400f80a2009c4178a87001e060404881011b8502463fa8083004e20bc5438141044a0244088864f03bd0506013800f056a0af44178181150e03fc0e981cd145e1fd40a08039033e370c635808304b9067e07f8027105e0734517800f03022a1c0804141804e20bc07f81cd145e003c15a80ef005606045438035028204061c18100828306040f78dc2801f03fc013882f063e13d42c58181150e00140e981cd001e012c062802b0072067c1f683eb08ba118c0a0419f804e20bc18f84f503022a1c02580ff039a003c01581d3018a00e42c58005077a117c23183e902830e2420984cb02171954324400583a60734002898d194e00e42048b7f19720ac440a40ff804e20bc07f810b0c06210c642410b950e377415d40ff804e20bc07f810b150e012c15d410b821603fc013882f0302180c1238c850b2a0cf422b8467183a25dc1ec410b81fe009c09b882f11ee163c5f28cc70c0613ec025810081ff042c07f813787ce164207fc02702162f4c07f410b905e060422d845f08c610ec14840ff8b1e009c015882f0302180c2778a690962067a013c0ff055a0abc0858a87004e06046ee804b063e23ec0d6819f028209f42538d43026d050607f82af004e06041568a8700960c7c47d810b035a067c0078ddd0282130c258419f877a117c2318290828303fc15782ad150e009c0c08ddd0096042c0d6859102470f5c4a283e708bd009e07f82ad150e0abc29384fd0866009c21c40ff8246050407f81d501fa104402889bc8327075414e40ff80a203fc54382ab09f6164c3fa80ff03020504179833d07a2067c0c9845d00ba0eca0c9c7f70fea119c04182230c7903fe0c08141024632146ec80ff0b160ae40288193137a0f5c204890281ff03fc32a80ff062a0c4c01c8229030232140a08647080608c415c81cd046e09146e1809108ce2e2411a424580de11445d24237830208940488dc3130200ac1f78453174908c6114825481ff08a40c980ff145e0954318419382820bcc3fa808303262b7a114c1811bb2321417985a90b0e06b415c8315057a1fdc0288a3283df06040488467067608920a0c1230fd607bc3fa82f3028218042128181086e16a40d683150fee18ec3b786e914060efc04184768283091c5438527139e27641c18dc3021e05040d68591039a0a8448741ad835a2eb20a0c58b06822f941f383e508bd048e002801105e60c745d680110fee10cc29381230fea26a40a082bd0c4e1d7c44c80830c7908960c084670879088e3ba871b03d5084622b837f08bd06961008047916a1fda020c82f0b1e06942c680bb11ad) (ReplayFast.packedGroup 6 0x6540c440758c620304228845504be011c123808300ea2c9402f86070686079c20a87570e3606542694125814e04a40928456831322d40c440479a06011a0b4c3150015011e31883f7145e030400d819f00f6064418486130e9a22640d2833f05e6011a002c3f7094e28bc04182471a9a05a4002419f803618c4060819b8c1e1d5c38d81eb032b12e43fb418d8402226a052cb7905be06341b581a3014a117a0c9c0b70251064617282d2830f0e640c2c4bb106106064a484d682ff02dc2c9417982e620bc0724173817607920b2c30f0b6e061c1d6415f8c0613ec07282b882af13d42e8815682b305642c6415d8b1a31e40acc0b70055055e05e858c82a702dc076414581ca03a20a0c631059e117a088c26f04e605b402a405b81ea13b42a88b0b010a171428781670322016c08882190be20e6c573413f89da155c398413b8ad205b445781e30a2d04d6137826d010204c2096c63b0b6604b2098c3410132003a096ca6311b220c2094c0ed1bc603ba092cb05141a38540744123960a0f94591858501d221ec55080e1142d045e1dc80e88223176402d840101ea15444da82d88217138c1028d22820f138c2d6837a820731ac01c410180063402006c5d9001903fe23984ac801711cc00540f188e6132a077c4990fd503b624987ea81d312543f540e59bba1faa06ccdc90fd5035e24187ea81ab12743f540d189421faa066c4a50fd5032624587ea8187030c3f540c581921faa060c49f0fd502fe25187ea817b0f4c3f540bb87aa1faa05bc3cd0fd502be66d87ea814f10cc3f5409f884e057204ec60f002d01fe06c801c806f15a403f400d806e003204bc3eb0439024e0148a3e812313bc1b3408f84fe0512042c5c501b9020e12680d080e7000c3fb406b89361faa002c0050e8d019e002807280cb001442e4063800a31d2030c0051331017e0028cba80af001449a4055800a0a32028c0050f39013e002865880430014238401d800a1f9200cc0050f61005e0028804802300142bc4003800a00740108019002e1fcc31a821500221fac3fa87db009e1fb425b89c90fde14f44b288c10cde1d3c3ab82d705aa0d5c001871b0dfa270a027c66b004f000c45440178032008400e8017065e006c3fa87ed0fde00443f586350af614f426d896511821d3c16b82d5117612bc2d0873b0cfe09040274017800a008400e8017004e015c0bf4027800a066400b80110fd60074010801900a22064013880480a3005c0108056802f007401080190fde16fc67380510036015400b820d0e960af4548405580221fac010801d00321fbc00d8253087e1fd43f684df0efe14f44b281210cd623043aa8757071e12ec25b82d705aa1cb4350871b0cfe19ec26b86950d0e1bf40358393041d014600287f30fea00146548ce70022230415e805100aa20bc592874680ab32a4477405199ce01ec61081ed0b1e164430084fd024605cc1e3820b08be04c41b7404f8a7a18343a6883b0eaa1cb438580d315f606145278a2b07f616ea020c42f084e08e45e4814f15f61aec103811f02420ec201acc03074d009e28488b90dc6001428486270eca1b143d8880d09b608e44d1868d029e055c0138afb023e0dda00cc5bf006a20bc27a88a5017e00640208b530aba06445964019800a00d445285bf105e02fc27a802100220a8c48f855b152e03041c08d3b128a322464280190c9e0a9c4de83e3086a027c08381ab0352040c1ac846f0832296a020c0970a6100d605f85bf09ea163c008803512ba086c09d802919120a545004035817e13d448f8b531659009e002842d085e109c2fe85090f620dcc61e83b1029e055c0908afb06ed00864b886530c56008406a85bf002203bc17481fb03ee035c2c784fb10ea1642010c65301aa16fc47e862d0c562de432483e7192500760108027012a035424481d30b7e20bc00d84ef0b1a00443f5801d062a00e41e88dd90302183c3a787f5005f000c3ed401d800a008401384890b7e20bc277858d017600bc4f585150ace15a400e81a111ae09945f282dd04d60f9c5c3804108d500be2df84ef0b1a00444a2840919e1009e00285bf004220bc2778c79004e272c0c084710122092a013c5bf09de163401080d5091220bc05d81d3002212ac013864f062a0a841558039024a23ec1e883c7009e03c40ca4027802218d410a801b09de16fc2c683bf0fd612d42048477128a1c3457289ea804313bc2df858d0912004401085670a2211244f5402189de16fc2c6848918da06f429d85bf09de1634636801b09120d3c68e401b800a1fca00ccc85036d00262dd86670e790016028801b00a21fd4002855900c6195466b812d0012009c05e8d00800b01443fa80190fee002400280b6803300d466b80550fdd002600c828300a210c43fa802100320a0c057823d08ce01ec164801d03620b1c032800904ea0604673833701d9009600887ea803300943f7801900a21fd402a802e803300640dc805e8033017c01280510032006a02fc05f065100be01780050f761b1c3b3871b0efa048404184d480bf014402f87f70fea0184002828300c600d4057823d08ce01ec14483750ca2021400e81b1058e09d40c0861700cd021603d8467050608f4057800506b60ebc5bd827110c21182032c07b04c20b1c1bc818103b5018e00287bb0fee01443fa808316a1)) (q (ReplayFast.packedGroup 6 0x78425f84bd18121a1c35c860f16721d343ac822d107619c41958121000102d628e851b038902ce3df860f0a7a136c3a7874d02ca2784451883b097a12fc345809d105a20cc4d8409d8bfa090a041c7c10c1e08fc0da898680ff1f8403f82ff0e9e1d343ac8899107619c43dc852111fe37dc175830d07fa000434380828093031416f88f30682033405f8812807301a42de84f502ae16340b9858f016e339c5bc887b019a035c064815902ba072c0fa81c7063209cc01c84190092049c08a406980d2006a01fc427114600fa041c1210d7200d2034c7f10fee020c03a8069013a183c3a788a30bf2218c4e340838fee020c04ec7ef111e250a041c07500d22c2c0a380830c1e1d3c3a68899107623fc53186c3097a1ea417f8bb704720bb4556863a8107271c1a580f50c1e1d3441d88990e9e228c3c982ff17e204b4583844280eb00143ed4069803601a43fb403f8dd2111401f8b5a80d301a44c3406f84722232034c7f10fda183c3a884bd097e16cc2d88637000a1f6c307874f0eae1d64451871b0ce21bdc2cc859b0cf606044a4841b064e0d5406d4065817e054a023c58f0b1a1c446d78b0c80871574046403b8f92024401d86908083109c555403b95de1ed2010c0af0289001600d8005004200ec4b58971145e07f45af403b800a00ec307874d10760104010896b12e20f242b48de68083008427680050ca6252c2a88b7680773304002c021000a011c01d83691396046c5af860102820e1c6bb8acf02ea19ac3bd403b808e01a40108083000a10fc032839d0fb21f246bb813d1022150c15f81990ad2246439088a719fe00ec3a787550eb21b0c36c82d10e5a19c449f8041028e1a4440b87430216041c34580310d2a198c35f8043029a2dc2032c04700d2008404180050a0203040538631057a28b4307874f0eaa1d6403286c30db21cb433887d90f9235dc09e88110a8624fc16281990ad2080c0a3869100ea064440b802b0162042c08381e105361a2c095815a80cb001402380c1014e183c3a7874d0db222640374047808e01a4041800500420654307874f0e9a1b0c44c809d0fee13bc31e81a100ca207c17985a9057a0b8466382e3027223b4536856908990276307874d11321fbc3f8817d0fed011e03480210182029c3188cc706d6011a041c0211616051c0348083013a0524051c39d0f91020e010855119fe2c2c4a58887000a331c6428631145e020c09f81f903ea11341858a351a860e9204ec55119fe2c2c4a584ed110e030405386310ba607f403a80e1082e16f4074895f12ba14da034c0050f51010605a82f68043006c0108003004210fc00280250f52028c02080b90eb61efc40088d100d21d3c04e4069857e08ec36186d905a21c2c49f825b13060a5c2178475016604ac33580070d2e01a2020c0210006028c0028405017200843d480eb0c1e1d3c3618025085a10bc21f87590ce2010415f893f04b6053c00386971282010e08f804280831d6433886c3171e1f0429e8025085a194c31682bd1792055402040eb8eb6223205cc0210146029632988c713ca098c1a640a399820082050c60f0e9e1d6c55840218fee00840e1801a8043006c307874d11321ff4002860f0e9e00843a688990db20304037c8ff096a1ea43dd80e905f20b32010c0210fed019631e863905e616a40f940218036223c3fe80210c1e1d3444c88ff0182001431882e1198e0d940c740218fee006c0e18020808f08e410140218fee006c01080650319008601080470fed00860608065000a18ac3188a2d01d60ba450b81f703fa02e422f84570252008405d80a1014601bc27e858f0bbe06ec69a404780360194060860f0e9a226402380a508bd011e00280c1008e114c06087a90f7608ec10140658fee006c032839d0181019600280650c62331c171801b01ce03c43fb860f0e9a226407388b503420bcc2d4882f024a3214091845b08be008459183e90522237c0e982a90712370c2098102824720bc0378122824b13ec27041238042049c4bb8c1d16b2115c08a8b2307d20a4446f81d30712364a073c0b701de03160bc80c51961019600d87f7073a019203cc12303410196002860f0e9a01e4318812508b6117c0108b2303222a7c07680e7018a03944af8345180e01940d1855d0315049603c8631057a001402e812503122c8c0c88a9f01da031403784b5077200e41a2840d0c1e1d340c9853b0612062c0d1c2ff1bd5062e0c585368327183c3a786c313c225ec1a441898dda1ea2092c02112ee064422b40798186064422f845700f20082091c63711fd03ae07580e108be2c8c07740b996462fcc2c940a5964624740764075814e03ac070819108bd0016681800516f2006c17282df040201d40c484a7014e02dc07680ef077204346588ce280eb001416f8201003606240028b79094e01d400d807b014a0f6c16f82bd014e049422f812301da12d4307874d113223fc05c87c8824b129c05380470326116a03acd03000a0b7c10082bd0036183c3ac867112da1dfa023c0a7024a116a002cd03008e006c002835b041a30841ff81ed0c62030403a818991361fda03ac2f3148a0802002c63100ea030400d80050c1e08043a6875711321c6c0c441a1897218e20cfc53d101106460778b0501d101d600d860f0e9a1d5c44c871b0c62030403a82010313) (ReplayFast.packedGroup 6 0x4601b801f061200fc008860b0e9e1d543ab86e1114622ec336871b00e2025440480150f4100460038053006e007c01f824700f6018400c801080c3001c06880d51a0200ac06280928023001c00880a7007e0184591860701da03bc5f9810d032e100c10e401f80ea1fda00ac5a10fd2168c4608c13003e19ec33b86f9002a14140a58aff0cdd01d601f803700ea01e42ad84c51a0101e60b1874d113201e444d4075807e00dc038c01919523404033c05300d6019a037c2bd118900de01b800500e21fdc021cd01007e014c0358067008602a2035c007018a01ba033c0070c161d3444c8053018a091c05789db0682026446b82f311b60c7431d806b021e16a403340718fee15d401f8d0100d3001c02980c500de001c02980c5048e02bc03483410132235c46d831d00d6043c2c480678b1602ec033815c80df075407e84fd02fe2f92034c00700a60af45f2842100a6031405b85ed00d616a425a82f080cf01c400340138b1a163c0b880b7017a004c68e40658ace290a02dc05b000d018e01f83470209016607a800680af001c27689b480a70014220860e80a3001c0b6856904fe033c2884047808e1f442a78798809f067c408402d844e00b2006c00d023901261f082d517b1011e2a285430f1d010e2de84f5114a163412b8c6d008500060008150808b00046d34041800236c201fc001009d00f600087e68077000440740398002207201ac0010fad00c60008806804300043cf401f8b46050a00ec0d501cd006668084f50b7a163c2c681710ab631b407b808c801f183c000874d1132054445a400d83fe16c45388406800f006c307874f11761ea448080058fea000600d80010006003c00387a9004a18d4002860f0e9e1d343ab883b0e3608543ed8ab3001a08e43a187f0802f150c3e5400d801a202a007c00f02260002006c23908b2228c5ba842715e606cc32f86630d321a9c045895b16c6003401f400f803600040018001000a18d400387a9001e0854050400f80020294000800f09b217ec04d89e505e634ec1b881f116dd003e00280010c6a0854003806f0f51003625b81848013091c02a8134800f006c000800300120034000802500ea109c003860f0e9e1d34451883b08860d2c0568de6801b0004003802500ea109c455805d014a13b416f8247083a181c5da80870262003c02c8a45001a34ea003c0010006000401280050ca622cc00387bf002e1f7a003c0010ca622cc0128005000e1f8c3e180178c1e109c11f874f0e1602943ad400784a6005c0008025084e272426e860f0e9e1d5c00388aa802f000401284dd0ca60014307874f0eb21b6433880090f720bd411f80210e16166c2cc862d0cfe0af40298afa801327040004007914606cc5db870b0e360104221809d06a21bec00383f30d2e06ba000c001000a002400b87f7003a006425c87fd084e08e432e81dd02c21dbc063812f0dd211dc5ad8339008a03e4003869d0115005e0048069002e13bc000800500621fa43da84270c1e1d3c45186c308860d2c58689eb028e159c2b489a3008e0af4084400980d2005c2778001000a094c47c80090fee0074031805109721ff421387710ede1dd436886e90e3611dc4be83bf0b1a16f4658806700690026034801711f200042bd800500621fa43d084270c1e1d3c3aa8757114619b4396871b088611641a58b0d138e27ac0a388110a76159c0c187d9110a06741c883950456149400484d2802f000403480050076007c66187f7003a005c25c87fd084e037c01c876e807700dc3fb801d002e00643fe84b9084e1dbc0b080398dd2136402b89d0806f0e743fb401f80020014129801f0fee007403187bb0972109c3fe82df048e1dbc3ba86e90e3611e44be80b1119e026418e803581e61dc436889fd0ede109c04f8445007e00f4065401f8002028c0008069000a0b7c4798247003e00c43f484270cd622ac3c5805d176a36840f682b90412038c09b80fe8063261c00fc7f709720006034800109de00140248035006200643fb87bb057e007c2b4891911d21a4428780af06c2051c0b5835d006e282c06c86c103d200e2018c00500d20004024803500622b3c2b48691123202bc0b588e909de143c1ae8361006e036401c84b5130e22b401d4031880a080403480050f921ee4307874d113220ec4d8827902f601943e08b3901a623fc30787590ce212f425f8833006101962de80dc806b13bc0bb80910ace27d405b8daf10f60c5c01a404980d2012403480c5198e03f4057806500fe236c0e9815f188d01fe66382b7039a00d43184065818a331c01c806b039a02ec23440018002006a004c3fd0011012605f80b701ce280c057403980ca03a401ac0cd0055000600087f68043047c1608326800301a42bd8005000200e4010820100fe1014307874d107622643a7890b14c6236404180b3016a1c2c4198276806312f425f868100621a7435f803502421c74455402180d2183c3a6889905fe18ec31e85a9096a05cc4178021019a02fc015815d198e07340af40398002183c3a6883b113201a42bd851900720804202890b14c629942dc403980d216f427a858d016e05cc06288a5105e05746428cc7056a236c06680208003183c3a7874d113223fc002803900d2012403f82010af6020c059890b016a12d411f870b084a019443d80cd0056))) (q (q (ReplayFast.packedGroup 5 0x14c008801300120154014802500d6026c02f80770032002c04f81690095002e012806b05660ad40ec804b0066002a00ec0030027004c002400d801a00743f1401380260044024805100120044029805913b6001a028c00900a601ac2a8809d009b252c02b805500fa00ac03b806c8093004400984ed0aa2026401f8212805b0244047401d8c4e012449e4013803a1fdc3f787f10c1a1d3444c80130e9e22ec609804c803b0074004860d0e9e22ec451801100a601ac0168026805f0024029806b02320bf4044802f064d01363aa872d077500be15e805d013500b631382bd039e026a00ec60d0e9a226400e8023003a18343aa872d0022014c04e87ef0ee61cfa014c029006e01ea011c7e905fe374200ec01100a6026402687da801f003c22f401386022c0a008c00502023404008857b0026019c039401180222754039401180a6004400e401380261f6a00ec06b014e0074062807d011a07b402f4013884e014c147860b118219bc3a782d705aa228c3748ae107c2008c33286f50d5203ec199802c8023029c029800900d6022c00e80c500fa00ac15a807701a2225a007c0d501a201fc01b802a801300140078025012a183c3a7802f00a60044028800f00ea0024042841d129604cc03f40098fde003c012800300220144307811b0fe2138c02387570e361d54396874f11761674313859f0f26120400940078012001a04fc131000d027609d800681370444003409991f2001a043c087000d025e055800681271304003409185ce001a047c2cb000d02361a08006811728c400340838756001a03fcd4d000d017e02f800680fb2f94003407b97ce001a03cc8d7000d01de03e800680eb01ec003407184e6001a036c26f000d01ae123800680c30b6c003404185ba001a01bc16f000d00660b38006802b05b4003401392f226442d6818680230014080800f8032004400780388023014c0088051002a00dc029801100a200640108015006a153c309874d11321d54396803f00720004020863b09de16a4009403789da154403040198fee00440288019006e011c031c4ed0a76018602b8062809b001c12384ef00d900de4ea800700320044028803709da15444da8062804f009c0034037800e0044029860b0e9a068c013c06b015e276200fc7910a8a1f8200cc01100a6046c04a80150032009c3f4401980a600441ce8015800e00fc0478247002a13bc03580c500ca004c057841903ae32c200ac007007e159c0478247002a180427884f3009a03940498dc3075631ac5f2852f012e045a00ac0070ace0d844da8be50056030c03b80870755004600287f7006e007c008830913a9) (ReplayFast.packedGroup 4 0x4012800d084e0044029800900d600ba007c001004a109c0088053002a01ac0168c1100e1003602980010006004404e8009002a002c29d806b002e00b4038808100f234ec2e5841f123217c4119825080030044005800d007600e42a28021013201140008890801b003c00885010016008c0238019003a007c30788c50e9e1d3416b88a311762264006401f8052002a00ec00b0a76002402984ef01260d84032807d0056015404b40198046003c008802700a6002c00f8047002201ac307874f114622ec31382bd00320074005853b0012014c035805d0102112c04f8c40804f009c029402f8c1e22ac3a7805d117625fc04d40178016005c3f0402d801614ec02980610082069a011c00f0022026400a800b0a76014c035860f0e9e1d3445188bb1132008c31382bd00e2121428b402988fa204200ec08700e2039401b8082803313c4032400f8022002c29d800900a6027402383690026066c053800e802701dc0164011802204040088d010026002c00880a90a7600fc1ce80688027013c0054011801600c429e803a8017004c005805b0021002e002800900a6004c00e800b004a004403586110e9e1d543ab875911461cb4350867113b6026c02e808115c201e43f0877d0fc634ec2d783c1005e0fc433e400b803a014c008809d13b6)) (q (ReplayFast.packedGroup 2 0x72005c0630015003e001800d0002002c29d800900a601ac026400d80020164001c1011a02000c680800b0a7601cc021803f00d1000e1ce80728003002c0298011000200ec2a28543004200d404e800f00790006029800100120034001801300de001a009c00b0012014c008853b00d6004c037809a801b) (ReplayFast.packedGroup 1 0xd80050006000402d800d0002000c005801100060004276836100a601f4007800d0012001a008c003001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438848 : (runProg 6 (evenMask 217) (s2438848,get4 s2438848 0) p2438848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h27 h28 h32 h43 h44 h46 h48 h54 h58 h59 h61 h64 h91 h107 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u112 := (R u48 Z2435 48)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have good : Claims4 f s2438848 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4147,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1110,(R u71 Z1991 71),(R u121 Z2942 121)⟩,⟨(R Z469 u66 66),Z1416,Z2303,Z3376⟩,⟨(R u71 Z714 71),(R u32 Z1543 32),Z2541,Z3708⟩,⟨Z905,Z1775,Z2713,Z4023⟩⟩,⟨⟨(R u6 Z262 6),(R u71 Z1153 71),(R u120 Z2049 120),(R (R Z3102 u122 122) u123 123)⟩,⟨Z568,Z1456,Z2362,Z3437⟩,⟨(R u48 (R u32 Z758 32) 48),(R u32 Z1589 32),(R Z2616 u59 59),Z3776⟩,⟨(R Z976 u28 28),Z1830,(R u54 Z2770 54),Z4047⟩⟩,⟨⟨(R u1 Z376 1),(R u57 (R u27 Z1231 27) 57),Z2126,Z3245⟩,⟨Z613,(R u32 Z1484 32),Z2396,Z3563⟩,⟨(R u65 Z835 65),(R u65 Z1679 65),Z2651,Z3833⟩,⟨(R Z1025 u5 5),(R Z1874 u5 5),(R u120 Z2835 120),Z4084⟩⟩,⟨⟨Z431,Z1297,(R Z2169 u122 122),Z3320⟩,⟨(R u70 Z667 70),Z1516,(R u57 Z2497 57),Z3614⟩,⟨Z875,Z1725,Z2682,Z3874⟩,⟨Z1057,(R u54 (R u6 Z1924 6) 54),(R u120 Z2891 120),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4152,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1122 7),(R u71 Z1999 71),Z3052⟩,⟨(R u27 Z480 27),(R (R Z1423 u91 91) u96 96),Z2309,Z3384⟩,⟨(R u71 Z723 71),(R u27 Z1547 27),Z2570,Z3715⟩,⟨Z925,(R (R Z1796 u67 67) u107 107),Z2742,Z4030⟩⟩,⟨⟨(R u70 Z279 70),Z1163,(R u57 Z2072 57),Z3200⟩,⟨Z576,Z1462,Z2374,Z3446⟩,⟨(R u1 Z795 1),(R (R u32 Z1611 32) u64 64),Z2623,Z3784⟩,⟨Z982,Z1838,Z2806,(R (R Z4053 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z396 65),(R u121 Z1251 121),(R (R Z2142 u46 46) u58 58),(R (R Z3259 u123 123) u125 125)⟩,⟨Z622,Z1488,Z2424,Z3569⟩,⟨Z847,Z1687,Z2661,Z3841⟩,⟨Z1035,Z1883,(R u120 Z2839 120),Z4089⟩⟩,⟨⟨(R Z443 u2 2),Z1309,Z2269,Z3331⟩,⟨(R u70 Z674 70),(R Z1528 u96 96),(R u57 Z2505 57),Z3620⟩,⟨Z882,Z1733,(R u120 Z2686 120),Z3879⟩,⟨(R u54 (R u6 Z1067 6) 54),(R u70 Z1944 70),(R u120 Z2903 120),Z4122⟩⟩⟩,⟨⟨⟨⟨Z161,Z4157,Z161,Z161⟩,(R u7 Z1130 7),(R u71 Z2004 71),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z1430,Z2320,Z3390⟩,⟨(R u71 Z730 71),(R u27 Z1553 27),(R (R Z2589 u118 118) u122 122),Z3756⟩,⟨(R (R Z945 u67 67) u91 91),Z1803,(R (R Z2750 u118 118) u125 125),Z4037⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u120 Z1196 120),(R Z2086 u43 43),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨Z580,Z1471,(R Z2379 u112 112),Z3515⟩,⟨(R u1 Z811 1),(R u1 Z1644 1),(R Z2641 u123 123),Z3803⟩,⟨Z993,Z1843,Z2820,Z4060⟩⟩,⟨⟨(R u65 Z405 65),(R Z1263 u91 91),Z2156,Z3291⟩,⟨(R Z631 u69 69),(R u32 Z1493 32),(R (R Z2433 u107 107) u112 112),Z3575⟩,⟨Z856,Z1701,(R u120 Z2674 120),Z3860⟩,⟨Z1043,Z1890,Z2844,Z4107⟩⟩,⟨⟨Z453,(R Z1319 u122 122),(R (R Z2274 u107 107) u112 112),Z3339⟩,⟨Z682,(R Z1533 u96 96),(R u121 Z2522 121),Z3656⟩,⟨(R Z892 u66 66),(R Z1743 u66 66),(R u120 Z2690 120),Z3883⟩,⟨(R u54 (R u6 Z1077 6) 54),Z1958,(R u120 (R Z2908 u118 118) 120),(R (R Z4127 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4165,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1146 71),(R u48 Z2022 48),Z3098⟩,⟨Z538,(R Z1451 u61 61),(R Z2327 u125 125),Z3424⟩,⟨(R u32 Z745 32),(R (R Z1582 u91 91) u96 96),Z2594,Z3760⟩,⟨Z951,(R Z1825 u44 44),(R u54 Z2759 54),Z4042⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u57 (R u27 Z1220 27) 57),(R u121 Z2107 121),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R Z602 u5 5),(R Z1479 u125 125),(R u48 Z2385 48),Z3545⟩,⟨(R u65 Z828 65),(R u1 Z1659 1),(R Z2646 u123 123),Z3823⟩,⟨Z1001,Z1849,(R Z2829 u56 56),Z4079⟩⟩,⟨⟨(R u65 Z412 65),(R (R Z1291 u28 28) u58 58),Z2165,(R (R Z3313 u96 96) u112 112)⟩,⟨(R u6 Z647 6),Z1500,Z2488,Z3591⟩,⟨(R Z866 u2 2),(R Z1716 u2 2),(R u120 Z2678 120),Z3864⟩,⟨(R Z1053 u69 69),(R Z1901 u69 69),Z2849,Z4112⟩⟩,⟨⟨Z460,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R Z2299 u46 46) u61 61),Z3353⟩,⟨(R u7 Z697 7),(R u32 Z1538 32),(R u121 Z2529 121),Z3690⟩,⟨(R Z897 u66 66),Z1749,Z2697,Z4016⟩,⟨(R u70 Z1095 70),(R u7 Z1976 7),(R u57 Z2926 57),Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4148,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1113 7),(R u71 Z1993 71),(R u121 Z2943 121)⟩,⟨(R Z472 u66 66),Z1417,Z2304,Z3378⟩,⟨(R u71 Z717 71),(R u32 Z1544 32),(R u54 Z2547 54),Z3710⟩,⟨(R u27 Z907 27),Z1778,(R Z2726 u61 61),Z4025⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u71 Z1155 71),(R (R Z2059 u72 72) u112 112),(R Z3103 u123 123)⟩,⟨Z569,Z1457,Z2363,Z3441⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u32 Z1601 32),(R Z2618 u59 59),Z3778⟩,⟨(R Z977 u28 28),Z1832,(R u54 Z2771 54),Z4049⟩⟩,⟨⟨(R u1 Z377 1),(R u57 (R u27 Z1232 27) 57),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3247⟩,⟨Z616,(R u32 Z1485 32),Z2398,Z3564⟩,⟨(R u65 Z837 65),(R u65 Z1682 65),Z2655,Z3835⟩,⟨(R Z1027 u5 5),(R Z1875 u5 5),(R u120 Z2836 120),Z4085⟩⟩,⟨⟨Z437,Z1298,Z2263,Z3321⟩,⟨(R u70 Z668 70),Z1517,(R u57 Z2499 57),Z3615⟩,⟨Z876,Z1727,Z2683,Z3875⟩,⟨(R u6 Z1060 6),(R u70 Z1935 70),(R u120 Z2892 120),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4153,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1126 7),(R u71 Z2000 71),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R (R Z496 u3 3) u43 43),(R (R Z1424 u91 91) u96 96),Z2311,Z3385⟩,⟨(R u71 Z726 71),Z1549,Z2577,Z3735⟩,⟨Z928,(R (R Z1797 u67 67) u107 107),Z2745,Z4031⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u32 Z1168 32),(R u57 Z2074 57),(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨Z577,Z1465,(R Z2376 u112 112),Z3488⟩,⟨(R u1 Z798 1),(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2624,Z3787⟩,⟨Z983,Z1839,Z2817,Z4056⟩⟩,⟨⟨(R u65 Z399 65),(R u121 Z1252 121),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3260 u123 123) u125 125)⟩,⟨Z625,Z1490,(R (R Z2429 u107 107) u112 112),Z3570⟩,⟨Z849,Z1693,Z2662,Z3854⟩,⟨Z1037,Z1884,(R u120 Z2840 120),Z4102⟩⟩,⟨⟨(R Z446 u2 2),Z1312,(R (R Z2270 u107 107) u112 112),Z3333⟩,⟨(R u70 Z676 70),(R Z1529 u96 96),(R u57 Z2506 57),Z3641⟩,⟨Z884,Z1736,Z2687,Z3880⟩,⟨(R u6 Z1069 6),(R u70 Z1946 70),(R u120 Z2904 120),(R (R Z4123 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4159,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u71 Z1139 71),Z2005,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z1434,(R Z2323 u125 125),Z3413⟩,⟨(R u71 Z732 71),Z1575,(R Z2591 u122 122),Z3757⟩,⟨(R (R Z948 u67 67) u91 91),Z1806,(R (R Z2751 u118 118) u125 125),(R (R Z4038 u43 43) u107 107)⟩⟩,⟨⟨(R u71 Z311 71),(R u120 Z1202 120),(R u121 Z2096 121),(R (R Z3210 u118 118) u122 122)⟩,⟨Z590,(R Z1476 u125 125),(R Z2381 u112 112),Z3519⟩,⟨(R u65 Z821 65),(R u1 Z1647 1),(R Z2642 u123 123),Z3811⟩,⟨Z997,Z1846,Z2821,Z4061⟩⟩,⟨⟨(R u65 Z408 65),Z1269,Z2158,(R u120 Z3292 120)⟩,⟨(R u6 Z635 6),(R u32 Z1494 32),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3577⟩,⟨Z858,Z1704,Z2675,Z3861⟩,⟨Z1045,Z1892,Z2845,Z4108⟩⟩,⟨⟨Z454,(R Z1320 u122 122),Z2276,Z3341⟩,⟨Z686,Z1534,(R u121 Z2523 121),Z3663⟩,⟨(R Z894 u66 66),(R Z1744 u66 66),(R u120 Z2691 120),Z3884⟩,⟨(R u70 Z1086 70),(R u7 Z1967 7),(R u120 (R Z2909 u118 118) 120),(R (R Z4129 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4166,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1148 71),(R (R Z2034 u8 8) u56 56),(R (R Z3099 u122 122) u123 123)⟩,⟨(R (R Z550 u28 28) u44 44),(R Z1453 u61 61),(R Z2328 u125 125),Z3425⟩,⟨(R u48 Z746 48),(R (R Z1583 u91 91) u96 96),Z2595,Z3762⟩,⟨Z952,Z1826,(R u54 Z2760 54),Z4043⟩⟩,⟨⟨Z368,(R u57 Z1223 57),(R u121 Z2109 121),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z609,(R Z1480 u125 125),(R u48 Z2386 48),Z3547⟩,⟨(R u65 Z830 65),(R u65 Z1670 65),Z2647,Z3824⟩,⟨Z1003,Z1850,(R Z2830 u56 56),(R (R Z4080 u43 43) u107 107)⟩⟩,⟨⟨Z417,(R (R Z1292 u28 28) u58 58),(R Z2166 u122 122),Z3317⟩,⟨(R u6 Z650 6),Z1512,(R u57 Z2490 57),Z3593⟩,⟨(R Z868 u2 2),Z1721,(R u120 Z2679 120),Z3866⟩,⟨(R Z1054 u69 69),Z1905,Z2850,(R (R Z4113 u43 43) u107 107)⟩⟩,⟨⟨Z463,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R Z2300 u46 46) u61 61),Z3372⟩,⟨(R u7 Z701 7),(R u32 (R u27 Z1539 27) 32),(R u121 Z2531 121),Z3691⟩,⟨Z898,Z1752,Z2700,Z4018⟩,⟨(R u70 Z1097 70),(R u7 Z1977 7),(R u57 Z2927 57),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4150,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1116 7),(R u71 Z1994 71),(R u121 Z2944 121)⟩,⟨(R Z473 u66 66),Z1421,Z2306,Z3380⟩,⟨(R u71 Z720 71),(R u27 Z1545 27),(R u54 Z2560 54),Z3712⟩,⟨(R u27 Z913 27),Z1784,Z2738,Z4027⟩⟩,⟨⟨(R u70 Z277 70),(R u71 Z1156 71),Z2064,Z3158⟩,⟨Z574,Z1459,Z2365,Z3443⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2619 u59 59),Z3780⟩,⟨Z979,Z1836,(R (R u54 Z2776 54) u56 56),Z4051⟩⟩,⟨⟨(R u1 Z379 1),(R u57 Z1235 57),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3257⟩,⟨Z618,Z1486,(R Z2408 u43 43),Z3566⟩,⟨Z840,(R u65 Z1684 65),Z2656,Z3837⟩,⟨Z1032,Z1880,(R u120 Z2837 120),Z4087⟩⟩,⟨⟨Z440,Z1306,Z2264,Z3323⟩,⟨(R u70 Z670 70),Z1525,(R u57 Z2502 57),Z3616⟩,⟨Z878,Z1730,(R u120 Z2684 120),Z3876⟩,⟨(R u6 Z1063 6),(R u70 Z1938 70),(R u120 Z2893 120),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4155,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1127 7),(R u71 Z2002 71),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨Z501,(R (R Z1426 u91 91) u96 96),Z2315,Z3386⟩,⟨(R u71 Z727 71),Z1550,Z2583,Z3737⟩,⟨Z931,(R (R Z1798 u67 67) u107 107),(R (R Z2747 u118 118) u125 125),Z4034⟩⟩,⟨⟨(R u7 Z296 7),(R (R Z1186 u8 8) u56 56),(R u57 Z2081 57),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨Z578,Z1466,(R Z2377 u112 112),Z3491⟩,⟨(R u1 Z804 1),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2630,Z3789⟩,⟨Z988,Z1840,Z2818,Z4057⟩⟩,⟨⟨(R u65 Z402 65),(R u121 Z1260 121),Z2150,(R Z3261 u125 125)⟩,⟨(R Z627 u69 69),Z1491,(R (R Z2430 u107 107) u112 112),Z3572⟩,⟨Z850,Z1695,Z2663,Z3858⟩,⟨Z1039,Z1886,(R u120 Z2841 120),(R (R Z4103 u43 43) u107 107)⟩⟩,⟨⟨Z450,(R Z1317 u122 122),(R (R Z2271 u107 107) u112 112),Z3335⟩,⟨(R u70 Z677 70),(R Z1530 u96 96),(R u121 Z2516 121),Z3645⟩,⟨Z886,(R Z1741 u66 66),Z2688,Z3881⟩,⟨(R u54 (R u6 Z1073 6) 54),(R u70 Z1949 70),(R u120 (R Z2906 u118 118) 120),(R (R Z4125 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4160,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u71 Z1142 71),Z2011,Z3095⟩,⟨Z527,Z1449,(R Z2325 u125 125),Z3415⟩,⟨Z735,Z1576,(R (R Z2592 u118 118) u122 122),Z3758⟩,⟨(R (R Z949 u67 67) u91 91),Z1812,(R Z2752 u125 125),Z4039⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1210 u72 72) u96 96),(R u121 Z2098 121),Z3211⟩,⟨Z596,(R Z1477 u125 125),Z2382,Z3522⟩,⟨(R u65 Z824 65),(R u1 Z1650 1),(R Z2644 u123 123),Z3813⟩,⟨Z998,Z1847,Z2823,Z4062⟩⟩,⟨⟨(R u65 Z409 65),Z1275,Z2161,(R u120 Z3295 120)⟩,⟨(R u6 Z638 6),(R u32 Z1496 32),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3579⟩,⟨Z860,Z1707,Z2676,Z3862⟩,⟨Z1048,Z1895,Z2846,Z4110⟩⟩,⟨⟨Z457,(R Z1321 u122 122),Z2289,Z3351⟩,⟨(R u7 Z688 7),(R u32 (R u27 Z1535 27) 32),(R u121 Z2525 121),Z3670⟩,⟨(R Z895 u66 66),(R Z1745 u66 66),(R u120 Z2692 120),Z3885⟩,⟨(R u70 Z1089 70),(R u7 Z1968 7),(R u120 Z2910 120),(R (R Z4130 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4167,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1150 71),(R u120 Z2040 120),(R (R Z3100 u122 122) u123 123)⟩,⟨(R (R Z552 u28 28) u44 44),(R Z1454 u61 61),Z2360,Z3427⟩,⟨(R u48 (R u32 Z749 32) 48),(R (R Z1585 u91 91) u96 96),Z2607,Z3763⟩,⟨(R Z973 u28 28),Z1827,(R u54 Z2761 54),Z4045⟩⟩,⟨⟨(R u1 Z370 1),(R u57 Z1225 57),(R Z2112 u107 107),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z610,Z1481,(R u48 Z2390 48),Z3548⟩,⟨(R u65 Z832 65),(R u65 Z1673 65),Z2649,Z3825⟩,⟨Z1004,Z1851,(R u120 Z2833 120),Z4081⟩⟩,⟨⟨Z421,(R (R Z1293 u28 28) u58 58),(R Z2167 u122 122),Z3318⟩,⟨(R u70 Z661 70),Z1513,(R u57 Z2493 57),Z3596⟩,⟨Z872,Z1722,(R u120 Z2680 120),Z3868⟩,⟨(R Z1055 u69 69),(R u54 (R u6 Z1915 6) 54),Z2858,Z4114⟩⟩,⟨⟨Z466,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R Z2301 u46 46) u61 61),Z3373⟩,⟨(R u7 Z704 7),(R u32 (R u27 Z1540 27) 32),(R u121 Z2532 121),Z3696⟩,⟨(R u27 Z900 27),(R (R Z1768 u3 3) u43 43),(R u54 Z2704 54),Z4021⟩,⟨(R u70 Z1100 70),(R u7 Z1978 7),(R u57 Z2928 57),Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4151,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1118 7),(R u71 Z1997 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z474,(R (R Z1422 u91 91) u96 96),Z2307,Z3382⟩,⟨(R u71 Z721 71),(R u27 Z1546 27),(R Z2565 u58 58),Z3713⟩,⟨(R u27 Z916 27),(R (R Z1794 u67 67) u107 107),Z2739,Z4029⟩⟩,⟨⟨(R u70 Z278 70),Z1158,(R u57 Z2070 57),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z575,Z1460,Z2372,Z3445⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2620 u59 59),Z3783⟩,⟨Z981,Z1837,(R (R u54 Z2777 54) u56 56),Z4052⟩⟩,⟨⟨(R u1 Z383 1),(R u121 Z1249 121),(R (R Z2141 u44 44) u58 58),(R (R Z3258 u123 123) u125 125)⟩,⟨Z619,Z1487,Z2422,Z3568⟩,⟨Z845,(R u65 Z1685 65),Z2657,Z3840⟩,⟨Z1034,Z1881,(R u120 Z2838 120),Z4088⟩⟩,⟨⟨(R Z442 u2 2),Z1307,Z2265,Z3328⟩,⟨(R u70 Z673 70),Z1526,(R u57 Z2503 57),Z3619⟩,⟨Z880,Z1731,(R u120 Z2685 120),Z3878⟩,⟨(R u6 Z1065 6),(R u70 Z1940 70),(R u120 Z2902 120),Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4156,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1129 7),(R u71 Z2003 71),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z1428,Z2317,Z3388⟩,⟨(R u71 Z729 71),(R u27 Z1552 27),(R (R Z2588 u118 118) u122 122),Z3739⟩,⟨Z937,Z1799,(R (R Z2748 u118 118) u125 125),Z4036⟩⟩,⟨⟨(R u7 Z297 7),(R u120 Z1193 120),(R u57 Z2083 57),(R (R Z3207 u122 122) u125 125)⟩,⟨Z579,Z1468,(R Z2378 u112 112),Z3512⟩,⟨(R u1 Z808 1),Z1640,Z2639,Z3792⟩,⟨Z992,Z1841,Z2819,Z4058⟩⟩,⟨⟨(R u65 Z403 65),(R u121 Z1261 121),Z2154,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z628 u69 69),(R u32 Z1492 32),(R (R Z2431 u107 107) u112 112),Z3574⟩,⟨Z854,Z1696,Z2667,Z3859⟩,⟨Z1041,Z1889,Z2843,Z4106⟩⟩,⟨⟨Z451,(R Z1318 u122 122),(R (R Z2272 u107 107) u112 112),Z3337⟩,⟨(R u70 Z679 70),(R Z1531 u96 96),(R u121 Z2519 121),Z3651⟩,⟨Z889,(R Z1742 u66 66),Z2689,Z3882⟩,⟨(R u54 (R u6 Z1076 6) 54),(R Z1952 u118 118),(R u120 (R Z2907 u118 118) 120),(R (R Z4126 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨Z187,Z4161,Z187,Z187⟩,(R u71 Z1144 71),(R u48 Z2016 48),Z3096⟩,⟨Z528,(R Z1450 u61 61),(R Z2326 u125 125),Z3417⟩,⟨Z739,(R (R Z1581 u91 91) u96 96),(R (R Z2593 u118 118) u122 122),Z3759⟩,⟨(R (R Z950 u67 67) u91 91),(R Z1820 u44 44),(R u54 Z2758 54),Z4041⟩⟩,⟨⟨(R u71 Z313 71),Z1216,(R u121 Z2100 121),Z3231⟩,⟨(R Z601 u5 5),(R Z1478 u125 125),(R u48 Z2384 48),Z3524⟩,⟨(R u65 Z826 65),(R u1 Z1655 1),(R Z2645 u123 123),Z3817⟩,⟨Z1000,Z1848,Z2824,Z4078⟩⟩,⟨⟨(R u65 Z411 65),Z1286,(R Z2164 u122 122),(R u120 Z3301 120)⟩,⟨(R u6 Z641 6),(R u32 Z1497 32),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3589⟩,⟨Z863,Z1710,Z2677,Z3863⟩,⟨(R Z1051 u69 69),(R Z1900 u69 69),Z2847,Z4111⟩⟩,⟨⟨Z459,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R Z2297 u46 46) u61 61),Z3352⟩,⟨(R u7 Z695 7),(R u32 Z1537 32),(R u121 Z2528 121),Z3689⟩,⟨(R Z896 u66 66),Z1746,Z2693,Z3886⟩,⟨(R u70 Z1091 70),(R u7 Z1973 7),(R u120 (R Z2911 u118 118) 120),(R (R Z4131 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u71 Z1152 71),(R u120 Z2043 120),(R (R Z3101 u122 122) u123 123)⟩,⟨(R (R Z553 u28 28) u44 44),Z1455,Z2361,Z3434⟩,⟨(R u48 (R u32 Z755 32) 48),(R Z1586 u91 91),(R Z2615 u59 59),Z3775⟩,⟨(R Z975 u28 28),Z1828,(R u54 Z2762 54),Z4046⟩⟩,⟨⟨(R u1 Z373 1),(R u57 (R u27 Z1229 27) 57),Z2117,(R (R Z3237 u59 59) u61 61)⟩,⟨Z612,(R u32 Z1482 32),(R u48 Z2392 48),Z3550⟩,⟨(R u65 Z834 65),(R u65 Z1676 65),Z2650,Z3830⟩,⟨Z1022,Z1852,(R u120 Z2834 120),Z4083⟩⟩,⟨⟨Z428,(R Z1294 u58 58),(R Z2168 u122 122),Z3319⟩,⟨(R u70 Z664 70),Z1514,(R u57 Z2496 57),Z3613⟩,⟨Z873,Z1724,Z2681,Z3873⟩,⟨(R Z1056 u69 69),(R u54 (R u6 Z1921 6) 54),(R u120 Z2890 120),Z4116⟩⟩,⟨⟨(R Z468 u66 66),Z1415,(R Z2302 u61 61),Z3375⟩,⟨(R u7 Z706 7),(R u32 (R u27 Z1541 27) 32),Z2537,Z3703⟩,⟨Z902,Z1773,(R u54 Z2706 54),(R (R Z4022 u43 43) u107 107)⟩,⟨(R Z1105 u118 118),(R u71 Z1988 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4138⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438848 ok2438848)
