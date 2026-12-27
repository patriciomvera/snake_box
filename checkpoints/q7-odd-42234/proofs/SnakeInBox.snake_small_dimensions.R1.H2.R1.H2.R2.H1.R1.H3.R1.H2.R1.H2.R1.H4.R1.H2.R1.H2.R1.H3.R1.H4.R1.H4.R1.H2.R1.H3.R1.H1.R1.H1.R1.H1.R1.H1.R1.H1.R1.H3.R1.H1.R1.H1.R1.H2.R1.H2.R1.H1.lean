import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2031736) (lf 286739) (lf 286739)) (lf 1417261) (lf 15906480331) (lf 25233924152)) (node (lf 954862087519273109) (lf 29140480991253) (lf 136354006221012) (lf 3293455)) (node (lf 8117414157133615939732) (lf 68723570810925) (lf 15369789635) (lf 3424599)) (node (lf 125905692598437) (lf 1017924579749298371) (lf 131407546245291) (lf 1245208))) (node (node (lf 1417373) (lf 12684992677) (lf 16040714443) (lf 141304224653533)) (node (lf 18143619768329) (lf 1396149973103820822) (lf 6241820701) (lf 3211553)) (node (lf 10671579287) (lf 16980091053) (lf 128108474425509) (lf 3408231)) (node (lf 127005338443943) (lf 125358554259650) (lf 68726792429645) (lf 116560312827956))) (node (node (lf 5570256915) (lf 12819243183) (lf 51132995624981) (lf 140754603065534)) (node (lf 7969822186296669536392) (lf 16711622837) (lf 8523604047) (lf 3506485)) (node (lf 2617548835) (lf 17114325167) (lf 1612349146651181094) (lf 3424627)) (node (lf 128105521160359) (lf 117661570228418) (lf 1135037413527748780) (lf 138550948364346))) (node (node (lf 10182981046451145187346) (lf 434227) (lf 1540282755446358086) (lf 3449251)) (node (lf 4093878299) (lf 103916399648923) (lf 193520355475488) (lf 3195205)) (node (lf 29139809902627) (lf 1153025970829459632) (lf 136904835915945) (lf 3473789)) (node (lf 58827831861283) (lf 15772262603) (lf 140203773452495) (lf 139652339056726)))) (node (node (node (node (lf 1597587) (lf 139654620758136) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 8707854109071898132676) (lf 141303956185273)) (node (lf 5838675991) (lf 11363446580124630417428) (lf 14967087307) (lf 3227925)) (node (lf 4228128799) (lf 12685107381) (lf 15504007331) (lf 3375457)) (node (lf 1026915284316102818) (lf 55531042021443) (lf 129207851638955) (lf 98967321215016))) (node (node (lf 385055) (lf 1433647) (lf 8781650092566125297862) (lf 140754468700348)) (node (lf 88520954929301) (lf 3825639465) (lf 14832804045) (lf 3178789)) (node (lf 14966579351) (lf 9298010295745849426076) (lf 130307766132933) (lf 3539303)) (node (lf 126455515512999) (lf 5839052867) (lf 139104127639781) (lf 128654940913716))) (node (node (lf 10403111059) (lf 16040452267) (lf 1531270608053633044) (lf 17249067261)) (node (lf 1270031589472165906) (lf 12416524441) (lf 14967038159) (lf 3473719)) (node (lf 6644129827) (lf 1144019321196232862) (lf 128108608643271) (lf 3375481)) (node (lf 128105521160357) (lf 1035945575865442498) (lf 61030076833839) (lf 126458065109076))) (node (node (lf 117108257235091) (lf 483379) (lf 122610110881991) (lf 3178761)) (node (lf 6241361941) (lf 102816351084699) (lf 6913040483) (lf 3490121)) (node (lf 55528357437477) (lf 1153024871049330848) (lf 136355080093864) (lf 3383707)) (node (lf 129204361732267) (lf 15772246211) (lf 1076488969238724782) (lf 136354743648356)))) (node (node (node (lf 2751668233) (lf 7315365933) (lf 7449747535) (lf 140754200363192)) (node (lf 118207768879251) (lf 846777897163571364) (lf 14899970250) (lf 3408153)) (node (lf 6375596059) (lf 103916399665325) (lf 1876069) (lf 3514795)) (node (lf 2751782947) (lf 55531042086981) (lf 1062978719843958954) (lf 125355600674856))) (node (node (lf 1695903) (lf 3154468903) (lf 1712332) (lf 210015244632158)) (node (lf 119309428007063) (lf 8120639529) (lf 16980353181) (lf 3195179)) (node (lf 2214846489) (lf 8523341883) (lf 1062977070778040516) (lf 3342701)) (node (lf 10920724719606218145828) (lf 6912925767) (lf 139104127639725) (lf 139650057355316))) (node (node (lf 1220629) (lf 8781505959783715651750) (lf 119311307415701) (lf 3162371)) (node (lf 12550643867) (lf 1116994424494424216) (lf 17114587295) (lf 3391803)) (node (lf 15235063971) (lf 17248542897) (lf 131407143297191) (lf 3473785)) (node (lf 6789194545579406164104) (lf 180325276237832) (lf 69826438291503) (lf 138552693194836))) (node (node (lf 99516339658901) (lf 12550840499) (lf 999917878962077846) (lf 3244301)) (node (lf 12684861595) (lf 846779546229620890) (lf 7181492323) (lf 3162451)) (node (lf 10773348923201055662114) (lf 5570601027) (lf 59930565173291) (lf 3506559)) (node (lf 102816082649251) (lf 7315497035) (lf 811059) (lf 1884262)))) (node (node (node (lf 368669) (lf 15906218155) (lf 7449862223) (lf 208915598770268)) (node (lf 117658348609682) (lf 846777897163456660) (lf 14899822746) (lf 3195163)) (node (lf 10805829787) (lf 139100906021021) (lf 1603336999258325028) (lf 3424613)) (node (lf 6912532515) (lf 125908377182403) (lf 59930565189709) (lf 136350717116456))) (node (node (lf 1812111379) (lf 7449468967) (lf 5839151171) (lf 141304358887647)) (node (lf 119309428007061) (lf 66524279119897) (lf 1826911) (lf 3375413)) (node (lf 10805829785) (lf 8523341855) (lf 1062977070777794724) (lf 3342703)) (node (lf 97318121824421) (lf 118211393151171) (lf 1135037413930598572) (lf 126456320278586))) (node (node (lf 29139004497941) (lf 11879702697) (lf 118761551593620) (lf 3227907)) (node (lf 12550627475) (lf 11584834534455803985946) (lf 6376104017) (lf 3277117)) (node (lf 12013887651) (lf 17248526497) (lf 1071984270166769830) (lf 3375485)) (node (lf 8560118009301034107016) (lf 113813212455107) (lf 131407411994831) (lf 128657222615126))) (node (node (lf 810733705035423890) (lf 12550824083) (lf 136903762043093) (lf 3162383)) (node (lf 14832378013) (lf 33539064504349) (lf 7181459491) (lf 3473749)) (node (lf 125905424130211) (lf 15235326147) (lf 13355929156955920744490) (lf 116558433779736)) (node (lf 837765199746654370) (lf 7315497029) (lf 1851570) (lf 1917034))))) (node (node (node (node (node (lf 548883) (lf 2064508) (lf 548883) (lf 548883)) (lf 3020251173) (lf 14832738501) (lf 25233924152)) (node (lf 1237015) (lf 33538661720085) (lf 119311374647448) (lf 3326223)) (node (lf 1302559) (lf 68723570810909) (lf 15369789603) (lf 3473751)) (node (lf 125906229469349) (lf 1613893) (lf 130307900137643) (lf 136349643374616))) (node (node (lf 1679517) (lf 15906218149) (lf 14966972615) (lf 139104127525053)) (node (lf 10330428896601853558792) (lf 1396146674166186006) (lf 8389369933) (lf 3244321)) (node (lf 12819095707) (lf 16980091037) (lf 130307497681093) (lf 3424615)) (node (lf 127005338427555) (lf 1026937276964839618) (lf 68726792429613) (lf 117659824472116))) (node (node (lf 10134659219) (lf 16040468655) (lf 46734814781461) (lf 140754602934462)) (node (lf 7969822190145161576584) (lf 101716973658265) (lf 8523603999) (lf 3359031)) (node (lf 2885984291) (lf 17114325151) (lf 1612345298024710182) (lf 3473779)) (node (lf 128104447402121) (lf 126457663250626) (lf 1957999) (lf 139650460008506))) (node (node (lf 10182981059645553156114) (lf 3959857203) (lf 1540282755446358038) (lf 3482023)) (node (lf 2214830101) (lf 103916399583387) (lf 193520355377184) (lf 3227973)) (node (lf 55528088969251) (lf 1153025970829459616) (lf 136904835899561) (lf 3506557)) (node (lf 10994520702001000833058) (lf 13893198019) (lf 140203773452463) (lf 126459138850916)))) (node (node (node (node (lf 1597603) (lf 139654889193596) (lf 1597603) (lf 1597603)) (lf 4094042157) (lf 1695823) (lf 141303956054201)) (node (lf 5838659603) (lf 11363464594523139899412) (lf 14967087259) (lf 3277077)) (node (lf 6375612447) (lf 12685107373) (lf 15772442819) (lf 3408225)) (node (lf 1026919682362613922) (lf 5704884293) (lf 1071986469458690250) (lf 102265856147496))) (node (node (lf 647199) (lf 3288719399) (lf 663631) (lf 139104060407996)) (node (lf 101715094462613) (lf 3825639449) (lf 16980353237) (lf 3195173)) (node (lf 14966841503) (lf 1564735) (lf 130307766132901) (lf 3391851)) (node (lf 126455515504802) (lf 6912794691) (lf 130307900350669) (lf 1474612))) (node (node (lf 12013723795) (lf 12819226791) (lf 1531274456545656852) (lf 17249067257)) (node (lf 10671595675) (lf 16711622825) (lf 17114587351) (lf 3506487)) (node (lf 11208532131) (lf 12819341497) (lf 131407277777095) (lf 3408249)) (node (lf 128104447385737) (lf 5436399685) (lf 69826438324303) (lf 128657088397396))) (node (node (lf 99516339626131) (lf 417811) (lf 122610110881943) (lf 3227913)) (node (lf 6241624093) (lf 855787295844221098) (lf 7181475939) (lf 3162443)) (node (lf 55528894308389) (lf 1597507) (lf 136355080077480) (lf 3408255)) (node (lf 102815948431523) (lf 1053955576194228418) (lf 1144045712696787118) (lf 138553766936676)))) (node (node (node (lf 145138219417609) (lf 11879686315) (lf 7449731147) (lf 140754200232120)) (node (lf 118208171548823) (lf 846777897163571348) (lf 14899970202) (lf 3424537)) (node (lf 4228112407) (lf 103916399665309) (lf 59930162520101) (lf 3309923)) (node (lf 56627600613411) (lf 11953940565911115702338) (lf 1071985919098699946) (lf 126455112319016))) (node (node (lf 1695919) (lf 4228243499) (lf 5839167571) (lf 210015244632126)) (node (lf 88520954912905) (lf 8120639513) (lf 139103053717709) (lf 3309867)) (node (lf 2214830105) (lf 69823216705583) (lf 1062977070778040484) (lf 3162479)) (node (lf 10920724715757726105608) (lf 56630687883331) (lf 139104127590605) (lf 116560715481146))) (node (node (lf 29138736029715) (lf 167129056133164) (lf 121510330671253) (lf 3187075)) (node (lf 102815008776339) (lf 1531963) (lf 140202699579599) (lf 3440955)) (node (lf 11476983971) (lf 17248542881) (lf 1071984270166999238) (lf 3506553)) (node (lf 8560118009301034123428) (lf 180325276221448) (lf 13503516619794991923246) (lf 139652204838996))) (node (node (lf 117108525703317) (lf 12148170915) (lf 122060287959190) (lf 3260685)) (node (lf 14832345243) (lf 855786745484361882) (lf 6913024067) (lf 3375445)) (node (lf 10773348927599370608674) (lf 6644342851) (lf 61030076801067) (lf 92369177608216)) (node (lf 129204361715875) (lf 6241787981) (lf 679987) (lf 136354877866086)))) (node (node (node (lf 630813) (lf 11879686309) (lf 14966989007) (lf 208915598770236)) (node (lf 1253401) (lf 4228325399) (lf 1810525) (lf 3244315)) (node (lf 10805829783) (lf 12685058221) (lf 1603340847750348836) (lf 3457381)) (node (lf 6912598055) (lf 125908377247941) (lf 59930565189677) (lf 138549740404776))) (node (node (lf 5570207763) (lf 7449600047) (lf 5839151123) (lf 141304358887615)) (node (lf 6789122479188201341064) (lf 66524279021593) (lf 6376054863) (lf 3391797)) (node (lf 10805813401) (lf 12819325103) (lf 1892455) (lf 3482023)) (node (lf 128104447402149) (lf 127007486173379) (lf 1067481769849749676) (lf 128655343566906))) (node (node (lf 46731190542357) (lf 11879686313) (lf 120960574849172) (lf 3260675)) (node (lf 837756402579759250) (lf 11584825526706189451290) (lf 6376103969) (lf 3309885)) (node (lf 15235113123) (lf 17248493729) (lf 1071983720075411622) (lf 3391869)) (node (lf 1400875) (lf 13893214411) (lf 131407411994799) (lf 1753174))) (node (node (lf 954848893111279762) (lf 837768498751226002) (lf 119311441764505) (lf 3211535)) (node (lf 12684861589) (lf 68723570860085) (lf 106993846205060452603936802) (lf 3490133)) (node (lf 125905692565667) (lf 13624729795) (lf 13355938164155175485482) (lf 125354526933016)) (node (lf 1053937981860438178) (lf 7315628109) (lf 2039929) (lf 136355146301546))))) (node (node (node (node (node (lf 141841429446674) (lf 2080894) (lf 141841429446674) (lf 141841429446674)) (lf 4094009387) (lf 15906480325) (lf 25233924152)) (node (lf 1677910035) (lf 11363464596172608782372) (lf 136354006220952) (lf 3178773)) (node (lf 2214846491) (lf 11658617006051033448476) (lf 15772475619) (lf 3490135)) (node (lf 125906229502117) (lf 6778560579) (lf 131407411962027) (lf 138548666662936))) (node (node (lf 1679533) (lf 15906349229) (lf 16040714439) (lf 140754468831452)) (node (lf 10330428900450345598984) (lf 1396149972701069334) (lf 8389369885) (lf 3277089)) (node (lf 14966579355) (lf 139100905971885) (lf 130307497681061) (lf 3457383)) (node (lf 95668787273890) (lf 125358554316997) (lf 13429720636300764741676) (lf 125356405981236))) (node (node (lf 10403094675) (lf 11745452199) (lf 1531274456545771588) (lf 140203706269886)) (node (lf 7969822190145161560200) (lf 136901614280873) (lf 69825364418639) (lf 3408183)) (node (lf 6644080675) (lf 140200551866543) (lf 1612349146650951718) (lf 3506547)) (node (lf 97318121808009) (lf 126458200121538) (lf 69826438324327) (lf 117661971955796))) (node (node (lf 86321931657363) (lf 3557187619) (lf 1540278906820018198) (lf 3514795)) (node (lf 4093911069) (lf 105015911276699) (lf 193520221159456) (lf 3227975)) (node (lf 55528894275619) (lf 1153025970829394080) (lf 136355080093924) (lf 3539325)) (node (lf 10994736874783114616866) (lf 129206509461699) (lf 1144045712696983758) (lf 128658162139236)))) (node (node (node (lf 13020446866) (lf 4094009381) (lf 5436465223) (lf 136904835801273)) (node (lf 5838725143) (lf 99517816152213) (lf 14832722075) (lf 3211543)) (node (lf 2080595991) (lf 12685107357) (lf 15772442787) (lf 3440993)) (node (lf 1026919682631049378) (lf 6778626117) (lf 1071986469458690218) (lf 116559507521576))) (node (node (lf 148439304618014) (lf 4228259887) (lf 663629) (lf 2089087)) (node (lf 119307280507029) (lf 8120639541) (lf 14832803997) (lf 3227941)) (node (lf 8191210140627843104918) (lf 4228341807) (lf 128108474179749) (lf 3178861)) (node (lf 1384489) (lf 5839118407) (lf 130307900350637) (lf 136351522422836))) (node (node (lf 12013756563) (lf 16040452263) (lf 121510599237829) (lf 17249050873)) (node (lf 102814874558611) (lf 16711622809) (lf 14967038111) (lf 3522871)) (node (lf 11476967587) (lf 17248542909) (lf 131407277777063) (lf 3424633)) (node (lf 128105521225897) (lf 180325276237892) (lf 69826438324271) (lf 1736788))) (node (node (lf 117108525670547) (lf 3959840803) (lf 119311441649815) (lf 3178765)) (node (lf 10805813403) (lf 855787295844221082) (lf 6778806339) (lf 3195211)) (node (lf 55528894341157) (lf 4765294659) (lf 1925227) (lf 3441023)) (node (lf 129204227498147) (lf 1679437) (lf 1144045712428351662) (lf 139653278580836)))) (node (node (node (lf 1245321) (lf 11611234469) (lf 6375989319) (lf 136904768684216)) (node (lf 118208171532435) (lf 828761849185206420) (lf 122060556288154) (lf 3490073)) (node (lf 6375596055) (lf 139100906021045) (lf 1603340847750594628) (lf 3375461)) (node (lf 56628003282983) (lf 117111747289283) (lf 1941613) (lf 128654135607336))) (node (node (lf 13825851550) (lf 7449468971) (lf 5704933443) (lf 210015244501054)) (node (lf 119307817394325) (lf 31339638497305) (lf 139103053717661) (lf 3178801)) (node (lf 1297054836638056472) (lf 69823216705567) (lf 1044961022799544484) (lf 3285391)) (node (lf 10920724719606218145800) (lf 56630687948871) (lf 139104127590573) (lf 117660227125306))) (node (node (lf 46730922074131) (lf 97318524526761) (lf 120960776315076) (lf 3195139)) (node (lf 10671579283) (lf 11584834534455804051498) (lf 140202699579551) (lf 3522875)) (node (lf 12013854883) (lf 17248526521) (lf 1071984270166999206) (lf 3187075)) (node (lf 8560118005452542083208) (lf 1663051) (lf 13503584176538449985582) (lf 125358687682646))) (node (node (lf 117110136316053) (lf 12148170899) (lf 118761685827734) (lf 3293453)) (node (lf 10805813397) (lf 1548349) (lf 6913024035) (lf 3391829)) (node (lf 95119098552483) (lf 13356277955) (lf 13355938164705535475786) (lf 98966247473176)) (node (lf 129205167055019) (lf 7315529805) (lf 203416228479026) (lf 138553901154406)))) (node (node (node (lf 630829) (lf 12685025453) (lf 13893198023) (lf 208915598639164)) (node (lf 18143619768341) (lf 4228276247) (lf 6241820749) (lf 3277083)) (node (lf 12819112095) (lf 12685058205) (lf 130307766132963) (lf 3506533)) (node (lf 96218610196643) (lf 116561924366530) (lf 68726792478797) (lf 139649252048936))) (node (node (lf 1812127763) (lf 11879702699) (lf 12470386349580669698066) (lf 140203773386943)) (node (lf 7969714099905612644488) (lf 12416622761) (lf 8523604055) (lf 3424565)) (node (lf 88521290514584) (lf 12819325087) (lf 61029808365639) (lf 3359091)) (node (lf 97318121824393) (lf 127008023044291) (lf 1135037413930401964) (lf 1523770))) (node (node (lf 46732801155093) (lf 97318457409704) (lf 1761367) (lf 3350935)) (node (lf 1286173) (lf 11584834533905444192282) (lf 6241787937) (lf 3350935)) (node (lf 8338730055520019054755) (lf 17248428193) (lf 136904835916005) (lf 3416479)) (node (lf 58827831877675) (lf 13758980291) (lf 140203773485263) (lf 136353804124246))) (node (node (lf 954862087250813074) (lf 1482805) (lf 136903762043033) (lf 3244303)) (node (lf 14832345237) (lf 68723570860077) (lf 15504023779) (lf 3359063)) (node (lf 125906229436579) (lf 15235342531) (lf 131407546245347) (lf 126454038577176)) (node (lf 1053944578930204834) (lf 13758980293) (lf 3080313) (lf 138554169589866))))) (node (node (node (node (node (lf 1335443) (lf 138555109113976) (lf 1335443) (lf 1335443)) (lf 7315234859) (lf 15906611405) (lf 141303956185305)) (node (lf 2080579607) (lf 11363464596172608782356) (lf 136354006204568) (lf 3195157)) (node (lf 2214846487) (lf 11658900734477227884572) (lf 15504007363) (lf 3318163)) (node (lf 810742502202319010) (lf 46734412128323) (lf 131407411765419) (lf 139648178307096))) (node (node (lf 13691617436) (lf 8707709976289488486564) (lf 16040845519) (lf 140754468831420)) (node (lf 10330428900450345582600) (lf 1515577) (lf 68725718556701) (lf 3293473)) (node (lf 12819095703) (lf 139100905971869) (lf 125909316706469) (lf 3506535)) (node (lf 126455112851618) (lf 1630279) (lf 13429788191944442740780) (lf 126455917625396))) (node (node (lf 12013707411) (lf 12819226795) (lf 1531274456545771540) (lf 141304359002361)) (node (lf 1269787) (lf 136901614280857) (lf 69825364418591) (lf 3424567)) (node (lf 2886000675) (lf 140200551866527) (lf 131407277777123) (lf 3252619)) (node (lf 128104984289445) (lf 126458200178887) (lf 61030076833871) (lf 125358553464916))) (node (node (lf 99516071190675) (lf 3557187603) (lf 1540282755446259734) (lf 3383707)) (node (lf 4093878293) (lf 105015911211163) (lf 1859683) (lf 3457353)) (node (lf 29140078370853) (lf 1153025970560958624) (lf 128108541542568) (lf 3359103)) (node (lf 102816082665643) (lf 15772278987) (lf 1144045712696983726) (lf 1867876)))) (node (node (node (lf 1122313) (lf 7315234853) (lf 6376005711) (lf 140754200363224)) (node (lf 10256777031044749778962) (lf 103915996881045) (lf 14966939803) (lf 3227927)) (node (lf 4228112411) (lf 16980091067) (lf 8634112179769926238370) (lf 3490145)) (node (lf 1368103) (lf 6778691653) (lf 1071986469458493610) (lf 117659019165736))) (node (node (lf 1433759) (lf 7449485359) (lf 1712334) (lf 69826438225983)) (node (lf 119307280507017) (lf 3825541145) (lf 16980353229) (lf 3457321)) (node (lf 1318945) (lf 4228341791) (lf 130307497435301) (lf 3309933)) (node (lf 22542605918217) (lf 6912860231) (lf 139104127639757) (lf 138550545711156))) (node (node (lf 801725406134829203) (lf 16040583343) (lf 121510599237781) (lf 141304291885304)) (node (lf 10537361555) (lf 136901614182553) (lf 17114587343) (lf 3359035)) (node (lf 12013838499) (lf 17248542905) (lf 128108608413863) (lf 3449251)) (node (lf 128104984289417) (lf 180324605132808) (lf 69826438291535) (lf 136353669906516))) (node (node (lf 117110136283283) (lf 3959840787) (lf 122060287959238) (lf 3195149)) (node (lf 10537361557) (lf 855787295844155546) (lf 6778806307) (lf 3342667)) (node (lf 10773132750418941878306) (lf 5033730115) (lf 61030211084331) (lf 3473791)) (node (lf 129205167038635) (lf 5167996997) (lf 811091) (lf 128658296356966)))) (node (node (node (lf 1376393) (lf 12684992683) (lf 7449731143) (lf 2072701)) (node (lf 86871620378770) (lf 846776247694688404) (lf 14765605018) (lf 3162395)) (node (lf 6375858207) (lf 139100906021037) (lf 1603340847750594596) (lf 3391845)) (node (lf 6912548903) (lf 125907840311491) (lf 68726792478821) (lf 1376296))) (node (node (lf 1543675923) (lf 4228243495) (lf 5704933395) (lf 1720444884026638398)) (node (lf 119307280490633) (lf 66524279119913) (lf 1135028616360984732) (lf 3309873)) (node (lf 10805829789) (lf 8523341871) (lf 1062975421309026468) (lf 3309935)) (node (lf 10920724719606218129416) (lf 12027736550504854511682) (lf 1135037413930598604) (lf 125356808634426))) (node (node (lf 46732801122323) (lf 11879702701) (lf 120960776315028) (lf 3219847)) (node (lf 12550660251) (lf 11584834534455804051482) (lf 1144036915261587614) (lf 3178813)) (node (lf 15235080355) (lf 17248526513) (lf 1044962122311188646) (lf 3219847)) (node (lf 8560118009301034123400) (lf 1486230763086635074) (lf 140203773485287) (lf 126458199326806))) (node (node (lf 117110136348821) (lf 12550824099) (lf 122060220711062) (lf 3326221)) (node (lf 12684894365) (lf 33539064504365) (lf 7181459523) (lf 3424597)) (node (lf 99517145063587) (lf 13624713411) (lf 13355938164705535475754) (lf 102264782405656)) (node (lf 129205167022243) (lf 6241755205) (lf 1859763) (lf 139653412798566)))) (node (node (node (lf 147339658756124) (lf 15906250925) (lf 14966972619) (lf 1711436585126035516)) (node (lf 13745439023113) (lf 1396149973103820838) (lf 8389369941) (lf 3178785)) (node (lf 14966595743) (lf 16980091061) (lf 128108474425541) (lf 3359079)) (node (lf 127004935774371) (lf 125358017388738) (lf 68726792478765) (lf 102266661453876))) (node (node (lf 5570224147) (lf 11879702695) (lf 1744981) (lf 140754603065566)) (node (lf 7969822190145161576596) (lf 12416622745) (lf 6376054815) (lf 3473717)) (node (lf 1335331) (lf 17114325179) (lf 1612349146651181126) (lf 3391859)) (node (lf 128104984289447) (lf 127008023109831) (lf 9298226494919463764140) (lf 136351925076026))) (node (node (lf 46732801187861) (lf 1466419) (lf 52232641470487) (lf 3416479)) (node (lf 1946378261) (lf 105016045559963) (lf 193520355475536) (lf 3547567)) (node (lf 1351717) (lf 855787295642878112) (lf 128108608659625) (lf 3441021)) (node (lf 58827831894059) (lf 129206375243971) (lf 140203773485231) (lf 138552827412566))) (node (node (lf 954862087519248530) (lf 33538661834773) (lf 136903762026649) (lf 3260687)) (node (lf 14832607389) (lf 68723570860061) (lf 15772459235) (lf 3408215)) (node (lf 99517413531813) (lf 15235375299) (lf 131407546245323) (lf 128653061865496)) (node (lf 1053944579064422562) (lf 14832738507) (lf 25233924152) (lf 139653681234026))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c24efc271123127762ae855493b7053c29b49318bfa24c422249d984ea17e24ebc4fd0306157c29a4901876224024e7c55f0a6119f633e802c91f318341b3471191f21382387c7110e1d265e00480d9132d233624d881a8c3f233430f46fd87d220ec17484988cbf197c2ca89ce8ccf1bf433387590c39275617d861c93a7020c02749d18cbe273e3ad8618939b13a44bf49cb8bda162a4e4c9270c39271e30c89c5924e18c24e1c81b0bfd2706465870a93530e9c4d449bf80de0a5a4dec16b110516162c282f29377017414449b98eda1b1e3a786c6936f1db44dac74f0e4525ae4b5860281c7038c2704705859a120a365c7050e221b2a39ec6670e7a17d24d9c0070012143a4d8c6ff0eba1cfa424c70b09c11d3621983b1071e118442484448cc3180427086610e9926be17a861c935b1da43a4415b82b617e24d5c433088926a62e1853e934f12ac24849a58112118a4d1c947110926861628610933f10cc223499d928e145a4cdc60510c2145a40bc4330bea205c301499989d6145a4cbc3eb0931265600380090a1e17e24c9c7150a2d26462e2853e931f12f4318498d8cce1cf44bb498b903225e24c4c1970a81206640c8718930f17142a04985871a14524c1c4390ca1260624f861892ff065c2a1497d886a10dc41b483390660a824bdc4eb0b320e4428a49798b2e186a4bbc2690be919563ab8654907f20fc016457b84c20a821f8c57b0aee0fc41eb482f80b20a1a38fc82f0e3d25d625c849292e719b400f496992d2187240dc81b0e9925c602e844692df0e3c28a465385721802328c6530ca125b61d8846092d71d4c332844692d323ac3af49678a2a206c38c49658c3224fe49f875a92c700b42e986810e0e1cda4b0c8a70a2d1bae3aa86ea92bf0ddc1fe83a292bb18744adc7590ecf199c3b3882292b3012c04b46fb86461bea4abc4030739255620183a292a325342d985b512a1254e27e853492a32114013894f864618a24a6c6250c4e0c84422494b856a00440534845896221124a4c31f0525251e43085fc928b05fc4a1c25b03b1250622486f58dea24fe32f893d8e9617f249dc63512731db439dc8ed0bf91b9e39d86e69147228c2fe4663879e1b9c33187510bf924de2ca8530926b063c2ad4933866223f2498c8ab0e9524be1108026925b0b1c309492b858e1842494c619124f22843ac492588fa1852491c4bd11fa248644784608e031d3c38047698ed21bf248fc8870e292476278891b876214fa48cc4ff0bf123ce255862a881f103c479491784e2212a341c27106120a4232ec02d0cba1a0a48ac2fb05ad244e26e83d292230dd41e1490f897211da486c3150c55242e06c82f292130c7c31449078b9e18c2482c6351207228438a48af915e2212393c8190d791ba63748726920313a429f48ff89d2150a47ec4bd0c6923ee2f0863e91f3228438448f7849600d2330c6610e1923d626084e311e7104431848f18582184a35dc75d0d7523be44c86308e2f1d7438b46958e221a52446c88d0c6523b6330874c8d2f1d5434b48eb8cc21d342ff48e98c6a106431948e784e20bb234cc7570d3123961f4849691c7118420b863091c30c5417648df851e14da46ec7510e4a150246dc39b004d1abe33186ae91b3132446bc3e7093123562da802691a71584468c2cb0c21233e34c87570d1923363a588cb8eba1d6a464c4790c29231e23c8612918b11e4461c55d0c2923061608610917f0a7c36186b8917b12e42394895912a06ca45dc4cd08ed22e642f8284916f0fa424c48b58dea197c459c74b0c011bee19080268ccb199437d48b18c9a184a457c4490e371c6c39d86f8915b0a2437d87110d8122ae3ae86f491530b1430a48a790a21afa452c2bd0306074a451c6330e9222863b48766913f221c3a4489d899611da44cc8990ecd226e16a86cf8cce1b3a44ac8950d5d226633387490c05225e32486248caf00b432b867a8dd30f3c33286e8912b198c3a88604912716a43134891876a118420c853e8caf195c34c80c8911f1c04446c74f0ed91b963a386e490bf180c42f86ba9117098c17d82849113098415481970512150c35c88878ed21c7a442c38f0a31220e274851691030e6c228887f852e0c6e18e831b004d21ae1ff886a90fb11e4239487b8a6a14cc202839c90f3109443848778bc6109401a487583ee164a439c4eb0b2e15d2438c24f006921be2008219004d21b6200849690d71004312486985c2124a433c1e705dd219628485f890c7140c2fc48618e2e217e3ae874a90bb0234045885a8d931b24392c73b0e49216e0cc819b103f207c002485980a2111a42bc34709aa191242ac2ed0256124a429c0d909252146331871a909f0224150484d832e0a7a424c8490df9212e28285f89093199c37948478a6e14c42b18186908b12bc01348438b1a164c11288418802009a41fc67b107b007c32b866e8ca31944002483b8a160fa42c848398a1614340064837800a007c32887550cd920d6301829f10671d24361c7690d8520c6323863e905f199c416c7490bf920ae2d885af004d20a61f38827899e1242412c27106120bb2411c3310c6520861f18380903f00b432a87570cf5207633d802c9037186440cc6610ebd205e39e87690e9120561bc83770b15204e0cf8556902305dc14a480f80ea1162406c0ef004d) (q (ReplayFast.packedGroup 6 0x14da583c9510fd926f60b584e9137a17445834ae589d617345724b1992a21f9a58bc16b10be283a58ac16b0a35289e4018a270f99195e11a8656944b18a4512862495b32b4425784b115b1289e169886b895618a43128225144e21ac2d485b3004e03c407d849708b626c620f8a1490d712ac3148625044a289c4d880fb004e21ac24b8045154d26c611284ab08b610141cf802706ee26c2589c4f309ea207a588c4a1093a20f2587c2b705ef098c17b4443851217bc2218518961b05840b3897c914f229c14448ad856a01744568970961710d421b86509613127457f4ad388fa2b4a583c519103a0fe441e4b0588f2183a581c5ff0ecf1d9c3a44b0188f6115257fc42d09bd2bf629a85310446061a17bc2f715f7059c1424ad788661db43b886f70e022b5a57cc4f113cf0ec44f34af786620a8257ac4f10b8a1b54579c76b0c612bc621283c095df13f42ae855295db0e641c04aeb8c021d24574c8a115352b9e27e853095cb145c40e859910792b8e19a8333107d2b8615b85fe95bf09a45654add88fe2b4a56dc6890ce112ce56884b509662b6641586fb0c4d2b5e387846109be0f2c2224ad584c61b52569c2cd0c252b463128629159f0c8c4154acd8d1e19f2565c6d50ed52b2609a865b0d492b1e13188ab0d761b541448a0f09da13bc02f805705ee19444b9849d0722111247ac4e111ea127441f4ac591da2b0e2ff878985620ab43c44ac184d20a7a55fc1e90b1d16e60fb85b8957b01dc18e8292957702242334ab985660ac43b94ab7857600440db4ab5823e04f2559c249049a0572558c1a30ab52abe019841f155b164c37881f89557108c20f83808837106c217498789e2261a552caa515531ffc2cb87ec954f049406d4aa58ffe2a7c3f64aa3942e2a862cb8514953f13ac28a4a9d8ff2165c3f34a8589fe1d045424a9b866218d24e6c7ed0f3a27343fb4a99884e17b454bc02f09ad2a562868a9384e617e2548c50b0bf12a3e0948098951b141c2a94a8b84e617e40a8829095130a4c14c827303112a1e06d8496950b13fc1cc83e908b6162c37884970b5620323aec24500691d5e22c80fd08a91d0625487408eab0ddc1ca87448e7f001c13a873e8e9f1c9c30d47478046036a3a2c58b0de21702376c14d0dd91d0e0b5888a8e83122425686f1004d1cfe0378735852a0a4c11081888e270fa41f08489073e1152383c3e907011bc62c582190b251bb610a81868dbb05a4441401f8dba007a016c70700591a9e38386a68ce71cd4339465b8e6a196a002c735000919663a386588d5b1d1c356468f8e8e1a3a344c7470d1119ae3a3866a8dbf1d5c37646b18eae1ac2355c7570d551a1e3ab8686887b1d5421e467f8e9e19fa36ac75d0e7d1b463ae86d08d031b7c36a45f58e8a17d233fc7410be919de3a185f489f71c4c27d443d8de210f2016c681005919ce33f802c803f19dc00f46718ce2007a32dc673003d001632d80048cb3196400248758a1a21d248fc4e9123d26560268994944313a451048d18ac62342470c27111c1291e3268a4695070b043414a33857a28ca50ac3fd14292a061f3859091470cac4514a7f87ce162a53ec3e7092129ee1f385050bb2162a53cc3e7085129de155884e8eb71d6c3004a75866e18ca539c18103b129c644c898e94df160c24b46bd8e9e1af2536c1810a651cae3ae872a94bf06e42aa467b81da0d8a337ca610b9600b433d87570cde297c2cf859d003d1d6e3ad874a94d704941764a699056189a533c1ef05d519e633c802c94cb08640fd4a63841e0a121c9c3d107a60db41c94a61894a0c0c30e4a5f8c36186418183010946007a52ec23b04720a7a52dc33914b3130c31a4a578a0a156a02cc05906060a1a52ac0e9050d294e0a682ea8ceb007c383867494a3121c23946cb84c2022415582a30d96119a527c8cb0dfd293613885f89497128c30c4a498ac6185232ac65500091b8e3a386e28dc31d5c3704a47861e189a522c2790bf1290e0aa815305d52906493861a8eb71d743ad861a947f175c3224a3d833213d42a04a3b880216f251cc5c50c6128de0fb82ea946b09c41754a3383061a0a518c4cb0c8928be08c80ed027928b62b1861090870bd430d45b985e60bac07888428b6f16dc01285b8945709a419882d69453008c01085ba944f12ac3148a258926124411280f110d6009a4fec127025621f24d6c3b10bfa26b4233488d8ebe1c3425289fd0c39131e19c84c70c691c8e4468722944712d42598026944317fc44f85428e7f1cfc2fa4a1f8796137a50ec47908ad286e18786289433049c23b4a1789d213ac3f749b181e2125a4bbc9771362269233cc7550cf128561bb83ea923f14fc48f8514942717d44d8846094230cfc322466d803e174c33687338eaa1cca507c26305091c6e222871b0a3127964f28460941b24a44c74a0b8b2e1862504c60d06d11c1630787050c211bde3a786f6940f0ba42fc47198e9e1c62502c31f052d1a4e3a7869293ef27dc3b74a038c96190a500c64b0c2527fe325863e93fb039427049fb89e217144c449f980de0a4a419c261055a20ca366c6df0d9927de392853e8b13162417949f58c92190a4f9c04d01b527c600483bd012e11da4f7c5c30b1927b61c7844a93d70b241af49e9865618ca4f3c4610a7e2796392870293c709ec2fc49e1936e) (ReplayFast.packedGroup 6 0x12f43c78789118e1e6232bc26305f606bc32b86350eda1dac35e88cb0da2283c14389d505ae0b5410181430072128c33886750cb61ab4359869d02e203244bc802903c9195e0d7826305f6130c26086bf0ebe1d6435e86cf11420a1c16b82d50c6600e432b46bf897a1e3c26084c3097206bc13182fb13aa186c24d84a309b21cbc300879908f2287422a846f00a20e0c1d382870d7e1b9c1e6472f84c61d2c3a486bb0da2228450782d50c66083c58646b9855206bc17b4105835e0412349c72f035f098c17d81ae85ef098c17d81050ebe1d6435e86cf11420a1c16b86350072130c064869b0d121d0c030410584c60bec4ea861b09461ae439786350eda1dac34986bd0da20a1c16b865b00720bdc345810d020a018400880a48ef30aa413182fb0ef206be530875f0eb21af436781ae8ef3098c17d87790c6a1db43b586bd0d8e232c36882a113aa0b5c08684a305ed1de613184bd0e5e1d0c3e288cb11ea1de2599ca610e4e01623a1c4c10986098c17d872f0ebe1d6435e86cf11420a1c16b82d50c66014c32b472f8982130c13182fb13aa186c25186b9107a19d440e872f0e8618cc3b6876b0d7a1b4417b82d68e87098c17d85cd046a0b542d286d30d7a1d0a35cc2630d712b6e56d806095ff128c57f4b319032186a597c0370876118a207c83d081e2072564c4ff0a6d103e26084fb081e128c56484e2964f15c40f24b0f8732115217bc26305ee0a1c32d8039137b1a74064489b90be2c3a33fc4c1081e04d42714373870e226c3ce82a906e50e2e08484e086e7127c4ea875f11da1af437b826305f6180450789bd05ee0a1c404816100ae01743c38ad30fc210cc4d5867f06e619441c5897291370e1c1988b268033098c3af87590d7a19fc36782d705aa05242b981e50032059c064805705151ae617b820711361ae2596c57303c92c9e24f89d50eb2228431a84c1098618cc17d82630d9e0b5411a82d70ebe1af437b8ae90ce6207434e80c900be0a2c22381430d812c5e02f828a960f1304261849f13aa1d7c4768b0715861e62583c49f13aa1d7c35e86f704c60bec40e869915d2032402f828b088e05843604ae9886e015c2234ac78906184a471c4c511c524862628921120d252e24f893f13a913ee2608ae8870f13ec3d5405b8c52189c2da884480ab19e440e8b1100aa1b044b5405580b601544b983870ca9244e25e8ae489f713ec40146c1886a10dc32a42398d821a5433286bf0dce214402e8011071e08e4489894a944f0e0c29a496182a607e247ac47d117b1b143b582a10c6a22b604188bc8d3f18043a586bb05ee26f43a9870f0e9222840b08005164e0cd4199862f11e913ee513826309f61e7434f8809115a0ad43c38ad312c2264e21987e0915b1e7434f8809115a1f84219826312c31e744a8894f129a1fb42ca882b02d61ffc275873d132522b61318951129e2b4c4a687ed0f0e1654415816b00ba1ffc14484eb12c11a7e15b86010e962b1c58344fb915a13ec34f87890f311a7e15484fb915a098c3cb84fb100218043a587490ea61aec450870f137a0bdc144805d16560cd419988f509821a7a47acb17026a23d2595c2630c021d2c35d828900ba0bdc4de87530e1e1d2445087510d5e18cc31a84c3098208bc34fc679103a1a7c4b98b11164704d421684e484730e3c22285ef110908be117823903612c3611a883e89f7098c0b5816102ce2cac300874b0e921d4c45586bb11421c3c4de8b27000a18bc19a833311ea2c5c09a805d0506103c48385cb09be127458686750daa11241b984fa850718043a588ab164500163008749114218d426084c30c661d2c35d89bd0da222ac0b08263000a1b44455816702c205ac131849d16222c3433a881d0daa17342e8823509f60dcc16a8283089100165908005086a1114594c3730da9001600286590d3a19f40648b28965725443f44b29846a0b72593c6010e961aec4de8749114222ac3188633098613041998b238cf219f440e897316220e1c5908658958f1aec38b826302d6110c5634b21886e015c4b54387886a0e1c2224b1f91da1b4a566c2a114ba2b340474b19888a139c1c18536962f1a7c350867916222ba620784de915b1e5c154879716462c7c57484b9097a18bc4a6826305a622b431482f5141e1ae43678b26915b126c58c8595129e2c5c02e88ad051217bc4b04b17908a12bc2e18b1695d32c645748a9b0b2a1db43b5871916412ba631382f5141e2ba435c4b2785ae2c960638492962f1e0458b87da96472c8c4118b190eda1af450782f50c4e165431487190962145c275882b0ff12c8e58f8796929f12c44a74b218a2e17bc5634b1f82d62c6258bc47d08e611bc049809101b6126420e837b07d600344158b038a1a07b42c64ae58866118a4dec26305f2017c143409f8f36201c4de84c109860adc2ff874b0d762c3c3a486c30ea21b9c368826315ca18bc04f82f9035f0a1c06f82d6813f170c35d879b100e0adc0d7828905420a7c52e8037031e065c40e87f50d0e20f427e855b00c20e9c04f8b02835f170c3cd8807056e0a7c52e818f032e06bc40e87f5107a13f42ad83a7160710b41e84ae58f36201c15b8b02937b1304261879b100e0adc2ff874b0d762c3c3a486c30e2e098c3f5816b162e0be43b38ae5137a29744b14b1d8072032258dc4ff0b5a))) (q (q (ReplayFast.packedGroup 6 0x14625d6c66900252eae32586109753127c4d54ba78c9a18425d2c4911747109c2c5410b8bba133c32241098212042c31a489b89fe226a135c26b086e1b525d0c315052d2e7e24f89d4973b11ec22c453f882a14fa262c1f5068a0bca1d6c4c5075a11825cdc0c5023602625ccc5610c2908e602e8238968f065c5a34b97832e1b2e1d886ca972b06942ad4b938b9619e208ac3390542045431a4b918b422c545c7c3f70c312e3619c808705411b66183865b0db12e2e06280c102720262209c29506960a5a1ebc41306df0dbc1eb46cd8d9a0a8a1c5c4bf07152e260468462970f180c3a486c305452e1632d86d906092e0e1e184769703134424848dd832e0ac446e85fe96ff1cf44164b7d867e190a5bdc30905d52de6121825c94b30cd452c4b7781d6039c4cf46c182ca1b025bac1a116e709641284b7185f61d6a5b7c93f0c352db619b8a5d0c652dae0fa858c933712ac22d42b7856e05ac275899a96d312dc2484b67825604941774b65824e02ea354cb0b0d5205ba5b1c4ed09de194211cc16b04720a225b0c2cd0c291d3e3a7828696bf0cfc5014b5d868219021c4c391071220da5adc73d0eb12d662ec8aac96af107c24b499982da26625aac5ad0b56009a5a9c08b0cb12d4603a82928b7f008c01085be903f0ecc1da881e969f0c941938026925f189c312853301fe24ba5a6c86b095618a4312831706322d2e20280269693034424b44bb89762aea5a3c7210a8108c6176821705e5051e118814703c52d1647382f1048e29925a1c1830a6508ae11585149683060c59fc5ad0b560a4414a80fb004d2cf618085a30c352cee27782650da92ce623c846e89e71b0c39e82a1053e13cc042808710b52cde15f8682966b134c2f086449667048404b4b2b8a0e2c9e284800c96470a8411b82a2962f014c13382869623115c22c80ff11b52ab62fb8aac961b11d42118910870f01441c34b078286080c0f24145828a05c22b7c6d30eda15ba332c21d04b915be16a856f0c6517d633285f491ab0dd41cf467789f21962115c8510ced06de2d988d4836706dc0d9822b04a52bde27886d495c30ec4562c53f0bde118252ac4a505fe18724fbc70d111a2bfc4b9420985fa186a0dac1b50366082412949c18b3e186a050c0a1036908d611a87aa919f065c560485f88aa20be1bb877987fa0e7a1d4c49306e7001422d41af875206ba11ac0031009052623d8456820b12ac22b401982922c9a001c79706e6000c082833105f620bc26184c10ef2127c4ea8759114218cc13187590d9e0b5411a82d70ebe1af40168673103a1acc34e8019086e1b040648161162d20be31a876b0e87232c4ea872f893e1f32393c39d0a6d1b9639389d48d731c9c14346938b9e0ebc4fb8906835f10e4230410586e6041425e84c305f6098c35c833105521a4c0d7875f0eb21af436386cf050e0a8416b8039011e233c08646b984c60ad459983310e851a964ea89c109bd04161b98a9b0ed6232c21f83310552041234fc43308c10dce40180030c9a0dca2b9caa7092d0db620e83ea85ef0db42484003800615cc3cc82a905f6098c17b83310f9e127c4ea87590d9e228416b82d50c661a7c31a42f785ee1e6234fc235160d15ce156889900060cc431a88e9098617fc0d782fb0e96232c4ea861b09461cba17bc331035e10fc19882f689c714dc37685908007000c1f9c93910010ede28685f88007000c54d436d824a125a04fc1350ce61a9202ac4e307e61382002c0ef008a01e2001c801000a10fc04f879700060ae4300874b0ea21b9c357800510be0cc431982b90d7620bc36884b904c612ac24980c705ba08d400882b9097a1304261881d0cfa00b441e86e50d6e10b412983d107a606d41b68197076d000e25e84c10986001413180030f360adc570874b0e921b4436183311046297456682a1053e00b401f803d032e1cdc36a82dd0ae6174a001c0550936000c25c8493018e124425e82d30f121e3c3b9860108f61d2c22a84570da228ac1bb83fd00e601a417a80db0c5600c441583ea80070adc570874b0d760be43a486c30ea21b9c368885f0972126c24980c709b212f426084c304c60cc431982dd046a207433e883d0dca0fdc5608acd079a065c00183b685f3098c34f4055897a12e413180550f361e143ef82b715c211ec3a486c306621ae202ac4b90956124c063879715c21d2c3a9870f0da2217c26084c304c60cc431982d705ba0be411a881d0ce620f43528b22800b01540028a9a91eb16a4315469f85f22952002c49b04c612e400287990f1a124c06384c109860cc4319869f158a1b4a34fc2dd05ae081411a8b111039015654d82630986130425e80050f321e343c486010662208c590874b0e9222ac35d86c3159a2b0452e805d12e2207414481410d81001634f87cd1002130426180550666001234fc7cd10020cc434f489b8b5214da417c26305f220ba002c05d056a098c329874b0d760014144405580ba0ad4131865310be1d2c45586bb0512058402a469f856e1a7c595485f856e226a41ac2fd0c36081c16a46dd8b461b7235fc26915ed0dce1b987aa8d730a8404184728caf065c41a410d821a00f4064437386e62012309c0e9070f217c143437386e60e1c19886b90f1a195c15386bf0c6a1db447685fd0f32184c15587728c2711fc30946bf854e) (ReplayFast.packedGroup 6 0x157c0bc887a9a5f09d41398d16926f24dc1e64d2d88f62fea695c47b1a4e01d422b840314462d3c694c17f0531349e03a8b9c9a4b156c2ac84fd0ad5348e27e855f0aa9135612581a489a713542694d218122013a269c4d30069347e09e83669a3b00540e84d1b88b21d5c03c4d198936115268bc3bd001934564cc85569a27157c2ab4d11884e04ac4384d0f8bb6176401a4d0d8d5a19c2685c3e9196934261df8034964b126c592489581fa01ea15dc2bb00222252683c21b04b934160be82949a0709cc0064d018866284a67fc23f04b933f6203864d19fa0d941b080f9059a009c10c8a2f05dd33f6203821f004e2f2411e825c99f70b2c1b0836304b603e40134b938b9a2e4a57cc5c515f133e60388292969728745f180fb169533de249849101a20f8401348378ace24aa16cc31714cd09b616e82d904da09bc17f82fd106d33d64848223080e16ea4f0c5c513c2261a679c64d096533c60bb829095e31554578855683e707cc01a4cef8bc61902676c30d0616009a675c62b19d30c64673c317004d33963148625063206da671c63311d2258a670c76b19bf1b445154cdd83d60baa66dc6410c86092466cc4270069335e1738cb099ab08445c24cd3886a10dc42d488382da220c108828499a312b42548026983313ac60c4ccf899e134401a4ccd944616f2665c405080e116a5f5c183168614d42028bea999308941118298998f01c415f8a88998b127c5054cc390561632660c421197f126444e849114d703cc63f442b8086025a1e8c12b14d50ebe1d7842b07a132f62fb8557151a32ee12681a4997326dc61f4cb78952125a65ac5910b1609240fc4cb38b16163c2868cb1848e07e2534c4af09622d3c5344bdf97be1892657c0fd052532b63268ad8995715842aa4ab382f22aca654c279194f09dc0064ca58bc6191263fc12118fd32860958ca0994703441784ca18246124a64fc127009d327624f8c9b897a1d3264cc33104d20a9264bc2350f3d32560cf81d49927025406a804e923f0e3c48f4c91938a282a647c5c5123d2a862758aa0991b0fa41e04c8b84d21e7a644c3ff07d5321e2198b5b96b61862642c7b702d61e2a641c499092203cc06d4c81804212da63fc04901b531f6274851498f7257c24c849101e6100c25b4c7989a6177431f4c778bbe190263ac24f0bd12a8e2ca858b153926661268034926b09a449a4239856a08e2001c27d00050f6628583d88bcf15b4551459b8b3626622f2c5e50066179a4b3c4e912cd2fe613e8234800718b400143d987b22fe23aac3790ea92abe2138aae932313c44c84ab18a122ac25f8c50d17e1295e2eb8a568033081c00c4aed8a022bb24b0c24512c130d620e8c349807148c6014bbf829a2efa599c049166531ce25c8a9a98e30cc45604c6f80a2112a636c2770bf10a1e156828698d728542484c69851a17e2633c00700f1319624f89c28e9f0bec3a74c6380ba0aac14349bb855626ea630c4c1120d317e03a848498bb126c4b248138782204a62dc2fb0c3531660c18ab7857a0a42394c1550349082e1058ab68d9b1b34394488f911e2aea62bc64b15b9301e2748c0698ab05340c44c5380a20a62628c1f70b19313e0aa85f893a3127c4e84c4d84c20a8a625c30f0c5531262e88633046e30fa623c93f0c3931163a584e90e2e1452453c2a9114d29de1308a769887002403c4c41939218ca527c4bd0866127c2308a4f0c3113961fd83f509c930fe2748540987b165c27589790a2e30ee17a815f052130e63b6870115c930de0ec81d70296063261ac37b07851d561cc8754894f129c30e4c33886624c2618c85b0a8507262988537039215a2617c72112fd30b62ae861091c71da445088e2985705f414b4c298eda1dac37b88cb17fa111249bc383126d309e03d8296984b0fa42484c2383f2164a098c13109c130861be83c287930df41e44c1f8bfa218428c4c1d86aa074260dc0d905e130662cb8516982f168430c481b8bfa127c40d4c1588aa304e22d8c1180d21212607c7250ede263a606c43313cd302e32686249813036424b4c07893e259e1c78966980b0de41cf4c0386f22f1a600ca4303492ffe0c7855697fb0e0c49b861897f701d422b4bf98b560e5c2c5842507012fde2af85c0946b0c5451a4779902a1de25fac0fd12ae2fce004807a97e307dc2c84beb852a0a4407d8bea97df09c4148831386220c4c0134bed84e6140c14a82910a6614d407d840517d708940134ac583ea0bac127858c915315844544887910e1da45624be9849e0d2401885ea97cf140c29b4be5899a03542494be388f211525f0c40701fe009a5efc82b064e18a25eec1a10aa926162d0898497b72bfc26f84e10856039441f4bd98686190a5ebc64916bb178c5ae4bd58c96234a5e9c27317a309d40064bcf84ea1414139800d04e22ab4200837706f6156c0d289d70b812f3600f87310b4924d61988823053e170c49a4b5796ae124a467c7d7119e1ed25e5c0b906bd2f2607f80f305dd2f1e202839e978b03c406d4bc383fe089a5e0c93910452efe10a81f8977b0c7c07c8628977703d41b24bb981f204f25dbc2ad04c222e25dac293052e0b140c4446588ca1054231426582ca099414446e58dca222a5b5c5050bb62daa5d9c5d70c812ec62668472975f193c1b144ed8b8a18ca1c2c38509da)) (q (ReplayFast.packedGroup 6 0x32846f98d95001937ce24982e5123137b66ea812b0ef21d1c6eb851f1b36374c6f64df186260a5a6ebc7791b761d1c4178d111bad37b666c8dd78b1e0b9c24b477999421d1c3bc851f1b360b7c6f68d9b1bad37be0958ded955e00d26ebca7d006935ee6e98d7b07391de63bc8ca106921d1c6508779105200d23bcc747049e1de455f4d7b804a32d255fc24f157e32ca3a3c7471af6147c6da8d3a936f26dc2764dd190a6351c2484d95806a107c6044d578866355a6bdcd7b0e8e14b416f8dd11b2a0e641cd8dd7001a364c6f5c31b137f09d44df4d959ba21d1c296851f05be375c2ae85631b32364425c8d95069200cc50a832b0582377c17a88050c6a1db43b589b51196379c6f4c7fd0fea27ec3cd4de78e5e18726f2c47708de11f45994de38e92228431a88049bc312e46ed4dd785be1d1c6e88ddd1bad2be62198af89bbf0a6462784969bbb12e41958ddb900a0fcc31a4dd98bfa20026ebc51f1b3137466ca83410e8e147c16f8dd09bab12446e9c3fd06ee0e72467c8cf0f1d37466cc8dc9899e00d23f9c8090ff61f743f984ed076226dc4c84dc79b021ed44d287769b2b00c450a8d949b871eac00187bc9b3317e42498491009a351a3a3c2df0e8e34ec06c82e51b3200326bac4b91ae936fe26480349b4f0cac6bac3831ae9351e1bb800c8e8f35ec3a38ca105be36fc1a48dc319420d2401984d71b8e32841a4803309ae12e4120824b17d20cac1c188031b4e1144234847b0aca15ac00a855b0bee30146e48d47004a06340e84da799420e0c401864f06920904125832b0aca15ac40286350eda1dac38c88cb1b9237446d38d9702be0bd40e88369002a02cc22b4dd197f6115c215806f1b9f345c23a4c85990a1e7a6bbc719136a14546bb4dcd855a1ec26bac8610c6a1db438c88ed1ae9372e3de874f0f5537261538d729b8f28746e2cc4f1a75370e0198c6a9a8f0af4149829505ea057c54e8d970ebe1c64476851b1a8d37061ba83c09b7f34ec0918dbb1b7b133c1a080349b7720bc2484db98316089a6dbc56117291d1e3a3895f07420de424b8db585ca17e26ccc3790bf135ce6cc8a090c6a1db447685ff1ae51d1e3a3895f1b2a0d244af8827006936c61d88d009b5f2f143154747805e257c3a38496989f01146274d7f900217f43a587171afd354e50b8d530c6a1db43b587191aff232c4018a9d1afd365e54e861a9aa71fb43e9880b0fee2aa46034aa592723672504caa510151d1e1d083a500121d1a16fca0905be3284543c33b0069282616f8d53194200d41208247049e365c281852d0b1a36bc50a8d3b150e031c07880ed0c5636c43038a08972f1fc43cb8781172e1f6a6d8c8f7006a091c281815d04e6097c6d84db388d20f026d8c32b10061ef440087ab0bfa2c7c48a4daf800e115c6278d3a9b5b2a744014dab920a36a628d87e69b4f2a7428d861b0f6e0bec3d24d979b2e14346cd4d97805e002c0038d3b01b6008c1cf4d5385be002c6cb8d530a0614b46d3803501ae04ac24a8a1507c20e726d3c277049607c40ae4da5868a368e1a380349b4326dc4fd4d9f846a2b0c3df4d9d9ac218d26cdc24f048e16326ccc71510a222843a886350bfe20226cbc00b073a008c1fe8a87950e3656095812309292a1e0038a86989f03bc06d42df80620b7c0198c4f0691364e2b18d91846a1ef26c7c2350f81353e11a87be989f353c16f8031000e133c2488b5707b6107421080db01de313a6c2c2631229313e0058383073e140c29684571b0a313c6c786070c7d363e2b485f902aa18fc1a8834f1b1b0744331c00f10021fc43ed83b10cc5313e627855a9b0b22742fc847b12b1353e0058d4f1b09150627885409b171f346c4c4330fb5361e3e584f10f91361616f80330062209c1a44d838df618aa6c0c7b508661eca6bfc5150c3235f624f87c69af718ac1a686249af31db431a4d778fca1f543f183b1132135d62fe8d738ff61fa455088069ae314246364b51857e2d42430c809101617f44308aa49adf18cc6b6c7e50b8a1f8a6adc8091016355c3e94d498bfa1fca6a3c5fd0fd10b7e13b80331a8e2d5c173886505be140c29688638ac6356a16fc27710ca2d5c16f862b10c60e0c6a484c9083e2fc4647cc8f100535ae1628cf09ad30b141484c8f953a20143f887f90fce1f6c6ae8c8e9acf202c25e87de9acb12f43ea4d63897a1f5a6b0c805097a1f6a6afc8050fe227843fc4d5d87621fc250bca170fca13c43f14d5b835205726a3cd471ab3140c6364d57893e24c26a7c3db0739351e0058d471a9d355625e87dc856f1fe43cb87e710020adc3d54d4f96ae0b9c13b838317e215942b58509033e05740af8d4e9aa7002c1d04d5185220a5c161807a9a9f1fe43f388011a9713ac60f486384ee218c6a54d4d8d8a1d2c2fe878314ee1f726a5c4cf1a9312440058d4787b60e7a589c271000913ce279873d066e2c4a6a2c211107d328e1898ca29a87048402480989a8312b450e422b89d608aa69fc023004a0ca244fc0c51492005a197c89f187d0cb6196832f103934f60c182bd053106560ca85c90a812e861388ba09a772d5c50a84969a730e1c22d4cf9804e0c6c67c4c9582ee325244fc89f0c0509be137873c9a6f2f4c2fc4d358bee0a52689c4fd033e344a699c4fd0aa6156c2af81a4812b025423b4d3189fa) (ReplayFast.packedGroup 6 0x89a1d1ca7b0a0a0e8c417839f1942162c65b85db024a00d24aaca3f0a0a29ec5d984d10c72295c3ae858c8747141453d89550746257c012859105ee07cc65a4e098bc606842ad4de38c8a38fc2484b73817a15ac7048b73070636ec25c8de310c1390e0bf82909bc7200c7158de30bf9240e4818aa09bdf09641b04de38e9637bc6f14b739c120e846dd8e3d099e36cc667839f0aca178c0d08025156207f45b94e4184e62192716cdbb1a7638b422b4e3f8842285271ecdbb1a76115c2688c4e9c770bec16d4e3988ea38de021800c9c6b14340f9858c9607032c06a8b03004d38ce2488e2d092d2c0e581800c9c63313c14b4e2f8ca227da645c2611915041669d81051c5b049462748eb854e23aa715c7bf0fd21fec40385971536240c54f4d739ae617fc6ba874b1bdf1c5c5504db5857e1cfa6bac3310f812a861988aa094131fb43ff880b141220645054aa18f6e2a843dd4cd98f6e1eec64284eb0a313286417839f08061242619c4ab12a918ee2fe8b1f05b50b7e3f487c70faa35f461940bd87060b7c20180bd0c7637bc1bb837919b22afc65083990aba158c6da8d750042291c25b4dfd8fe217143fc4d758656211401380d10932201425c86350eda1bdc4da8de9067600d426487cd17521f6a650c0bd1bde336455f837906ea0ddc005863b05be126c19583831bfa12ac6d68db5067600d46508db70bf2109c6ba4de185820a4a6dace0b1b69376e6df8b389aeb0b9424c4a7984e229e231dc0bd05be100c1958def06ee0dd466c8abf1aea14b46ed8845062e016c7158035086218ec1a8822705ce378424c463b9c1618ec2144ddb9bde35d41cc80bd19b22afc1bb82df0806376a715c2470482089a6edc32b096e034424c84b91c16376a714c49901e612da66cc37906ee16446cd881505ce12640958cd89c3f1f343ed8c331001386628a88510ec2200c50587f89c170d146e44d759bde0de41bb80bd05be37f46688df11bde37f416f84ab06f20ddc05e832b067e35d46dacdb5093137fe15687a49be307bc2c848b58fa622d43f04def817a382c28f8aa4957f04ac6ff4aa5995217e2238cb3308e129e613b818a93fb133c2ee8a788d97132c237463d84e237c21e7cd9b03de16342c883e70bd90a86422831700b502f616f8403157e147c29682a11b3618f46f78aa5079e15742b18727002e114c1a48127023a27f470a80bd046a1e2c3e1879f0f721ed43bb8197097a1b2a6f7c00b1bde227a6eec12b00690f3e31e82a1157e147c6cd83cf02560d226cfc4890b16353621385ec954b11344ab43cf8c7a0a8455f851f1b360b7c24d832b0706255c229844d095633446818349024e047470a83cf0abe096c1e185ed0c9e11c42c68aa5042e0da41648d4d1196367c3b688ed0bfa387c4034d9f9b3e36743e14d9f93aa38621e7c017046a367c05e878b0f861d443a487770dce228400883cf11fa0e9c23a87b4954b1ec455287ac8c7b0a8455f851f05be18f46ee4e278c9623c231ec4890c7a162a70fc7bf13aa1eb26fbc291053209d403d4ddd85be0a8444f8abf0a3e366c70f84ad068617e46dec9f311ae00d232bc2b10cad227e00483e91add0a8655f852d05be100c150889f073236f46fb8ddc9c4b19344a84df7825637dc2b184b701fa03fc6c88df985820a6244fc2a102560b7c55f851f1c3e114c2268dbd1bba15746fc812b099217e41e1847512b20b345698353113d37766de8ddd054136f66de82a09c432004709c5fd1c1b1d2c46588031c0327fc3de4df7908a0d244a886fb06a2091c1134da78fa210cc3ef42a185be383415049ff93aa1eaa209c0fd01fe0a5a150cabf0a5a0b7c70f84530542104c6d38d9288271134256832b0826200468183c31c2627fa681c0311bed27fe55288048827114c29684030abe36446f58d0308250a8616f8e1f089a12b455f851f1bfe3804710846f054217e44f98499142a10844ff42a19c020b7c66884ab08a62afc296840309360cac1c185690682388c40085fd0cc6096c3a5874911961b0c401861d05ea089c0ff815303a20a9c16487ab04c2275415087b501121dda711c31b1a79380616f8cd1157e14b428f85f90682380447d8351069a089c0ac81fe9c4330d42fc89f30931387e4ab82de9c3b353c11a89318f6636044984da78826369c6814e1b82ba0032707c7b30fa6000c3d049ab8c92254245ac8b51355369e13a8412957f0b7c6d38e0f0256122455f8e0b19b2205270cc7df1266202a70ac9d91c232a540064dd7919635343d64da79c22375c0958df91b4e375c09582df1bfa33442298403099223dc01a824f1c29385e18d82929c2b2354602839f0ab617e4004800b0ace09ec165817f06360a626d3cdd70972384416f8dfd0956369a6ebce111bae37fc1a44dd785be00cc50a8dd71c15328665088029c27384c2388a15024e37da709c47118fe1262708ce0f1b7b04ac6de4947928e2a7a707c2df1c16383600483771add382e16f8e0988060e7a703c8011c0b24f4701cdad0ef1380601a8dff8062048c50a84989bfb0b7c6fdc403074937e626b8df780660d226fac64d15a537ce5a789e29bdb17f43e789ab0fb9375e0048d6f8e8e1262650ca170c321d7c3ac87191142282428a8d6e8ef3232c30c88028e8f03cc09180da85bf0b7c3a387791bae147c6cd8ded0732)))) (q (q (q (ReplayFast.packedGroup 6 0x7d401380fb001a3ad46ca4eb39d66003275dcc0b1d73123c74c82ec9d6f125c17185909d0309dc7404eb58252013a759c4d104f203642628d949d633a3c0e680bd10a633dc0f7830b194e0baa757c19d04a13ab63c985c50f29262e3f687ff1316202a0e7c4c9039d3a5e6fe86309d1f3a3c74b85648ff71fec403898b0fd107e625c84c903f2356a755c49109260ff406880269d0709dc7414ea99ba23a9e4d88e9e9d3b03640064e97839a02f474b8a7b16d63a7413b81f71d4b00d4751c0d705e53a7674e81cd1d4320bc74fcc0900193a7674b81cd1d3a09dc48c4e9d9d2e073474dc9191d3309e40064e97839a34ec06c8d7100193a5621184270ab53a3e0e6851f1d1e34ea749c3170c553a460f5815c9d1f0364746cca70bf13a2e6fe89c485bf06ec12841cf839e0b7a744caf90f993a1e4008d5790061f6c6ab87cc9d0b009c741c30b19b93a060fb82f29cfb09c41848b509bab127c3e54d7f9196365a0e7c8011afe17f4275874b1156073a4c5c98b0bcd0b7e16f87ea9a7f312441f4c2784e20c2459b8c2698672fc40064c0b8b1639442f641cd839a1c9c69f8c33181534fe39381cd017a375473e8561105e0e7c011802508063a0469f8e790c0e11fc306836106c60974017813c9d0320bc1cf802308060e8c2b08e7908a2183443287349b5339343b6876b0e32232c6cb8c3b1b512a5e0198a969cfb07346ea872711e220bc1cf8023004a100c73e4e7f81520d7a73ece7908f2124424b82f715322a9c26b80071c92265273cce3308ad33664028e4d1cf21db438c8cd9153e000c3d24e7b936a1fe44c88d5d0fb51c9e0e688f10e4e364a739ce331ccb34ec50a8031189d1c9e393839b039a14b4160831b17a60a424e5ce51174a272a478c1cd017a23c42ae882f073e0e840118403074638cc2fc84570a8e3992478c0bd039a3754478882f073e32840118403196e13442678e33154e00d422b89950bbe3996303864091e307346ea852d0736192c47880bd0c86132c25c8c570ac62e5e5cb87aa91e323c4160831b08a20a626eac3a10e4f147c296872712ae374c0118d99874617e26bdc95f0f91352673287de95f3127c401495f893e1fd23f9c29705220b1c03d43a3892e0bdc4f941cd839a0e8c2558956874720040e687f30746255c201849b0a5a384c6f58e4100191fce40081cd0746255c22984030fe615a2365c6cb146210941e147f38936388c70941cd8746073431587f307361bea3f9c51f1ba6125c17b895e8fbb05642fc41f983f235242fe87fb0f9e2be43ee41f98e961d2445588a10c62073c2e287f50fae2ea43e441cf8ffa1f645d487ca839b35ec0fc81cf074602f43f98dd5039a36442af88011cea2012581c423078523ae6fe8e72839b193c1cd831b11d607345818d3a91d714b428f880510020e6c6f58d2d1572025c30287491142393425c8d99110211ca3f9cdd50fe623aa6e2c31b156d23ae296851f100220146e1839b100a0c6c6e284b909ae393420f88ea9b8b36641cd8dc510fd23ae3b688eb1bbd36661398d989bab20044028dd5097224e472647f38abe201473a87f29cf31eec00187a89cef1f0424f87b29ab7264c6ad4d7b83f235ea73acdfd0bfa39ce3a488a11ce3208c3de4e6f9aaa2022736c12108ed1fce3df83310fe5264e4c987d29af700c450a82f698d7176c01a41f98746147c0e781f90abe38546c841f9839e35ec1d1851f017a15a4635839b03f2193c0e685f91cc6378c2494e6381da27ca581cc4f029228ba0e6cbaf039a0d920fccba5005e2c0c2f6864f092616342fc811f02b207e412d83649cb301cc22b4e5788f62ccc23b4ba587ce2e92729c257044d2e060f98b8097470f9c5d14e1b897a1ed26bdc1cf0746147c6bd855f14f6386c1cd831b1b21386e6e982f71cc535ee0e783a30a3e31ac1cd8d7b1bc7200425c85fd0e9236364508e4d100935ee248849307ce2c0c4af4c6b9ba60e746bd858b0b22394401180071ca600c42f640f181e227ca5c0c58d1332386a4afc0f11cad25562498497099e28523aec10f019108ce16d82d704660792331c7b51cca27520e7c1cf09a2124c06a800d01962e041fe8027017a0e8c3ae8121147e00c428f83830bf2190c2b483c3113a198c4af475d89a200c463541cf9cb2073c41483a30a5a147c05e83830bf2378c73684cb0c72370471a858d12aa15a40068047006a1d7422b823d090a0b246c64e6d905219142ef80349bc7190c32085df199d073e1d18e59017a34ec62781cf08ad19ee078867a839f313c28f85f91bc627cc02684cb099e008407880ed090a37046a18e6d0ad20b2405d81cf06bd39b62af8b7316f239ae31c83649cd30ec44bf4e5d9cba1eca5ddc0fb1775399e067800c9ccb127c3e24e639ba6398672880349cbf147c2fc4e5d85f61e8272dc36106ca0b245174e598746147c6e9839d092e008c72bc9f30bf105be686816e99c309a436a4b73806a2ac4006481f8116207a1d1c56507462dcc6198dbb0972395c3158d3b05ea031c40287bd19c22a6a72bcb731866225a72ac2bd0529394e06d81f3084e1252728c58b04921642727c8230f6d393654d87bc9c972a6c3dc4e498b1e00cc0fc4287850e1eaa723c8a112652c0e01785ed1605391601785ec96e72dcc1d18564983b0354006495f84b605640ba8155183a) (ReplayFast.packedGroup 6 0x842b189e6962b240c05e81cf162a192c68e4b15920636a403f8cd1089a073c26884cf017a122c2018b1511e2002400583790bf2159c13d82c514012c5667f8034920701fc201890309562c541d2494d8c9a2532481c07f08062c541d28a9700fe100c58a88d5039e3344481800b06f232446f1867b1b6d378e03f8cd11206073c1bc80bd10762e8c10b821309ae047c6efc3650c120d7a648c07f19a22c5425c849b1532377c40188050ff237f464887e6920701fc24580bd1205377e03f8489102a163c0f781cc9b5f3a5c701876a962b073c03f84890972100c28f855d15322a5c2c58da9162a0e726d4c07f091602f41cc8cd1120707040e641cf839e132c05e807f0916240c422898b10ce378a66ec24919b935ce059835e9a3b133c2688cef0069073e03f81cf09360e0c70f4867862e219a481c1cf120601fc24584b90806126c05e8383096e03f407c80ff1d0e132c4c58e070c9e14b44028d731a3a157c6e182991c9a0a9c3b688ed0bfe20026bbc80112723a5a6b9c2ef047a0d920e7c903039e01fc24d83991ab712ac7034d53900625944004cff83ce2de667682ee9207073c1bc800b00fe122425c849b017a0e0c40a883b174639442e1898b006a134408f890316f232d410b8213175f0e0c1af82a7175e22d645a8808975f23bc4004b7989a212e424d81ef108a356c318876d0dee23b46f64903839e01fc24483791ca22e8c01a84d1023e20ec05e8cd10956095610b82130c9e0d920e7c07f017a0734201839d091633440e0c1571d3208c20abc27703d60bca03fc15700120ddc1bc81c100fe12420e0c62b092e0bdc2fc82e1178901fe0ab837706f20b8c0e78009017a01fc12a89030381279e325836516f219020e0c955154e008c1d281c11c79240e268895500122a9c0118377001614b472f8cff04f5095603f84b902ae0ddc1bc82e3039e02f44f3802f04aa35cc1c183a500460e8c5d78561100a200c6a989031d2d2ebe40288031b5a2ebc1608da89ae70ddc29683971b2633fe160831b1bbd336650b8d76975f36b466c49e7897219ec58a898b8992133401a425586ee00241cc8254909313346ed467b884e17aa12ac4971c5a070655386070c1a19ea03fc15706ee125c06882f709720de417181cf017a01fc26784cb0c96190401a8cef0b86218450b81c10f9a1f6c21989e70fe10706325864104920e5462b856719da28bc0e0407f82ae0ddc24b80d105ee12e41bc82e3039e02f41c18255175e00cc43084d700fe1584165825913160bd4424835e80ff21841bc8375001217e413882e100fe005c67f86070c1211d459980c5109304bc7448e03109133fe5698a2f012e0d8c3068474975f12e401a842709922c561bc8375001636dc4028e970eda39ec3f8425582ae0ddc24b80d105ee12e41bc82e3039e0dd400580bd07060e6412a8035084e13246db8c8e90c709c418482c110c5162658a8a9f0f5109561bc837507060e641ca80270b12158412a85e505be0bd44c5458983ce159c2fc82e114f2089c1218588962b2a7c58a879490c70bac11e836090c314b41cb857399da394c01341fd804615ca0e7c15706ee073c24841f9978a38c20e7c15706ee00240e781f9092e0bdc6d741f9839e055c1bc8377017a0b8c0fc837705ee133c01a84cb0016002424b8aa7004207f40768bc503823adc2b541c18382096473541f9870602f40ab81cf06ee0bdc1bc82e3092e00245e28aa701da07e425c8baf054e21846b98e2a83f3002c0048377092e2a9c01081fd01da0bdc5e2837906ea0e0c1cc81f90abe125c07680210c9e0d945bc8cff0ab507e62f2856903f200d40e0c25906be070412841cf82ae0ddc24b81cf06f2218c3154ebd8f4205ac3c64ce78c560e5467341cf82ae0ddc1bc82f706ea073c26784cb006a3adc2b28eb99c1215aa75bc3831d570e647434ea785ea089a0e7c15706ee0de4171849705ee073a6abc31305d5073e1bc8863070603446ab8ea7039e00d405e856b04b2396a753c39519da03441ca80271aae15ac05e825b1cb7193c72d4d57870614b41cc8397004e20046ab8e9b8616394a6abc0350992355a729c1e71ca5398625c8d1d90021cee39d876d1d2e201266ec2450ab52e06219896c85bf079c16f822690c70b842fc4589847e156a1d0c1a51d290b8e17b8ba51cc1055e2c481cd170233740ab8491092637447558869142a0b8c43282210066328428f886282af16240e68a47039a33745c089b1092e0b8417b85891d4e219474d84cf006a397c2fc815102ae34741d04eb393121e4268ec56718ae09641658d1c9d37073466e8b811362125c17082f51d4e219425c83831cbe262e4c58dfd0c621dac4658d97100533765c081cd017a3a6c6e88eab04ee337274dcea704ee056c1754e8f94721e525c0c1cd1d1e3a6c4298491092633dc43480d704420f9c006850d17013a6e05e81cd1d7a3a7c41780bd039a3af474d4e8f839a02f451b8e8f1d63214c0064e8f817a073451b8eb31d1d3a8617485909d1f02f40e68a371d1e3a82503ca070b213a3e05e81cd146e162428f855d1d72272a2c4ce8f039a02f47588ebd1d7e3adc2c48e9e9d7f02f40e68e8f1d623af474f8e8f017a07347588eb91d7b2fc42478e808b1317dc2478588946f09dc51b4eb79d6e0ff475aceb7091e3a0474c82f303de)) (q (ReplayFast.packedGroup 6 0x37762ca89809b5f1de473a43738a8e33441b947679bfa1d9a6d5c07719f127be06784928da71b4c3b682d50c66076c4f74da985f6098c16a495d901a124a2f2c5290bc9228e17d895c8ef3070429588a30b562d543bc80d104e20c4c2098a6f05e11de60e088a316aa16b42d5880101a21654676877919ee125c2c183e716f22d9c5434779893617f43a588cb0c321de415687ae8ef317fc3bc874a9b2b37f43194c9184320baa451ce610382228c2de840118bb101c24848a391462002503cc5d100527a632783689147200c0e0821f0b2a20142b4830b18ba37f424988a31cb5151e6688492879f365442943198a8e209a18bc2e507c612620e0c07f140e0c5c27f85371aae070442288f50632009c1f08c091865070627f8221079e070447a4317900a20046488dfd140e312c42283170bfa1d2445089e90bee0bb406c81169923281c03f85370ad2060460dc84518952e8e13c8c1a959306144224a07992213fc5038ba31592366c6ee4ac99746302c1f4848f09120f847408eb51d75281e03f8c91159213fc6ab8a07186636a41f083e703ee05ec2c68cf7004e17b46cd8bc8940f09e406c8c5f10a612641e78d9b07c20f9c0138a07006936a603f8d77801a355e1f483810b1610946054c9199222012494c9290c6533e6668845a9923324467c88010bee37f408b88a318bd32466fe8cf919220cac1f9863299f312e46bb4c918ad201fc2fc81c90a6e06040e38c91092612641ff864f004e03fc1b04c9185c2396a647c493092203441ee8026833b067401a4c8189360f542484c5f81b2214c11882ed0932334407f83ff096d290e1858a431d21073e37681cf030d2ebe15f8cf8940f049c07e804e94072f2425b49c188ee24d60498486920730d423b48f18602270245ac45518be116a430c5d10cf116261188cd084a719e435a82528a8f0f8c006442987c600d215dc0251901085e3fb821710110a0e47382f1048e07ea10bc79d0f0e065c15d41cf84420bba08bc5010a06003205ec2c10e6901fe08b81cf017a280c2f2811700fe100c42484ad0aba20bc0e7849905060e7c00480db023200bc0188c050016235466880bd085220ec10b82131bbd10a62f58db68507179408b807f080621242ae8c05105e073c24c84ab19a2114c2b0849b017a0e0c5038d1d1b5a073430c87fd0fd613ac70c41cd8ebe1c642c487e6822f045c0e780bd0c86192405e85e5039e045c51f86451c7e151c2f08ca500fe100c1418255039a0024005803503fe126406580270bf215ac12d827b02fe0c6c1134283817a17940e78117147e191471f85e10a9632941c18255039a32fc7554255806a035c24c411780fe09542558403074a01fc12a84ab0bca045c0e683750962073c1bb849918fe002406d88bb023200bc018837900162114201849b017a0e0c2af8e1d169e34cc2e185eb1076084c1af8baf054e39bc48188b4822f01fc12a84ab08060e9403f8255108a080425584b10bca073c201849b070614b42af84311ba60e7424c800906ea218461380d7006a102c21485c31cbe097c70f8477010620044028ac30e961d2436188a1115618c431981170f121e5c3e687ab08963134591805f03220a0a12ac1cf00fe100c05e88f1126a07340048377093203cc06d802702322f0c12a883a9787126c703493591e220bc64785e5039e01fc4788cd10936126406c893506f22c9a49acdf11c0d24c66d6896491e3073c03f80bd191e33441cc81cd126212344784931991e0e640e681cf093203646538e5e920724c42ff874911421b0c49a45e5920617946fd807e8bcb32444a685e48e4f12f43e245e58bca26ac64845e58bca1c9c004807f192212c41bb81cf0932036c0178031108a002c296851f08061bec2b48c0b04b62f0a648c5e50e4e0ddc48181cf00fe100c71445418f1e1f5c3ec81970a81179664889ab0a5a147c48181cf00fe100c6ab8845096215cc6e9839d086237c41ba85e5093210a46c9c0d70069355e0e7807f080602f46ab802701a203fc176827704f2351c24c4d5f87d200326abc90300fe100c6404c919206323e03f84031ba6073c714478d832e1e32481c1cf017a32445018902954305fc14a49039922073c03f84031206235459c84ab095a0e0c55081cd00120ddc1bc849901b600c46058c8e954332440e7807f0806240c46a8b39095602f41c18c8f19a22a840f7883a9207240c03f4d1d8c7a09c410a8d569923159403f84ab19a2073c24d80bd0732073440188f1100203642fe874b1196003413b81eb135e0baa58ac48d16f12a8666881c10bee143474e8230920733440e780bd073207347418e9d11e107060e08df091e312640ab823104f2351a0e0c48d038121262ae83a4839f212447884cd0992132c0e7807f080602f41d2852d006a25344814a098f2e1fc40cb8d5e920712dc07e80ff120637e46c9490381fe03e45e4823d1bbd212603f84ab19a2073c47884cb09161224201849b017a0e0c6d488d5073e30144248009001617e4728890319ba2de412b8cdd14122a8418d827a8dcb1e5c40187e70f7a1eac3c0816b056a1b92550cdad0972089c0af8dab1aea186440c8aa09207201425c8dae91e3073c03f840312062c5442286470c4e0c5c478800900160de46f94b1580fe100c58a83a500fe100c05e81cf12062c5425b80ff01f2) (ReplayFast.packedGroup 6 0x3bbe22d8dab036e237e46f862a93c7002c28089e29d4f12ac7654e5b945218aa72ac03100120f8c06d8498839307240e089ab0ac933063248ad887ef0fdc72d4b2584c6232c3688e01164a245253fc42508420e0400646eb806200bc2f445218bba29fa28ec425198107262b485650bca07242fe874b1196200c744861d1de60bd477a82bd1c01072677781c90a4217a41218249005e15942f28ecb0936334440181810bfa1d2c4658ef30c3a147475345218aca3bbc2f284210dd617f43a588cb10063a2477985f70a42045c24c80451caa3802375c033006215942f28ecb0dd6200a77bc2bb0925378e61286cb857637b2331c6630f4507262b28eef100617940e085dd0bbe15a46f18ef70d960f1c38385fd0e96232c27f8035138214dc0bc800d01aa124c24d81c8938316545aa857f0c32032c24d8494839307041a185e50ad23bdc27f861d0c320bd42ca81c90a6e05e40e38cb506be0f8409b80268d97070401a85c91bda0f0c4e086ca9bdb0fa46128ded03d9378e6f18ef783022c6a777c8031dde15a40e085650bfa1d2c4658e890c3a0bd42f28ef31dea18fc1a786449deb17f43a588cb0bee148474482911c013bce30c85950a6e060c7004ef1893638025a0c2bd16813bbe0e08eef0c891bae2f286ea9ddf15942f281c10eca0d04375c49b0dd63342776c3e70de13bae5aa83d68dd715a40c0825b0bfa1d2c465861d0c320bd42ca8b1b0a6e1bac113498d8bfa26343a44ee987ce1d12773c11d024e030a772c2bd02ee0a62771c08d0af5385e15e8e1699c3362c6704ee186823b7e1a180349dbb096c1af498d8f821f444c687de9db71d5c22d807309093b661a38e6100193b5e0c28cd111693afe1ff84989b371ecc3c68ac08ecb124c22d8123189d1bae28181fe87af13fc6cd858d177e14da1c8c2790b110b5e38b88cb0e560f5a137c3e71d7d037e274849f0c3a1d7c38c83910eb21b3c37b838f110a301c222844b0b4617cc21a82d705aa037c0a1826e8d031a043b2861c8bcf09a436a84390876217442d84bf135915de247840887af282c2f389790b2e30641fb82f501d60834175897303b61bac2bb83d70af1162624585889dab37543fe4ed38fc61f1c5c087d48b93132c0938123120612622e3c83d0b8e172440e498d88662632768c3451d9f16e40064dbb9b763b2e76584929d9b2edc3cf4ecb989e116a171c50b07d20b8a3eec50d0fba16326d5c0211b553b1e1618ec701813b2616180c51d8f072c14c4ec589d2110a761ce3308b52b562198ad495e72114310825b06c12b5656a8af2888f17cc2234625895e1892760c82b0c5537de15e831f108a05fc12d8861052209cc0d5824b048a0d84310822694df0c7c148829904e60c7c31585af105616c4537806b1947357c7194a6f81a229bc6514bdf857a0c7c2558845096205fc6fb4a6994d22f7a75fc6f119ed050606c827902813aee6648cd09d6f334422a41c1838215922bdc2ad0af53ad6159878082bb07dc0ae40f581ea03dc149426f92e62c2c13786509d5709dc1784e91848e0bb2690cc7f08ed110e38b86bb08861b5261fc00700f5218615e817f03a10fc64d98a44828f051c1f846c18e2e1b5436085188d530ec424d8cd104022a6c3b6876b0ee21c044da88cb0e1e2b84233861d09c217440838bda886f21742a1426d87622aea117c209045d05060348d2082230e3c2748e5f093e301c2d1814110c21d7c3ac87190dee26d4367811082830e3c274876d0ed61c6437b89b50da2044644284450d5210d40a08143187e18bc20c826d022210da743c44b088a017c4be48618982130c52a822f12e6218431947a98f520bec3dd42098b460822741c02502fe09c46e24e7b81de39d6417845a937b186462d8e76886f17cc21b86a90282050c61f862f0ba20b7416a867301c226f26f1ccd10a8e12441f08de29a172cf44b94c5382be314a0f6c00b0a16342a0bac17503da089a64fc50b07d21bc262fc27918be327c01a4ca384e2328c0134e6b81b209e462f88d905e613340fa80348b73143413b85b897e32fc451b83e119d9398613c8c5e9cbf16841c88e539032260267bccd119ed2b8e11a87b6846f2d3c315422f94aa2b8a116c2ed05d6034472941b1845e18cc116823703611c1e28587069cb70fec28a4e5383de009a5c7c8cb0e2e16845c78c7c9c7b174453a44a78606129a60bc4a3182d315610a8c5487230e442d085149c631c5c4658c3c9c5705ac60c4e298e56232c5058c8110e5387e62d87aa9c3b1fc44c387f883830704402497580de116a369ce1d1c3d07062f286d312ea16a427f8537038238a40bc8181196a21141f08d829c53179436989750b5213fc29b81c11b860c7c70fc185108a23d270ec2210b5213fc0be8b4f07c232d24bac97510013866153895d1571380e6fe88229bf3226472649759cea070636981c1036e12c406885a9100224e44ba8e968da71b4c4024df389fe0fa46ab8c251bdb12640798b548da71b4c4004b41830613fc5a08536967f14ac59f4daf8a5616ac5aa831b12bb01c414c477985621e5a369c6d30ef217942b48e751006060c58d84ff0a6e17f42d585950e961d2446588a10c32126c72684b912ba388a369cdaf0ef237b464584ff0bfa0cc43d588030e96232c47682fb18b616543694ded8ef21ef26f1c80d08b5))) (q (q (ReplayFast.packedGroup 6 0x1c145a385c98c961722451c53114760e020e4c7f11a921c1455081c91146378c6f9895718a535260e487051542037c6a488a29adf0d5c0ec4d498c2a11f400a8e5f17072fb40c1898383b2075412c81aa9147200c06f8bab11461f343f0c7e10f79228e3828aa101be13fc6f185f910f6053c13d804d009623645c147e1893e20143d58dfd11451c1640187db0fc2037c55087050f9a0b045d587bd1a921fc221dc43b13052fb60be8bec9a9310cc6b08d0104d22bd427f87f88fc3037c38282c117562012382c8030fb62a8438287e109fe037c40287cd1a0310cc24f84bd185239323f0cc8b0fc234043dc47e19a921f843eb4d499ade1f246bd8d489adf1f3421988051bfa208c3b588cb15ee3b544ff470581be192c3824d498fee12f456b89329a031ed46c087c30f7612f457a47e19a921e8c3f08f0b1145337e0be887a995f374c610ce51177e1642513c15f144d2d3e2fc814f0a65278e249849907fe0fac48a89e29543200c55082c1059a3082550caa10393192c0e44aa195422d1e16082cb1b212a863f88aa110052b5640587df1ace2b52550cb4715422d3c6104c9784c60aac3a74c218f7a1f3424f8c8b0f561e0470082fb0556017435c4b4f81be24925a3caa1022237cc54a82bb193a07b400682750bf230841ff84b7063632ba56cc04501de01ea42cc6bf0f391c8612f85f310b20a4a0e4c61101bf072406f872110d612ac303845709261154077807f105639ca390cad90e4226ac06f4ad983921c8406f86470c8620c44a68ad918ea10842488c5d15c735bc4ca891580123bcc24c478b895e21145a782230c4d1c8606f81c91c4a1c82312c05b0c4a2d3a390c0df03921e2c3908df31e1e1834303847d002a2114257894d0df6096c1118af303a220de1b48d03023a23da390c1c90f161c846f98f0f093611f411cc239106d1e2e3908c8b0fe21f343f384e90f1520de11a87b88f171f6c6b08d5d1a0108e611c8ae28e3717d4222423989d208d464b87b30f1632143bb838f047217cc38d472181be07242b380b7858a2534326890917be37dc422892d016e3322354c94d0c9a0b044a7831f1212211441b85ed844633242f6829081bf037c3f845ed808e01ea06fc80301be1aa42f687208d030bec34089148e4321c43d581c90f7a1f6c3fc864b0e4117b60e485ed0d5217945a384ff0bf2192c321876506820d0c2568dbc8e43190c31f832b0b862c94390891c919f150436488ce968f07242f686a910e23c545a346a9839217b42b180df1b2117b60e485ed1e1a1aa23e2c07f08a91aa62f686a901be1f9c3d581c90fb6192c62b86430c7e1e0419585c314ee1b2448046a99006037c3de85ed100a1eac6b086a905f62a6c249876b018e337a354c7db100a358435445ed8bda21c43e245ed8ace04442f681c9154237ce2498491186a3792088cdad100604443f34dab849606aa3eec0311c8917b60e480df05762a84787860d0c0e1f742f64c218a1a29ac23b8c21084a39223eecc9d03da14340068f0f08fa1f741f38c3507fe02540138bb9006a03fc12c83688fbb3c3c23e8a6b093211dc0798a2f18420ca468183628bdb3c3c23e8015193a07b42fc85ed001a32d402589028bdb05640a787dd02aa164421081d1048617b264ec4070b812a8664e880481bf072406f8aa10bca36ac78b81c90582037c6688aa1039206142548efd1b57072406f8aa10bca36ac7868e110ac637ca789c503152538462f28b55180d2a8606f81c90ace0b145508e111e263c5e22a87650c0e190a789c0df0ace2a840e482c5095233440bf8efd94020c6c2278298954307242b380df15423c3450b87e70ff2200c4028dfd1e261f6a550c1c9058a2a84708c82f194201fc24883950b82114c6644aa183923c341628dab1dfa38444bac97504ea01bc5508cd09dfb1c1c72a83c69c9f393c3f64df39ac2282206fcdf301be3bf45a381c91e1e181c7814b478392192c0e485630c7e170c5a34efd9be63c540e44df39be6072406f85631cbf20146d0cdfd0ff21e5c6d08e70968f1ef43fc84f1168d37ce06f85e518a713fc6f98d3692cf259c4024c0789fe14dc6ab817d13b200324b3c7bd0fb6362c457c3311245037e40187c510e2037c3f3487183923c3c30385c98c863c0c31f85c918f221c2152ce370e69044660387cc81bf07242b382c5035a1ef43e28f0f08fa13a413e88050f9a3a243c0838f12ce0cc41348e5f0222037c2d1863505ea0bfc3b68771115e25cc37b86c70e1e2c2c22584e10332027415247c590061ef43f381c918a6201478b8dad142e192c31f85c30f8a3bf43ed47c58f963c4c3e24b478f2e33845a34f1798a607244028f158c96190c31f83410686177401a4c9d8fce18b43ed87cd15f235843a64c538fce1f6c64e87cc911f12f44478932915f0e3c457825f0e7a1c54379888518a61122457c38f05260a44028815f115d248e1d889229e1f3c3c2394f13923638a43904f0d90fa3c3459c4c0f981e246a40cc38f198a206454f4f118012025a787c46f1e1b30d45354f0b8fc217143ec4f099ada1fb2783c4ab14493c0e31f8f030c8518962d986249e0b0aa43d64f038a3a31d2535c49114d61262780c181044d07260e488009dff0d0c3224efd84d2321e24f8c869df716d40bd85369df321143108ef5830a14da779c42107d5) (ReplayFast.packedGroup 6 0xdfe74882f086fb0dfc1be8ade97e3003457ac09108e9165e30e861b1daa165c6be4adf9bca1262482c4b912090ede13b83b690db11bc2398c3510d92b5e1638924958f0b3c4924a138ac60b145c149e789323224249411182221fc24dbc7c90fa61f2c4db89908e471f8c3f2872313212786315840919d1272e20e8498935f0f74674486d96661262431c46f186a12423c6c22510d91ae620283a48c6f13fc4e58d87092d17ee1b4833d17710ed61da87da8beb1ae430e453d8bea25c21dac5fb079614f4541830905820ed4325833f1756218c1b081c71a0d0ed61da853d0f9a0b042fd83cb04e20c24149805104fa0b4c31b849f133e1bdc3af87e70c3216846b0875f093e187430c888d19a918de29e80b7100514f61da85fb079614f431b87110f9a36b4325833f0c8612e450b89af0f4e1e343fa49af8c960cfc32085c3142e30323c6c261190d1c4619f864b061e286c2578cfb0c4518de1da853d142e18dc6d687cd1006321c4f0849f0c321d7c3ac8719114221743d887ed0502145a31bc5fb0796193450d894d108a087c29e88050c9a286c38882cb0c460cac16686370eda1c0438247118c9a286c24d830f06c20da4195812f097a1c4431b453d876a17ec1e58cad135e0ed465687cd100620143f8849f19361f9a1dac53d058217ec1e5827106120a4c541818514660ed43258e27067e279c05a8ac6876b14f416085fb079609c41848293150606145198a13076a1e343e443b59c4a17ec1e5853d150605f40c282c104e20c241498a13050603641da805113c3127c4cf86f31142201442ec4bd1d2d0ed63fa87d11016359c3fe800d08660ed456b836b10ba2782509c30904e230cc1168027101a0cf419d80fd006a248e1f384968a7b1f343f8853d1246192c2fd83cb067e190c25c84330ff213c43d582611aba284a491c7f112461f323c6c7cb0fa612f43c689e09247389429e892295af30e451c4923900a37f425e86311246127c56b4923897a10cc3d787fd04c22bd229ec5fb079614f4325833f098a2b7c37ec10b006914f63e687f1100a17ec1e58923065614f45f88d871d0114f627f8d7b12460cac2fd83cb186633b4116825f04f214f42ca86fd001914f625e849f190e293c29e89c6924710cc4914d8781a22d526bdce2510051bf61f486fd1532162a31bc4bd1bfa18da6b5cc55031208845d1486d8b8232744364d4987d2272c6ab8e511b3e31ea68ec4d11db1341601180210b79340627f827102fa057263bc313004e03441414c3389fe16ac1f08e511816272c6cf83d9093203646194c2f8ac60b145f54bfd84e20c4c5f78293030a01c40134bbd8a6e01fc2994b81846207ea56fc4d1068e190a554c4a102661382516c34712cd26be1738da512ce1f5e01a84c58fae09e406c84c492cf035c740895f805e134476c881f87d209523ebc5df03ea2ef4285874d87d2164a173c4cf02160f9c2ee882709320aec64e82e70b1d1c8615d8c9c8e071f4c4c9880b1552127c1308b5a8d53023440f43cb879620021ebc49f1156232c5fe8ba887971fc41e586a90f56259c27884e91b0e016c26784d10c9635ac1eb8ee10ffa31dc01a43d780b6133c26882c11756192c6a484b90fce28b42f2849f0ff21e5c6ae819717021bfc38188cb0e4a18642a285950b860f5c32046a98fe21eac3de87db0d5220143e6843304d22b2c49946a9816e016c25c87210f7902de71280b70d511c8616087cd0fb6192c3908a2d19c21e5c6ae8c2e8e43200c24f874d0fcd1a9645588cb0daa26bc390466795be2a6a1e5c8011a0a34746c386670fae1f243dc85ef0972257c3fa86a513aa1d7c37b870117520f2c23046679b0e1ef43ed8d7b09d209f411a87cd09ce12e433385631006340440246678fd635f476982fb0ccd36765df858c9af7133c2688d7a9b0f38946568a169a9335243ec4d7b8c9613c401a83410c82177c3fc4d6b9b0e352669880349a3b1fc468287db0f7a1f3425c8d1c9a630d0463b4d2b892e26545e24d1d84c636c221cc009001609ea1d9c4390766284a682c05b100119be2e6866e99fb18b46ce46258c4a3bba082c4ab0209188e3118a46998f0c746634ccd858634aa550c6d31541228e28088a298bf38b422a492181b2317a1dac3b512412bce3698af2850709c41414a4384ee290a082c105125d188e3118cfc998f00846634b4584e22d12312cef90c49218e19d8862997f38643c44cbd804a347263ac4531ce5314e0058d30832b13c40ca4bf5801632f25f0c4cb197d1d3e131874e977b177c768486184b621825a5c2631c75227e44f8c2495c704ac7054ab384e635aa550c225169528ee2038ccc944b140c55949a586a62ef24a8c5031df524be25584549257108c6d943ef84e634121b7c3ef06dd20de2298bf481e30b8407841198232398a369c22517c100e601c8232839313fc2d486d30a65016e0e4864d00b51c166c587db0f0235844d24647880216ea02dc1c900b628921a5c6c7053d016e0e480df095e12c4422834b00b606dc110892f0a7214044ab434b83920d2c06f87051256191c6c847058392037c38289a10d5120c64028da10fe11c1624d834b0392037c11c8647908a253410f8223095e1bec1658af3106e074a1a5c1c9195a072406f86470c22190c4188c7512a225341a5842118ba2b8c31441c98392)) (q (ReplayFast.packedGroup 6 0x1f9c30c8759039a228431a838f0e4d21d630c875f0dee0e3c22243178bb221d20a5cc6d029507ae13b84af108a33a40f582f08297052c18b8a86948b0eec1c04317948a17e418b800c932f3afc4cb4a878296293e19e8a8690f32fc447b88790aa924861bf8920849f093c2f54a0381fe124a432c4910926035c5f8837b0019052e02d86231cc2052c4328031077e11bc23b847d012d219602d8d7100b6188c0a58e61186621945018c7b1a0e33ec2494a039cc2016c6518721092230942bf8ece90cb188c730855d1ab233ec68b8493181a31aa0a5c05b0c4639846198a4f10ca052c6368c3300b6003463d8821877620820a5c033057615742128c910c6e14cc298814b080607ec5014c918bb216e457783bb001930ce595805a90cb30cc13b886500b530ce648805b0c46398452782bb0c6e294c6d6849b191200d45268d490ac2200c3f38c330c3135266d68c6b074e20143e588030fce282c3af8719031a35240e68c19071e3af26a4c2cb034209640e94a538aba14cc2988c6b06ea100c654800d19da294a648ca4f00b6188c0ce8c0d0e423242606c62319462d540688bc90b061262311c62314f319344694a4f80b6303453c8a4f092128363ec87fd1daa2832695c8030fce36b417a83090b2e30ce0e68c01871e1f32527c03308422d1c1ed841d0ac233b4600855a8f97293c3e54a7990a6016c248849301ae30cc01a8a791d19293e3ec8a4f0ff929e64208d15191e0dec1858c6b18c60bac2ae8a790b6e3a6a619c49301ae214c02d8c25186534563268a1a9a0f0aec0068d1707020ffc25b8bc919ba07ea67dc5f904ee345c6f24ca3833a32465b5803498d7155c2a9824d0bd5318e2b081a10aad30e668a8b7298670f046358b72981b016c4298b2a834715540d181531d49301e2ad8b7302a63a8a5f8c5571332154a5a3c421083a154a212c555084a155a579c271062632442de4a4187ba10224b3c37f1746329a4a7c00d121709e448549258faa1f8c73487909207290431a48a380162bf2420c85303e2079c647800c8ee727ec3b947e1859637ba2c8c4ff03de2d542c84771802a07621fcc239108214c21dac8a1098d0c361308c62847314d41118530833b067406b8e611d0200320cec02f0062207a088c2cf1491016e1da806b09962d7c02d40b78062215c1a389670dd501ae03583b5061a016c266819d022219344a680b7129e2b4c55a83f909362114369821f06d20b2c11c43f98c520c843238d2a833b0c3403583b500b6133426484b91c4a20145048e4d059629242b1876d08fa1af400a8a130f9a0fe40af81d5033a260a1fcc7e1193501ae6568903076a0c3402d84cd099212e43e68035168e2fc454a8925114617e403584e70e6a0144401849f15e61fc430e86190f7a0bfc17e8805093e3934333876d0ee21bdc4da870f08960fe44b98b0b0332287c2a148a38bee09d4451800c80d7096454a84b915220034401849f15e6187430c82f50b2a0a4c148806b02fe2ad4013835f07c2093c659492597e2240c65683b5061a016c264847d124a17dc4518bd297e332b4186805b09721eac3e68803093e2bcc4ea87bc95e736343ac4925952217e41e1850d17e1240e27f85f9061a240c6c882c1152a09d449285e5180e2d54295831d053203f46514925876a0c3402d84ff0bf2240c6c8892504ea2a5416084c90c2a11a400683e90e0e302c1cb852f06360a6441b8e32924b0b0449285e51b5e301a481ccad04be13fc186805b09720ed41658a490ac611f400a8a13131609640eb81d9048a09340af858d0b2a200c48189b78f7a247e17d87aa9207186c3af87590d7a228472687d30f0e1ec402e828a91470fa46a487210746008c01085c0908f09342c9446b9d1618621bec35506fd0c36186846b06fa12e4504472388fa11ba1bec37d076a37cc15d846b061a04446ac86370e46140400680d91cc2126419d83ff03f633b45d147239ab217e413881870a6617944234637880e16f2235c37d076a1f3423584b909921334481446b88d60df41db8c388bf70cec4c5446b876a0df46ac8c33123209e423584cd09922a1c1da837d1ab230cc48c827908d613342648ced006a07d400682ef07d2122c31b446b876a2bcc6f9437d876a1934569830d0c460cf47128cad07e2025c19d837d074e36fc23b437d861a188c1958cad136e0c34311832b129a16547128cad100a37f4391891f0fe10c361da85fb061a0c245198ab30222303461c430d876a17ec165837d0992133460681111492158c6ac847d08d611a400a89830302228c006827901b200d41bf804f061a020264dc7af04c2326a451c98b0676262c4518259072e075c6768027048a03441774c9b8f5e26ec3c24c0d876a133426484b90bf61f34481c3b7006a0cec0fa8e6b001a142c1f4883b0b2616542e18803093e271c402437d876a17ec6068111076a0b2c6f985fb11a229242b18d5908fa00541be833b06a206ac0eb437d876a356415d8e611912025c481847709320034068837d06ea12dc2038530991300c401780d704aa07ec1ff8b78981b0ed42fd83b7181a30e61da8c7b1be61c8461c800d1cd6036419e833b11b200d261cc37d1aad30361da83b70bf6246413c8df318662bce25b80d11abe12622fdc2cb0c9a25341878a1b15a62114579825b0bf5188e32686231435) (ReplayFast.packedGroup 6 0x25fe4af84851a35257e09c89ea92ab134426783c909fa08e429a8bf11dae061c6678877122b0684691490b8c92286a40fc81f067e133c26881a301e30f24268845b08aa121405c80b500d2333c00685070b0e17e411f849701e20d7a40fc33f19a212a42458b7903ce333a407c84b076e131413c880f001a333c40f460f899e134430748f98a0e06f412a48d7895212ac60285b700fe2fc231ec2710c7a0c4410a82f0919f191409189e7093221d61bd8a8c9093141c2fc41ff83fe36e2413cca1089a3092088c47f0221203e26785dd07ce09bc24c850b1d391f8640784c50fc200d428584cf0bba09ba407c03112bd1f862628d1d001a00d406c88748f370024005827b15211c9e03484588e4711fc5fd8075058e3aec23f82c7101e01fc30a4711905e300c2c946cd980601fa340cb4d125d17264aa845a8793192c1e485c90beb133c47d45c98c960f245ae872100690f263888c570c96212427383c9099e2d7c321863f0b92037c19585c30bba10844608bab104e126464582a70596126c06388cf0bea1fd43cd86cd0f0917d664585f50f721a043d345f599161e5c366878087930f2442487110e42315c3258035068234c43f086430c82336c4d984b90996090c48587271006179447c8051177601bc09e8c8b06ce0d94153860d05ea115424d85f50f550f26390864b0792133c5af8914879321243908c570c9600d41a087e10c8612e426583c9001a140c2b38726879321243258c570e4200d41a0864309960f24320824309721f8439147118c961c4443548498e42192c2fc8849000e09dc46b8035099e245631f84211905235e32588490bf209cc62b834112fe190a424c5f90e42192c424804d11ae27242678b570c7e12a448a49c98c961c8442485f9009a235c4ec800918ae00d44f3897f8972132c3f08b9691f323e42f2894f8b6e01fa47cc45b08b22ee447c48d79a6200d443ac4cf11ad21263908849099e00341f18b5f190521263908c57109200d43f0c2cb0c960d043f082590c860d9c07b8ab490931c8462b864b006a0d0400686430c8212e42658243078e1c8e391872791822e5a391c56715da1794244845b08aa2eec3068d1e8d9b0ec40cb82af01121b344bf47218c9613445ec46378bb62f72311c5d91dd1183e1e08bf08b0f2d1c1bd8bf08847016c424807e87a30ef439189f084571ecc6c087b70f760e3c11543cf8b2a14c46d6437d8bb6164a18bc499092203cc72a424f8296093c2688b5e849f052c02d864b067e2d7c6778dc88493002c01a83c10bc62ac20d1c50904ee00d46d285e3034507361a28ca4837b17841dd85528297016c0a581bd0a0e142428281cd01ae04ac0f541cd80b606f427e85050a1217dc0a582490ac2093c2648b2b01b200d46b5833b06fe2a0c31182f51b5a0734401424f80b609242b081bd09fa141428485070bee052c54b800d01b20f3c6b58b8109362a0c1958727129a0c3c5328ba28493016c0de85050a12141c2fb814b049e1324124800d08d2342406c860f06fa1852127c05b037a141428485070bee052c26b8a97001a108c21380d9079e15645c081a50596234c5d3834d057629da124c24911ee093c2ac4249849200d42ac800d048a242a124c67b0492253a0f5c02f001a09e45c041bd829607ac09580d7062e3a0402d8623037a15742fc82790e4200320dec14b03d604ac06b83171d02209408f8129099a016c1e8891904f200341f482f7037a0dd429a853115fa2d5436982cb17920d7c2c08a5e837b188c2ab8bf507020b2c1cb8a4919da12dc241835f01fa06f405d43d1829607ac266831700b604ac311803109720f441d383c106f60bdc15d8c9d0b16170c31b43d1829607ac09580d7062e3a0402d86230972154c2e18875001a09e448583d10b0e0bd417b849b10061e34402487587d230341c0478d939218c231bc8050c621db43808c90862f052c0f584cd00b60c5c018800b0782291a18bc05b029607ac0958623023e00bc18b85610aba34ac5b38ddf042607ea18bc14b03d6133402d802f0256035c5c08ca904f2188c0188c6b06f60bdc3e6849b057618dc5298dad10061f9c6c5887483d707ac656814b00b630042ae878d180e0c5c01a4c0780b6052c0f58cad180215743c68035195a15743c68561074130066518bf118da135a0f5c14b00b630043118d150676122c01a867b03d6108c6db8ca29803016c6b8805b149a301c2ae85b700fe36b42b0814b100633ec654800d01b2341c264803506fe0bd40e6c597039a30043f34d0789ae2a5c1d04cfb8012208401a8cfb1a2e135a67dc33b19ba0e0424783dd16f1301e02d8d7100b6052c6518879006a301c4858c329947108c213855299231f6c6c5846090931014424472187d20bdc390858b00fe152c3834c6d877a2a923c6cb6b0bb607d42c9848f07d21e344b34c3389ae345c5f84c0d9bf60bda5c0cb8105e508fe121823f0aa9301e12282490aa929de0fd8ba28ef71e943ea8a770ef52a1e06b89e6948f09dc0058007005e0cf42f58c068e8b00341f48744932f03644cb88528e071ec43ff87ed09d61c0a0a5c05b150e00cc0a585070a12141400680d910a612641ff8a47057612dc0fd80ff1745291e543814b00b61424283800d01b2126442983ff0a0a00cc6748ba314ca291a18bc3e7062d1c9e6d688051006))))) (q (q (q (ReplayFast.packedGroup 6 0x1154028848500e6242c2db88010bfa1d2c35d87ab04c20ab41448d3902be0bd42b9857705d9058657183c901e2285c0b08383037a068e6d681a3100106f60b08d3b01a226c46048383079203c42fc8ca719ce16544008a17034717f43a587170a2a1f9a0b0c4d1099e00d41e484cb01e2133c1e381050bf20fc465341058702123c1ee8b7903ce3b6c01340f181e204140b084cb034607f451f85051052124c3b28123134e21e20d1c10501e2132c51f824902c3175c28284cb039a09bc42b8034820b041427e80f1099605842f085e3034606f466884ab03fe233c11c8a6b089a11ca0ffc0f1020a05842f085e30346132c0de84ab0792334424d84fd134e152c5f0848d13c6061429b85951aa506f627e85f90922124c71f89af009a3b2c68b8e6c834713f42fc84cb1ab209e41388d17001a11dc1cc825507ba00d40498a3b06e6157c18c4161820a13f42fc80f1099628c40b081a3095a255446b855f068634242a941a3946213f42fc84cb0922124c4bf87650246013401a89a71365035606a89e6820b041425583c91785041608281a301e2132c2488493105e3b2c5f28121165622ec23983bd001a11ec77980250bf209cc1b94105834603c408284cb14621cfc1c881bd19421d94753849b03fe33421c8c4cb0e7e235c01a41a381e2041426583c9039a23e40b085e1132e2cac0d18cd1095220041c8834701ae08c40ab8ced16f2097c68b821308ee155c041811b031e0d7c1538b868723178416f88771871068e249886501ae068a0b0c4cb142104161e4860f01e2132c2488493105e04140b0854b1cda36ea0b0c4cb103d04162658493039a035c01a85e1142103c60788105072207f40788161072228fc44f85d70a0a20a43b283c1134e154a1c8c0f11096175c28284cf09a21d042e48a8507822dcc4d3804708b504160788161020a28fc124c89f194228fc3b281fd8bae28fc2828cd11dda235c76f4105899e134412480f10a0a175c3a08ccf02c20f241c883c1020a00241f481fd0e890e4675c8bf0820b0f041ba8391125d03c6082880f09fa17e44e580f102c2235c4678491093212b4668804d13e608e401883991b82204c3948556919f13f45a38a150a6234141fc473f8062233a0ffc6450c7e0f242db88d706860d341a7835105be00d44ba81ff190600342848b4683ff001c39f81fe92eb25d45a385f71c8638824bacc8312ea38824f0c93f1c01204e59588130019272e07881610792203c27e855f0bf2269c4f084ad12aa178466885f91396165429b8ed702f6278c026827a939720042558a0692ab0f2446b864512aa1ca401a89f3139634924f0c80f134e13f42fc80f102c20f242488493009a1d9432289af081200324d7c00b029e3bcc2008536934f14a403f497f892200cc0178a151d952556018812313ce1264005850706f62e52407c3c90c1e203a46bc3411949203e0788491105e0f541e48161020a203c2e1881f8eca1912407cdad1bb21d2c39587f90aea13ac3f3410593d603c61e481050b9203c4307c49b1ab5172626784d1049213f44aa83990c1d03c608283c9099e134412481610b92141c1e08ccf0bc600345eb85591b5a23dc0d080f118ea115c2428db5056d172608284d1099e05843078bf10b0e0dd476141058792041424d84ab02c2381c27e855f099e134412485f90b92003413a88011c1a2b0a2e4ce070732200470388030bfa1d2c46586191c02165476b8536820b133c2688035099e134412481610792041428384fd0d9a317c609800c820b178c26784d1049205841e481050bf210241e085c916e504160b081050792133c2b585b71c1201fc1e0837b1d85041626784d1049205841e481050bf20e44704856b081200342e4c047009a1722204c009073222d413d439192560dd41bd8e3313350586407816085bf141c4108034830f0d141c8800c82c3207c0b081cd030e13f46ac855f0bf209e416f8cd1095228442f0800d063317e41388d59073200d41a380d7039e2de410c853685bf17e413c81cd09260c646c9418782c2207c0c3807f105e269c2db4187903e0f242b58161030e28442f0899713ce035c124800c830f05840e683c90012002c283882104aa00d41ee834701ae2e042a3827119da096c4bf4161999e0b7c27e85f904e209e41e4881f0abe1344267824908360d1400688d70732116c22a8051090a02e403980b5081211840c3853702c22002230c30b04ae0d7a0b0c4b902c2123c1ee886f16f105861388ac30f12097c3a586bb0e921da44768381074e1f6c40187ab050e1e5c230828902c20c0421d89f6881306dc31589af13c10b7e267881f079215ac16f8dc10d9a382466742df89a2133c01a83c909a2133c124834511ae0b7c00680d90b92304422a42df87920d1446b881f0ad6178c20d85071c120dec24b80d117ae16dc2048ced04b20b7c01348d799a212a42458cfe903f207c52388d711f1291e27e83991ab23a642fc48f9839a328441788f891af207c26784d11362068c6e08bf10a0e13f446b8e9e837b141c0de4a3b89fa356429882390bf228ec6478e9893d7192478349b3968e142418c481f903e073450885e1067e26cc6c988249367207c50885e1039a26cc4e4cd93092526ce19f881f079228442f08997039a3344254830b006a035c5bc89e7093208c4109837b17ea) (q (ReplayFast.packedGroup 6 0x7c615682b30ee907a6517835e83c310741bd89e683bf05f45f341c9936e200a078c3a7157502de3fe84eb0fd5025659585f8801f003c1e48800811b061458d400f811a003c07881df012a078406f81c91e1e2a5423d80b703e200c40a78cd1089a06ac0fe85c303d217f43a88725002a1f9c274886113121e5a0fec343146107c6007808d01e23c3c01a8c791052236408584ad089e27cc1a6834f0525072604a83c9001e02340f080f101be072405b856d03e213fc0fe83831dae14d20fec5110bfa1d44373874b11961f6c3de8d5d009229541e684d9085a187430c82fd179907c62fe87510dce1d243b487250e961f6c3de8d5d0fce23fc27482690bce065c0cc86d5075e12ec21d8bac83d313fc11c41c98792003c046809503c203c406f8803095607246128ca11169078604a800f011a33dc188802504e20cfc116409583be003c0f081e903e207f42ee80350bfa1d2c46580951005053e61284930786048444e4095801e1774078808d1e1e11ec06f814f09fe270404a414f904e3bc41d440958a6214cc2fc89110732053c04a800c83fb07c407881e1011a3c3c23d801503d2037c0ef800f146218fc1a18351069e00d441488d9093612b422687471dd6001c0d581d70dc907c60f081e901e202340f880b71006170c06f87bd0bfa1d4437387490ed21c943a588cb0fb61eac7008d5d123624045708c5b09ce1f9c26c893683e307840f8808d03be3bfc01a41f1811a003c078882907ce0c5c25483c5086227f20f4c08d13d50786046800f19ee078419f830b146e1f820f0c4ab0b623a4a0efc08d001e07762ef81bd86821912046c3c9011a20020b0c6490965023626884cf006a12e426583c9016e003c26281bd1006177c04685fd0e96232c0b088b509363344244861903d216542c7408d89a2133c046803481731d7416d408d8972132c05b800f017206f440185fd0e96232c0b08ef1011905861c180490fb5023600780f10996133c1e38707079202e42fe81bd10061ef43a588cb0bbe134470f85951c6a023205cc4d1099e1f5a05bc0f10fe1023660a800c809317f43a487690ea21c9437383b1135a06bc4b683cd110e00fc04685ef082230c2007c3c91002003c07880490936334425484ab0172058405b8f0f01be113470281851e2608e428081db9bd600320b0c0490956126c05b8e128233096c53940b78792012425580b909523344256849b001e03c419f8a311cc202dc40189311ab20034280839914fe08e401a85690bfa06043a5865f0ae502e605c8049095212ac08c80f1001e037c668849b100625942ca8dad030a37ac08b853282330f2402484ab09523344078833f061602e45798271197a0bac22982151b8a15a42fe85390e961d4450b8725124a058440140b981e2012466884ab0936200c3d582ad0c021d4c38787490d861d2c1308201017215ec14f87f9119618743f887db15ee066c046845f17b502e615686010ea21d4c38787250e96232c3fc861d0c320c0c3f887db0b3a24741c585c6809303c40078491186a124c0ed80b9001e124c063849101e20f244f581e103e231d44178a1507fa102c22b8d43090a012418d8e2316a20afc00b8119017501263de80490ff2200c3ed831913c2128c25f81dd03be129441f41f181e2003c24884930172078476586eb103d078619f885301a2035c214800d04ee00d41ed8e84820b06dc013862b044214ca05cc0f1001e124461a849303b6003c2488033142a00bc765800f092200cc50a83c9116a0d0424980f1132e03444208105022e116c22a83f9000a15a405c80b504b211841af8c8f10d200345128eae820b003c2488033142a0f2445a89eb0bfa200c3a588cb0926265c1a0802f08b6115400280b9016a1184647800d020a0bd46cb41db9cae218a0d1c0750531061e62285fc82c30b5c3f787d91cd21e52082c277006a07c46d282ea801f0f2426580f1099e0f1c0b0800f0936334425484ab09122bb4082880310022784789831b030a055e4df800c820b003c2458cd1099e04146d28156820b03c426584cf078e0584007848915da13440c38034809309a43f887db0ff2200c18c89ad09e217f40ee81e101160ecc4768e2e801f132c1e48161020a07f463a8457090a34ec063839b073203c42f283830346200426884cf0972095402680cf009200d42fc802709ce149c291834110fe095c0ed8227001e19042e187f10fb63574443882c801f0d0431c825106b20d540c780bb001e1fc43ed8d5d0dd2150a0edc7bd03b6322c137863a8633200c3d585fd163e2d2a137c91f10050956553800d1a0a140c5a741fd820a058422d8e33099e07f4005850307d617e420089da83fb058422d84cb079211542428069020a003428084090bf1068e4d58160820b0584267810513620e641cd8d3b18120344013800d02f636942818a42820b05846678d5909960f2407884cf078e0d1422d8455090a01a40068117020905861e4860f02c2134407883c903fa0e0c69d8255142e068a12ac995178a396c55341fd82c20f2426588b503fa36b440082498bfa1ef43a588cb1c3e200a0fec161037b192443541618792183c1e480f115c605842fb8ccf037a0e0c1bc850f03e20bac17a81fd10061fec2fe81ff9afe1d2a0fec161037a300c44b41bd82c2333c2fb83c915c6106c26588b508b6) (ReplayFast.packedGroup 6 0x344c3d58833158507f609f810b029e09bc04581070a3a18fc518835106a60d3c1958031037a10741df88710f7a0d34641849914d6001c62781ab0176005c45287ab0bfa1d2c5928802829f09bc0458107027e1474518810b001e053c1f3882905763274659413f820e09bc1a381fd001e042c083808b04de0cfc5188e61166a108408b84910932293424d80d10f5612dc1f6840314fe04fc3e685fd0e96232c3f888030ff213c430e82610daa129c180897c83fb042c083800f05ce053e1a0810b9982042c045826f04ae0d12085c1070c9217d2083c26f0116041c0de803503fa28b40858319029e0d321c8c3830895053e516800f012622740a786cb07850c66045810703fa09bc0de8035145a042c18c834d801e121c7874319945a003c049889d029e0f0c113c2bb193a07b20feccc1020d042e13781bd075e041e137808b037a00d418c8a310bd2022c137800f037a00d40fe834d09fa042c137808b037a00d418c8227020e0ef469b87ab0f7a252c401434d84de022c0de80350632089c1a0c1071b5a200c3fc88190fcd0c66093812303c22272113c26f13e907f645d893508dd042e12b826f037a368c007803501ae279c249800b05763222045c26f001e022c1a0810b0f9e0f2c51f85d70a0a18fc19581fd00620f9c53d8eed0b26165462e8961196205642aa80070902330440385c117ee127c1a783530132005c30c8b3f0186375a0fec08b068209bc007810b079606f41d7410b8fb609bc045834107220c642ee81bd0c7e042c1a8834f044e037c19583e7001e200c1a684ff1dda14842c98595177e258465881d317da1e2430081fd0a6a1d2c3a4838311561b0c5d48d9a869b003c045834107220c6413782270bba042c31f834f10060f9c2fe874b11961fc408384330f7a127c30c83c713aa2a8c3d284e70d49089e137808b06820e4418c83e70bba00c400781bd147e141453d85f506563bb42c9859518ba0d3c1a68353177e25846588ee9004e1554691800702b232fc240801701322cfc30080c319161d2c3a488cb0d86200c331884f044e1dd218cc7db001e022c1a08391078a200c13781bd0f9a13fc1d780df06310f161e2800f068217f43a587f10f7a1f9c1e3c4e919c10f1604581bd04de0ebe76f8a3e82a7054c0d243919982022a1a3c5dd14210d0619f825704de022c0ce81bd0df9095e13783c4811720043ed834704de0ebc06f8391001e1f343de843306821fc412b8af90ff213c413483f901162d6c38d8595078e1de21a0c3410fe90ebe3ed800f04de0e443e6833f1cc206f4401849f067e003c1fc830904e2209417580d11262309c0be818503f50d1e1e6810704de003c1c88347081a1f6c57c8d8b0ff21ef4134841b09fa022c15884110f2d022e1348601102e1d2c3a484f709f2232c36187690c3a186452a83af05fa1674045441b8ff236b43f384eb190d10462af89d71686233c682840516d1103624f89e088170ab43d14347879a041c13781bd14221784205830904e20d1c01a440b8fb60fe63fc83f908130ab43d543f9893e10cc300896b0e96232c3d5861904c22c8402f859d0b3e205c33884f70ced0fc64668600879b0e44401408b8ce225cc32c838b01162c8a1e4c5090e690f1e1c181830a710d1e06b834705d90e46007826f072226ac1e283cb04af285c12b893c878b19245be4215842a07ea1e0c18305860a421d9c0d1036d0e460de826f0c92190c47d8ede871719e4328808b08c90c5e0f1857884ff14240cf842483bb0e3c4a041cd871e1f9a0dec00f062e200413781dd001e073413f826f11ae1ef40de8243006600bc4cc85c301be1f3440187f90fe20e44278894b0f56229446e879684ff330413781cd04fe2f5c1a2c6491e0509fe13f87da839b0d14007827f098a0e2c0e687db1462170c1378e610f9a200c57c87f909e20e4408b8a4d0f560ab413086010e961d4446586d50e4a187430c84a7060216744b98a3d16150e463f38e291279073613781cd0fe109fe400826f03ba09fa18cc3d7127909fe1c8827f08ba0c621a0c7fd09e2263213fc3410722131408387f90bfa1d2c46587f1115610cc169880315f22bdc30e899f0c322ddc13f859d19a90ebe25f8b88872309bc46b434184de0d044fa438b84de0d144fa43198f7a17f43fc87f109e2003c670874a85af14142c68cc30c4227ba137cccf05ae09bc007805b0632192c5d943298a0a158431b4319801e016c28285df099e132c125824714ae32342c9426f89961f6c08382d7098a132c007826f0796330425c8229063217f404ec49f0e961d243a988ed11561da4387888d133e1a7c57284df09c2103404e43198fea1f0413485fd08661d2c3a486d50ed213d434f86a915c90b5e00782d7062f016c3258b5c85af200426582d70fb503de1b0836719da0c6c11280f706510b5e137800f045212e408382d70ff23a2440187f109e210cc2fe874b0ea21d243a988ed11561c943b4870f111a267c4488ae5013a138216bc00f099609bc4d58a170bfa1d2c12b864906820c3c116862884df132c3ed88010bfa041c0078bd7099612e43a9870f0e921da43a588ab1006127c12a8ba8820f003c3e6409d820e027404f425799c21ef204ac8e101b2025212aca1f192108b6422848b10cd07860f08498844f1e145b8877683fb1fd43d38b710f71))) (q (q (ReplayFast.packedGroup 6 0x3b415e85270a9a13f45f5454d93ae17dc13882750a9a3704635454d8bee00c45a38ca31905149e51485ed0b7507f6202840103fa149c2fb8a4517a5149e01281fd006616bc13f81fb080203b431082bd0a4d07f62008621057a005418c81fc8a4f0c7c4a48ad905e238ca0eac5610c9a2302076c1d5061203b407b8407080238cc2e3441d857a15846b788c083ab03b415e8293052201bc0bb800d01da212207bc2bd157a0c6c20e40ed857a09cc13a80ed001a075407b8527073210142df82e700ea0a342f0452781ee03b40ea89d70b6d03de07681d504ea09cc00682bd174e03dc4eb8a290bbe16ec173822300ea175c2dd40f7857a0e642028a290b760b9c11180750bc103b613882bd0abe03dc202854d01da28a463a82e681db149c076454d8abe10141cf85b717ee1d54076854d00ea005443040f78ac203dc2efc401080e177a2f1c55f0b6e0af42a7854b03a209645e745df84ea09cc2fb800d0702345c45a40f78abe158413882bd01ee16dc51485bb0c2e0b9c03a801510c2153c04a8bdf116a348424940f78636158413a8273057a03b403b80751056009c00a825b10c206842a7800d07860f9401a80f70c9e0d0c51f8ab506bd03de1b4811d01ed0756076828d04e601dc415807500de0af400685e103aa177a2f0c4050bbf009c2ebc015128507562828637004a10045e783810aa200540ea40ed8a0a03b431b85d7199617722e3c2bd0526385c36985c68bbb0af46648e230b81175e07682bd199214142d4882b159e16bc511894905323b9412b8275001a2efc22d83750e22155c2ec81b9133204dc2e4c10102460d7a076c2bd1992172407685dd02c220ac56785af14460a640808257038e0d7c09183488b93157c15e8cc90bb606842eb8cc90a0a16bc511855b11aa116a076c55f0b920af401a85d90bba20ac56789a5129203b477288e704ea00341f28aac8bbb157c15e8cc90baf32742e385c08b930af4664813710560b9c64e85c7880a116a2dac0cb092d0d96676833d06c90de61bc800b004a101465a458f905e124417b834d174a1014311457b9c662c4c24b445f91421b0c54d845f0d7d15de45686be850b27ec364850e84cb05940008265050a039c56d457392c2164a2acccd11d8508ee318823b0c6915162b080028a87101422a452780ee20aa292c45508ae1014406428384e20c543138629112606dc2da80f3082605f41414523836e14ac4ae45218b3a186228ec289050a039c10886d88a1f0ac40cb8c70882b241c2e784150a8913e62f985ef131218bc32b44e38b5213fc27144f791562c6436a44f589f6139e04f84e089a327942a244cf88aa12241c044cb9a1e1d32262c4590806287225fc7d3093e202a219c27312b2345c21944bb89fa2bbc247ccbb0aad11ce30f85fc88d30e6422d86d30a6d07e64ec8f13149a00341cc81f9161d11961cf840308ad113e0078992886704a42374411882210aa218cce9085b32a4176442989362f8a20ece43004d106e23c8b0d10f91046018812912222ce2021c4591a36010c004887d160611d2206c70707ff26a464f43f988fe1c9a1f7c5610c210f365a383ea8797258442343c783ae075412d818c878b249c72643c38bee0e021d7c06700190d3600784d6868f05fc4c142c9859201c405483408383003c0e0434582ee09cc18f8d5086830c6c76e80268633068412c81d6862f00cc017825903ae23dc1af42e7863634a4013429d89220bdc619426f81222cac68b855a84af09c41498bef00ee088c013422d88f22f8c101c82f1cf105560aa85f7084a15542ed857f03fb0bdc01a41f989fe2d5429b818502fa32d41ff802683c713f42fc4095812a20020dec18f0ab1055e00784c908d231aa04ac0951006055c416800f100a1fe425c88a11c9a3a5c318863514b60c3c2e585cd065619f40de84fd099a132401a85f9045a32a462583bd19ba0ecc17741bd8ed2362c3ed81e308c606bc27c8b5282af0254401800f100a1fe425c81570f56098415684ab11de17fc3a587490d7622847268a9b14b6312c5c981b70dae03740688d3b133634e40288307041a0a220abc4ab063e06f431585010a4a3c4c0ab41bd89560c7c312862b07360e644d88d3b0a5e06dc6f5800d05ee034413981f8812b200440184b9001e1cec0de87e70f9a1fe40078805097217f43a587491142393431a832b03fa02543d541fd8c62172c52d85cd103a13ac130838f0d81078e3b48d8b0fb6118c14e873c837b1f9c3fc800f100a12ac25c81bd0fb61334264803503c617fc15982ad0f0234b43d541e384521fe4275800f100a12ac3a587490e2e1cac4508e4d153618c452d8c4b0676172c2ca8095103a145c54f87ab0d621b7c2cd816506de0c5a0dec4eb0bfa1d2c3a487170e5622847268a9b0c62131c62585cb0b9a165440e8517153e1ac436f836f0af2050c10181e2812b09c404a414f86723b8a09fc1850a65042e2af8b42811713f469b400f81161c8400741078ac22682057c26909d62d6a007c0af0116003c02d81bd04de23ec01a40af8c96022e400810b04de022c083813f0a3a18fc12b87bd01be07f45f083e308de22740a78a3106a20d3c195834d015e0244056800d07de1eac173817903b10b9e4018ac3164a1d2a12bc08b04de07f444e8083027e053c083851d14620cac0de8d331e26) (ReplayFast.packedGroup 6 0x74424c407b80b6158400783cd06d2008c03d841c83a3003c02d821d15b210740058b2b1152158405a8c7b03a2120a20ecbd3084200321b4c00f07ba0f3210ec21d000e09d41b48bb500a210721f7c7851ace0fba20ec0b51b5a200c20e875f089d107605a841d1005113e7448618883b1bdc3f387cd093e27b21b4c0b5001e016c2b089a104ea0da46d682c502960bd41478357100a005440181d70c36063c3af87590d8e1b3c3de8a2b1932031c4e940af9b5a10743ff87c30fda113c40584bf015d10766b08e4d0eda1dac38088cb1b8e365c05b878507df369c4bb87de86d3016c6b4801508390876162805b0ac205fc1b482751ad208743b843698042009403d82e6845717dc08ec2730a9902d605a85bb095e21144a6864d0df6087c08e82c10c9a164c02d88d3001e052c6c8411d86d20d8408e8bb8816b16ec25788450b26016c007814b059a38944a6864d1bea22c437d8595043e0fbc1b480b5199208aa2dfc2690f7916ee2c9805b001e052c32688d312123642115cc8b046a08aa210c2c510210f362108875164e0f322c3c3bd1519108621085eb1de600bc59585868b27164c326886a8b2712ac68a43ef859e0fba2abc24b03511546001877689a7134c2f5803113e1134e269867a8a9b09d468b84328a4f3c24759404f809e00320dec3a70379123e1cc85368867123c2a94427864e00842d488f51136104c12ec27304b90f96161895c8777003c3f6408b877a022a1d0c00b0a06337a1a4cad905250d1632086eb0687109c1a6425d84e209d46a38cb484830d8c1b4824104b90d062b08ac682b3259c1bf81591d310296005850915e1018e5238afc806f0294053803700c50cce212855715e2370445142df84e20bc216bc47f16c10b263aa8c9f19a22f8a123c261137504f66128eb081eb03d409e41f783ee3aaa0fec5d1066618ca0eac11b0201074e2998531030a236a0e5c3a10069071e11181888387328c5f841bf8a0a00cc2ec8c22834306840df8ab30ac2230432583290a0a0254076814b13b217e4006854d07d20bdc20388950bb906fe282831d06361b4c18484011b31068604a80b302420c6c3698309080214146cc41278bde2502090c2bd0242019c093800d04e633c2093c121038606fc1dd837b012a02cc5aa82bd024e176c2a58551006a074c12d8c9d05ed049e15e81bf024214140d0855505220dec1dd800b0a0a025415e82710b261bc455681270bc609646b941a1837e0dec00581a1156e09c455641bf8242019c076809501662d5435c8505057a06fc2ec81cb0ab6067c00683e507860a420dfc0950a0a0af40e385530ab615840d081bf086600d409c834313d1072e11181770b8200342008380838f0484076809501662d5435c857f0a0a0af40e18291078638520e1c50518d1048615e809501660b9c2008b551992327409041bb8aa606ec2ad4121857a048414941279962091c19e8034824309c41d140b38046008418e80711a7a170204ac2bd063e025416b80b30b5e20ac2d8813b00e22ebc14c8ee504e209d400681270c921884080812106be335c091834907d20df2090c259038e07142a681210175049e1b4836304b2071c0e28b650a9902ce15e809505ae075418f80ed024e192431080b319920a6469e82931dca191c51486b904ea2f4c1e181c31a2e072c2408b9b1d8d02ce09386210c920af404a82d701da01c40338345016606dc35c81c3801a17e413885270385074668b81c38aa629fc63540b381da025403881b70d72019c1a2800d024e188432482bd05ae075418f81c30166345c1c0840106820b2405a84748167025415e82d70bf202540768071036e1ae40338345001a02cc018803305bd02ce14680ed063e075404a82bd05ae049c324862100e2019c1a281c3086607f401a825906be02cc0e841fd863e025407681d5057a0b5c09386490c4201c40db8067068a070c21981391dba07f2219c1a1037e257c01a41c380ce003403882bd18d21a0c1488be91a0610cc24085270ab6070c77388f68a4f0dec1d144339a2e156c29388f6824f003c04a831f057a049c2af8a29086609c4484840705ce009c12d836906c202cc09c8d0311ee2182219c1270abe0af418f8cf505210b5e2fb85070a120ebc4a44127812a0b5c1118183024e16ea16bc31f057a0a640388909080e009c12d81d901660da209bc555084a17aa04ac09517be2422093c407121102560ea80ed057a04dc2438095024e001c0048275129217e42a48e38824f0c7c15e812705ae0a440bb8dce85af09cc6e74127863e0af404b812702360d7c0e384330521025609b86210c92075418f861701da0af416b829915b2124c537809485af157c1118177037607f6310861703fa124432383e90b0615fc16b800c83fb2a5c04a85050bf23a5413a8035001a0fa417b41378c920c7c15e81fd026e2a2c2df85f704ea2f4c68b8c6b0062328c4f845bf863e0af4545862101da252414881e315b2088c5a286471c6504de28285f90c4204dc15e85be8b8f39c440245278256286209bc5050c6e20ac18f82bd05320a4c772827104ea003468b854d0aae04dc0dc85c883fb188418f82bd03fa141441586370a4e0a4c772827104ea00342a6813701960402293c1fd0c420af429385bf851a29ba2a6c505006a161c5ac4527909607f60fe8649063e)) (q (ReplayFast.packedGroup 6 0x11fc1db8279001a0fa4060886308ae115424b898b08360e5440682e501521182060c2c90b860fa424d8cd11be216544e3861909721d7c56f89b507fd019e40287f10fce13a43ed8243181e170c04c83b704f2019c00640998bee037c38987410745019e3aa8c9f1d6d00ae04c86f910a2019c23f808101861e5c0628803059a00ac46185050fce38ac3fc406780ce003c6b0809911561c2c37986f7018220143ed809b0f9a362c06d864d1005036e3b489131142223424f88fd0476238c2708113013d031632680c0813302643d5872301b5030e39187aa81330304166864d01b611fc461802b0a0e2cac1fc806908c900ae23f88c30fce020400b800f100a200c3cb861500ce35843ed853b01320314061870d0e161c24081871911962284014802b1c562e4459e8a610cda263a061c8c30fce019c0078d61100a1f6c29d809b15fe13840a5812f0185040e0b5870d0e161c2438c8701119622841c2851917222cf4530823b0bde13bc1c58972818b126c22a858f129d030e46187e702d6019c0078d610fb6031406180510106118c2f785f3114e146204cc47f11861f9c040879702d6005c401800f100a09f46e180671ac21f6c1c183f902061c2c3b581cd11fa04bc084832b018a030c13082a900a202640948289033a1af43af81568207026c29d80670fb6003c40280810f2e11fc46187e7071a052c1c183f9002e10fc38b88cb0d7638ac59e8a6112e620f439986a10206073438488a1131e08ec2e9826105520eb4132843a8207026c09781350186040c04c41cd870634642704141805205020a5c6ff0e021c5c465870d0eda22347158b3d131e08ec4b9840f0e66050601585d281b70304326880300ce1f6c3e68ba9039a03043268e890f9a019c0078d6110061f6c2ae84fd07ae1bfc38582548183003c40280670fb6026c1668add185a1f346c587e701220e3c40187cd1d122ea425e86f311561bdc45088e30e162234263823b09cd024665680b480cf003c23e814115ae08843918067152617e405a842313b22f4c68b870680cf11f40a088a9002e201403380910662052c3de406788fa22a456b855d198e0b1c49684750182030c1df854f077a152c0338bd3043502463e6814115f211f44548ad70aba331c3f3838f1006005c49682c7100a02440498251088a112c2f780510296031406d835915120a6415d815f09262414442425181261bcc37b88a10ebe18d431986190972170c2ca8a9d08de29ec71a854f04dd05061a088051b86052c03dc47d059a185411088c3116201ec0a08d71154a345c1e88ddb099e337403f84cb0b6d0886595854915e9087600583bd0975086e1ac835302720d743f9803518aa09420bdc31d06bd01e600788050c2a292410e805b134e115422c87570ff237f4028805b19a2269c05a87f109e2096413a872502be1bb4110821b02f61dbc42e8e970c6612e419580df1cc20bbc6ef8079001a123405482eb078621f41d387a311121e3a13ac00f1bfa269c02d80b504b21c943b78e970c6612e419580df1cc20c2c6ac8079001a140429b821f1bbe02a443e8d6084b3003c6fe805b13220e9c50484b9097a2ce42a0421d80b618544d3845519a2003c52481850d0620c20bfc5670013029400480b50b6e087403f800f016a36b40dc82430fb62f8c24d86190ebe1d644da88a1100a1fe43f88a3902fe2642121ca17100a37f460787f0843b002405281d1001e02d43ed8dad1006201425e885d08d61db424d8701043a11fc22a838319b108763c08d5d1575074623c82cb0c2906ee0078804837302d4401417f89720e9c59c40a5801202d42b08081016e005405289a1058a32546d685b7063206e40ec815f02fe33440dd82f5051e116c1c188030fce2cc428d41bb837609d44fc41bb831a05fc668800f001a0da40e8845b06ea124433d81ba83a3334403b8451004e20842178a408373003c12d835719a2063409b81b9052226fc14c8bd306d215ea0c6c5f713f22caa052c009016e11e42b08081002a0b2c052818f016a200c00788050f5606341558780831b11e43c0800f031a313404487da831b1b1436388cb0eda296c0abc7f91ac203563378630814b02941e340b785962e62057c0d50932351c68d408188fe0b3c5cc407b88fa024c5d840098012016c1a080b5001e052c40187e71b5a01ec27587f880f716fc3e68c870fb500260ab805b0ac20b2c05b80af03a21dc41658009000e01ec02d8561001e052c05a818d004a008415d83eb01020e8c00a8319192600d2057c07b001e052c05a80ae83a302dc1658157000e01ec02d8561016a13241df8de5002a076477b818c816f0b2c0ab800700f6016c2b0800f029602d412c80af016e201400a8803006a34241e384c908ee37940c780830926126c700875f0d8e32643de40b7899a0352057c0af03a202dc1f787c083a307443d440d5801200c406a4157801e016c0ab821d00162cac2b08d170b0e318c269421d816a003c0ab805b1b5a01ec2b0814b043a0e9c40288030f96074664581d1015d08766d68a8d0b86322c38180af141a074405b87d10f822b543d741d19b5a1f9c2758e5d03a20bec64387a283a31ddc3cf8e771b0214f20abc05b16560034007805b0ac209fc0cf85550bd6090c00a82cb03ad01ee02d856111520874595807b02ae120a03dc21d00f6) (ReplayFast.packedGroup 6 0x108c1e1425184a20dfc2498497083e00d2128c0d710a90926111818516221164149839917a5088e14a8223053100e60308001007108de04483a717fe3262111c5f708d22f4a0a5c14b14460c94111414b846e06dc03b832708b614bc1cc814a846f092411b88df02ab140c0aa424988b608de1cd8236844712d451181b7030a088c14b822d8bee123c5e942239446061425a81b708a614dc4a88154844315241de8d36843710ac788839f08b1086610c82ee83d71d7c3b68a5b0cdd073638b88cb0a2a18641c18428837f12944b441af81ae20920cec9b9126505b648385cf0a7d05961c785ef183e25bc0b5816d02ca2c2c334897307f60fd422583d300ba004a0bfc55f038105ee15682610229056654a800c82af11fc62141558a02003208bc165022e2cea0a7c4ab1b05052e5e98296826b2e3c69f4109898604242704131898604c208bc5ef0be6110a089c5070a1238da07ecb5503a503e620285bc81b7115c587806881a72f4c15240cd82fe0702037c07d03d50036037800c81970334006407d81a60032032c065001901a6034800c809b01340064047808e0032025c04b00190116022800c800f001c03e4097800e025a05bc2bd02f501b6015878080d72764548800c802f16b400780d900da036c00b80b700d5005e06d806d01b2003c2d68b5509fe032c2ae80b713b206fc0d082c111862fb400683e91bda0a742418017151e135c08f80fd0175036e08b800f00da16a406c85ad0b2a13fc05b89d91e2600346f684b91bb21d2c3a488cb1142186472684be816f13fc08980b6819713fc06583e91bda0ef44c580cf99ba0df2065c4ff016f17e47898bd080db003c2d480d9029601b406588071b1e055c3d7406d89fe052c05b85ad01b2044c668800f16aa15742fc81bf02aa09ec067806d0a8e115c6a081af09ad032e2d480b701b2003c5aa8595019602a423d87bd01b603e46e6840b0bfa391c3a440db9012355406d40f98c022dc43a487b11c8e1e8a065c00f01b236442d680b719a2052c2d585a917ee032c0aa81e2819716b406c80b7022633440a58b5509fe067400680cf00da151c22b848512562f945f840b78b5203642ca814f02b202dc40387bf0f5a1f3c0e68782816f13fc2ca85a9001e03640ac814b0aba02dc6c780cb0f861f4c3c3879d0f620ad402e874e819708d470781351cee1e7c4c0805d0ebe1bdc35e844b144e091a05bc5950b5203640a5815909fe16b42ae81bf16aa0ca401a80cb016e120c62985f9099a097c6f68499092621ec006857f093603e40af804b195604b40c7832b04361f443d7878519360aac45f421b8c321d7c363829f0f020aac3d541cd80ba325a0dfc3e70bb215cc2124159829e05620d7cb55019616d4249857f12562bba0cec3e7037d05660158800829f16a42ca814f0f5e206c3d0414f801e16a40a580d9029e363c0abc7c1101635d415686010e92228436186331582170c0c78d22829f16a42ca80d9127e26f20a5c5a901b21654124800f0b5203642ca8803100a20043de87ab00d6316c00187590ac607444508d611c9904d62a8877482270fa41cc855881b7201c3d688090f7e0cc417d890281b30364089824e81b320040898117001e16a44ef80d909722d542ca87cd01b604d448184bf08e504d600784b90b2a04d46e6863513a21daa09ac0d105ea165409a812b07e2248c01a88e502b104d617a859505de160c1f8849681b72d542d4800f0c9e045c0688595065604d417a82ef0b06125c24d89c3054e036a09ac1170b2a2dba089cb5501a216b408941178b52200a089ccd1092e0fa4079cca9123103665aa80d101b2280c0fb40d996aa034445b8ca90b5a16a409e80d9001a1b4c07e892081b304f41f3849901e6036401383d90019040e13087ab0206097c18f829102be20042f8862b0b2a088c4ce87e702fa23d42d98c770b7d040e25587cd04be09843d589490936014440086f5088d038e3c5890881b7101c1b1836101f2087c01340c5801e3582061cd131a6502763a4809d114208ea060c02b08ba12040078805005603041f989328183030422e800f1ac2201421f802b10021ef473e87ab055a09846ec874b0e921d4c35d88a10d861da4387814f005620043d5809b0476030c1438289041a031418386d70db619e4353867e818b039407584e0818708ec59780c301d2038a061c0610d0a1a2433c86a30cfd030622e800f1ac220140158801013637643a587490ea623b435d88a10e1e2234263823b15362bfc20787bd1cfa1eac15682610602298c3ad409981da042a033cd5d005620043f8845d0bfa1d243b4800f100a35844b681af08ce17bc34985fd0ea21c9421b402b8056016c04c802b08fe0b3430a85e500cd026604c801707f211fc06180510181030e04c801707f211fc06180c1859a0302061c07318ae0314015872315a6026403383f90185031604c80670e46005c01583f908fe0b5c304800f018201cc4028dc300f2045c5aa83b71aed030e3f88797032e1eac3ed8d610762282441c8b550a6e057c37688890b1a17bc2e184d081832e745c540998222019e23f809905ae019c054c073095a115a04cc47f0c9a1a02033c723005605fc03385f910721b341fc4067805611fc62b8067100620143f887e709d202a43de81c9013208b419885c309363102054c5f7059a)))) (q (q (q (ReplayFast.packedGroup 6 0x90c3ed412b867a01bc06b83e905ee32dc66881ef16f103fe54e861881e720243f6832f0fed01be06b806f1952151c19e823080df01bc654812b0252162407f82f680df32a40188a870256035c179815b00dd036619e80d901e503fe06b82ed04620f8474080ff004d03660bf80d9039f20ec17181ef19a105fe1cc85010016081419e80d7005e2e04138817f03f6151a0bfc23902fe073a0fdc00b005e33440fd82f716ce0f74676420581ae00bc6ac820519a2151c17b812b040e116c07983dd07d2009c0fd80fb16cd03ce6ac80f300dd081e1cc80f31a75081606b8205073232a40798abf046108166ac80d7067a08c42fb82710472158c0e7c1cf0a6e089410c41b9855a22e20b8c59f0b3a25ca0a8c00f1cdd05163c48f050f31038638680e0827f392c3fb40bf89d2199a049c8010c0a1d2c3a48717114239343fb8c7d0fd900fe09c8093017d00f6368826910462a6c19886bf16da045420c8acd005a00fc01e86b30daa28ac16e82051659043e0a883af0a020622074c31f1d8223d466340e18476223427a40c9801632d205cc2d505ba03840864061823a17e202bc0191165014e27f813e80832f4c07b403b857a1a0a01cccd1037900a612883e91951006613e800f046a00e40d680190da2232c17d826318b6187410783fb0cb6051434e86d5007600a40008143017100e600780390006202435d88cb05f609f430e8dcd05f100ee00c86d11b52050c014403980321b4446582fb0c3a12941988da9028600e40d6800f17f100e64658c5b05f618741fd801904c6051436a80298032232c62d820f05f618741fd86750d6619c4356865b0d3a1b44131817112f208cc02080c90052043c13a40198d76098c17d828b0da2232c62d861d07f603a400c8511007200ec32d8bcd0d3a1b542b881b88077098c465800f00061b4441a803b0d760bec125403b8662202201cc6bb04c60bec14588cb0c3a03a462d8a0f0da2110401d8039040e20d416d810f01921a6c3448060807300ec22080e907f6196c345806080331aec13182fb0516232c30e80e9141e0064220803b00c2232c17d861d18b60fec00786d104c61a1434586970cb62cf410388350fda0b6c19a80c880331aec13182fb0516232c30e80e918b60fec50780030daa006415c80530fd22d8c685401984c6232c62d8a9d0ada1aec17d828b141e000c13e80191bfe1fa200cc8cb05f618740748c5b07f61b441318b3d1676196c33a869d0d161acc01c82331196129c17d861d18b61b44131844100ae1b54064810f1b52361413d801884eb2c1c6d44145841e34340a24003801e000c40241b985aa0b6c0878b1c818f0b2c52440038da21aec46582fb18b618741fd8003167a25e403684a50cea196c359869d14560cc41558da911162c5c13f4003851e232c17d862d0c3a126c62d85950e861aec13182d30fce000c2b181d104ea116c1cd8399018e13fc0dc853315322a5c6ce40c78e86232c17d861d09360b4c001856304c61aec62d859504ea116c3688a2b018e34ea147c74304fa0a3c198854500060b5c0e8877b033a1f52147c2fb1196316c2ca86bb0aba13f4299815f141e0aac036426584ca32bc5de40618556018213fcb0704f700a4064427580a20a2c0af8bbd0a7213fc63a424b855a283a0a2c513028908fe1b88b28845f26d4206421b99a216241188b3310f907ae548800c839b0e0c63741c99ba226c424b41b989fe06e45de41bd85ee0d3424840ff81fe03ec2da83e9009d029e07280e7014d06e60bc8181004e399c2a341a5866224a20c6c479167211d4094821a82d313f45a14133801a0a4a07ac5f70a12141c00683c880b301640dd40a385822eaa02cc1b900b21f3405187ab0ff2093c03682ab04c2017430b87bd0392372c13783310d7a15ba051c5c31bfa028c0b484fd13ba063c02c806d00560b0430a8bed02662f4c5f58797034a0abc017823f049603d41af82f50612379c3de875f04d20cc41a541698fce01643e6838f0ff213ac30b8dad1ca61452099c02b04ea120a02cc05902660b040b4870100da18b43ed8d611bfa028c2e18abb074e154c5468aef0bee1424004800d0e6905a66fe8133058218b402c8d610eda3934184827102c706342fc413380da18b40518dfd00b21f6c6b087f90f56170c0f582ab01121b1c3808c4d037a119a02cc0a30ff2172c2e6806d119211e40e882a705821e5c3d581eb04c21af43638059171a19bc33c876311961c3c45e862f15fe25cc1808afa817b141c284800c814702d40dd827b0aba1f9c3fc880309d616dc03f8dad0ac217342e5806d0f2e004405187db017a306454f898502d20e3c3e6847908b2073402886910ed60abc52d80a70cf204cc4b940bd81461f6c13d855d100616dc03f8dad10a21d8430c849b17c63a22051c7f900da09ec2b087970022200c2ae87e702c61ef46b882af011208bc38e87190d2a07ac05187ab00a209c405e422f9c5630643d5815f1505058e3fc845d04f615843cb800f0b9615743f3880309d60b4c6e18d61058209fc60c898502c605a41e284eb14aa08bc61e89730c6a097c21d8aca84ff1c5438e885111421c3c3b088fd15fe08ba13dcdfd037509e60aa851f08b108762ae821c84eb170c6fe83bd15dd09be17d830c84cb157457342598a0a34da12ac5050bf22f4c08e83e9077a) (ReplayFast.packedGroup 6 0xf7c65b4045808a2a4428583df1d4102c613f80ab03de087c0588230843f09fc055821f03de0edc170828e843f07bc17580b1907632a2055c479052a09fc2be829f0b022a845268aa505de0a94013821f01560aa422c8005091621f40588e7e855311e41ba848b08dd02ae23c8455143a0dd40028475015639fa152c0211792149214ac27f0b720a7414a429f880e150a14ec1f503de00c467b8cd1006a107c5ab8e9f05d22a4214ac27f0b720a3c2fb874d19510a3e5488e9d05e509fe13f82e5076e2a4474e428b88f2131213fca4f12460f9c2548cd1093233b40f78d1105e217dc77640cd8ac61584066415d8a1a057212bc31304ad09ee25c8277861e18ac1d9849284eb14346284055911a01544b9426f89ca292a132c8e904d200f40008acc84c7079405c40d581aa130440e41418986050431840d58e961d2446588a101a9095619f834516f9094604284f281cf084436b872d060a006c07389ed0b4906261848271052e0a4c15e8188849b167c106875a8497128c2ce89c2848b167c17e875a84872e4c411422996da338a113cd2f08dd0876008803683db228451c41cd95b22e820e2c6bf171a021442d41bf84c22db2053c6010ea61a5405381be838313a40b681348357039c5c2415d84ee05720d2c2bd034906a6476810901c1033e2bd80ce817b02f42fc41a7948e2084654410587323aa2034cb0f08ae115403480730736140c08240cf87d21414612845b155e0dd40678034834b060c5a18beb0a6a10145e98e2307320ddc56c8837092d047e08f8d348343098459141098ea61c3c3a488a1021106767478792825b128c290411d82d6091a049c1a70352155c12685b8802f003c21f8093002e093c3de805b09fa1574402849f0c2e016408e83cf0349047621f8093002e016412787bd100a127c08e895b13fd0476402811d018a12e421f8093002e016402d855d0c2e233c12787bd025a0e8410e84bb073a255c1df83ed092a307401a82291046130c260849f0ed6232c30c861d14aa351208ec43f0126005c02c805b0aba093c3de84fd100a185c24f819d1c9a1e343b6876b05ea0bec37b88cb0f561864096811d079e0b040e68292802f016c27e8016833b127c54d8d89185102de02c89c501fd024e4028617087e093c3de80b7033a068404980591045024e02d809304a9068621f80b7049e041e3de81071009024e02d8505049e06842fc8bd301260b8a0cec43f049e1ef43d58b9f0ebe1af4137806c816f10fc1278617093e1db43b58701119603fc700802b002a02dc3824107818a2a6a00bc24f002e099205bc24f00b60b0428282550bf2041c07c856106322f4c4c580b680fb01f41764169801e08d2094c56103a1025e110846f08ea04a404b41679c8200320a9c19d0d7d034e1228152812f025c78880d282c319941b1415584e630aa096c05b0aba233c27e824f02d230bc4eb8d0517a60e5c25b83a281d309c41848a4d02aa3782031cd7109fa157403140bb89723c546b040b7844e3092049c2bb03d9019e67984b302c2019c18f814f038218842d4882b0b5e16c403b809301d20f9415f8ccd027604b40208d4308b602ec1bb81c5016e340c0b3409380ee15942ca80150126116c601839f06ea0ddc00581c708ae0af407b848504860d740eb83cb0355090e080831716662ab46a68476812701dc43f829908b6115c5e982a706b60e0c1ba84850202024c599890e83470afc0d141c180ce0c7c479414f863e053a033c067030f0c3c0a7c4ab00533b0406880291691019e1218067002a33cc255814f11ea3b0431580dd0b2a20043de87ab0bfa1d2c38b874911421aec13187810fe21f9c52c8c61057207f40c388830cf20e344b9414f89660bd40b08cf30382053c12582351a9e3214766424b86420d5c1aa8c368487058440240678392019c3ed41c988f612ac25981c9189612ac0548e791d820f8437d4239863e0254315414f89fe16a4298839b029d08ce33a86b6844b2d5c1a6420597c6081450e4219997218ca0ecc37b043103e6160864d0ac6060c563801503b22e0c12d89d702d2068407c42198772302a019c27116f500be019802f0699084e5a0839b01ed081e16088c4840b104420d41fb8806078646a818c81fb13fc07e41c98c42396441541af806617e4394842482cf12ac0de4151877a2bb209cc0750586060c111411182220054509818311520b144eb8451044504de03b81551dea009a096c073020104ae0948958823f140428183ae8237059c1808bb681b305dc01d40af8a4e1f8a037c98b03c22ce2018c06f0016036406b802f001e0cf40d7812b170217dc08f84930a8e078424d84ab09520c2c5bc8213006204e408d80af08ee04b41b08485001e181c0048136825b04bc153812d0596183409bc43302b504b609680ff0ebe1d8c476870f0c020544270412d900e359c3304031867a06bc06b811f092612a45bc8547042604ac00784ab0062126450a830b00de002c096836506be02c4057860b0c9d02c605880ab08b1047e095833d035e01bc00580d7023e04dc17b81c907ba116c22a81fb19da2de401082131796310a09bc00f00de002c095811f067a035c0178b810bee03642558cd109520c2c5bc821306ca0d7c09b87290596193a0bfc5990a3904de08f800f099a00bc0bf864f1bbe04da0bfc00f02b7)) (q (ReplayFast.packedGroup 6 0x28a4417886f08aa116c23d802b000a28d463f80f11b29048e2558ec111ea39ea015c4ab065618b40158635097212442498123189e116c1fe882f0df623d46818a14805712ac6258a4f0676286c1a7802b00b6115c14f8257000a2d5a015c4ab1316124424983db07c6034412b8eb1036e319c015418f97a633c400641338bee14342858132831b308471982988317060c116821281af0a442fb85371ba638ca01ac30914f62dac527803501ae239a0bcc85b0cfa3264347808e82d30cdc2e8819b0431059e1f08c0a82c704a45408160825317dc2858e9d05e1049653d83e1196a125c2488125025105860f78df1149e2c520aec4a1093a1b620adc4fd139d055e0bc819f02b9054e12d830b03de3c0200bcb6b0a0a09d42c583e707d20f84527803519da005a0a6c65d0e6219e424f89810422039c2d28a55028b027c272413d895e312a095c3370672103a094c03503e60292032c13b096203440fb810111ca019208cc40900f1044e1f084908223293c176410b8a0e0ef41c04105866e19e2081c37b06d903ee258802681f314041cc853081eb13f42af8a6c81e72b6416f837f00dd002648682711c8217e425884af0a0e009c74e80bf00120ebc089898b011103c623d8477000a0ef40b340cd877a033204ec4bd0139030e48a80c281d313fc21340df80421642069c50700160ef421940cf855a06fa066c50b03b1032e30b8596818f0a1c03c40bf804a18f204cc4fd013102ee2fb825c816f0ff41bc40b1857a0b9a055c5050c6d0296282837c80a716b402940a389fa042a001c0030289025e00180f28123000c10b408980062942040c003020501fe00182b680fb000c45a407b80060b4203cc003100101b6001864e80b7000c24240598006121a021c0030ad100e600185648063000c2b5402f833228f451084170ba900ae5e3845a802f32a403e40098622079c16f40038006005c0078805005600c4391801500b60b043de806d0fb6002401c8cd10112054c15787970ac22512004c05b0fb6003c0368003002e00c440280430582016403c86310eda1c0400481110aba2fb407884328013010c00788050122000c02c86310ed61cac46587f900f2200c018805b058200243f380ff1c6238a4439849b04e600bc1ea82f7039501e6018801700060b0427e800901e900e600b8003005600c439185050bf2390401c8bd2806300c43f8405b80621fc4001807b002d010e00b8003058200ac25c80c511922ce411080de8063005c01881ad0a76010c2b3800300f21f6c0dd845d018a00ac03f845d00b5010e00180170582232406280a3100a00ac021807f8eda3932021c0430006005c16088c900b7031403f806c8087000c00b82c111921f6a018c06d0f2e00c42f7809b0a76003c021805b0fb6000c00b8805022214ec015800901560814726815903f63344117876c80b7003c402802b0f7a0ec44474031801e00c429d8003002e0b043ed88c900b601e42b3405b80060b0400b853b006220143ed88c7008603e401587bd017e1f9a021c4b90006005c160802b018a037c464403180561ef400788af1009005e00b87cc8007024440180430162016c0018031010215845ea8a79100a200c04b8505014902d60b083668163003c001802b0f7a04a411a405b800600ac3de855d00b6192c05881d1046902c602d864b100a193440180030aba0b5c27e8097818a000c01587bd15361db43b586c70e0200643d18775046e2aea02dc0030aba234458284fd0666063c61682a700561ef40078805066231c406286c71af1000e015800f100a016c04888030f7a1eac001876b1c99016e007880500b600ac25c80c501be07446e14017802e0244401407988f20b041248077119209e40fc807880f70b044648479040e158404b802b0f7a315c391823480c70a340f5404588de04ac23a403987d20bdc0674031805605a43de402b808a00ac01c8063018a2824127807b04fa00ac02280b108fe005416580310012033408c8d5919a20414668845b01760dca058c02b0072011416580c71402056a03fc70104d901ee3d58063005600e4022815b01d2093a037c14d0429018e0158039008a192c12a402b805611e41274043802e1f32015c045016a200c00b87cd005600c40218039040a21b42fd821a808700e41388ca912b211d41ba8042807301bc058803900c6093a037c045016a003c0378803018a01142db8805016e126c0588039049e01140188d7100f601fc22d83a901770014112407f9d5220bc03f8507035e06f203dc47f0f8a0b5a037c0b10072093c6b8818b008a02d42db803108f201ec0558005085601bc23a8e9b077a334475484548163093c13883090582058a01cc561049e02040228a790596232400a80b109fa233c08c85f9034e00e2058c045014902ae23c828b03c21162022c045049d02a606984d505dd01161db80451d3a02a2022c1cf04fe02a454882e901562f244158595008a0a542e18803093602ec4e381ba81570edc022829500620d0c09e40a9852a09fc1188a9104e202a42c082ef0da602ac1ca8b788157116c22a80fb02ad02a61db827f052a08c414e883a808b0a5413f83b7008a02a40658230815311e43ab802307320dd4054818c808b02ac1db829504fe02c4013828b008a087c118cca90b0a2a9210fc3b7015602c4013828b008a) (ReplayFast.packedGroup 6 0x6c02e8119113200aa02ec4ab189601a40db847b00e5012e255806511ea1bec1cd83e109c500e623d806e803700143c082b3015218043a488a10ed21c140338a5b00361eac025803880370acc300874911421fe452d87530e1e1b0c3a5872b0d7622ac3e680050a220c3412380cf0106083402e861702ba25c457484fb089617bc21a86790cfa197436b872d0cb21bbc183814306de006c2d3857880cf02a43c082b30c021d243b487050d861d2c35d88ab0f9a001404087ab00ce1e5c04480e30f7a143c3f8408180ba0c3412382f5010103a624d8390815300140a580050f0203a43d586530e9222840f980ef061e0cac255862b04ee06dc2d984b901a22d2474b86310862040c27e85c30016030c054855a81d301940a581871b85012e18f8283009609c41a782ed15b2034465e81b71835038e0f1808b00b2011206fc4ff02c20f9c06f408191ea057c24d83911135019e0f08bd3063e34f40c1806501d22fca032c5a902b6019a002c005013601943f387bd066202042fe874b0e9224ec45588a10d8612f426184c103e639c43e68265071e0ac43cb80950fe208e424d84b1095e112c02880b0812b09a427481fd16fe09ac21a8178810304643d580950ff2020403287bd066203c204ac0650232079c3de8005039217f457584c3010501fe6b28aea805700ac255847b035d019600287e700ca1fe4275807f166e39f40af89a30f9901fe03287f9061e001408c87ab00fe02063e687e70c021d2c455871703b2045c2cd897b071e1284743407f8ff21f9c255862b0b2a01fc1c1894680ff12ac580845500df03043ed40658fce001403282bf029e09c459b87cd1292057c1c78051024e268a032c7e7000a04643d58261030e01bc03287cd15861e5c03f874b02d63b143f8407f905614146258a7b095e05840134065861e0192004c98b000d00160028ab9001217fc3c087bd0e9209a419881e711421b0c5c680ef010500c62fc80310455018601880608013001404a807f0ff21e5c2fe87510e921c943b489fb0fe20204004870481031e5c2fe87510e4a27ec3f88749114209c4077832b0066315405e8a04801309c41878009145239040e881c7140901fe04a82d3000a2ae430b807b15861d2c35d87e70ff21e5c3d5807f010205ac0bf4095830e022400281870bfa1d2c35d87e70f2e1f343d5811d0f010226187827114d200a425884af004e07bc16c82df069e0d22026c4c30c02020c3d94015841a0572003ca7d1391001600285fd00b21d244508007002a0af40258e4d097212f43ed804d096212bc0588bf3187e38dc044404d8472011a025c31f04e21a0c07989488073020c3de4015800a001c3e680150bfa1d243b48704802b17f43a587170f561d4c38787510dce22ac02c8039095e005425c808908de2ccc0818498807317f43a587170f561d4c38787510dce22ac00a84b909262ccc04440158fce1e040ea8aa902c9001e00285fd0e921da4382804b000e0af400285fd0e92228402c8015012a00e402684b1095e02c40138c3f068d02562828095047237ec2fc80cd17a5012e00382bd000a0054138868302ee252456c80e3104a0d4402580950069012e01c8dab03ad001e00285fd0e921da4382800500de001c25884af1056009c37d825b02ea012c002806f0bfa1d2445080591c9a12e443640cd87d203341c0404b8a0a17e421c804b0112262c2448e50800f0014037800701f5020e22e874911422bac41183310972020a07dc5fd0e92228402c804d808e12e472640478922124c61a8470800f2b44002806f0bfa1d244508505033e17e437d84390c563b043de8047000e069c6398088808f16c4026804701f6125c080898b0b0615fc1a98b7480df00a418784b1095e20ac01381ef04b605d40b14029861e00a2015ce4d03d6386a002c00500de046430087491142072c091879b005612ac0338505037e07a4266892b1316343c66e8b7483e71ef40f5c33101dd048e255800500de072c1878123037d072e02d81cb095607a6101845483cf03146fc41cb80b60c3c2558123039501be0028067095608e2002c06f023218043a488a10e961c5c3f387f901de0cac19887bd09560c3c625859514522a7c1c1845b000a310c216406f857a0c7c2fe8749114203bc19583310f7a00ec01988e100de08f40f441e1863e31620e6c7f90fe20a143cb41a18caa1a3440e808f034105de18a81f702ee0732030c50500c103ee0f080fb0925076638b81d90b3622ac275811716161b54133838908920a046a541d992f60762041c74b0e92228436186bf04ca020c04d808883c312bc08941dd854233920ecc59b12e507563e687f90fce13ac5bf89a3050207720e8cc3f15b22d120dfc1cb0926124423d81be80e7034469d845b08aa01cc02d41cf88b620bc24b41cb90be1242034c45500d20e6c2948cea837f001473a41bd9c3a20120d7c4571c66399422a41599522056414b41a7966607544ac415b82b603d41cd8a231b05067e01280231d8220ac282830f024903c649c80ef895603bc37d830f064618d431984b90922124c1fe83e118fe115422d8dfd01e20312077c0ef0c69048e255862b1d8216bc0688b49083e0fa4527843081df12ac31584b90922124c2008123020603140cf81b701de116c6ca8c03142a38fc29480c3035d067e25584930922))) (q (q (ReplayFast.packedGroup 6 0x17fc3a587490da22284361863311d213b452c8c710d7e00b43398265038a1acc34e823f01722c1c60f40018f7a000c15e81ad08ba17fc3a587510e921c9402888cb153a285c07f8001002a1fb2000c0171196186c17e82ff11421c5c21f80390a2a145c1fb825f047e05bc4b9873d000210f2028c003057a20142b685ff0e961d2436188a10da2232c02887e303fa318452c826918e21afc198881d033220d434c86b104c50146001856d0bfe1d2436188a10e96232c104805105ea0bfc09985f904be015409f806f14b20196260805796da20fa02ac5ff0e96232c10487490d8622843a88725022a0702028c5ff0e96232c10487490d8622843a8872512d2186c1fd8a5501e219d409f8737098209a45b685d31045012e00180751a5a12b425480b0809312a44c581128073000c46587171c621fbc3ff806901e1006610480f0802f09f400140138616299a001c07900ba003c08c87ab0026000c00b88050a7618043a487690d8622843c080c50fb609845b6817b01662aec0328630802f201404d80170096180200bc0130c02201404d874b0006005c00c8749114223b402487bd018a1f6c26380b3007203843fc849b02ae036a009c1190f561804028801300f61d4c3a488a10e1e1b0c3a588cb0006005c288806d100a14ec6c8879714c209845b6817b0166046c67187f9065602942ca8bcd16d609bc09780b480a3004c40285ff0136012e3a587490ea6232c45086c30e1e1e5c53082610236296c5b6840f094609bc27d809e802704643d588050c02000c00b874b0ea61c3c00c88cb0abe14443de80b314c209843fc8051015603740098bcc800701743d5804b000607c43f887970f0217fc130811b0ea21d243a988ed0d5e1c9438781bb032e1b0c1518085010e228432b8415066e13cc33c825309f2028402a404b801e1eac4028057000607c4300874b119629843a9870f0e92228402587f11c7a318413080b314b61fe440e8051002620f2028c3010c36083c0dc401387da128c67686190b2a0fd40a984df004e12e406880e880070174009809b001e20143d580030fe21e5c2ff8261032e195c3a587510e921d4c08d805106720cdc465872511421c3c20a809f103a09bc41e40498e92228406780c50351004e007805d0f56026c402801301e61f32009c8050136004c08c86010e9222843f880c50fb6030402481a907063462009c1ad013603cc3e68119009610fc300874b119629843a9870f0e9222843a886e70a22026c3f88c6104c2296c71e867d0cf2027c33586e3002603d4137840f07260c0426c896881eb18043a488a111da026c0d489f709360c041c3814881e7046424f8969060218043a488a10ea61c3c27d81090e96232c4c08a61009614443f880b31c7a05145e640578f56017408c80570f7903c64658a5514b20702077c8cb0e561864640857481d312641f483e719520442059c74b0e92232c4508a61016503962568026816723c409680b281c706640f240df848a092c41e40b3816625ca052c50501ba07d405283e91549037630c849b001103565c98a750cf102ce52d866f0c6218cc2608104800b001405940cf800a3a22063c0051bd102be0028e76815b00146ba40a9800a16f2036c00500d9025e00287f4811f0014405408b800a1f7a044c005096d020e00287ea810300143e0404b8fce003c00b87f1000a1eac40188050bfe1d2445087510e4a1d2c36188cb167a2984025407394ba066c04b406f8b42128c4e140698b46186c1068516802f003c00b40678d86228419885770c69005e40287e700ce1eac02e8069002e17fc29d874b0e92232c00c88a10d862cf460b8a610c321ef441e849b14b6033c06a8ce30ff20cac00485db03ea2dd200bc595153a168c2d085ff04c21d2c3a480510032228436189730f7a296c06780170cf2170c26088ee80d303143ed860114e21d2c3a4875311da232c45087690e1e223459e8c170c6a08ec4b983b5025619e420b8aba80cf1f9c00287ab0a76200c3cb85ff02d61d2c3a887490ea61c5c46586af11421c3c7158b3d182e29840d889730cea1ccc35b8141036600442074065882e258a02fc331022a08a202ec00510050146181861312d1012e274816d02f604d2015c3e9021500a626085cb11dd006e50b80ae802b35b45e0400580f2003c402800500360054014802b0bfa1d24450804b1c9a12e406287bd039a0afc18f81e30116089c11584770a4602b43158ac90531012e15f8bfd0b6604f2015c01b002a0c7c0028c59030634f409c85f707ca01442fe81b70f9a1d2c3158537115603a2014c015063e00142d488f5029617f43a488a1005221140468957102a170c7384015800a006c015804b0f9a1eac13087f9023218043a587510e4a1d244508a5b0d761d4c38786c3019e026c02e8015093621140ee862109f601943cb867d0d1e19e41008b2113f61fc402f84bd03c6023c6548c4d06d606440d0405f8f56098458484e112e6017c07280c680cb060407a84f70fe2334c0de401594b6026c6258015036e13ec06e809f04f6138202eca5b0f7a39c4198893304c900563d582610232185c169830f189606dc09d80d10202014406380150511012e08c801b0136001401487bd03ce0cc422e860115d61d2c3a484c311421b0c1328e70805316a40148845095e037a015c0050096) (ReplayFast.packedGroup 6 0x4153806d003a006427e80990abe028c4eb818310f600340058005080a0dd4013831b0186096c5f48360803300642fe87491142041a00cc0011d6a01740018001054e007400c85fd0e96232c023801f00421654421812080430f842828749114200c42c5401f874a00ac0224019800601d423d8d2d1a4e006401f84030bee2f4c113831b01620ef40e1813b1d9100760008eb5100a00842fe8749114233f400f8331003900860018805004217f44758023000a2d52011c003004204e42fe880511d61d244508e4d0972060c00082a7023e14dc6e98023006e1f7424c8c4f1c45008e2fe88050b1623aa010c45d013620143de83310bfa24ec3a587490982130c02588a10d861f343f880950fcd00760008e1b0f6a24ec14d89ac8033000c23d80f717f6100c693400d8006157c0d2400180020172005c00316aa0c7427e855f02420692000c00f0002002c06789c28017201400086010e9222843a588cb00421444006800b0f7a379c52c8a550031003630087490d8622842b68040801716743fc40018006008400080990bfe1d24450874b119610fc00788050016270c30d849b05ea03ac00e800d0a5214ac22d81a300ee2d5472684c30946136c260802305fa1ef2011c0170ea61a543a488a1004500360018017003a008400080990bfe1d2400589c30e96232c30d80eb05ea126c00788050ea61a54450843f001a05f40aa8953034601dc20280fd01520134726400d8006003420283990a5e076a006c0030132116c03e80d30019007600180170042000404c85ff0e92002c4e1874b1196186c07582f50936003c40287530d2a228421f803d007200740be81df02aa068c1cd80771c9a009c026c4c30946136c2608201004719c44b98b850d1219e441185cd00450076001801d08b6013403e400b8006003c40288a10b2a00e4027800b02fa077c5e988811c9a12f43ed80670f79013e0018595001e201427e801d0a6e061472684bd0fb633e4026c003001a04dc1ee81508073000c04c84fd0a6614c407c81d3030a05f41cd8bd3001a399c2568baf009e115c01c805a807b000c01e804d00a23c4c00e40518006023409b80e508b5013600184fd0a62014c05d81e28087005c2ff874b115625a40d5844a807311b42194021801e0082011c0170efe08743ca4021804217fc3a587171196008c01c880500422a744e182fd0bfe1d2436188a101d6000429d804d0086393c52d85cb0b9a128c41f404385fa17fc3a488a10e961c5c07584eb07ee2964121897280472a7407f861b01d61eec3db84eb07ee008a020c0010a76201402687bc8043003c01080428063170c2e3402180060004282802100a2000c07680608043000c00085050062000c00085050042010469b404584b2000a020c00f019a02dc1d2402180060af40078505009600f42fc831b00820ef40668021089a0112028c6b9005634da026c26900bd011e06780fe8087079c402403d8a0a009425481248003003c000403983fe17fa011c0170f6e01a45c2400180ba0004402402180060fa40c640018002079a00ec00307360e6429681da80330bf44b982431799000600180190bfe1d2445087bd0002393425c804d003a23ac27f803d0046008418e804718ca165465a83e917a6316401c80430a61011e001800b02fa05545e9841315b2124a01ecb55006e01640448046803b000c036874b11960afc3b3801d00420c74038813b1a7a090200ec01d16aa00da00ecddd003900e66e980c9073900de001802509fe0f847288cb51316002c0ef895709210076001831b004e02240c2800301ae0a6200cc5ff0e9222843de801914b21d2c4658a550d861b4409f84c104d20cc44118b6d106a258c125883e8033000421f85ff0e921b0c450874b08ba1ef428880190e9222847018003057a060c111807716aa062a00cc019002e17fc3a488a103fa1d4c34a87510dce1abc3a588cb14aa2964630881d0cf21a6434386ab0d621b8406f86b5007200440da8037032600f400e82fd072613744b4403d802e05cc0d940398e921b0c3a586d1119621640868269066231c416e883501c500be0738e3d0cf100560088197036900060008015012e02040478083011613a413485ff0e961d2422f86d4802b000400a87ed00fe1eda00ac80500021ef430087491142005400fcd63027d0056300874911421d2c46582090ea21c9407840018002117400a4019807a06646384001802e0004300874b0e921d4c45588cb11421b0c38780190fc61fb43db8e4f0f8e35f40fe8a5b18c209a463886bf0b8a18740a68cd304a1006630087490d861d44392874b11961c5c00080190fee1f4c3e184e9198a2954037826900d2007c4b980730daa1ce40178b0a803318043a9870f0e921b0c450874b1196000400c87b90f92082424f8a5514b601bc27d826900ad0066300874911421d44392874b11961c5c00084e900d203c400b85ff0e9222843a887250e96232c45587b90f6602bc3db8c49130231844b48a0b01ce042433c400188ba005400085ff0e961c5c3a486c30ea21c9446587bd00321fdc1dd879d139a13a4134806f14aa1b744c4884d107a105c19640198bfe1d2c3a486c311421d4439280190fc6143c3c840199196082400c813f00de295452c826900c900664658018802b025c040808f010602b4274826902d2)) (q (ReplayFast.packedGroup 5 0x240028003000200ac04780070e3e031a002c00500060004006802b1571001600180050013000401281e2800b00240018001005617fc002800d0ea21c94357800b0fee1e743ff80910022065c0ca824b049a029c11981b4801717fc001800100561d2445087510d5e002c3c987ef0022092c0148a5b014e03540b889730eb60934105400b8002000c01585ff0e9222843a886af05a6318471e8a5b0cf200b432e86b50d661bbc00a874911421d44392874b0e561e540ce8ead09e2261c4c884b901de0eac2cf81468013000c00c8000800f0004015801c800b1d44392800d0f0e1df43b9877e8007017400185fd0e9600144658046800b000401f80048007001400080250062000c01d85071d3a00ba002c00f000e00140068ab90c061d44392801b0c061d2c38b88cb142e2a7400082d313862dbc03483f701d6005a003c009000e002a004c001000a00940118031009a31540274007800e1f342fe874b0ea61c3c3a488a1119622ac000856d0042002424d8c47001a186440287810262007a003c001004a008c0108033009200242ca84ad004e004c0f78a4f009e2a02002c00f000a001c005c00b0bf9001e0038a9d000a1cbc4b24007800e00ce0008021001a002475a83f080430cec0fa8032800f15b400287cd001a20143c08eb50bfe1d2c3a487531156228438780cf0262007c4b44005801e00e40008023004200f401a8045004a00dc0038a170002009425483dd092212e42fe80050e921f8c3f681ed0fc900e6000803d0072010c01a4007801e001a01ac0350081001e54e8595000200940118021007a00dc01a8041009612a40228167158a001c1ca8aaa805f00bc66881ce809f14340944003817a000a026c1590005012e0998002808b063c001404380c6000a020c189000500fe48b8002807b0364001403b9c82000a019c033000500e601d8002806f03dc00140359d06000a018ca4d000500be05f8002802f005c5c2402b9466000a012c2710005008e184800280430af4001401d800609c427f80931a0201aa00cc9df00050036001800d00020c2413883c1057e2ff414980250522043c2fc400d80ba000c00680011cfa1f343f3849f0ef20062006c05d001e000c0008e7d05a617f43a587171196003400e800300020b4c73e85fd0e961c5c465800d0ada1d4c3878749114222ac40287cd093e26040848c47003f005c24f84fb00020b4c01787f0803b000c1848121006900664b489c30422000416985a1071e010a006c01701fe032c6be80eb1baa13ac0348985170900060078000800b000c5b78c3b1339000600287790001002e40287db0f9a027402e40058006) (ReplayFast.packedGroup 0 0x3c800f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h27 h32 h44 h45 h48 h52 h56 h58 h59 h61 h64 h91 h96 h100 h105 h112 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u36 := (R (R (R Z4109 u56 56) u100 100) u120 120)
  have u109 := (R (R (R Z4136 u45 45) u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4162 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1057,(R u70 Z1941 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R Z473 u66 66),Z1277,(R (R Z2270 u100 100) u112 112),Z3388⟩,⟨Z682,Z1499,(R u121 Z2522 121),Z3719⟩,⟨Z884,(R Z1687 u105 105),Z2730,(R (R Z4028 u56 56) u120 120)⟩⟩,⟨⟨(R u70 Z277 70),(R u70 Z1100 70),(R u71 Z2000 71),Z3198⟩,⟨Z532,(R (R u27 Z1345 27) u59 59),(R u48 Z2342 48),Z3470⟩,⟨(R u71 Z723 71),(R u96 Z1522 96),Z2571,Z3786⟩,⟨Z931,(R (R Z1743 u66 66) u100 100),Z2770,Z4052⟩⟩,⟨⟨(R u1 Z386 1),(R u71 Z1144 71),Z2124,(R (R Z3259 u123 123) u125 125)⟩,⟨Z577,(R u96 Z1414 96),(R u48 Z2390 48),Z3569⟩,⟨(R u1 Z795 1),(R u96 Z1569 96),(R (R Z2616 u52 52) u59 59),Z3837⟩,⟨Z986,(R (R Z1794 u67 67) u100 100),(R Z2805 u120 120),Z4088⟩⟩,⟨⟨(R Z443 u2 2),(R u57 (R u27 Z1220 27) 57),(R (R Z2191 u44 44) u59 59),Z3333⟩,⟨(R u6 Z641 6),Z1460,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3633⟩,⟨Z847,(R u96 Z1635 96),Z2682,Z3877⟩,⟨Z1022,(R u109 Z1886 109),Z2849,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4166,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1069 6),Z1952,Z3096⟩,⟨(R u27 Z484 27),(R Z1293 u58 58),(R u109 Z2304 109),Z3415⟩,⟨(R u7 Z694 7),(R u96 Z1508 96),(R u121 Z2529 121),Z3758⟩,⟨(R Z894 u66 66),Z1701,Z2745,Z4032⟩⟩,⟨⟨(R u7 Z295 7),Z1110,Z2005,(R (R Z3207 u122 122) u125 125)⟩,⟨Z554,(R u27 Z1377 27),(R u109 Z2360 109),Z3488⟩,⟨(R u71 Z730 71),Z1532,Z2579,Z3792⟩,⟨(R (R Z949 u67 67) u91 91),(R u36 Z1748 36),Z2784,Z4058⟩⟩,⟨⟨(R u65 Z405 65),(R u71 Z1152 71),(R (R Z2141 u44 44) u58 58),(R u96 Z3294 96)⟩,⟨(R (R Z602 u5 5) u45 45),(R u96 Z1418 96),(R u109 Z2419 109),Z3577⟩,⟨(R u1 Z811 1),(R Z1586 u91 91),Z2623,Z3858⟩,⟨Z992,(R Z1798 u67 67),Z2819,Z4117⟩⟩,⟨⟨Z451,(R u57 (R u27 Z1229 27) 57),Z2201,Z3351⟩,⟨(R u6 Z651 6),Z1471,(R u57 Z2490 57),Z3658⟩,⟨Z858,(R u96 Z1639 96),(R (R Z2698 u100 100) u120 120),Z3881⟩,⟨Z1034,(R u109 Z1895 109),(R Z2855 u120 120),Z4150⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R u6 Z1077 6),(R u7 Z1968 7),(R (R Z3100 u122 122) u123 123)⟩,⟨Z504,(R Z1317 u122 122),(R (R u109 (R Z2323 u105 105) 109) u125 125),Z3433⟩,⟨(R u7 Z701 7),Z1512,Z2541,Z3763⟩,⟨(R u27 Z900 27),Z1710,(R Z2751 u125 125),Z4041⟩⟩,⟨⟨(R u71 Z312 71),(R u7 Z1122 7),(R (R (R (R Z2063 u72 72) u100 100) u112 112) u120 120),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z563,(R u27 Z1384 27),(R u109 Z2365 109),Z3519⟩,⟨(R u48 Z746 48),(R u27 Z1547 27),(R Z2588 u122 122),Z3817⟩,⟨(R Z973 u52 52),(R u36 Z1754 36),Z2788,Z4062⟩⟩,⟨⟨Z421,Z1158,Z2158,Z3317⟩,⟨(R u109 Z616 109),(R Z1425 u91 91),(R u109 Z2424 109),Z3591⟩,⟨(R u65 Z828 65),(R u96 Z1622 96),Z2639,Z3862⟩,⟨Z998,(R (R (R u36 Z1824 36) u44 44) u52 52),Z2824,Z4121⟩⟩,⟨⟨Z459,(R u121 Z1249 121),(R Z2218 u105 105),Z3375⟩,⟨(R u70 Z667 70),(R Z1479 u125 125),(R u57 Z2499 57),Z3697⟩,⟨(R Z868 u2 2),(R u1 Z1649 1),Z2707,Z3885⟩,⟨Z1041,(R u6 Z1915 6),(R u57 Z2927 57),(R (R Z4154 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u70 Z1093 70),(R u7 Z1978 7),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R (R Z526 u67 67) u91 91),(R Z1321 u122 122),(R (R u109 (R Z2328 u105 105) 109) u125 125),Z3443⟩,⟨(R u71 Z714 71),Z1517,(R (R Z2565 u52 52) u58 58),Z3778⟩,⟨(R u27 Z913 27),Z1727,Z2759,Z4045⟩⟩,⟨⟨(R u1 Z373 1),(R u7 Z1129 7),(R u57 Z2078 57),Z3245⟩,⟨Z569,Z1391,Z2382,Z3563⟩,⟨(R u96 Z771 96),(R u27 Z1553 27),(R Z2593 u122 122),Z3825⟩,⟨Z978,Z1783,(R Z2801 u120 120),Z4084⟩⟩,⟨⟨Z433,(R u96 Z1194 96),(R (R Z2167 u105 105) u122 122),Z3321⟩,⟨(R u109 Z625 109),(R Z1452 u61 61),(R u48 Z2437 48),Z3602⟩,⟨(R u65 Z835 65),(R u96 Z1629 96),(R Z2645 u123 123),Z3873⟩,⟨Z1003,Z1879,Z2844,Z4127⟩⟩,⟨⟨(R Z468 u66 66),(R u121 Z1261 121),Z2252,Z3382⟩,⟨(R u70 Z674 70),Z1487,(R u57 Z2506 57),Z3712⟩,⟨Z875,(R u65 Z1676 65),(R Z2725 u61 61),Z4021⟩,⟨(R Z1051 u69 69),(R u6 Z1924 6),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R (R Z4158 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4163 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1063 6),(R u70 Z1949 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨Z474,Z1286,(R (R Z2271 u100 100) u112 112),Z3390⟩,⟨Z686,Z1500,(R u121 Z2523 121),Z3721⟩,⟨Z886,Z1693,Z2736,Z4029⟩⟩,⟨⟨(R u70 Z278 70),(R u70 Z1102 70),(R u71 Z2002 71),Z3204⟩,⟨(R Z551 u44 44),(R (R u27 Z1346 27) u59 59),(R u48 Z2343 48),Z3471⟩,⟨(R u71 Z726 71),(R u96 Z1523 96),Z2573,Z3787⟩,⟨Z937,(R Z1744 u66 66),Z2771,Z4053⟩⟩,⟨⟨(R u65 Z396 65),(R u71 Z1146 71),Z2126,(R (R Z3260 u123 123) u125 125)⟩,⟨Z578,Z1415,(R u48 Z2392 48),Z3572⟩,⟨(R u1 Z798 1),(R u96 Z1570 96),(R (R Z2618 u52 52) u59 59),Z3839⟩,⟨Z987,(R (R Z1795 u67 67) u100 100),Z2806,Z4089⟩⟩,⟨⟨(R Z446 u2 2),(R u57 Z1223 57),(R (R Z2193 u44 44) u59 59),Z3335⟩,⟨(R u6 Z644 6),Z1462,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3635⟩,⟨Z849,(R u96 Z1636 96),Z2688,Z3878⟩,⟨(R Z1025 u5 5),(R u109 Z1889 109),Z2850,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4167,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1071 6),Z1958,Z3097⟩,⟨(R u27 Z490 27),(R Z1294 u58 58),(R u109 Z2306 109),Z3417⟩,⟨(R u7 Z695 7),(R u96 Z1509 96),(R u121 Z2531 121),Z3759⟩,⟨(R Z895 u66 66),(R u36 Z1704 36),(R Z2747 u125 125),Z4034⟩⟩,⟨⟨(R u7 Z296 7),(R u7 Z1116 7),(R u48 (R u36 Z2016 36) 48),(R (R Z3209 u122 122) u125 125)⟩,⟨Z556,(R u27 Z1378 27),(R u109 Z2361 109),Z3489⟩,⟨(R u71 Z732 71),Z1534,Z2580,Z3803⟩,⟨(R (R Z950 u67 67) u91 91),(R u36 Z1749 36),Z2785,(R (R Z4059 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z408 65),(R u71 Z1153 71),(R (R Z2143 u44 44) u58 58),(R u96 Z3297 96)⟩,⟨(R u109 Z610 109),(R u96 Z1419 96),(R u109 Z2420 109),Z3578⟩,⟨(R u65 Z821 65),(R u96 Z1614 96),Z2626,Z3859⟩,⟨Z993,(R u36 Z1800 36),Z2820,Z4118⟩⟩,⟨⟨Z453,(R u57 (R u27 Z1232 27) 57),Z2203,Z3353⟩,⟨(R u6 Z653 6),(R Z1476 u125 125),(R u57 Z2493 57),Z3661⟩,⟨Z860,Z1640,(R (R Z2699 u100 100) u120 120),Z3882⟩,⟨Z1035,(R Z1901 u69 69),(R Z2856 u120 120),Z4151⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u70 Z1086 70),(R u7 Z1974 7),(R (R Z3101 u122 122) u123 123)⟩,⟨Z507,(R Z1318 u122 122),(R (R u109 (R Z2325 u105 105) 109) u125 125),Z3434⟩,⟨(R u7 Z703 7),Z1513,Z2548,Z3773⟩,⟨Z902,(R Z1718 u2 2),(R Z2752 u125 125),Z4042⟩⟩,⟨⟨(R u71 Z313 71),(R u7 Z1124 7),(R u57 Z2067 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z564,(R u27 Z1385 27),Z2372,Z3524⟩,⟨(R u48 Z752 48),Z1549,(R Z2589 u122 122),Z3818⟩,⟨(R Z975 u52 52),Z1760,Z2796,Z4079⟩⟩,⟨⟨Z424,(R (R (R Z1187 u8 8) u32 32) u56 56),Z2161,Z3318⟩,⟨Z618,Z1428,Z2425,Z3593⟩,⟨(R u65 Z830 65),(R u96 Z1623 96),(R Z2641 u123 123),Z3863⟩,⟨Z999,(R (R (R u36 Z1825 36) u44 44) u52 52),(R Z2829 u56 56),Z4122⟩⟩,⟨⟨Z460,(R u121 Z1251 121),(R (R Z2219 u105 105) u123 123),Z3376⟩,⟨(R u70 Z668 70),(R Z1480 u125 125),(R u57 Z2502 57),Z3707⟩,⟨(R Z870 u2 2),(R u1 Z1650 1),Z2713,Z4015⟩,⟨Z1043,(R u6 Z1920 6),(R u57 Z2928 57),Z4155⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u70 Z1095 70),(R u71 Z1993 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z527,(R u27 Z1328 27),Z2329,Z3445⟩,⟨(R u71 Z717 71),(R u96 Z1518 96),(R (R Z2567 u52 52) u58 58),Z3780⟩,⟨(R u27 Z916 27),Z1736,Z2760,Z4046⟩⟩,⟨⟨(R u1 Z377 1),(R u7 Z1130 7),(R u57 Z2080 57),Z3246⟩,⟨Z574,Z1395,(R u48 Z2387 48),Z3564⟩,⟨(R u96 Z777 96),(R u96 Z1562 96),Z2594,Z3830⟩,⟨Z981,Z1784,(R Z2802 u120 120),Z4085⟩⟩,⟨⟨Z434,(R u96 Z1200 96),(R (R Z2168 u105 105) u122 122),Z3323⟩,⟨(R Z627 u69 69),(R Z1453 u61 61),(R u48 Z2439 48),Z3603⟩,⟨(R u65 Z837 65),(R u96 Z1632 96),(R Z2646 u123 123),Z3874⟩,⟨Z1004,(R u109 Z1880 109),Z2845,(R (R Z4128 u56 56) u120 120)⟩⟩,⟨⟨(R Z469 u66 66),(R Z1263 u91 91),Z2253,Z3384⟩,⟨(R u70 Z676 70),Z1488,Z2511,Z3713⟩,⟨Z878,(R u65 Z1679 65),(R Z2726 u61 61),Z4025⟩,⟨(R Z1053 u69 69),(R u6 Z1925 6),Z3052,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4164 u56 56) u120 120),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1065 6),(R u70 Z1950 70),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨(R u27 Z477 27),(R Z1291 u58 58),(R (R Z2274 u100 100) u112 112),Z3412⟩,⟨(R u7 Z688 7),(R Z1502 u32 32),(R u121 Z2525 121),Z3722⟩,⟨Z889,(R u36 Z1696 36),Z2739,Z4030⟩⟩,⟨⟨(R u70 Z279 70),(R u70 Z1103 70),(R u71 Z2003 71),(R (R Z3205 u122 122) u125 125)⟩,⟨(R Z552 u44 44),(R (R u27 Z1348 27) u59 59),(R u48 Z2345 48),Z3472⟩,⟨(R u71 Z727 71),Z1525,Z2574,Z3789⟩,⟨(R (R Z945 u67 67) u91 91),(R (R Z1745 u66 66) u100 100),(R Z2776 u56 56),Z4056⟩⟩,⟨⟨(R u65 Z399 65),(R u71 Z1148 71),(R (R Z2138 u44 44) u58 58),(R (R Z3263 u123 123) u125 125)⟩,⟨Z579,Z1416,Z2399,Z3574⟩,⟨(R u1 Z802 1),Z1575,(R (R Z2619 u52 52) u59 59),Z3840⟩,⟨Z989,(R (R Z1796 u67 67) u100 100),Z2817,Z4113⟩⟩,⟨⟨Z448,(R u57 Z1225 57),(R (R Z2194 u44 44) u59 59),Z3337⟩,⟨(R u6 Z647 6),Z1466,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3645⟩,⟨Z854,(R u96 Z1637 96),(R (R Z2694 u100 100) u120 120),Z3879⟩,⟨(R Z1027 u5 5),Z1890,(R Z2853 u120 120),Z4148⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u6 Z1074 6),(R u7 Z1965 7),Z3098⟩,⟨(R u27 Z493 27),Z1303,(R u109 Z2311 109),Z3424⟩,⟨(R u7 Z697 7),(R u96 Z1510 96),(R u121 Z2532 121),Z3760⟩,⟨(R Z896 u66 66),(R u36 Z1705 36),(R Z2748 u125 125),Z4037⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u7 Z1118 7),(R u48 (R u36 Z2022 36) 48),Z3211⟩,⟨Z557,(R u27 Z1379 27),(R u109 Z2362 109),Z3491⟩,⟨Z735,(R u27 Z1545 27),Z2583,Z3810⟩,⟨Z951,(R u36 Z1751 36),Z2786,Z4060⟩⟩,⟨⟨(R u65 Z411 65),(R u71 Z1155 71),Z2154,(R u96 Z3303 96)⟩,⟨Z612,(R u96 Z1420 96),(R u109 Z2421 109),Z3579⟩,⟨(R u65 Z824 65),(R u96 Z1617 96),Z2627,Z3860⟩,⟨Z995,(R (R (R u36 Z1820 36) u44 44) u52 52),Z2821,(R (R Z4119 u56 56) u120 120)⟩⟩,⟨⟨Z454,(R u57 Z1234 57),Z2205,Z3372⟩,⟨(R u70 Z661 70),(R Z1477 u125 125),(R u57 Z2496 57),Z3663⟩,⟨Z863,(R u1 Z1644 1),Z2700,Z3883⟩,⟨Z1037,Z1905,(R Z2857 u120 120),Z4152⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R u70 Z1089 70),(R u7 Z1976 7),(R (R Z3102 u122 122) u123 123)⟩,⟨Z513,(R Z1319 u122 122),(R (R u109 Z2326 109) u125 125),Z3437⟩,⟨(R u7 Z704 7),Z1514,(R (R Z2562 u52 52) u58 58),Z3775⟩,⟨Z905,Z1724,Z2753,Z4043⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u7 Z1126 7),(R u57 Z2072 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z566,Z1389,Z2374,Z3545⟩,⟨(R (R Z760 u8 8) u32 32),Z1550,(R Z2591 u122 122),Z3823⟩,⟨(R Z976 u52 52),Z1763,Z2797,Z4080⟩⟩,⟨⟨Z425,Z1190,(R (R Z2164 u105 105) u122 122),Z3319⟩,⟨(R u109 Z619 109),(R Z1450 u61 61),Z2427,Z3596⟩,⟨(R u65 Z832 65),(R u96 Z1626 96),(R Z2642 u123 123),Z3866⟩,⟨Z1001,Z1852,(R Z2830 u56 56),Z4125⟩⟩,⟨⟨Z463,(R u121 Z1252 121),(R (R Z2220 u105 105) u123 123),Z3378⟩,⟨(R u70 Z670 70),Z1481,(R u57 Z2503 57),Z3708⟩,⟨Z872,(R u65 Z1670 65),(R Z2721 u61 61),Z4016⟩,⟨Z1045,(R u6 Z1921 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4156⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u70 Z1097 70),(R u71 Z1997 71),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z528,(R u27 Z1334 27),(R u48 Z2340 48),Z3446⟩,⟨(R u71 Z720 71),(R u96 Z1519 96),Z2568,Z3782⟩,⟨Z925,(R (R Z1741 u66 66) u100 100),Z2761,Z4047⟩⟩,⟨⟨(R u1 Z379 1),(R u71 Z1139 71),(R Z2086 u45 45),Z3257⟩,⟨Z575,(R u96 Z1412 96),(R u48 Z2388 48),Z3566⟩,⟨(R (R Z787 u72 72) u112 112),(R u96 Z1563 96),Z2606,Z3833⟩,⟨Z983,Z1786,(R Z2803 u120 120),(R (R Z4086 u56 56) u120 120)⟩⟩,⟨⟨Z437,(R (R Z1212 u72 72) u120 120),Z2170,Z3328⟩,⟨Z633,(R Z1454 u61 61),(R u48 Z2450 48),Z3613⟩,⟨Z840,(R u96 Z1633 96),Z2675,Z3875⟩,⟨Z1013,(R u109 Z1883 109),Z2846,Z4129⟩⟩,⟨⟨(R Z471 u66 66),Z1269,Z2259,Z3385⟩,⟨(R u70 Z677 70),Z1490,(R u121 Z2516 121),Z3716⟩,⟨Z880,(R u65 Z1682 65),Z2727,Z4026⟩,⟨(R Z1055 u69 69),(R u70 Z1938 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4165,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1067 6),(R u70 Z1951 70),Z3095⟩,⟨(R u27 Z480 27),(R Z1292 u58 58),(R (R Z2275 u100 100) u112 112),Z3413⟩,⟨(R u7 Z691 7),(R Z1505 u32 32),(R u121 Z2528 121),Z3756⟩,⟨(R Z892 u66 66),Z1698,Z2742,Z4031⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1105,(R u71 Z2004 71),(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z553 u44 44),Z1375,Z2348,Z3473⟩,⟨(R u71 Z729 71),Z1526,Z2577,Z3791⟩,⟨(R (R Z948 u67 67) u91 91),Z1746,(R Z2779 u56 56),Z4057⟩⟩,⟨⟨(R u65 Z402 65),(R u71 Z1150 71),(R (R Z2140 u44 44) u58 58),Z3291⟩,⟨Z580,Z1417,Z2401,Z3575⟩,⟨(R u1 Z804 1),Z1576,Z2621,Z3854⟩,⟨Z990,(R (R Z1797 u67 67) u100 100),Z2818,Z4116⟩⟩,⟨⟨Z450,(R u57 Z1226 57),(R (R Z2195 u44 44) u59 59),Z3341⟩,⟨(R u6 Z650 6),Z1468,Z2488,Z3656⟩,⟨Z856,(R u96 Z1638 96),(R (R Z2696 u100 100) u120 120),Z3880⟩,⟨Z1032,(R u109 Z1892 109),(R Z2854 u120 120),(R (R Z4149 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨Z141,(R u6 Z1076 6),(R u7 Z1967 7),(R (R Z3099 u122 122) u123 123)⟩,⟨(R Z496 u3 3),Z1312,(R u109 Z2317 109),Z3425⟩,⟨(R u7 Z700 7),(R u96 Z1511 96),Z2537,Z3762⟩,⟨Z898,(R u36 Z1707 36),(R Z2750 u125 125),Z4038⟩⟩,⟨⟨(R u71 Z311 71),(R u7 Z1120 7),(R (R (R (R Z2062 u72 72) u100 100) u112 112) u120 120),Z3231⟩,⟨Z562,(R u27 Z1383 27),(R u109 Z2363 109),Z3512⟩,⟨Z739,(R u27 Z1546 27),Z2586,Z3816⟩,⟨Z954,(R u36 Z1752 36),Z2787,Z4061⟩⟩,⟨⟨(R Z417 u105 105),(R u71 Z1156 71),Z2156,(R (R Z3311 u112 112) u120 120)⟩,⟨(R u109 Z613 109),Z1421,(R u109 Z2422 109),Z3589⟩,⟨(R u65 Z826 65),(R u96 Z1620 96),Z2630,Z3861⟩,⟨Z996,(R (R (R u36 Z1823 36) u44 44) u52 52),Z2823,Z4120⟩⟩,⟨⟨Z457,(R u57 Z1235 57),(R (R Z2217 u105 105) u123 123),Z3373⟩,⟨(R u70 Z664 70),(R Z1478 u125 125),(R u57 Z2497 57),Z3670⟩,⟨(R Z866 u2 2),(R u1 Z1647 1),Z2704,Z3884⟩,⟨Z1039,(R u6 Z1912 6),(R u57 Z2926 57),Z4153⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R u70 Z1091 70),(R u7 Z1977 7),Z3158⟩,⟨(R (R Z521 u67 67) u91 91),(R Z1320 u122 122),(R (R u109 (R Z2327 u105 105) 109) u125 125),Z3441⟩,⟨(R u7 Z706 7),Z1516,(R (R Z2563 u52 52) u58 58),Z3776⟩,⟨(R u27 Z907 27),Z1725,Z2758,(R (R Z4044 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z370 1),(R u7 Z1127 7),(R u57 Z2074 57),(R (R Z3236 u59 59) u64 64)⟩,⟨Z568,Z1390,(R Z2381 u112 112),Z3550⟩,⟨(R u96 Z768 96),(R u27 Z1552 27),(R Z2592 u122 122),Z3824⟩,⟨(R Z977 u52 52),(R Z1772 u3 3),(R Z2800 u120 120),Z4083⟩⟩,⟨⟨Z431,(R u96 Z1191 96),(R (R Z2166 u105 105) u122 122),Z3320⟩,⟨(R u109 Z622 109),(R Z1451 u61 61),(R Z2433 u112 112),Z3598⟩,⟨(R u65 Z834 65),(R u96 Z1628 96),(R Z2644 u123 123),Z3868⟩,⟨Z1002,(R (R Z1874 u5 5) u45 45),Z2843,Z4126⟩⟩,⟨⟨Z466,(R u121 Z1260 121),(R (R Z2222 u105 105) u123 123),Z3380⟩,⟨(R u70 Z673 70),Z1486,(R u57 Z2505 57),Z3710⟩,⟨Z873,(R u65 Z1673 65),(R Z2722 u61 61),Z4018⟩,⟨Z1048,(R u6 Z1923 6),(R u121 Z2943 121),Z4157⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u70 Z1099 70),(R u71 Z1999 71),(R (R Z3184 u58 58) u64 64)⟩,⟨Z529,(R (R u27 Z1344 27) u59 59),(R u48 Z2341 48),Z3469⟩,⟨(R u71 Z721 71),(R u96 Z1520 96),Z2570,Z3784⟩,⟨Z928,(R (R Z1742 u66 66) u100 100),Z2762,Z4049⟩⟩,⟨⟨(R u1 Z383 1),(R u71 Z1142 71),Z2117,(R (R Z3258 u123 123) u125 125)⟩,⟨Z576,(R u96 Z1413 96),(R u48 Z2389 48),Z3568⟩,⟨Z792,(R u96 Z1564 96),(R (R Z2615 u52 52) u59 59),Z3835⟩,⟨Z984,Z1789,Z2804,Z4087⟩⟩,⟨⟨Z440,Z1216,Z2183,Z3331⟩,⟨(R u6 Z638 6),Z1457,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3620⟩,⟨Z845,(R u96 Z1634 96),Z2677,Z3876⟩,⟨Z1019,Z1884,Z2847,Z4130⟩⟩,⟨⟨(R Z472 u66 66),Z1275,Z2265,Z3386⟩,⟨(R u70 Z679 70),Z1491,(R u121 Z2519 121),Z3718⟩,⟨Z882,(R u65 Z1685 65),Z2729,Z4027⟩,⟨(R Z1056 u69 69),(R u70 Z1940 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4161⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
