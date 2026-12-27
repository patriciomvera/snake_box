import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3195173) (lf 155655) (lf 155655)) (node (lf 15235113123) (lf 14631206964) (lf 15235113123) (lf 15235113123)) (lf 139100905971885) (lf 6376103969)) (node (node (lf 647199) (lf 3162451) (lf 647199) (lf 647199)) (lf 8560118005452542083208) (lf 14295867589) (lf 59930564976683)) (node (node (lf 7822230220957885309060) (lf 3375485) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16040583343) (lf 5436465227) (lf 1144045712696787118)) (node (node (lf 2214830101) (lf 1785991) (lf 2214830101) (lf 2214830101)) (lf 8120639513) (lf 118761685827734) (lf 17249067261))) (node (node (node (lf 1089541) (lf 3359023) (lf 1089541) (lf 1089541)) (node (lf 12148121765) (lf 14362001480) (lf 12148121765) (lf 12148121765)) (lf 17114325151) (lf 1925347)) (node (node (lf 401425) (lf 3162463) (lf 401425) (lf 401425)) (lf 102816082649251) (lf 127008023044291) (lf 1071986469458690218)) (node (node (lf 1253401) (lf 1106053) (lf 1253401) (lf 1253401)) (lf 3557187603) (lf 8781650092566125297862) (lf 2039929)) (node (node (lf 8117414157133615939732) (lf 12080783412) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1531963) (lf 122060556427466) (lf 3482023))) (node (node (node (lf 1368199) (lf 3506487) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 128657222615126) (lf 127005338427555) (lf 127005338427555)) (lf 17248428193) (lf 15906414757)) (node (node (lf 10403094675) (lf 3457383) (lf 10403094675) (lf 10403094675)) (lf 7315365933) (lf 1486246156383641666) (lf 139104127639757)) (node (node (lf 119309428007063) (lf 14362001413) (lf 119309428007063) (lf 119309428007063)) (lf 11363464596172608782356) (lf 1744981) (lf 208915598770268)) (node (node (lf 10671579287) (lf 16644186232) (lf 10671579287) (lf 10671579287)) (lf 102816351084699) (lf 121510733455517) (lf 3244303))) (node (node (node (lf 1417361) (lf 3342661) (lf 1417361) (lf 1417361)) (node (lf 10920724719606218129416) (lf 138555109113976) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 13356277955) (lf 131407277777095)) (node (node (lf 83418980732527781374738436) (lf 3539313) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3154468903) (lf 7315497035) (lf 61030076833839)) (node (node (lf 102815008792731) (lf 1187975) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163456660) (lf 120960574849172) (lf 69826438225983)) (node (node (lf 1335331) (lf 139648178307096) (lf 1335331) (lf 1335331)) (lf 11658900734477227950108) (lf 69825364418639) (lf 3473689)))) (node (node (node (node (lf 548899) (lf 3227943) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 138550545711156) (lf 29140078370853) (lf 29140078370853)) (lf 4228341807) (lf 193520355475488)) (node (node (lf 1433745) (lf 3391829) (lf 1433745) (lf 1433745)) (lf 32438747504683) (lf 56629748359235) (lf 13355938164705535279146)) (node (node (lf 47830836387863) (lf 3473789) (lf 47830836387863) (lf 47830836387863)) (lf 3288719401) (lf 5302214727) (lf 202317522370640)) (node (node (lf 6241361941) (lf 15704580202) (lf 6241361941) (lf 6241361941)) (lf 66524279021593) (lf 119311441764505) (lf 3162371))) (node (node (node (lf 565253) (lf 3260721) (lf 565253) (lf 565253)) (node (lf 56627600613411) (lf 16643981384) (lf 56627600613411) (lf 56627600613411)) (lf 12819341497) (lf 15504007363)) (node (node (lf 1450129) (lf 3375457) (lf 1450129) (lf 1450129)) (lf 837765199746654370) (lf 1035945575395639430) (lf 1941613)) (node (node (lf 31338296188951) (lf 10200743941) (lf 31338296188951) (lf 31338296188951)) (lf 3959840787) (lf 5436448841) (lf 25233924152)) (node (node (lf 4228128799) (lf 1187912) (lf 4228128799) (lf 4228128799)) (lf 11584834534455804051482) (lf 122060489179290) (lf 3178761))) (node (node (node (lf 79790579942186610048679940) (lf 3440955) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035923583015338118) (lf 15436824678) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1153025970829394080) (lf 129757540286628)) (node (node (lf 12013756563) (lf 3441003) (lf 12013756563) (lf 12013756563)) (lf 15906218155) (lf 120410282221763) (lf 1135037413930401964)) (node (node (lf 119307817394313) (lf 15435874309) (lf 119307817394313) (lf 119307817394313)) (lf 103916265447603) (lf 1531274456545771588) (lf 1711436585126035516)) (node (node (lf 14966579351) (lf 17046839422) (lf 14966579351) (lf 14966579351)) (lf 846779546229620890) (lf 139103053717661) (lf 3391763))) (node (node (node (lf 1679493) (lf 3342663) (lf 1679493) (lf 1679493)) (lf 101716705222823) (lf 15235342531) (lf 1071984270166999206)) (node (node (lf 117108257235091) (lf 3473779) (lf 117108257235091) (lf 117108257235091)) (lf 7449468967) (lf 6241755205) (lf 69826438291503)) (node (node (lf 120409073885339) (lf 11275395112) (lf 120409073885339) (lf 120409073885339)) (lf 4228177943) (lf 52232641372183) (lf 1720444884026638398)) (node (node (lf 2886000675) (lf 116559507521576) (lf 2886000675) (lf 2886000675)) (lf 12685107357) (lf 140202699612375) (lf 3195163)))) (node (node (node (node (lf 1597573) (lf 3457321) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 117660227125306) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705567) (lf 1859683)) (node (node (lf 1695879) (lf 3539285) (lf 1695879) (lf 1695879)) (lf 58827831861283) (lf 47834057990211) (lf 131407546245323)) (node (node (lf 84023517438318590189256710) (lf 3383707) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11879702701) (lf 7449862223) (lf 202317522141232)) (node (node (lf 12684861595) (lf 16912539772) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 119311374647448) (lf 3227907))) (node (node (node (lf 1613957) (lf 3424565) (lf 1613957) (lf 1613957)) (node (lf 3154436131) (lf 14631469140) (lf 3154436131) (lf 3154436131)) (lf 12819243169) (lf 15906709731)) (node (node (lf 1812111379) (lf 3490145) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 12101424440460528091144) (lf 68726792478797)) (node (node (lf 10330428896601853558792) (lf 12080021509) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12550824099) (lf 14027440272) (lf 141303956054201)) (node (node (lf 6375596059) (lf 14362484822) (lf 6375596059) (lf 6375596059)) (lf 105016045559987) (lf 6241820701) (lf 3178765))) (node (node (node (lf 756683911430455428) (lf 3309885) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 31339370061863) (lf 17047437438) (lf 31339370061863) (lf 31339370061863)) (lf 4765294659) (lf 56631493189671)) (node (node (lf 46730922074131) (lf 3162479) (lf 46730922074131) (lf 46730922074131)) (lf 15906218149) (lf 129206509461699) (lf 7449960527)) (node (node (lf 7969822186296669536392) (lf 16643981317) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996995733) (lf 1531274456545656852) (lf 139104127525053)) (node (node (lf 2214846493) (lf 10201137176) (lf 2214846493) (lf 2214846493)) (lf 33539064504349) (lf 1135028616763637916) (lf 3227925))) (node (node (node (lf 918828892453732484) (lf 3457353) (lf 918828892453732484) (lf 918828892453732484)) (lf 128104984289445) (lf 46734143692867) (lf 1071983720075411622)) (node (node (lf 99516339658901) (lf 3408249) (lf 99516339658901) (lf 99516339658901)) (lf 11879702695) (lf 13758980293) (lf 131407411994799)) (node (node (lf 120409073868947) (lf 12483354682) (lf 120409073868947) (lf 120409073868947)) (lf 1396149973103722518) (lf 1540282755446259734) (lf 141304358756543)) (node (node (lf 87650737709102135901454371) (lf 128654135607336) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021045) (lf 140202699579599) (lf 3211553)))) (node (node (node (node (lf 1335443) (lf 3195179) (lf 1335443) (lf 1335443)) (node (lf 12148056227) (lf 136351925076026) (lf 12148056227) (lf 12148056227)) (lf 12819325103) (lf 7181459523)) (node (node (lf 927837191354318982) (lf 3473751) (lf 927837191354318982) (lf 927837191354318982)) (lf 129204361732267) (lf 98531217785703672605851654) (lf 131407411962027)) (node (node (lf 711652314142883974) (lf 3506559) (lf 711652314142883974) (lf 711652314142883974)) (lf 1466419) (lf 16040714443) (lf 679987)) (node (node (lf 14832378013) (lf 10201735192) (lf 14832378013) (lf 14832378013)) (lf 16711622825) (lf 122610379350219) (lf 3326211))) (node (node (node (lf 319495) (lf 3359031) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 138552693194836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12685025441) (lf 15235326117)) (node (node (lf 5570224147) (lf 3342691) (lf 5570224147) (lf 5570224147)) (lf 4094042157) (lf 1477224663142137864) (lf 13429788191944845393964)) (node (node (lf 101715094462613) (lf 589829) (lf 101715094462613) (lf 101715094462613)) (lf 33538661834773) (lf 5704933395) (lf 140754200232120)) (node (node (lf 10805829787) (lf 15436226662) (lf 10805829787) (lf 10805829787)) (lf 103916399583387) (lf 68725718556701) (lf 3293453))) (node (node (node (lf 368669) (lf 3490115) (lf 368669) (lf 368669)) (node (lf 31339370061833) (lf 139653412798566) (lf 31339370061833) (lf 31339370061833)) (lf 5033746499) (lf 1612345298024710182)) (node (node (lf 46731190542357) (lf 3441009) (lf 46731190542357) (lf 46731190542357)) (lf 3288719403) (lf 1053955576194228418) (lf 7449927727)) (node (node (lf 32437673631771) (lf 17046683653) (lf 32437673631771) (lf 32437673631771)) (lf 846777897163571364) (lf 121510330671253) (lf 1153060608667254972)) (node (node (lf 10805829789) (lf 126454038577176) (lf 10805829789) (lf 10805829789)) (lf 68723570810925) (lf 8523604055) (lf 3277079))) (node (node (node (lf 253959) (lf 3195211) (lf 253959) (lf 253959)) (lf 128104984289417) (lf 11953868503918561476612) (lf 16712016041)) (node (node (lf 6641530511650192507012) (lf 3506553) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226795) (lf 15906480325) (lf 140203773452463)) (node (node (lf 2214830107) (lf 14228185172) (lf 2214830107) (lf 2214830107)) (lf 3825639449) (lf 122609976533143) (lf 140754602934462)) (node (node (lf 15235063971) (lf 102266661453876) (lf 15235063971) (lf 15235063971)) (lf 12685058205) (lf 1144036915530088606) (lf 3359011))))) (node (node (node (node (node (lf 548871) (lf 3227941) (lf 548871) (lf 548871)) (node (lf 8338730055520019054755) (lf 126455917625396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971869) (lf 6376005665)) (node (node (lf 647215) (lf 3195219) (lf 647215) (lf 647215)) (lf 8560118009301034123400) (lf 954875284410613892) (lf 61030076801067)) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (lf 8781505959783715651750) (lf 5436465223) (lf 1144045712428351662)) (node (node (lf 4093911069) (lf 15435874311) (lf 4093911069) (lf 4093911069)) (lf 31339638497305) (lf 999917878962077846) (lf 17249067257))) (node (node (node (lf 73733) (lf 3457327) (lf 73733) (lf 73733)) (node (lf 6641602578041397330052) (lf 1785928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551866543) (lf 1859779)) (node (node (lf 663569) (lf 3277151) (lf 663569) (lf 663569)) (lf 129204361715875) (lf 127008023109831) (lf 1071986469458493610)) (node (node (lf 18143619768341) (lf 1187845) (lf 18143619768341) (lf 18143619768341)) (lf 483379) (lf 5436465225) (lf 3080313)) (node (node (lf 1302559) (lf 12482723857) (lf 1302559) (lf 1302559)) (lf 34638710399019) (lf 122060556427418) (lf 3514795))) (node (node (node (lf 1630343) (lf 3522871) (lf 1630343) (lf 1630343)) (node (lf 783718705347707014) (lf 136353804124246) (lf 783718705347707014) (lf 783718705347707014)) (lf 855787295642878112) (lf 129757943185604)) (node (node (lf 12013707411) (lf 3506535) (lf 12013707411) (lf 12013707411)) (lf 11879686315) (lf 113813212455107) (lf 139104127639725)) (node (node (lf 119307817394325) (lf 14362386518) (lf 119307817394325) (lf 119307817394325)) (lf 11363446580124630417428) (lf 51132995625029) (lf 208915598770236)) (node (node (lf 12819095707) (lf 16912449553) (lf 12819095707) (lf 12819095707)) (lf 855787295844221098) (lf 139103053766861) (lf 3260687))) (node (node (node (lf 1679505) (lf 3162439) (lf 1679505) (lf 1679505)) (node (lf 97318121824421) (lf 139654620758136) (lf 97318121824421) (lf 97318121824421)) (lf 13624713411) (lf 128108608413863)) (node (node (lf 83418980840616371454885892) (lf 3359091) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228243499) (lf 5436448837) (lf 69826438324303)) (node (node (lf 120407194837147) (lf 10200743943) (lf 120407194837147) (lf 120407194837147)) (lf 4228325415) (lf 1761367) (lf 210015244632158)) (node (node (lf 2617548835) (lf 98967321215016) (lf 2617548835) (lf 2617548835)) (lf 11658900734477227884572) (lf 69825364418591) (lf 3490073)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309863) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10773096719422698307588) (lf 139650057355316) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 4228341791) (lf 1585318752055590944)) (node (node (lf 1695889) (lf 3424597) (lf 1695889) (lf 1695889)) (lf 32438613270563) (lf 47834058006599) (lf 13355929156955920744490)) (node (node (lf 5838675991) (lf 3506557) (lf 5838675991) (lf 5838675991)) (lf 3288703017) (lf 6375989323) (lf 202317522370608)) (node (node (lf 6241624093) (lf 16643981319) (lf 6241624093) (lf 6241624093)) (lf 12416622761) (lf 136903762043033) (lf 3187075))) (node (node (node (lf 1122437) (lf 3309873) (lf 1122437) (lf 1122437)) (node (lf 3154452519) (lf 16912449608) (lf 3154452519) (lf 3154452519)) (lf 17248542909) (lf 15504007331)) (node (node (lf 1712273) (lf 3408225) (lf 1712273) (lf 1712273)) (lf 1053937981860438178) (lf 1035945575865442438) (lf 8389501035)) (node (node (lf 18143619751945) (lf 10201636888) (lf 18143619751945) (lf 18143619751945)) (lf 12550840499) (lf 5436448841) (lf 25233924152)) (node (node (lf 6375612447) (lf 14227767313) (lf 6375612447) (lf 6375612447)) (lf 11584834534455803985946) (lf 1810525) (lf 3211529))) (node (node (node (lf 79791760533807327459983364) (lf 3522875) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 15705260138) (lf 1384489) (lf 1384489)) (lf 1153025970560958624) (lf 129757942939812)) (node (node (lf 801725406134829203) (lf 3457387) (lf 801725406134829203) (lf 801725406134829203)) (lf 11879686309) (lf 129206375243971) (lf 1957999)) (node (node (lf 6789122479188201341064) (lf 15436128358) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973740197) (lf 1531274456545771540) (lf 141304224653533)) (node (node (lf 14966841503) (lf 92369177608216) (lf 14966841503) (lf 14966841503)) (lf 855786745484361882) (lf 1135028616763703500) (lf 3522835))) (node (node (node (lf 1417373) (lf 3375433) (lf 1417373) (lf 1417373)) (lf 97318121824393) (lf 15235375299) (lf 8781695141208057757862)) (node (node (lf 99516339626131) (lf 3506547) (lf 99516339626131) (lf 99516339626131)) (lf 7449600047) (lf 7315497029) (lf 110621361574202983892762670)) (node (node (lf 102815008776339) (lf 12080021511) (lf 102815008776339) (lf 102815008776339)) (lf 1396149973103820838) (lf 1540282755446358086) (lf 1720444884026638398)) (node (node (lf 3422871587) (lf 117659019165736) (lf 3422871587) (lf 3422871587)) (lf 16980091067) (lf 122610245099679) (lf 3244315)))) (node (node (node (node (lf 1204359) (lf 3506473) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 14631256122) (lf 99517145063587) (lf 99517145063587)) (lf 8523341871) (lf 7181492323)) (node (node (lf 1433759) (lf 3359063) (lf 1433759) (lf 1433759)) (lf 10994520702001000833058) (lf 56630687883331) (lf 131407546245291)) (node (node (lf 118207768879251) (lf 3408255) (lf 118207768879251) (lf 118207768879251)) (lf 11879702697) (lf 14966989007) (lf 202317387923504)) (node (node (lf 14832345243) (lf 17046683655) (lf 14832345243) (lf 14832345243)) (lf 136901614280873) (lf 1117012018962530456) (lf 3260675))) (node (node (node (lf 1105927) (lf 3473717) (lf 1105927) (lf 1105927)) (node (lf 56628003266595) (lf 126458065109076) (lf 56628003266595) (lf 56628003266595)) (lf 17248542897) (lf 15638225093)) (node (node (lf 3422724115) (lf 3514795) (lf 3422724115) (lf 3422724115)) (lf 3020251173) (lf 12101424440460528091144) (lf 68726792478765)) (node (node (lf 10330428900450345598984) (lf 12080685108) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12550824083) (lf 14027423888) (lf 136904835801273)) (node (node (lf 4228112407) (lf 1785873) (lf 4228112407) (lf 4228112407)) (lf 105016045559963) (lf 8389369933) (lf 3195149))) (node (node (node (lf 237585) (lf 3277119) (lf 237585) (lf 237585)) (node (lf 26940786663433) (lf 128658296356966) (lf 26940786663433) (lf 26940786663433)) (lf 5033730115) (lf 1612349146651181126)) (node (node (lf 46731190509587) (lf 3285391) (lf 46731190509587) (lf 46731190509587)) (lf 15906349229) (lf 129207314800843) (lf 7449960495)) (node (node (lf 7969822190145161576584) (lf 16644087928) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 99517816152213) (lf 121510599237829) (lf 140754468831452)) (node (node (lf 2214846489) (lf 116558433779736) (lf 2214846489) (lf 2214846489)) (lf 68723570860085) (lf 1135028616360984732) (lf 3277077))) (node (node (node (lf 253969) (lf 3490121) (lf 253969) (lf 253969)) (lf 128105521160357) (lf 46734412128323) (lf 16712016103)) (node (node (lf 117108525703317) (lf 3424633) (lf 117108525703317) (lf 117108525703317)) (lf 12819243183) (lf 14832738507) (lf 140203773485263)) (node (node (lf 837756402579759250) (lf 589831) (lf 837756402579759250) (lf 837756402579759250)) (lf 1396149972701069334) (lf 122610110881991) (lf 140203773386943)) (node (node (lf 11208532131) (lf 136350717116456) (lf 11208532131) (lf 11208532131)) (lf 139100906021037) (lf 140202699579551) (lf 3244321)))) (node (node (node (node (lf 1597587) (lf 3244331) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 138550948364346) (lf 99517413531813) (lf 99517413531813)) (lf 12819325087) (lf 7181459491)) (node (node (lf 1187857) (lf 3490135) (lf 1187857) (lf 1187857)) (lf 102815948431523) (lf 98531217821735768159698950) (lf 131407411765419)) (node (node (lf 963853893275631750) (lf 3539327) (lf 963853893275631750) (lf 963853893275631750)) (lf 434227) (lf 14966972615) (lf 203416228479026)) (node (node (lf 12684861589) (lf 11274616849) (lf 12684861589) (lf 12684861589)) (lf 16711622809) (lf 122610379350171) (lf 3350935))) (node (node (node (lf 581639) (lf 3408183) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 139652204838996) (lf 96218610196643) (lf 96218610196643)) (lf 17248526513) (lf 15906709701)) (node (node (lf 5570256915) (lf 3359079) (lf 5570256915) (lf 5570256915)) (lf 7315267629) (lf 1663051) (lf 16980484331)) (node (node (lf 119307280507029) (lf 1089608) (lf 119307280507029) (lf 119307280507029)) (lf 33538930286613) (lf 5839151171) (lf 136904768684216)) (node (node (lf 10805829783) (lf 15704342545) (lf 10805829783) (lf 10805829783)) (lf 105015911276715) (lf 12839492372788570325020) (lf 3326221))) (node (node (node (lf 630813) (lf 3178821) (lf 630813) (lf 630813)) (node (lf 10920724719606218145828) (lf 136355146301546) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5570617411) (lf 1612349146650951718)) (node (node (lf 46732801155093) (lf 3457393) (lf 46732801155093) (lf 46732801155093)) (lf 3288719399) (lf 1679437) (lf 8523735119)) (node (node (lf 32437673615379) (lf 17046741118) (lf 32437673615379) (lf 32437673615379)) (lf 846777897163571348) (lf 120960776315076) (lf 139104060407996)) (node (node (lf 10805829785) (lf 128653061865496) (lf 10805829785) (lf 10805829785)) (lf 68723570810909) (lf 6376054815) (lf 3375385))) (node (node (node (lf 385031) (lf 3244363) (lf 385031) (lf 385031)) (lf 6789194545579406164104) (lf 117111747289283) (lf 136355080093864)) (node (node (lf 7822122132367603810436) (lf 3539321) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452267) (lf 15906611405) (lf 1144045712696983758)) (node (node (lf 1946378261) (lf 14362001415) (lf 1946378261) (lf 1946378261)) (lf 8120639541) (lf 122060287959238) (lf 1153061708313116862)) (node (node (lf 11476983971) (lf 12080185396) (lf 11476983971) (lf 11476983971)) (lf 16980091061) (lf 1144036915530023070) (lf 3391779))))) (node (node (node (node (node (lf 286739) (lf 3309861) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 128654940913716) (lf 1351717) (lf 1351717)) (lf 9298010295745849426076) (lf 6241787937)) (node (node (lf 9961593105864873607174) (lf 3227987) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560118009301034107016) (lf 1630279) (lf 13355938164705535475786)) (node (node (lf 1677910035) (lf 3416479) (lf 1677910035) (lf 1677910035)) (lf 1450033) (lf 6376005711) (lf 7449976913)) (node (node (lf 6241394717) (lf 15436144742) (lf 6241394717) (lf 6241394717)) (lf 66524279119913) (lf 122060220711062) (lf 17249050873))) (node (node (node (lf 172037) (lf 3178801) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 15435874376) (lf 1368103) (lf 1368103)) (lf 140200551866527) (lf 1859747)) (node (node (lf 1187977) (lf 3318163) (lf 1187977) (lf 1187977)) (lf 129205167055019) (lf 963883583311200390) (lf 1062978719843958954)) (node (node (lf 13745439023113) (lf 1089553) (lf 13745439023113) (lf 13745439023113)) (lf 417827) (lf 5436465225) (lf 25233924152)) (node (node (lf 2214846491) (lf 12483436602) (lf 2214846491) (lf 2214846491)) (lf 34638710399003) (lf 999920078253801626) (lf 3547567))) (node (node (node (lf 1122313) (lf 3359035) (lf 1122313) (lf 1122313)) (node (lf 1035920284480454790) (lf 138552827412566) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1153025970829459632) (lf 129757943185572)) (node (node (lf 10403111059) (lf 3539303) (lf 10403111059) (lf 10403111059)) (lf 11611234469) (lf 120410416455883) (lf 16980484301)) (node (node (lf 119307280490633) (lf 1785861) (lf 119307280490633) (lf 119307280490633)) (lf 11363464594523139899412) (lf 51132995624981) (lf 208915598639164)) (node (node (lf 14966579355) (lf 16912621692) (lf 14966579355) (lf 14966579355)) (lf 855787295844221082) (lf 139103053766813) (lf 3293455))) (node (node (node (lf 1286277) (lf 3211591) (lf 1286277) (lf 1286277)) (node (lf 101716168335525) (lf 139654889193596) (lf 101716168335525) (lf 101716168335525)) (lf 15235326147) (lf 131407143526599)) (node (node (lf 86321931657363) (lf 3391859) (lf 86321931657363) (lf 86321931657363)) (lf 7449468971) (lf 6241787981) (lf 69826438324271)) (node (node (lf 102814874558611) (lf 10201653272) (lf 102814874558611) (lf 102814874558611)) (lf 4228276247) (lf 52232641470535) (lf 210015244632126)) (node (node (lf 2885984291) (lf 102265856147496) (lf 2885984291) (lf 2885984291)) (lf 12685107381) (lf 12913288357382309134366) (lf 3522841)))) (node (node (node (node (lf 1204357) (lf 3408169) (lf 1204357) (lf 1204357)) (node (lf 10773132750418740527108) (lf 12482838586) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 8523341883) (lf 193520355377184)) (node (node (lf 1302663) (lf 3473749) (lf 1302663) (lf 1302663)) (lf 58827831877675) (lf 56630151028807) (lf 13355938164155175485482)) (node (node (lf 5838659603) (lf 3539325) (lf 5838659603) (lf 5838659603)) (lf 11215841098488869093392) (lf 6375989319) (lf 1657385143260282928)) (node (node (lf 10805813403) (lf 16644104312) (lf 10805813403) (lf 10805813403)) (lf 12416622745) (lf 136903762026649) (lf 3195139))) (node (node (node (lf 1220741) (lf 3375413) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 17046683720) (lf 56628003282983) (lf 56628003282983)) (lf 12819308721) (lf 15772442819)) (node (node (lf 1204243) (lf 3440993) (lf 1204243) (lf 1204243)) (lf 1053944578930204834) (lf 44535120453701) (lf 7315742797)) (node (node (lf 31337759285257) (lf 11274616837) (lf 31337759285257) (lf 31337759285257)) (lf 12148170915) (lf 663629) (lf 141303956185305)) (node (node (lf 2080595991) (lf 14228267092) (lf 2080595991) (lf 2080595991)) (lf 11584825526706189451290) (lf 6241820749) (lf 3227913))) (node (node (node (lf 79791760605864921497911300) (lf 3178813) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 16644784248) (lf 26940786663461) (lf 26940786663461)) (lf 1153024871049330848) (lf 1892455)) (node (node (lf 1220629) (lf 3178861) (lf 1220629) (lf 1220629)) (lf 15906250925) (lf 129207314784459) (lf 7449960551)) (node (node (lf 7969714099905612644488) (lf 15704342533) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973740181) (lf 1531270608053633044) (lf 141304224653501)) (node (node (lf 8191210140627843104918) (lf 98966247473176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1548349) (lf 995415378645057692) (lf 3178773))) (node (node (node (lf 1679517) (lf 3408201) (lf 1679517) (lf 1679517)) (lf 128104984289447) (lf 1017924579749298371) (lf 1044962122311188646)) (node (node (lf 117108525670547) (lf 3252619) (lf 117108525670547) (lf 117108525670547)) (lf 91277957943850287122169894) (lf 7315628109) (lf 140203773485287)) (node (node (lf 120407194820755) (lf 12080701492) (lf 120407194820755) (lf 120407194820755)) (lf 1396149973103820822) (lf 1540282755446358038) (lf 141304358887647)) (node (node (lf 6644097059) (lf 14631108648) (lf 6644097059) (lf 6644097059)) (lf 103916399665325) (lf 140202699612367) (lf 3277083)))) (node (node (node (node (lf 1335431) (lf 3522857) (lf 1335431) (lf 1335431)) (node (lf 11342749859) (lf 126456320278586) (lf 11342749859) (lf 11342749859)) (lf 8523341855) (lf 6913024067)) (node (node (lf 1695903) (lf 3408215) (lf 1695903) (lf 1695903)) (lf 10994736874783114616866) (lf 56630687948871) (lf 130307900137643)) (node (node (lf 118208171548823) (lf 3441023) (lf 118208171548823) (lf 118208171548823)) (lf 11879686313) (lf 13893198023) (lf 811091)) (node (node (lf 10805813397) (lf 17046757502) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 136354006220952) (lf 3285391))) (node (node (node (lf 73735) (lf 3506485) (lf 73735) (lf 73735)) (node (lf 6912532515) (lf 128657088397396) (lf 6912532515) (lf 6912532515)) (lf 17248542881) (lf 15638225061)) (node (node (lf 5570207763) (lf 3195235) (lf 5570207763) (lf 5570207763)) (lf 4094009387) (lf 1477220814650114056) (lf 8389501005)) (node (node (lf 10330428900450345582600) (lf 12482723845) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 837768498751226002) (lf 5839167571) (lf 140754200363224)) (node (node (lf 6375596055) (lf 1786001) (lf 6375596055) (lf 6375596055)) (lf 103916399648939) (lf 8389369885) (lf 3244301))) (node (node (node (lf 368657) (lf 3350935) (lf 368657) (lf 368657)) (node (lf 31338833174537) (lf 136354877866086) (lf 31338833174537) (lf 31338833174537)) (lf 5570601027) (lf 1612349146651181094)) (node (node (lf 46732801122323) (lf 3375473) (lf 46732801122323) (lf 46732801122323)) (lf 8707709976289488486564) (lf 129207314768067) (lf 8523735143)) (node (node (lf 7969822190145161560200) (lf 16912449541) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916265447589) (lf 121510599237781) (lf 140754468831420)) (node (node (lf 2214830105) (lf 117657945423896) (lf 2214830105) (lf 2214830105)) (lf 68723570860077) (lf 1826911) (lf 3211543))) (node (node (node (lf 385041) (lf 3539273) (lf 385041) (lf 385041)) (lf 128104447385737) (lf 46734412161093) (lf 15638257833)) (node (node (lf 117110136316053) (lf 3449251) (lf 117110136316053) (lf 117110136316053)) (lf 16040468655) (lf 15906480331) (lf 140203773485231)) (node (node (lf 981871590655615122) (lf 1105992) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 122610110881943) (lf 140754603065566)) (node (node (lf 11476967587) (lf 138549740404776) (lf 11476967587) (lf 11476967587)) (lf 139100906021021) (lf 1144036915530088654) (lf 3277089)))) (node (node (node (node (lf 1597603) (lf 3260715) (lf 1597603) (lf 1597603)) (node (lf 11611218085) (lf 139650460008506) (lf 11611218085) (lf 11611218085)) (lf 17114325179) (lf 13060772241828601151522)) (node (node (lf 139273) (lf 3539287) (lf 139273) (lf 139273)) (lf 129204227498147) (lf 118211393151171) (lf 129207851638955)) (node (node (lf 963857191877664902) (lf 1105925) (lf 963857191877664902) (lf 963857191877664902)) (lf 3959857203) (lf 16040714439) (lf 1859763)) (node (node (lf 14832345237) (lf 11275477032) (lf 14832345237) (lf 14832345237)) (lf 136901614182553) (lf 121510733373595) (lf 3416479))) (node (node (node (lf 1122439) (lf 3424567) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 14631485526) (lf 127004935774371) (lf 127004935774371)) (lf 17248526497) (lf 15906709669)) (node (node (lf 82814444134824463330082835) (lf 3408231) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4094009381) (lf 58829174317131) (lf 15906726093)) (node (node (lf 119307817394327) (lf 14227767301) (lf 119307817394327) (lf 119307817394327)) (lf 33538661720085) (lf 5839151123) (lf 2072701)) (node (node (lf 12819112095) (lf 15704662122) (lf 12819112095) (lf 12819112095)) (lf 105015911276699) (lf 121510733455565) (lf 3162383))) (node (node (node (lf 9887797121271134814212) (lf 3195205) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920724715757726105608) (lf 138554169589866) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 6644359235) (lf 13208364209366475784230)) (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (lf 4228259887) (lf 5167996997) (lf 8523735087)) (node (node (lf 1270031589472165906) (lf 1187847) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 828761849185206420) (lf 120960776315028) (lf 1153060608667254972)) (node (node (lf 10805813401) (lf 136349643374616) (lf 10805813401) (lf 10805813401)) (lf 11658617006051033448476) (lf 8523604047) (lf 3408153))) (node (node (node (lf 647175) (lf 3342667) (lf 647175) (lf 647175)) (lf 8560118009301034123428) (lf 13758931139) (lf 1925227)) (node (node (lf 7822230218758660702340) (lf 3187075) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12819226791) (lf 8707854109071898132676) (lf 1144045712696983726)) (node (node (lf 4093878299) (lf 14362402902) (lf 4093878299) (lf 4093878299)) (lf 3825541145) (lf 999917878962077846) (lf 140203706269886)) (node (node (lf 12013854883) (lf 116560312827956) (lf 12013854883) (lf 12013854883)) (lf 16980091053) (lf 1144036915261587614) (lf 3457315))))) (node (node (node (node (node (lf 548883) (lf 3211559) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 136351522422836) (lf 29139809902627) (lf 29139809902627)) (lf 1564735) (lf 193520355475536)) (node (node (lf 1302673) (lf 3375445) (lf 1302673) (lf 1302673)) (lf 1400875) (lf 47833655337027) (lf 13355938164705535475754)) (node (node (lf 2080579607) (lf 3441021) (lf 2080579607) (lf 2080579607)) (lf 3288719405) (lf 7449747535) (lf 7449976881)) (node (node (lf 4093878293) (lf 15704342535) (lf 4093878293) (lf 4093878293)) (lf 66524279119897) (lf 136903762043093) (lf 141304291885304))) (node (node (node (lf 303109) (lf 3211569) (lf 303109) (lf 303109)) (node (lf 2751782947) (lf 15704342600) (lf 2751782947) (lf 2751782947)) (lf 1144019321196232862) (lf 15772475619)) (node (node (lf 1319057) (lf 3342687) (lf 1319057) (lf 1319057)) (lf 129205167022243) (lf 1035941177349128326) (lf 1071985919098699946)) (node (node (lf 18143619768329) (lf 1187973) (lf 18143619768329) (lf 18143619768329)) (lf 417811) (lf 663631) (lf 25233924152)) (node (node (lf 2214846487) (lf 589841) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051498) (lf 120960977551514) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 3391803) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035923583082487942) (lf 139652339056726) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1153025970829459616) (lf 127558517031076)) (node (node (lf 12013723795) (lf 3391851) (lf 12013723795) (lf 12013723795)) (lf 12684992683) (lf 129206509478091) (lf 16980484269)) (node (node (lf 119309428007061) (lf 1785989) (lf 119309428007061) (lf 119309428007061)) (lf 11363464596172608667668) (lf 46734814781461) (lf 1711436585126035516)) (node (node (lf 12819095703) (lf 17046683665) (lf 12819095703) (lf 12819095703)) (lf 855787295844155546) (lf 139103053717709) (lf 3326223))) (node (node (node (lf 1417349) (lf 3227975) (lf 1417349) (lf 1417349)) (lf 128104447402149) (lf 13624729795) (lf 1071984270166999238)) (node (node (lf 99516071190675) (lf 3424627) (lf 99516071190675) (lf 99516071190675)) (lf 4228243495) (lf 7315529805) (lf 69826438291535)) (node (node (lf 120407060603027) (lf 11274616839) (lf 120407060603027) (lf 120407060603027)) (lf 3422871575) (lf 47834326425623) (lf 210015244501054)) (node (node (lf 6644080675) (lf 11274879016) (lf 6644080675) (lf 6644080675)) (lf 12685107373) (lf 122610245099727) (lf 3162395)))) (node (node (node (node (lf 1335429) (lf 3424553) (lf 1335429) (lf 1335429)) (node (lf 10773132750418941878276) (lf 116560715481146) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 69823216705583) (lf 193520221159456)) (node (node (lf 1433735) (lf 3490133) (lf 1433735) (lf 1433735)) (lf 58827831894059) (lf 56630687899719) (lf 131407546245347)) (node (node (lf 5838725143) (lf 3359103) (lf 5838725143) (lf 5838725143)) (lf 97318524526761) (lf 7449731143) (lf 1657385143260282928)) (node (node (lf 10537361557) (lf 16912449543) (lf 10537361557) (lf 10537361557)) (lf 16711622837) (lf 136354006221012) (lf 3219847))) (node (node (node (lf 1351813) (lf 3391797) (lf 1351813) (lf 1351813)) (node (lf 6912548903) (lf 117661971955796) (lf 6912548903) (lf 6912548903)) (lf 17248542905) (lf 15772442787)) (node (node (lf 1543675923) (lf 3473761) (lf 1543675923) (lf 1543675923)) (lf 1053944579064422562) (lf 1477224663142154308) (lf 7315742765)) (node (node (lf 10330428900450345598996) (lf 11275378728) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12148170899) (lf 663625) (lf 141303956185273)) (node (node (lf 4228112411) (lf 14362001425) (lf 4228112411) (lf 4228112411)) (lf 11584834533905444192282) (lf 8389369941) (lf 3293449))) (node (node (node (lf 684626317392527492) (lf 3277117) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 22542605918217) (lf 16913219708) (lf 22542605918217) (lf 22542605918217)) (lf 1597507) (lf 61029808365639)) (node (node (lf 29138736029715) (lf 3309933) (lf 29138736029715) (lf 29138736029715)) (lf 12684992677) (lf 120410416439491) (lf 8523735147)) (node (node (lf 7969822190145161576596) (lf 15704563818) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103915996995749) (lf 12544200348022960848916) (lf 141304224522429)) (node (node (lf 1318945) (lf 102264782405656) (lf 1318945) (lf 1318945)) (lf 33539064504365) (lf 1135028616763703452) (lf 3195157))) (node (node (node (lf 1679533) (lf 3424585) (lf 1679533) (lf 1679533)) (lf 128105521160359) (lf 1613893) (lf 1071984270166769830)) (node (node (lf 117110136283283) (lf 3375481) (lf 117110136283283) (lf 117110136283283)) (lf 11879702699) (lf 100344827939109294114947140) (lf 131407411994831)) (node (node (lf 120409073901723) (lf 12482723847) (lf 120409073901723) (lf 120409073901723)) (lf 1396146674166186006) (lf 1540278906820018198) (lf 141304358887615)) (node (node (lf 6644129827) (lf 126455112319016) (lf 6644129827) (lf 6644129827)) (lf 103916399665309) (lf 140202699612319) (lf 3178785)))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 1597575) (lf 1597575)) (node (lf 11611185315) (lf 128655343566906) (lf 11611185315) (lf 11611185315)) (lf 11732696719070832476190) (lf 6913024035)) (node (node (lf 1695919) (lf 3424599) (lf 1695919) (lf 1695919)) (lf 102816082665643) (lf 98530627489893313900199942) (lf 131407411962059)) (node (node (lf 118208171532435) (lf 3473791) (lf 118208171532435) (lf 118208171532435)) (lf 797232803100295312) (lf 14966972619) (lf 811059)) (node (node (lf 12684894365) (lf 10200743953) (lf 12684894365) (lf 12684894365)) (lf 12416524441) (lf 136354006204568) (lf 3293443))) (node (node (node (lf 188423) (lf 3522869) (lf 188423) (lf 188423)) (node (lf 6912598055) (lf 136353669906516) (lf 6912598055) (lf 6912598055)) (lf 17248526521) (lf 15906660549)) (node (node (lf 1812127763) (lf 3309923) (lf 1812127763) (lf 1812127763)) (lf 7315234859) (lf 1477224663142154248) (lf 8389500973)) (node (node (lf 88520954929301) (lf 12483338298) (lf 88520954929301) (lf 88520954929301)) (lf 1482805) (lf 5704933443) (lf 140754200363192)) (node (node (lf 6375858207) (lf 15435874321) (lf 6375858207) (lf 6375858207)) (lf 103916399648923) (lf 68725718556749) (lf 3260685))) (node (node (node (lf 630801) (lf 3547567) (lf 630801) (lf 630801)) (node (lf 26940786647049) (lf 138553901154406) (lf 26940786647049) (lf 26940786647049)) (lf 6644342851) (lf 13208364209366475784230)) (node (node (lf 29139004497941) (lf 3408241) (lf 29139004497941) (lf 29139004497941)) (lf 1433647) (lf 981897982156300482) (lf 7449927759)) (node (node (lf 1269787) (lf 16912523388) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 119311307415701) (lf 140754468700348)) (node (node (lf 10625473221738958618640) (lf 14630977560) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570860061) (lf 6376054863) (lf 3227927))) (node (node (node (lf 647185) (lf 3162443) (lf 647185) (lf 647185)) (lf 128105521225897) (lf 11953832472922519257092) (lf 136904835915945)) (node (node (lf 117110136348821) (lf 3473785) (lf 117110136348821) (lf 117110136348821)) (lf 11745452199) (lf 14832738501) (lf 140203773452495)) (node (node (lf 1286173) (lf 14227767303) (lf 1286173) (lf 1286173)) (lf 3825639465) (lf 119311441649815) (lf 140754603065534)) (node (node (lf 12013838499) (lf 139649252048936) (lf 12013838499) (lf 12013838499)) (lf 12685058221) (lf 1004422578034032798) (lf 3326241)))) (node (node (node (node (lf 873787397950718084) (lf 3309867) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12148088997) (lf 14227767368) (lf 12148088997) (lf 12148088997)) (lf 17114325167) (lf 1892579)) (node (node (lf 270353) (lf 3277149) (lf 270353) (lf 270353)) (lf 129205167038635) (lf 127007486173379) (lf 1071986469458690250)) (node (node (lf 963857191810515078) (lf 1089543) (lf 963857191810515078) (lf 963857191810515078)) (lf 3557187619) (lf 16040845519) (lf 1851570)) (node (node (lf 14832607389) (lf 12080021521) (lf 14832607389) (lf 14832607389)) (lf 1116994424494424216) (lf 122610245001371) (lf 3449251))) (node (node (node (lf 1237127) (lf 3473719) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 126458199326806) (lf 127005338443943) (lf 127005338443943)) (lf 17248493745) (lf 15637979301)) (node (node (lf 10134659219) (lf 3424615) (lf 10134659219) (lf 10134659219)) (lf 7315234853) (lf 1486230763086635074) (lf 15906726061)) (node (node (lf 119307280507017) (lf 14228168788) (lf 119307280507017) (lf 119307280507017)) (lf 11363464596172608782372) (lf 12470386349580669698066) (lf 68726792364093)) (node (node (lf 14966595743) (lf 16643981329) (lf 14966595743) (lf 14966595743)) (lf 105015911211163) (lf 139103053766869) (lf 3211535))) (node (node (node (lf 1286289) (lf 3227973) (lf 1286289) (lf 1286289)) (node (lf 10920724719606218145800) (lf 139653681234026) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 97322144410151951708749891) (lf 128108608643271)) (node (node (lf 83417800140907063963435012) (lf 3506545) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449485359) (lf 6241755211) (lf 69826438324327)) (node (node (lf 87421711769747) (lf 1105937) (lf 87421711769747) (lf 87421711769747)) (lf 846776247694688404) (lf 118761551593620) (lf 2089087)) (node (node (lf 725166411895472272) (lf 138548666662936) (lf 725166411895472272) (lf 725166411895472272)) (lf 11658900734477227950124) (lf 8523603999) (lf 3424537))) (node (node (node (lf 385055) (lf 3457357) (lf 385055) (lf 385055)) (lf 8560081976655523119240) (lf 14295802051) (lf 59930565173291)) (node (node (lf 7822230220957683957892) (lf 3219847) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040452263) (lf 1695823) (lf 1076488969238724782)) (node (node (lf 6241361947) (lf 1785863) (lf 6241361947) (lf 6241361947)) (lf 8120639529) (lf 122060287959190) (lf 141304359002361)) (node (node (lf 12013887651) (lf 117659824472116) (lf 12013887651) (lf 12013887651)) (lf 16980091037) (lf 6376104017) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x940118bed0aa22fc6444879d10da2d025f6c5ab0b5e2f6c4aa4bcb86ea1ce25b9cb730b0e24f449c8bad805200943c289550b5e14bc5e5855096e700a4012878512aa2dcc49e85af0aa222243ce88ab16d618225b9c02900462bfc2c085d5090a24e429784b50c1a20365e4886e8f47250440687a30b0e2c9e49e8939164e248c0148025004215442d585af12aa1d5c3a983ff07fa1b140384b2791121e74592c86d17751f7641883a90f3e21223d1c80d1282040c3ee89590f460da459246058c0a12e2592c029004e008c2c08739127212141cc892d164e09723eec9450bd215fa3d1cbc312620c6c014802500462eb4592893d105a20bc41a87a70f3a1e8c48787dd111e2dcc09a4beb88c2129a406c941020600a40128023101a161c49e89390f0a2fac4aa480d97da101c4a081030052009c01280230f0a25545f7893d0b5e1544444888b111e1e743cf87a30fba20344838835026a1d140e783cd17e21cec2218679060a09844964bf1804e00941c7893106ca0d0a5f7c78312b22474014802315fe16042ea84850a3624e429784b110d621bc3d3879f121e22b430385ab0ab61184253891d004210343b189350d9e2ac455c894c97db25040818029004a008c3c2878312aa25645f38587127a24e45f5c5af0a5e1544444879d10da22ac2588607090a2fa62ea858497cf00a40128023127214bc5f3893d0b5e1544444879d10da22ac2588607090a17542c14be78a5e00a40118aff0b02175424284b1174a21aa5f2c31b06852f8e2978be18baa18325efc3f10eb52f760b883ca97b70fec3ab481584ba1e963d2881497b31b9c3b1480f91ea203a5ebc3fb06b129ce539883097ab17643b34bd38dee1dd25e8c763179f2d144544bcd85fa02625e5c88b0c1e2f263cf88ac956f2adc4874bc78bba18345e2c5070ec52f0e1c78738978324144174bbf966a1d8a5dec939177700a40118b40964b009c0128b250e712eb6013802515fe175439c838f175a24c25dcc8f90fc722cc3f14b15962a1d925dbc6df0cb92ed63cf88f28fcf23f43f34bb38f3e23cc3924bb18b560f343ab4baf86560f123f4c8ff0fd12eb61a18bab974a20b25d4c4d50b4d2e9e3938b470ecd2e963d3890f0ecd2e8e1f883c497430d5c3244b9b805200945cd4b9f91ee2b5432a4b9d890201c25cdc5350a992e66419825d10231e844084b978bce2e5626985a897271b1c0384b918cee2e3e1cc8736971b16bc2a84b8b8db61d8a5c4c7e911fe1f525c3c8f1170b24144814b83968a20b25c0c5870e752dfe2c3873896fb161c5bdc6730e752de61c7873696ef0dac5baca9110592dce2a886010ecd2dc620e8a8096df17a42d14b6d8f3a22f25b5c5d50afd2cde59b881096d317ac2c24b31966220e25b3cb11067d2d9626a85a8906f1e9441b4b6391121e745b0c8f10e4d2d7e1fe807096bb1ca44788b5b920a20bc1a14b598f46223a5abc34316ab223c5a9c8b310692d464828888969f0e4c39d4b4d8716087c13e4b4b8daa1cac5a4c765168f23bc5a2c911121d2d0e014802312721ca447b87a110e22d0629784b8967f194c58388ee967b23cc47a88d8967717a42c24b3990e22cde46e88f6966b2cc4487480991da2022599c3a7108b1e9c4224b1d963a2042598c7a7165f23bc3944b2d8f021d4a595c31d1653009c0128342964f12d458f88128f1f02143c787be964b0e3c1a18930964719cc39a4b218db61d9258fc7a310e52c763d088f70e552c6e35d8754963312542b585110ca51e3e3c787e902b92c5e44b8b1591ea2452433c8ed10cd2c4e24784b496231ca456dcadb105d2c3e1fd844c961b1e041fd8754903b234c40e4b0b863a0f4c19f4b0986360ddc11783430cb220b4583c91111752c1627b807096071ad435b805c960312042ab835f07f20fdc0384ae989e62ba257fc5870afd2bf622984dd097e11dc43b88fd10b52bee323864509f2120a578c51d15e12be637c851d01312bde15386a695eb08f433b866c95e71464578c30101312bbe315801e95db05a40b8816f15da007c14d82a100e2131404c4aed82d205bc26484cf00e20a5c04c4aeb89ea0b240384ae58c462b92574c4f50ea52b9e1db85a295cb189400f4ae3852e0f1a570c549090a11bc2364adf8c561c7a56ec6250e3d2b6e48288f095b3043c0868ad295af20fc56ac8dd11812b4e11a823714f729ec0054ad1840a1922567c4250be61df2566c3c50396168a565c1710b452b2620d83c4958f042c1b64ac5845e0daa561c56d0a962b0655b8892957f13ec34f4abd8bde17b404c4abb8f3a20bc1a04ab98c4e1c7a55bc7a7110d2ad632486430cf2088a559c5c300e12ac61988333003d2abe35086a705a613d40384aad8dea1bcc04c4aab8f7e2aa602e8aa78f1e1eca552c6cd0ca92a8e3c580d515431e240054a9f8c5a13543524a9d8d4e2a6e316862f003d2a6606e8a97801601743c488fd0f612a56394836b152723bc548c91110712a3e3bf8774951b224c545c7a7151323bc3914a878d861b040384a8589a62a0e2f685a095030cac1f283c494ff10343b24a7d899e11b253dc0850f1a23fc3df4a798f1e29de3df808494eb1d04539c79f120d29c6471891111dd29be23284630d3d29b611e866c94d708641978353003e11fc2af4a6981ea157a533c02d0182063c0b9808700e1) (ReplayFast.packedGroup 6 0x4844d689c1136217542d581e1065a26841bd87270f17268429a895d1246026c47788f111e61e9c3ce879f11262224456856d0ad6152466980af021e114406e800b0f121e2c3f781d70c11342e4d68d070efe1cdc4d88535136216ac33989b913523426247852f0ad6224c3d388a90c0d341e1cd85909a0b018449381f70445340e44d8d0191662102538c71f0c22021c04585f70b3626b44d88ac30a6a02a40538961124e1e0467e89b90c46189400f8d011382164c681844b089a10741fd89a5134232541bd8a709a07051c0a080ca9a0326c44d68535010e258402f89271a020e6c1c7811d0202032a680c7810152029c225844d0e6e101c20e83fb0cf226944d0899d045e0ddc18e8c9506d62394482883a99ff1e9c471871a99fb187c38f4cf1912a24144724aef92c2249c3148aee99c3054c4cc4ac3935a26c467889c1158614d42ea85ab19fa26641c0872719c223ba67ec0a7014a054c0a6837519f7033467bc7271826334a5e4cbc911e533c6045808700c6017c67885fd0efe174a678ccf10e7133d61e6874499e326c44d685d50b5633c41cd899899e30e3c4d08c778a6a036c6788cd29587040c4d689b10a6a17542d580a7014a33dc4d08ac3138215b467a8893019a036c3d3899911de31da561c9ad0b56175467b89a1020626c429a8cfb1332036c5614cfb814e02940438961023e02fc67cc39b02a933de05380a5010e258467b8cf9138204741ca815499f3040c4d88535014e029404389610ada224c3d388ef023a31de63b815499ef040c4d880cd19eb14d45614cf3981223ba678cce1110d33be100871e99db123c4d44ca588de32943a04ceb8b5e1522674c5350a912dd65ba836c99cf30244164ce58d9e1d8a671c6cb0ec533863d3889319bf042c2b64cdd880e1d9a66dc6cb0ee933661a38cd7879a1d6a66ac3930e6d334e29a854a99a31e0c4e44ccf836a18323d8c05d097e21dc3d84ccd8a6a332e38d8a7194e21ca2664c4d90b51331e5888346998b13642d34cc38d9a194a660c6df0ca532fe3678cba997b272465dc5d90ec532e63d388e3192932de29789a8996b042c4cc4cb386460db2658c22f0ca932be2978708995b14bc3894cab880e1034654c44907d62692653c6df0ca932962d58560913f14ec550479589ca16ee02e87b70f2a227c2dd4ca38b5e1d02650c5ab0eb5327e354875a993b08bc32c4c9b8a6e14e454b4c998e522a4e549836c992f0cb4197801e8fb720e448887da992b0c8c38d4b1586d62c5441e4c938d96199a3c6c8ff0f192aae555808499230f342214c8f821615ba646c10b06dd322e2df85f699132fb42574c8786360db2270c68d0d0e138425f4c8587260a12641c5bf1369320606b834095172a2c45d4c7f936231f62f489b498f717542d14c798f62017263bc3750e5131d61bd872698cf17546334c7398b21d12638c7270d5629d653a88f298df10742244c6d8a6a31ae06d854a94f329e43d94c69870e1c9a633c5a11369319620383c295431e2c5504c63880e0f342244c61891e15aa62fca751115317639180db18b723e45ac854a98b32ecc4834c5781b60d0262ac6ab18a71d04614cc29120521de47e887698a31d14627c901189b1e9c4878a7e9897031c08c4b5f87fe2d7a624cae909ad311e3ba877908422bc2622c4f70905310661e86c50d8e3102621c61f0c8d31065598071187f0ffc3ab4c3d8ea61d541fe8ab298770e0c02381349873291c2c38a3a986f16a42d08585018a17140b94c358376071c2244ab38b8a2aca619c3fb06b530c62c48580985f009c0128be497f70dec5fd4c2b927a30ac5cd4c2d8a9a30ae4448c298f3a309e4788722984b1d9c611c91518432ed43914c1f91ba21c25a4cb490e45307625a87a190e21e8447b872298371aa43214c198d962efa60bc2250ce130562068bd4962700a40118b1298272d444784c0d859e01c25f9c3950e712f2e1ca8736964f189c3334b2592a22c945938bca97e32d442a84bcb8f4624a45e58029004616342c5893d127225045f88b9a97df1e9c449856a964f2c944a88b2717de0ddc5f94bef86ea1e8c49487850f0625544ac8c0d128217645f7873a981b0dd46064c118e82303e5a28900981b1e8c4948bad8b161cea593c951164a0dd44988b270e5a0dd43d189290206248c48e802117592c9e3d189290e76162c4a087850f0625544ac85d917dd2c964a88b2712622c9449c4b5b8f4e243c5ea4b25804e009418d8b5b1649302e2ec8bd517cf2c5c2b5489791ea225a593cbe717861e8c494858d164d3026488889297cf2f9c3d18929072a040c491891d00421e143c1895512b217645f7873b175b19e449c805102a605440e780f5175a24f25f7c58d127a24e45cd85af0a5e222c5e4860697cf25043d18929072a162c39c81030f0a1e0c4aa895917ce2fbc49e8b8d11121e745928938980f1f0c4698852980b184c601c48f0ca53006310871e97ff05c40654bfd8b7e1d6a5fdc027004a2d7618d8b5c978b14145e248a191fa22825a1c32b15711e8e3d1895107022d0a5c6c029004a2e325fcc32b07ca0d623e3c73d0f0d1e6e042879b0f8d1e8e08587a297ef0f4c1d44bf58a5e18325f6c8bb122221aa5b9c71d0d411e8e4a081030f4604a45b983750e6e2fb4498838317e719e44964bed979624e42c3893d0052)) (q (ReplayFast.packedGroup 6 0x224043892712c215ec69a837506fe0e041bd899d133226841fd81130886109c5fc832b04261c7c234801e9a6b040c6d5836d06321d945a586cf1a6936ae08189b50b7e26b405480a70b56101c20689a507d6110c6da81131b5e36ac1b74db5810e25846d9c119189636c606283c49b5f249c4b08113072e267411789b909422bbc68e4dad8b261c8c4778911107215fc659c103196536ae493896106321c6418d83230a9626844d280cd07e21c7c1af846903f2007a659c7810ef229c4203841d196536a62b586531b4f2b5444c4da5968e1d8a6d1c3350e3d32ae05480a71955368662d87629b3f05344cc4d9d847a19a2692c38b1a49366e1958c009b3319cc3344d9799e61caa6cac1f70c91364e48b8d918e22363e46e88da9b1b11bc4d48d8b891e14bc2574d8995620aa26c3c0890116188430f86fe98271c8c60985489b0b0cbc38f4b538c3e087c33a8646911f223c5a983409b071b542478d8197ce1d8a6bfc3791afd2c3e05480a7071e2c3a6bfc10b01b60c6c669836d1522221a6bec6750c8535ee1b4865a9af30db456c836a94e30dec53889a08f831f040424b3f967e1c8a6bbc733089535d605480a7080e112a6b9c8f91ae3183c6b7c8b3116135b6043896101ea03bc08c4d6b883a32a26b4c6ab0e81358e00d8171199132a63c18ca88f4f26f4366872311de1e9c45d8c051351356e2d58a749a2b2b642b74ca99ac6164c044808700c2017c3be8d5b07860f1468a8175003232a438f4d1582e2345438f4b87970e1d226adc9c10b261df46b187811ab5359e081836c9acb135454f83c10b51356e19589a106f625844938ab10b2616ac031805f138a174c2e88d6509aa16a439283c111e22a7c3cec79d0d52356a6b2c33112c2249c558871d0116022403180610dfe1b2415583c70b3a11fc321866108d9358e1f289a10f0627043a789c5079a16ac1bd8c729a3731544de4d15811602244b0892715de2a6c37f4ca98d320aaa3cfc0a7014a0e542c68d468b2732a468d89c10b2627142ea85ab0f3e10744d28d151ac21d144d083cd071e358a68ac9030f3a22ac68a4b2f996a0db23cfcb2f136232a468d89c10f0602a4053844b08920dd41c7839907360f344d0899d13321ddc18d810b0d9635944808903120e1e9c3ce879f1072235c418836f067e08bc102824d13721c2c339861f0d5219126b2c3cd0b2627142d587449ac702a405384430ee2113268dc5d50b56346a6b0c3d30e89357e1bd89a09abb1e746adc9030e81355660488a8996732cc4d24c8b845e0dba2c9cb2f0b26022c0438c8a99532cbc648c08b010e17f2597c593192235545978b7f13812cbe6488c7d195227144e485930baa16ac6a48b2e9aab324463e8ca9138a27242c985d50b560dd46aa8b2f1381356636a8762965f02a40538b2f0f4e243c3b3840708920f346394d558b0e1cd46aa8581090a19cc33c89b9133a1b54117876318b6196a6aac5870e6a0dd40818d549aaf2c1c4804d558ce619e44dc899d0daa08bc3b189150f3e20f445f836f1aa71c5c32a4d39810e258409c80bf0231324663e8ca90b2617542d5808b010e17ec2cc859b192227042c38d389aa31c246a7c90f1a9b244446a4d399392271469c872f07320e3c21784371342353448787a712021d143a083d30d521aac4d289bd078a188468286449a9b02244b087630ece339436586d5081a26f44dc89a50c4e19a457b82429a7327244e2873b1a9a1d0448087a7121e1d9c69c8407081a2a044d24d4d8116022435486ab137a19cc3108d4b8e061a7a648cc7d0116021c2fd859b0b3232a44e289c90b2617542d58d49192210bc21b87250112018447788f10f4e1e7448789030ec61d9c3a086cb081a1aa44d283c5078e1c74198869f055532462c98d4918fa32a44e289c90baa16ac39380a9014e23bc47887a70f3a243c48187670e8a101c6484d49814e02941ba837b070226844cc85891a8f03d40aa4d45981e1d126a1c6cb1a831d0469fcc0f0ec534f653a87249a771b5461187629a7302a4053806100be1d8c3b38ce50d961b5420389bd1372110c31386a7080a34de1da871e9a6b26f455c89b89a6718243a28d31970a22aa697c9bd1a5b1b3430986529a4722ac456879d0f3e20bc4378343097203346914d2b8d961dda694c0ef06bd348e237855e8b27018c02f85931a4617a42e64d278d320f2a5f9c58b17e5349610f82849a47238c654c5ab195134866118ce4995327242ea8ca89a3f19cc3814d1d95621c7a654cca91382346e4d48d199a222f243914ca98152029c4d48d1111521e9c4878767080e10343c28ca89a2f1d8c48787a71152345668889a89a27036c1a14d118a5e181a5b6c22f0e3619545b688e49a1f0dac686c9151a1723d441e4c5b922a2b8647a88be9587316c3944a718152029c1ba8b0e91c7018c02f85d28b27022c04385fd00c6017c2c985d28f1706043044593810e022c2fb8599135a26c456185d50b5625844938a710e3a342c4e085931a1a1e2c197801f023e238c39380a9014e02941ba814b06a21e04226478b934204844e0871d0baa16ac4b0892706f61c9c4718ab10f15238e29a88ef11e21e9c3ce889311122b842b5478b938226841bd85350baa16ac0448061134a0aa439388ef0f161e9c4718d0f137a1aec3524d0f8c363252686cac30b26) (ReplayFast.packedGroup 6 0x8042c9808900c2249c4b085ab135222c44e48ae58dda3742458c5d91a2222ac45889051166240c48c87410ec61aa43658ae4911723d44454dd598be15226e7c7091b6f357446b4d179392176468848898ce6222439a89bd1112345c10085ab0f06271435589c90bb230446724d17840216ac39a877f13921b3c2ec8d169113187c4444ca985062672444c6731112018403186c900be018c2e985530c85222610089b50b7e26b43398535137a022404588890efe272438085d90d9e199c3b1848517cd222610089b50b7e19cc39b85631a0d08062c9808712c226c410089c11b9e162c65485851b6e26c42c98201138226d46548dcf0c4222226b6c3fb06bd22262c2858b010e25840458063111132a64b0808b195211a430f84a6995312144da89b10b260224493896101161c7c6ea85a91b820ef41e08ab1065632a42508461134226e46b687030d4d35b64d882011382373c2c5899906f226d46b685bf135a036c38f8319135226f44e486df0c2614bc32988bd11762414488882f11aa0d0c3848ddb840a375e35486489bab164c4da8d6d0e3e16fc05480a70112021c030892712c2022c031846709b2129c55884831baa2b943a8874b1b6a109c2244dd592c2022c23384a700c6136433086910c851f7e47a87de9b9f164c4da89b1040227046b68dcf0afd2a6e54d89169ba70db4680cd0110e5373e04389610116018c3c28739073604646258dce9adb35b410089c11362017c03185870ba535b64e289b1040227042c9806100be16ac2bf810311c635b44d08dd31baa26942028d61120e23d441e8dd71392376c2038ddd8f061de26edc31b06da0dd46ecc7830e71375e4d28d61120e23d441e831b0152029c04480870ebe1034213836d06ea110a6eac9b50b2626c42bf857b0152029c49389611562119c23085a90abe0edc1de8d390885374e4da8593136215fc2bd89610116374c089871f15de11a42534dd38afe021c4b0808b00c604642bf8dcf8e3e18843324d6d91c608044e08593136215fc04389610f3e35b46258dcf0abd37463c187749b9f0e3c39d8dcd8c7e0d726e5c9071b9323d44374dbb8c4e2b926b3c4071acd36260c186089a5f184c36f8cb09a3703bc1ad4201840226c2659c31b06f62a4a421c8571085318e310864295cb1c7c34f86a109aa07fc6c44a9b95aa194a444c1190ccb006c0628cc8840326d42d582010b7e271468d89b5040222242df89c50b12154c39080a9014e16ac33289b90c4e1c7c54d87870e4623c448289030e821d1435483cd0c92190c226834b1b752a6e33289b90c4e26d444482010b7e27142c48593010e25842d58db51ad626946dc872311e224146d789031ac22682332c9b5040222244d4852f0b7e27142a985ab0e4623c447b88f311de241446e88f51222240c46d89151072199454d8407083a26946a483231ac20dac4d08741045e1aa44ce8621043e192254dc5930152029c2d5877d19521b2c4d287091ac21aa44d08745079a1884324844306961c7a332c9c50e4202a405389c90f0e1b543a28c630ec908064da88e30b260224043808b00c634bc100872311e623d448a8a9b1b922724572801b1ac6136461b87810eea199437f4ae5924e25845724a9b9b9626d44718d2f0e4623bc48888390e3a164c0448087124e258454d8cb3084e05c41f585a90d3a0f22659c9610c4e18b42c9808b1966129c2c24cb38b2632ca6e5c8e31a5e1c8c47988f5122a08042c98dc91392361c3be4dc98eca371e36a86cf1372189c4de42018e3a26d40448061124e25842038dc7139210344d283eb078a0f0c0b8820115360aaa6e3c4070b26370e3c087789a5f34bc38f85930b0a040c47188890152029c04389610632312c0a0872311de244441c8dc3065626841bd836d080e0fac2214ca98b2632a43bc4dc38b0a040c0638961010e312c0a08dc3003a0c6405480a5134a0cd46ba836d06e60dfc112899d1b8b087c13d4dc38632249c4b08ab1003e269419689a106f60db46bac40d1aea1e044e44d2f936a238c2c9892712c2022c0318d2f0942120c38f8ab11b5e37042d484d90d76190c32486751a093706043805f1b7f03240b94d2f890a26d44718593010e017c4dc872311ee2374460871f1b7e006c23385a902e634bc35d8d649b7f258404584a69b7b2ce42574dbb8cea0e7a6dcc01b094204642c24db58dda1dd26d6c6cb0d4136ae023899c911322244e285930b5636ac6d689b90e4615ec25088f111de24144888903107235a44de86271b6a0dec6d789a09b6b35a44de86270206249c4b08745079a36bc4d08d61063626941b68ab1080e0f0c6da82a70226007a6d7c92712c2325c38f4dad9b56040c44489c5136a164c2d5857b1b5a27246dc872511de36bc48886cb10721df43ba840706da0c8c6b589a49b73017c0318d490ba536be242864d010e258447888f7120a237448188c11ad2194c32d89bd0c2208941178741133a1aa46d78db798961c7a6d7c0a9014a25840458113072e09ec10f8215094e1c7c6b283349b5b121405480a70daa1c8c47888f711e6241446e88f51206230448a87450cb61d9453f83cd045e101c4d2899d1b6a0e5c2214dab8b2615fa670c37507023382444c593111215fa69ac4070ec922266d689c90b261c8c47988f511de244441c891511e2241444480a9014e))) (q (q (ReplayFast.packedGroup 6 0xdbc68185709a6f26b449f83e91a6e2aba739cb8511291ef62978979135624f44bb89ad127e1ef4558801f078a05c451847bd82421214313849f08ce026434f81a303b61aa404284430f7a0c1447e87130f5223640248e6f91ea21bc25b4e5986561c7a41ec83d1c7b0e647174e21890a15ea45fce210e1120f673983990f061e1451d8a391cee27f473c858b0e5a274c1bc88bf107a28ca71dcce51b67303c6b4483d92f226b449f804f13fa0c6c50f852f107a0f341f483e7087601c41428205067e187c419871f11ba2ac446d847d18361c2241ec979135a24fc0278a1f0a5e36cc1828313062a1c4446c88d511ea244441e890f0ec6175471d871d156212843368585044a040c1b74e3b9cb21c7a6d9c2831c76110c11f871d156236cc25086670b0a06fc71e48bf93fa287c2978979135a24fc3268e790b161cb44e9804f117e1c443848df3060a1aa451a8283050a18840f98c01043a2ad41248ab105fe29ba45fc31b135624f44bb88d911ae235447a8905122220c441e88bf1206243c3b28763082610542ee80850f7e23fc73787b3044a0a041028343067e035c1ec8b0300ba39ee2d987409cf319e439d4e77873238e273ac6110e3d39ce73986cb0eee28ec36a8b91146539ce3658979127e1e0c51d86d50d9e28cc51a86770c4e199c2508d1c9cb3189c3158e588f1b1e340054e718b561682737c36f0cb6040c2428be90ec52006400830d11fe209a2c1c8ef122220e447b88dd11820dbc32d8103090a160a400c6b710012a9e186805d154e209a5b9cb730785217e476885e9cdb07042d44e6b85ba0b6c1b54e698daa32ea42ec8ff10b9399e51c8e6587d61d52731c3330e3d397e36587611cbd3986060818f01fd397e2b884850cd539760e784429cb707f40fd83c29cb30aac1e14e578d9612143334e559a9e1c2a729c5ab0c11394658b8cde9c9f303c3a14e4d920a240c3a14e4b8dda1df2724c6cb0ef92c9e36586cf164e28d2723c2350c2e1952722c6d70db2301e0428c07082d390e27a86c89c831b7c3b14e3f854e0f0a71ec51f013138ee1e28e33088520063d988011606082c06b83429c73087c5fc4db3837610f46d94db1866636c271bc5d50af538d62f4877c9c2f1b2c70b4e33837206340ef4e318b5635a2712ce250ca538be33c87369c5b0f343a14e2b8c2637cc6a686549c531c246a6cd4d1175389e46e86cb1182196a712c7150add388e3858e218e86387e5c288d69c3b0f2c1e18191155d386e17882f708860fa45574e1986ea0dec4fe8e1587ca110a709c9e9047e28cc39588f711ba230446d82f705fe089470a8a3b0daa384a70ac9e9047e28cc39588ef1222224c41c88f711ba230443882f705fe0b5c11289ab127a25dc70a86d71c3228bc2478659096e1c5438b856f191e0dac0d98049010a36343d44e1985fe0bf470bce110ef9385646088db1c271c2432a86a90c22184c3508a349c2317a45184e0f8d521c4a706c6a90d41382e2b4836e9c130c340428d8d1049218e47e88629c0f0c8c20683a89c0b16fc3ab8e038b461684169819115d201c2700c1c703962bfa6ffc48f0e4633cc2b84d89920e22b42da8d890e8937f620a85e30ecd37ee6a88a7e9bf317242e380709bef175c3068df58a0615aa6f9c52f0d9a1aac3844df186ba0d640cd80fa95f72bec6f7c0310c8d2396472871a9bdb12b43034bcd80822f326f5c02d0062157a6f4c9810131379e2c3855c9bc70fac3ab4ddf931a02626ddc1c70b0933c600d801d1b45325664a8cf119bd363647e87bc9aff118c26c4d178e3633c42b54d15805a00c42b04d07883a1df2468c8fd11a1334618e833e94e31e0453848899b4e15aa439c201136a21cc2df89ad111226e42c985ab19a21dfc3bc8d07080e2c3c20e89a1134a0c746bf8999073626a439b848f0cf2267411783770cb62b5c1b54cd1911226e44e486d5040217642d58763121e24444548d171351318e0918cd294d70c6c5634873911226e42c9887311c71b546688d0690e7080444488e318c627144dc892712c216ac4d4852f10e622f445d89051222240c46a886b1ad21c246c689bd0d521884535864290e722244dc82011352123c2d589c511c6318c49389610ca6184468a890512061d044398de70d5229ae33c871f0c9229ac6824d15912a22ac4ae809b1246196c32987150c2a26a468a8d1090e7257404d89231b1a26a4439886f10e2123c45988f511ba230c45688990ca6196c68887150c2a34562eb8d149953341438f4c63938a238c10088891372164c05480a70b56154c2c68999135214bc2478dbb0e2a32a46838653117a2414481874518c60f346f04ca981520294398872d18c6241c47a886f117e12dc32c8047044a32a2631c7411ad21aa463189bc9b7722244dc88e313520804247852f0b1a26642a989c50b2616ac6ef8905120636ec6f1872d1bce194c36a8cd09bcf18446f2cc1b0e81378e2478d071bc6194a6ddc8bb1182244446e88a910d622646dd4de38152029c30887410e8a1aa41e686431bc31ccc2264ddf90da22544558dbb896e15bc093860e9a0f1b2c36a8775139132f639a8c979a0e1cda458c92712c2325a444c8890ce6189c4da82010112018449389610b5622c44e285bf0d7626b4321853508de15244438911121e36ec36586ed197922c64448627136a) (ReplayFast.packedGroup 6 0xa12695cb3519752bb634a85a6906323d44184a79843a1912463c905118d2306131866890730634223482f8bb239da3dfc2251cbd1ece70c86e3010a1efc47f87b31c2e1acc358805c8eb31af434f84f10c8509b672688f084d307141e2412d825a28dc50f8759072e274c1c589fd18d223bc488883911ee237446d88f1120a20bc1ba826d049609a44604893853e0f0a134c12d146e287c3ac839713a60e2c4fe8c6911e623d4456889304da1b2c36a86cf146628d43138a7914722bb413b82690cd12bb61f58449039e14bc5764a79912604b451b8759072e274c1c589fd18d223cc47a891511e2241448189ab127a25dc400c6db0dba200464f8a791c2d2f866c680848eb304b451b8a1f0e4623bc488883911e623d448a88ad11ee237446d88f1120a240c449826d135624f44bb852f17c227f418d837b0eb21c2438883051cd6111422583eb039e28e430685dd10011d660968a37143e1c8c47b88dd11b614bc5f089fd11e623d448a88ad11e22414481889304da26ac49e8977135a24fc36586dd0daa1b6c3678a33146a189c6958305062a1c4c354869f100228e41f58759088e06642798ab30b99200664f8e19100134ae22581cf15d92f86449826d12f226b449f83e5088a111c1828313062a1c443898a810d961b5436786a9037206345198a35013201c431384c70d3d2c0e16482aa912704b451b8a1f1476224c1cb89d3071627f463488ef122220e447b88dd11b623c4482882f06ea09b4695824b11812ab62478e2491830c6c4e989ab127a14bc38487110d520aec735830d104e23fc3d98e6710e22c0a449ca1f025a28dc1368e7f07d628e45f086a91d0e27f418d837b0e4a23c4482882f079a0cfc10283e7135a24fc1f4807111de244444988f711ba230446d8aad0d5628bc51a8e130c421a7c278864897c3287c0968a371d0e27f41bd872511e623d445688f711ba236c136852f195a1c2418286cb08961dec0e78be09d0f04b451b826d143e0f9473fc445088e0c140e7852f0e4623dc47988dd11ea236c45687110c1a1b2c2ea877a9c3712dc25c845108f138662da83db0e89385e3a1874107b60f642d9805c9c230bac174836a993f1054603c5df0ecd200653c8b028b07189c338426d8b0604b450f826d072e274c1c589fd086e10fc400487181ae0f6c1a048018ebe28dc63488ef122220e447988f5122a22b447b88dd10e2236c4d5893d12ee26b449f87870a5e2004388870914620aec354875b0b562acc688860f043a0b540d585dd03aa0a7c51a87650d5a2af62098aaa900314bc18d83750d961b543678a33146a189c57688010cd2199c112848506de049c25b48018cea28ca2c1c12d146e287c136839713a60e2c4fe8c6911de2444449883911e623d4456831b06ea0e844d58977147614bc2c18a2f02160db41b782e71002176c2eb8c06900318342b881d30916301a2c1ca1f0a5e09b41cb812d0b2e1e0451c8a3713a60e2c4fe8c6911ee237446088db11e22414417831b06ea092c4d5893d1c2e384438887090efa0aec3558a350dda28cc2c18e47046e2002558c18906811f1e66f871906dd09b655e8a3b025a28dc50f826d145e1c8c47988f5115a23dc46e88db0f0e14bc2ec83eb193d09b655e8a3b04da04b451b8a1f0f8e28e41f5852f0e4623dc47988dd11ea236c4568e7f12f226b449f86cb0daa1b3c5198a350c4e199c5768669094612840e78e5b1c3602645588e189d0b16845184e8383ea0f0a136c12d146e287c55e8a3b0f8e28e41f5852f0e4623dc47988dd11ea236c456826d1cff1c2438886a9060a110c0e78ca10c1d09b60968a37143e1c8c47988f5115a23dc46e88db0a5e0fac1368a2f0bb2327e68c860d0b56073c2218305193e1c4a136c6d514661b3c51a86270d9604b451b8a1f0e4623cc47a88ad11ee237446d852f12f226b449f8aed039e110c182831304da1c4c33886a9094612845b98099156239fa70cce1907892bb64bc89ad127e183430785d50b5628c42d085a309aa2bb45588e1c8f8f2af409687c68f73017445287b89d03308446c4e7f878a0a9c70cc16b003d2af60968a37143e1e0451c872311ee23bc46e891111b623044498aad145e2af4709c52f135624f44bb86cb0e121aac51a86ed1466123c32d86531c4a1c5430a856b0bae2b6255ec12d146e287c39188f311ea22b44788905120614bc1258979135a1df42ea860d039e28c455e8313088638641e68e1306060a9473eca351a6f1aac3a14aad825a28dc50f872311e623d445688f711ba230446d88f1120a20bc297824b12f226ac49e89ad1c221df436587090e221aac35b86b5060a28d43768aad1c7228cc4fe8e4706360dec69b83cd067e0d041058805114a1ee402e85b50302183a69bc44303b606ec5c7c5970afd243e2978d51197522ee46d88dd115d04b633c812d171d20f645d89110f7b2354657412d907a28bc1cc8a1f049626ac49e89770f061e1451d8a390a5e17643de8cbb122a245c48788f511ba2444418886f11b622a438486070d521aac2da873f146a2c0c3108e390cf2191432187b313fa081423788ff06360d1425c87ab067e04b402447bd8f0628ec41e8a2f0bb2287c1cc824b0d961b7436a86db0d9e28cc51a86770c4e199c3348485044a08fc11e8e5913fa39dc4e98d370f7939de18d810b06f2)) (q (ReplayFast.packedGroup 6 0xe041bf89ca9d530e2402382609d4f06fc0ef4ea585f60bfc1014ea3848219c2750c0970a2e3a7e35388ed05513a76021803f0b013a6e4ec8df313a1144e28980aa994f184c6534e9994be296474bc6cd0d093a560e281729d27024c2fd4def805e37ba4bec0110c4224144be4e91881a1d9a747c9e113ee28b4746c52f008e12da745c5f50a3e17ec04981c90e0619842c04e898a3e1c0c743c0930bf93a16017802d06b9391631785f9865a1c7a2fac5f9012a17d24cac091011a17f24c8c62d0e3d26360e4811e931318a43334985865a1c7c0fc835880a30294028498182e6169a4bec62108fe13542b0869f11da169c35e8a6692f30034007833492eb006417b82a900c2004a4b8c10b13ad25b600e81ff09ae1a9a4b4c961142525962af819d0ab524162c985bd120925863a183d31401257e18b82cd05861a824abca730e852486017802d06c1247602180410ce1159e2b3836e92231924475c1f511d524162cc85c111da01c247fc1a717c123f6310847f11eb135423648ed8d3e0b2435348eb858a088a474c60b11761c4a00fc943003d239e49f88e691cb255c47248dd92a62372469c95b11a522e64a788b8916f24ec45b48b5926622d2459c92b116522964a588a4913724bc44d4885926e2212441c9471105026649380989103249c440487f924a21fa01ec02b007900ce48f803290ab008442a405180560142027c02b009d012e04e804a80930274024404d813a0132025c0350095012601a8048809b00d402640999242026200bc0170131005600a80988027004c04c401f92fa007a473c979003d23964c8801e91bb263400f48d3932a007a45cc989003d22de4ba801e916b25b400f48b392ca007a452c985003d226e4b4801e910b25c400f48839302007a440c961003d21fe4af801e811f023c00f408d811a007a021c043003d0106020801e807b00f400f40338066007a42ac91d003d0246048801e807f00fc00f405d90aa0172005c85500151fde42a87f6810b22940424797914a1e5a3d7c8a50f5d1ede46987b68f33234c3cc479391a61e4a414c8d310511f2e47687ca8f2323b43c8480391da200a3ebc8ed0fad1f4647687d08f5b23b43d6461d91fe187229fc8ff0a7d21e647f8878903323fc40c47cf91fe1f3a3fcc8fd0ff1205e47e8816904723d44114857920a23923e2c9050f8902f648280bc908f241442347c992221f223e1c9110f851eee42b87ba9097215c42547e590ae1f9222fc8b308bd2166459889a89df237427742ed91ba0bb20f8c8dd03e11c6e475871a9047239c38d482191d21c6a30ec8b50c391ff645c861c8ff722dc30e453f910614fa3fcc8810a7d1f2e442853e89df21fc277445f90b2117a176c82305d91f2641082ec83e31ff40f847c58ff607c23e1c7f903e102f63e480bc8f771f2c05e40858f8a02123dbc7c3010901763dd805c8f6b1ed402e47998f6e0172005c79900151e5e3cb800a8f271e4c00547918f22002a57bc62f15ed2c060188b009b731b547224ad9806e2b62569c03915a5311e00b8db8980b010c6234789804e1e223acc6210eb12ede3668c049747184c5db4af986562e8a24dc04315f1044601b811083af027c0eb40e1804a0382071c02501c50c36050830c841b009c106420f804e083a105c027041508e601c8238892f00ec24b44998076126a23bc03b093100a6014847695fb00a457e4479805211e257ac62b15e9012e011804a8093008c024404d8046013206fc02501bd39fe3c28e649c730e3c5fc4c4b871638e2587c785161d2fae0218bea988b00c46224531807e312a055c0ab0a61129602184a48953010c25444ab808612aa253c043094d014601e80508a6702ac29940f9805a03e207ec02d01f903ee01680fa81ff00b407f431781520c5a027c03d009d077e05381de95e3010c5784119807e046208ec03f0239046e01f811a848f010412342438082090a08fc03f023d120e0188482820300b4080424580820912124c0410491088e01782229c67029c7194e61805a39826bfc4f11afd1e2630a86170016082c3c488fd0ffd399e31086bd0c89397e26986a49a3b101c5a44a9d8226165a437c4a30ce104b64378a37025a107451d8407169204b420e8a3b12f226b420c841b01321b2c3678a9c964f134c34f4a9d946a308c2038979127e2f5454e8a2e90df21bc71e4903844a2a52479c4d30b4121be4818a37025a107451d84070e4623cc47a891510de2d22579c4d30c4e1bbc34f486f90de04b420e8a3b0d9e28d43138979135a106420d8099080e2bcc5ea8a2e95e71b3c51a86cb14622e5c26983bf0d4d240e437812d083a28ec4bc89ad0832106c04c8407127e1e1451c861f164e1d9448989051206347433b8979135a199c579851f0dde28d46b485ab1d092c9e0968979135a106420d8099083a28ec43786770c3e24fc5938d1d893e3472437c12d10de28dc519841d147625e44d6841908360264203893f0e4623cc47a89150eca2f5436586df145e28d454eca3109a62e5c1df81711539236e269852090df28cc096842f0866107451d8419080e25e43c28a390daa1d9448a891711ea237443788db0cf2287c2978df3146a188438486a90c86191423782150972092402282829c9b0de45634e17979e1832465c8dd119509b613687269c27104c3b24d8d843a) (ReplayFast.packedGroup 6 0x3d947b48c6b0a92152c06e8aa909c63d227b4c5b10b5a2aa27b2c3851e0f0c747834f61946226cc4bf8945070a0c7429b85390f22081c1a18cd101ba036c2a283cf03ae2aa4307852914453c9e4f683850e4e23bc5a28763149e1b2c79388cd99ca292a42eca4f063a233474885df0bba28c44a2897f136629347b18a7717c221747b489d70706036c7b08f651e6a31ac104888d1122307c41b834107a231e4511804708ea14a425c4f6581b60e0c18e86010b6216b463c83cf04120d1c416883519fe2d643f1854d1876115c0144f618bbe0c7429b85391ec23d927b4c58b0e6a19cc5248f678daa29fa7b2c97f128a1e3410387e913660c741c180db068620b441a884516b21f8c5118551187611d40ea8aa902ba0f3c7034f63881e1d9436586e51e4e292a7b0c715136625fc4a285d50c0215142d885ad1eae3d844eb858b0e6a15ec3398485161229227b0c383068620d451187e318753d5e103820919351f8660f87e096ab2d542a843a5874a0d0279ac38316af036c5ab8c6a919b2334526494783ea1922466c9171b1e245418e8f350bbe1774518897f1366251c4da8f610ce63d5c5248a2314961b5429787090e221aec15d83090eaa2f845af88cd09b61ae27b0c9b312fe251441887df11160c7439a87370b160dd44eb8a2301b60d0c1a08c3b040e08241e8860118d615447ad847518f13d5e4d9897f128a245457089130ce6292451186131982329c42b84890a7208b279ac9191ade28c47ab8a4b0d763cd43a94f5f8b5634427abc9b312fe251448c8d6f122a20c4445831d1eae162c4eb8a230706036c1a18341040a081c10483d11eb231e47ad8f110a9a29242378f5d8ce6310a7adc5370a722a827acc5ad1e793d5e48c8d6f122a372418e87350e7219cc1cd8a491446275c788852f1a22011c2a184b89daf162c76b4f558e6a1ce41cd86731e4627627a9c5d502062bfa7a8c45109313d3e29786cf0e113d1e2c387349ddb26dc4c18aaa8ebb3bb43ae8a510bbe17744f68a01149e3d1c5264f4d8e4a313662688ee9e8f251c4da8c4914960e144d9897f128a1504511872711e223dc5e08d8f183e14bc3678f469e971b7c53f4f4593ee28b44e3899312b215042978f470da62f843cd87ef10b621a402dca2d0a5e27dc2a08563093212dc2578f45008e11e42d5805b1e93075c3074f47863a0e14388870906160c243568be110b631e470d83d104ae0cfa116c22d045229ea776ceed14a13d16516852f095e3a3c2378f438b12156a7a0c6df177d3bb63ae8eed149d3cfe3918a4c9e7b14a43034f3b840a191279cc6470c863cde16882229ddb3cdc7488915176a1c8c7764f379a422932783c3cf04120cfa3aecf01149e161c39a86730e7237ac3ae85d50af6121478389c914b2312452f86130d9a194c4618b1f07363a3a783c9b514921b546248a4b0c26194c691cad5122e29fa624c6bb189237e43a9475d8b0e1cd43398deb0eba282c4f189a114063c1c48a8ae11dc234bc502475d863a161c39c83750e6a19cc6f5875d139227dc52c8a2d0a5e3cdc2d58df90c0e312445688af14be2b846c786130d9a1954388824d04a6348a79bc5870e6a156c31d87528ebb0c742c387350ce63c1c48a8919106235bc3ae8f358b563cce3038f318a5e288a789c52f144d312636386210eaa0b3c16386490d421a9423f851918913c2e2978f188ebb161c39c83750e6a379c2ad80cd0c760d041e6875c9e0f1d8c6728f0a9e033c1c7808a4e9dbb14d448a89191116225c76e88229e0329445008ebd1e263c025f7cbef11dd3c9e31086bb0d3e1d4c3aa8ae91e4d3c4e5288f1314793cbe36a8f2d97a23442789cebd1e2628047948ebd063a28c452585351e22292439b83750736275c06d8e91122a222c4188f2b8a9a0d0c237820518853ca631086bb0ea61d5432184f71e4f067c2e64f138ce628c45118a490a6a360a783cf071e26293a792ca571e473a442068377045e3c72790c67314ae3c7e6c18a2a9e2729447898a009e3b343475c4f1b8c26123c6d44f198ce62892789cebd1e2628f278ac37715893c4e18e89b5128e3b845258e91122a342c44b8ae11e261c5478a8a490ce61cdc773837512e23c5e206836c9e2b1b7c329848f14453c4e2b68ee712e13c4630986df10ae3c3e48987629e1b14742524f0b8daa252c4dc8ee114a53c2630f86730ccd3c1e5008a511d7a3c02782c8171542186414a4f0388fe11b2780c9ed149a3bfe1c28efd8e4e3bee4778ef9968a3a4277bc61f0c853bd618487109de710442078aaa9de30e143924eef96b623ba776c95313823b8452d4eeb86463b3a774c37506813b9e2c68ed69dcb14bc25b4ee38146027c3064ee19daa17242e38edf950e2d7c3aa4de9936a37a276ecd6f0ad63b4c303400b8052002c4304ed388ba140c2a5854901aa12b42718ed29db7210c1b54ed9863a215a76bc39b0e713b563a9875707fe2a1a769c02910b6218c550861708ed3b463eb87c09d9f215c4894ecd83ae3b2e3cc87f49d93244c7484ec78fde075a5e3c609178e16b45554ec5922a3b0e5da8ec18e4a3afe1bf837b13c53af65288ebb8bb228f275cc32306d53ade14c86a29c3b0a9c70e4eb592a2262c4df89dd0c12181c0ea81d31d6714b42938aaa9d63290451f86cd0d0d3abe07b83f906b53ab608585709d57)))) (q (q (q (ReplayFast.packedGroup 6 0x3b527d1c82d17822d145ea8a451e43162c7cf4ed593ea3b54530839b1dae29142ec85351e421cda7cfc83b12260db43b38b6b82062daa7ceca91108a2d141b587670eca327c11385dd1f3d3b564aa89c3131e04845e3840d1f592f1e39388f117823c1c77f88f91ade23bc5a282071f423e74208840f0ec22f1a03cc85d00f21d72025c04b04b901e603c8ed49c0b14d4523488f911e334a03cc0791c0a3e8c75f89f29f470ddc7024f278bfe12ba702c079063a38147d38f270e4e23c447788f917822d146b78b291dfe3c1c1a180db1f463e947d68411081e2f1c2ee8fb29f1f2c6c4a78c4104021d5a5e3cf8f03ae2f1a7d6c31d0e4e23c45e0834301b63c1c77f8b2911f235bc4778b4511ee20443b287670bbe17747d68fb397c229dc3f78c791ed2075c296860e9f63027405082609f5f0a2c1d64fad85be0ba412d4fab85ca2aaa7d4cf691ed93e9e18e8027040e0824793872711e223bc47c8b5117822d146b78eff1f463e947ce8fa10ec210442078bc71f1e075c06d8f9b178a2f6437186070b5a3d5c3dc87fb90ae153422b87fa9f371c9c4788b511f353e9648f895d18813e8639388ef168a1d9c2ee85df0eca23c45e08eff108e2d441038027063a3e844238b510412081c013831d0b5a3da47ab87b914ee215c37286e905ca1fec22b83a7067a15327d1c925013631027d0cf991f3e14dc2a4845710ad3e7e3c987910fda1f040ae8f9e9e4f254c7934f9f85ca0eba7cec72711e22f0477f88ef168a2d443b187650bbe17742078f9b97c21f0453b8c791ed211cc3c88f998a72035456144738a6e11cc2a44f97976a21227cac31d131626fc7ca882d152221141b68ed1016e0ea27cac31d1dfe0d0406a898b137e3b447ca883a9da30db47088ed102213e5642383a90f1e0e9a7c9c5490c223e4623786489f1f1fbc3f88be11ed23e1e5e2860680f338141bb80789eab22ac68840799c0a01e47c38f8f0bbe17742ec87611f0a0c743aa87531eaa0f341fe85ab10e620b45598a91108a008448f892507520e9c17287b70f821f641b6836b016e044411387910a6e3cd27c7cf850eaa0f346688ef910593e360ab85a29f17189c3504f87840a3e143aa875307fa21cc55980310c9619cc36a894a9f0b32ac62086bb0d9e26f2655c6bb0d9e253a03cce0500f2177c6558a7f063a245448b88311b1e2ca477f8f0719a20f343ab875510e63e146204cab94fe3814104802700f217642ef85d5063a245448989171062211c6c78eff1eaa3e1462088730eae0f342d1815719560ea261fc5c5187d3e16354891f124a3e0a7aac7550ea60f341fe887306822acc06d8f0592863b5c49540799c0a0c743b1891510622ca47838f8500f23c146688343079a036c3ab85ab10e63b7462089431256162c7aa4f0588221d8c03f807900e624544188f071dfe0c7459489191ade244c42382071f0e1d5c1e6834107520e9c06a81a50c1216b42a28c791e0a208a7c3cf870ec53e260d6836c9f0b10347028763122a244c42388311dfe0c745948f89079a33441a083a9040e03540ae87eb0fda3e144ae88730f221d4c7c086bb13793e16620891510623bfc18e8b29124a1e642d68f849f131d8c3ab8f878b5621cc7c2c9191ade3104688893a9f071c2c38483091d653e0629b861910453dfe317829d0d413df629a856c9dff0c741e880dd06813816497899d188121763ae885d1c0a3bfc5324f7b837e11227bbc0170026010277fceff1eeb27d453085dd0bbe0e1439288f117823d944778a9111ee307c423831d1eea1d847bb83d11ef30d040bd83a89eef1b2c5e089f514c20e144aa89c3131e3de41a1836d06d638440578225045e29dc52b87cf1552187c33880e1145612140928f768a7f14fc42b4f798d9627d4530838512aa270c4c7836b1c220894117824f14ee295c554861f0ce228ac2428f778a5212da7bac9f514c20e147a64eff9dfe298279bc6470c8607cc79b4eff9dfe27d27b9c0b102b93dc631086bf0c913dbe2948f6b808e12e2702ce051dab256c4e48c409c0b381476a4edf83ae182a702c5bf1a2a3b7c70283851e4d38162df87570ea60b4c68a83a11ed63dbc2ea8e050b461684031808b14ce158435d8d7e9edf16fc3a98d1518821aec67289bc9ed716fc68a891517663c9e4e08c409dbf16fc3ab87531a2a0e844ce8e0307fe2d7c57484f90b4e3c9c2b0485d8eba217451c89f514ca0ddc76f85d50bb229147a38aff02063dac3398f6714ad3db636e8a769ed70c7448a8d0b1e2d3b7e4fa83771dbe3a42792c6d514ad3b7e51c831d122a342c76f8a45081a0db4773810b13bd3b7e7a386731e491e5630487950c19217642e89c91ec628ea42ec85d1da91e3e172878e9c071d5c70187529dab24fc4d68c4097573b542e185c51dbd217618e83a10b7e1d5c3a982d31ec6018c42e8de71756299c63d4f638b7e1d5c3a982d31a2a381435d86c500e206440cd85a70ac23d8628b8d7e90bb16fc3ab83cd136232442d18cab02ae2f5442e83a89e4f030474a4bab85a60f3468a85871bce156c39c80cd033613e41ba8071068232ac5d5475d8eba2802780c6150c2e29ea48dc6cf14fd2176425891a8ebb29443ae8f0113da21741c28f270bbe1774518894512fe26cc527872711e223bc47c8b5117822d146b78f6314ee1f045f087ef1ec2) (ReplayFast.packedGroup 6 0xb8c33f4ffb83121e3e588834080073f1c03c840d000627a43c783751ff61d9c48a8bb50e4627cc8028379139540162c687389fff005444d4ffb86ea17644f58ebf16fe27ca3c7c92d13360c741e98f790f1e1d9c48a891310622e144238cd11ac20e9c15981e50b661ed47d5c80304151e3e7bc896713360c741e985df0bba3eac4838901106221145a2834107520e9c3b280b10f1d3eae2ec89eb0bba177c2ea8f7912ce24b44cd831d07a635843a185ab0b6617fc5ba872713e6161c6f3855b0af6033423784850682279c4198c1f095d2dd618e88f111de2f044238b4519a20e9c3b282bf1f55000e1bb800296670d1405880e08f97005446e4003a00a0c741e98f791fce2c944838901106221145a28b2919a23c1c1a083a9074e2f543b28767040e02c417285df02ba1fac3f687d1103a038414a86df0d06208c3e58003200226bc4db86731e8d2c967bc831d07a635843a185b3166600043b389151226246441888471ade2ca466883a9074e081c7718abb8f72401a000cd610b561c8418e83d30bb22c9400089af0b0e379c7cf80cd15752c965928b75165100062ef83d30e862ccc6b085b31ef20c747ff8799000200dc3f6836d02ba20ec42383a89ef30c741e98f789fcf0c741e98fe7120e24044188bb5108a2d145948cd11e0e0d041d483a717aa1d943b3820701620b942ef815d0fd61fb43e8881d01c20a5434188230f96000c8008c69137d3f9e18e83d31ac21d0c2d585b316663f9c7fd9008a00f3f7c40f90069ff73fec5fd8950a0131d9c48a89131062211c5948cd107520e9c63c82071fbe205c803c07f0d560a527fdcffb1ffe1c9c4c550059ffa3c861bb831d07a63c847bcce19120e240441888451ef13c864d5893d063a0f4c7908767122a244c4188d0b170a211c1b68d61075206b42d98fde9e4325dc4d5893d063a17647ff9001145e2e1479089d2a00738645398870a00317742ef831d07a63ffc4838901106221145a2834107520e9c3b280cf0f1d3ffe2ee85df063a0f4c6b087430b662ccc5548a770dba1d9448a89131062211c7ef83a896670c745994ffd935624f451b83850e4a3fee18e83d311e223bc5c28bc1108e2d146b08e1907521d9c2d985df1fbd3fe64858d6f0c113cf62d98f3c9fef03341a24ff5815e14f42b64bc595522f1453b4ff38c4219227f8c6df14a93fbe3f88a7703ae148c3064fed8b0e16344ea4bc58bba3b545e28feb8b663b3430647a38fea075a33fc67f0529008e01280230f4604c27f4c6e305293f9e18e83d3137e26ac04e80a30e4e23c447b8bc1183e0d04066856108de3f9625c89a69faf103c2088fd69fc733447838207152d3f5e39388f117823c1c5548a770bba3f5a7f0c47f0ab53f7e18e8f0706821e640588fdd8fda05727ebc915115a1fc47eb8a769fb72c447b24fd7978a075c3064fc780f23f1c4fb83771fad3f660d486089faf16bc6b08907176a20c444589c71326256418e83d30e4e334477f8f070682298c10380d501b6278476b8a470a6a33a441184571fab2a8463c8fd388ea28b27e3c079081a3f1a7e8c31d120e24044188823108a0ea41d381ef0d060a5402c820902ba03541a24b339e0e0adc599882c9f8f0c741e985af1ac224044228b4507520e9c3b2876705ca3f1c7c34fcf8d060a527e3c5af1ac224045a287670bba177c3b283d3063a21141d382e50752242c6b789071062222c5c28b8d1f9a3f1c4cd89670f6e29dc3f6815d01ba0d142a581e51f753f1e1bb8fc69f9303741a24fc791163f343b385df0eca0b945ea8831063a334477f8f070682081c06d8fc71e423f227c3c5dd0bbe16bc6b08907176a3e1c76089f29f0f16bc6b089071062222c18e83d3171a3e1c1c2898b137e29dc3f48fcd02ba03741a2854b040e3eea7e6c53901aa152a7c3c5af1ac2241c4458b8d121635bc4808b45176a20c418e83d30e4e334477f8f070682262c4df820701aa3e1a410cad510413f2e2c887388a1f143c2b54be78bc22f9c5ec4fc992f626bc7c34fc7932e258c7c34fa78b5e30a46b04f878eba3b562ee8f868ebb2f847d38a7680f31d7403c8ed49f8b1b545014fc38d9e28127e0c7570eaa1b1c5594ed59daa28227dacbe114ee3da47da8fbb15853ed606c80d11f4f31e4239878c9dab26844998c409ca317647be485d836a0db203cc85d00f227d45328ed513be3e9c53080db070625544e1898f063a39441a0882d106a21145a28b591f6a081c1048e910bbe17747df8a77081e0e9c17287649f7f3da46358fbb8a6e14e43c64fb581b60c741c18fa714c239441a088350fc620b45a288451386263c20683a9074e1d9c3b281b105ca177453b87e91f3a30ec5154f9d83620754300815d0a723cd2302c6051875394606d838307a23ed42068f9d148a176429a8e5117a93e7678e820512aa270c4c78541063a28ac7ce8fbb0eca245444588230a9a18447dec46f0c8d3eee3658fb71e493ee631086449f6f187c78484a115f53e7618e85370a723d5c7ce85ad08ea221c2a84f1d8ce6295c36a822f1e3a1d927dac38301b60c741a1883516b220b45a28a91079e0f444aa89c3131e10343b387650bbe17741b6836b1c2204141138fb397c229dc3e0879118f23da42394fa781b60e0c4e1898f063a31a44788bc1068610347d04fa583f60aa276ac9f506ee)) (q (ReplayFast.packedGroup 6 0x22b444588311f7e40be1038342a05b0e0c06d902918d23ed447c8d6f1da93ebe35d864899030c741e88c809f3b1b747ce888b10623f347838eff0686081c3ae4f9d8baa0e0c06d902900f625444a989c1131621242ef85dd14ee3ebc365831d0daa1b3c52a8a5b0c4e3e740bb83d1150e409681283a69f3b295452d862713160e0c06d902914ee1fa4456884912a20c74759860f1f423e741d7828720571aec3504fa190321fa418e8207052a3eec7df83af110e057467f80070c3901ee06d83830bba177c18e8c691f6a23c403d8bc11f420d0a814c0a3013e027430781350fbe22b27d7c31d05620f3c1048ab31e6a168c7dd81571f5d409e129865a9f6b036c1c1831d18d23d2447888f916a22f043f18b2b0686081c7da8037006a04c2812c2870d41408e3b38411070a3d247ed8ef111e223e45e08d6f16561824303901983ae1fc42968aa8a01b028c04f89bf1f5b183c5e48ef085d32f841744bc7870a2f1c7d64fdb870a1c9c56d8efe9e930e147ed47e19d663d22174c7ef1e9101e63b08a7e8007000c03c8a0b201a27f44f182e90fc224546859018a0430f543a182b7074d407e5888e06a03b1b7477a501b8822103c53b5019a032406c4ff840d06460df4563501b8b0e3d1c39c8375081a3ae411786731405406677389cca01f182430381d709ce3b2a3f0c00300f2282c80689fd05d2403c74885ab0baa176430085ff13fe161c57f8de70af61ce42ad8103019a12141ba813908de27344fd812f0fc212ba807d00d13fa403c4838d0b1d2217542ec89ff0b0e2bfc39c810306ea3c5e1918f16a01f3a448078a7e85d3000c1748915176a1c8c50342e98006281c03c8a0b20320ba474843ab81da0682174c9e307121c9c47b881111e2211c5c2899f12d624c42ef85dd203616cc2da840d0eca0ba453b87e915520f543a182b7074e0eac194815c85d30e24174501b8bba177c4f183890e4e23dc60f881111e22e144cf896b12621d143a083d507ae10343b282e914ee2aa427384eb1ed627ea174c2df05d2097c02389faa0332734503900d13fa3a44809c5d50bb227fc2c48ebf0646103439388ef152240461b681030afd2a561178a94a01b278c806837d2026281c2d7899f1262273480c8915122624644458897170a35bc3a2874107aa0f5c76b89ff0bb214d48085019a02610344e68a0717aa3b5c4ff500f8e8a1d041ea83d7201d404e75f900d8b5e267c4b5893113c64034503840d2026241c4808b851116342c5a28bd50eca1d9c59089ff0bbe40544e6832306da3ae47088105044e29dc3e08fbb0f2227ec2388548a02b162c1918f9ea027278c8068a07081a16bc4cf896b12621d143a083d507ae404c80a8767122a24644458d0b1ade182430384e718f20c8c1b68eb90246089c7ad854aa02f26840098017002a22d280ac9e3201a281c80985af0e8a0f5c1ea8741081a267c4b589310bbe1774191900f0eca24544458d0b06da3ae4082822704561d72807c5dd0bbe267c4b58931201d404e4e685af0e8a0f5c1ea8741081a267c4988ed713fe176429a8bd5122a246444588971ade4046674856d0c1213ac3cc87f5034e075a806c5af133e25ac498872711e223bc47c8b85168a35bc3a287411daa0f541eb900d0eca1d9c2ef900f8dba3f1a806c99f12d624c4208840f1f8f29dc35a8aa89f132e146b04f6f8b5e28c2763cee31daa18245f081811d8d1f364838bb50c0b1c9c5264003800627dc1bb8fc7000627dc4e38959063a01e41e986051ef21f3441688371522211448683a9074e35843a182b70b661e643f6836d162306b405b815c8f9b28ec3408a631ef2271c4ac831d07a633441a084b1120e24046858dc9108a0ea43e68f6f1f123f7a3e6c0b101c21f343f3836d035a0572258c3d3063a0d040668f79138e264c4ac8d610e8616ac2d98de70aba1584523858d08de278451680cf008e3f8c29d848709623c1c3dc881f19a2081c18e83a9074e3f7c03f81b10cfe345a340cb110d02401e62c8d608d030f4c18e83411e0e3de44e389590b662ecc3da88490fa20ea43938a2d1fbe02c447c81ad034a03843f18047026518167e38003147627dc18e807907a640145318605120e24044188dc9108a33441a08ee713c23dbc801831d10620d044f080cf13ee33441038f071b92271c4c989590d021ee47f183ad103e0b8c14a86191046116c7474f6f819a081451d8f6f187228b402385291eba11bc25c4f5d896e123c7ae8a589edf157c2378f6f1459181651d89f7200a298c1e98d611c321d0c2d9845f106620d44088c1f0fc61adc2d58a3b138e264c4ac8aa9200e27843028c39145a011c804900d05ce0b7412f500d94ee402e291848b096d40260d981a9026518162d5855d0ab603342378a2d008e1812803c9c7132616342ad846f145a102c76b8a47081229dc2458523095d117e2d589c71326256418e8cd11e0e0d0410387b9019a207c6f3855d0ac2291c2c6846f13c228b406780471fc614ec243845f0d020eb4258c8491b92225c25885ff0ad51a060d78fde88bf0b8c14a867f0d02117c38d500598b20f4c6b08e190e8616ac2d98b1107a628ec18e8bb31092271c4c9895919a23c1c1a082070f6a1ee406687d1103e15842378727145a23c447b8c1f200a03847f18047096a117422d8856a00b02c405a83ad10ae) (ReplayFast.packedGroup 6 0x10342df8b2b0b46048403d856108de28a4761c52f1ed51e2e03c8915176a3cd403c8915176a31a425985d90baa20c418e83a10f163afc4e589ed13d6162403e44b389663b0c5264fad8d523e427d4c6090c0e069c80c4f359de227d2761c4b313da1e2e7d48078896701e448a8bb5096627d47788a608967150403c89151b92342c418831d0b7e308c4f98951131626fc7d689dd081a0ddc1b6836b020608ac514852f0f16290c2c48c310aba156c24280cd08de12cc12783428f17245441883771e0e24646b789171b1e043c3c5900f1d861b6c79a501b8a5e34440c2860ca01f3e0c8078fd789da16ea3c5c9191ade2454418831d07a20a2c3c583409f5b01e461189bf131625444f98541123235bc48a8dc91a1620c418e838319023c1c206836d06d6041c1158eb31452181c7b584e90b753ea648a8bb51de13e7629586ad0e1101e603c8e909eeb07142d34edf9d663b7a7a8c1d71e6b1edc3fa4bc788de3daa03dc18f018203e203cc0790baa01ec5308a4d12a627042df85a1081a1d943678a5b099a2d7c3714b2b949a176452185d513ba0ddc2c4807d067b2f047cf407b80f215047ba807b070e1c9c4788bc119022cac47b8d8f108e17742ef85d500f20c7419e899b12ce27b42df85a302ae279c5e38765075e0ea415a82e5079a29dc042875b155220ac3548529061a1c4a5e3c967133617742ef840f0ec20214533c82b0ff714bc384871105760c3219ec07b070e1c9c4788bc119022cac47c87e311ee307c40885d90bba177c03c8f49081a1d9419e897f13661b5436e8eb30f82219c51187e1808e14fe25b8f5109710cf61c388470baa0c742df85a302ae0ebc1d4853f013e027409a833d1f6114fe17285d90bba177c2a086cf0f9e29dc40c8295000a00240f7853e8f9f00ec01a8ee512e501f62df8d150ab615742d185a1019a063c060817308c613c41a08095010e0f3426c8a870eb501ee03c80030f0e01ec2ec85dd0bbe0c7403e897f13661f8203ec5ab0bb217541d085a30b42055c3e78ef100fa23c44cb89af108e16242ad855d1c0e13c453383cd0d8e1d6a3e7c5d50b46055c2d08d150bb20e844ce8ebf13d6272c393858911e2156c2ae88471c0e118c27880f301d20f340b9875b012a2a1c26c407d863a0e1477888ef152201f41c28ef111e22f0414588471e9217542d585a302ae17742ef8541063a10343b283af05ca29dc3e788190d9e0a54002820701c20d0a145c31d1e6901ee2ec85dd0bbe0c74145807b12fe1f8681689ec80f717642ea831d00f627d44ef8a45070a3bc42c488ef15221034808407b851617542df85a302ae01ea145c0a3013e3eb44cd407b8bba177c18e807b125a259c75f872711e223bc47c8847152235bc53f8e111c0e1edc1e883cf0fc101ee18e83851de223bc548807b00fb00dc01c836e80f70e1477888f117822cac47c8d6f108e3d242ee85df063a10343b283a9075e0f4417287b70fc101e603c807b13da1fec518828b149a16c42d6807c8ff728c43b387fb0b6216b44a2897f136629341c28ef1176a3f5a3fdca4d1de2408c47c8d6f1dc501ee2ef85dd128a25fc4d989ed1462293403d8f491de23f6c5e388f9081e406c6b787b71ed21f863fa87e080f33e7403c8e908dc71aec3ad407d81b60e0c3b3840f08221d8c18e8c691e9223c447c8b51178235bc59583431dc6081c7da87b900fa2f643718f570ff53cd61e88ab09d87075c759860c80f316ac18e85d500f227cc4f485a302ae259c496899b0bba177c20687650fba3b0c42447dd875e0ea415a82e51ed229da03cc5ff0bba17542d5831d1e6a0e0c03c8a39127a26ac4bb8a371e923bc447888f70b462f044238d8f02ae32043ee8765075e2d2c36586cf050e28cc51a862720551f763b0901b0e1213b455440798706180406d8079013a26fc09a8bb91de101e61c185dd0bbe17542d5831d00f625444c585a302ae01e43b286dd14ee3da41e787dd1e0d3cd62ee85df0baa16ac18e8f35135625dc51b83851e923bc447888ef0b46211c5488157081a29fc75c8e11075e1b3c1138a7710320a5279ac5ff0bb2175418e8f35013a26fc4d783851de2103447b88ef183e2a441b68103206216127cac485096d3cd62ec85dd0bbe3cd44a8898b081a0ddc53f8f95079e3ea2818c485201b12dc4d34f9d9d220c742ef85dd0bb23e744cd892d12ce27cc4f48ebf0e4e103453f8f9911e223bc5a88bc115223b4475c8e1101b631ac53b834303c63eea7cec5dd0bbe0c7480683831f3a26ac4bb8a3718d23d242068a7f11e223bc5e08847152232041b68eb91c2204141138a770fd22064367815d052a0eba7cec3830bba177c18e80db205201ec5308951131610347ce8a7e80f717742ef8fb5081e01ea806c5d90bba177c18e900d135625dc51b902d870a103453f872511e223bc5488ed106da3ae47088005000e02e4117861d94ee215c367861ca01b40342ec85dd0bbe0c7479a8951131610341bb8a7f1f2a0f441e786dd17c23acc3f781d71f7f183c456888b1a163f347684f35863a3bc44778a91081a2f1c75ac03700720dca5e3c3851de223c45e08b2b178d0a2e1c18767081e10443b1831d01b640a4816895113161b6c80d87e91d6a0f3c1048f071e6a20b429c8fbb108a0a2c1d6805902b93ad64c589510706036c81481211d6a))) (q (q (ReplayFast.packedGroup 6 0x2f0452885d513ee298c7b28385138e264c4ac831d074216fc03e85a10dc61d6c25d8a5f0d523e0c34585110d9a18647a2859483df0f4400081ef051520062c4855c851727dc1c2872511e22f047b288ef152223dc60f8d8f13c217fc1e885d50a8229944e38959063a0e845288fd70b7601f438984e90b12291c51684b9095e094c70541ef800207bc4fb41b1800219fc00089f7070a1c944788bc11eca23e46b788f7183e363c14581b10a8229944e489c712b2256c7eb85bb09b613945af88010e1106c65e089f7070a0a2c7b281b0957716fc2ae480185d616ac53286e314be1b442a089c7132625642dd84e508163efa33fcd19145907be1c2872511e22f047b288f7183e06c62a089c712b216ec27484e51ed628b203cc1ef0cfd000618e8dd30e7a0f4c000899b12ce01e44f485af1ac2241c480888b108a2d1420683a9074e1d9c590876503620b942ea8a770fd227b40ab89e90b4616a427985d302ee3f340ae40798002374c03c840d12ce24b44cd831d15761d9c5ea8b210eca17542ef89eb0dba1b3c36a85870af62bfc3e089f113de128408188090c4e1c7c063889b03c208e41b98801170a20ea55dc9ed125a266c1e9831d122a244c4188b85108e358470c874307520e9c81085ab0b661aa43558157050e1ed43cc87b913e2200c3f6881f0c421a842d185a70a322aec0ae80050162082c1a24abb834601fc2fe82951bce07947fb40019ba601e4000840d07a60c7455d8b250bbe17742ec8f210b5e35844838901170a342c5a287651d6a2ccc4cb89af0b160ddc7cf4b33863a240442283a705ca0ea44838831207a02143db8a77103e1fb47e885391f7605741038fc8964b0f4c18e8767122a244c48c8831170a211c6b7903d1ac238643a183a9074e408459285b30b5e3dbc35482870f6a1f443558a350c422a7c35284cd171208145994b898906192255dc3d3063a2aec3b38b890b5e315c539ca731ac12e261c18b89063a400c49e897720012aee1c18b89063a400c1e98915122620c45c28847207a2c2c7838d610e860ea41d382070b662aea62bc38318ad3de65398340971326ac2d780db20512c964d585af206d2a6e373848d15362f6240ec53b0ad5000603c8dd3164a17642ef83d3063a2074206837700023de448389011062342c422834106da0ea4058811117122c4281fc30b0d6e1c2a81ec025004e0d1281dc6b50e1120762ef83d3063a0e0c801840d0002241c4808831108a0d045858f0707520e9c067820702ba1fb440e8b450eca1b743678294a073028438850378146027c30550359ac234c43034b2580f2374c7488913170a10341bb8b249d67028c759503186ee0d02816cc0910d53efe7718f510c193e862b888991e47307c3e74dd380f2000c6e9878513e9374e03c80031ba61e1451c8a4f12aa270c4c78fa1122a3efc1bb8f229f7f24646b789171b1e244c4238915112e342c4aa89c3131e0c747df89df073640c4515852f1a223d64388860d0b620c241858aa91fde10440d3902ca067040c7be503193be25544e1898f063a1b2c36d86dd0d9e1b5452e8a570c4e10340288a2b0a5e34447ac860d0b62073c7a881a7034a3df41d483af148a0f3c143858b0f721a9c0a9881f09aa044c14a81e111c93ff629a856a9f7f24646b789171b1e2454418888b12aa270c4c7831d0706036c6408343040a1e2c237900f1046184432486470d5219cc5158a571f4714bc36a87089f4325544e1898f063a3a442ef85dd0bb23e844ef840d06ee29fc7d186dd1e0e3bfc53b8eb31ed23d447df4fa18bb217742ef89551386263c20687650dba1b3c36a8a770f3621a4515852f1ffa21b45e088471f413ff60238ffca05b0ddc1b64edf94ee1edc7b487f51dbd40ae29787109ffb3dac25b8fe788e212627d0c0db07060c7477f8f071f420d0a7c3c74b0b413dd61c18c811e0e2aa278ec1d31555374e03c840d1f0e374c48a8917123220c46858d8f1ade3c744ef858d1fcd3c764e1898f0a820c741c18f1d06da040c0858107148a2bfc2ea8a2b1eea344278ec6cb0d9e1b5452e8a570c4e0dac1128f1d0cd1374e5ea8a450b0e374c4ef8fe786ee0e6c78e873a9ba72f5452285870ece17542bd8aff063a0e0c24281031456011c2978dd3096d3e1e03c878500053dd6783831d16520a2c7eb8f8296eb145426c44b39eea168203cc07916ea27cc1bb83d3063a12cc2068a370b5e35844808845168a0ea41d387651f0e1d9a259c4b313e53e1e1728f8696eb0dec59a80791fce259c496899b081a1d9c59085df0e4a3de41e988f1170a35843a185b316e93f9e03c90071fce10347fe50078b5e401a7f3c079096710347bc8541081a3f9a03cc079184627cc1bb84b2a047192480cc8eb0d492cae2d880dd19a512ce03c84b3184627cc5308a37122a2cac4df898b12a23c8e2ee85df10623bfc7838d0b11160c74206836b044e08ac53b8f691f9a1d72595c9f316563c8c52a500f9eae150c2968606965727cc51b891510623bfc18e8b2b146e27cc48a88311dfe3c1c4df8951123235bc685831d145234442978f690c1a1fc40eb84111e6b069c1b64b2b937e262c4a889171b1e2454418888b01b60d0c102861f0f1611bc32486a90d7628a47a78a5a8f1715442a685ad1ead12ce03c89151b920c741d084b30baa1e2c4f98a61149a) (ReplayFast.packedGroup 6 0x28042df86818b4612c603d856088bf016c8098a0a83df1d9c3b1860d0822103c36d81851f7d016e001800113ee016c1bb81ee88af34c430541ef93ee1a0453183d308ae20cc4168835106e307c42287e31ade24346b08e190e8616ac2d78a3b145a1aa41e989f71392256c18e845f13c21634345855b01d203cc237847f0902234c0388625042e19143398a590a5e07bc25785d5090a123c2bd8a4688bf16bc1e989f7063a117c61c8a2d13ee011c09081ef0c0204cc2b48e8e88bf16ac2d7845f147507be2d78a3b0d5216cc2d589c712b21adc35587990f72297c3fa881f0c4207bc4f0858d0d16156c074847f145a234c29781e10c1a075c03f81a9052a0e9a0f7c45f0e5a07bc321445f83de156a22bc45f147616bc6b0890b1ade241c18e83d313ee315c77f8b0b138e264c4ac84b110ba222c18e834101aa3bfc4e3899312b2152441184571fa63f8a258c9f70b5e35844838eff1e0e0f4c18e890b1ade342c62b879488bf1d344fb80510d02298c585820507a60c741a080cd145a15042978cd70b1a30e44f085db0bae011c22f8d61120e37240f78f5c88bf0c7443883d30682033451689c7132625642d585b30ac23dd40f78a7710da2c7c1848b8511be32b422f84b099af1a2c2af8d61120e242c6e48d6f03de183c4f081cf19f11d363a689f68f173fe46b0474d8d02298c1e9831d06820334516852f0a82271c4c98959206a16ac2d985b50d16163461c856113c207bc067886b1fc6302403e468b8b561572340c385200e4014340405b8002000c532878500b5151e24784ae85d3181c0d5860e80b70004532805b05d227dc5318ef111f235bc47788f7183e363c47888c717822d4451d8fdb1e920c74001868b0b561d2c7e689f7070a271c4c989590f1619f43a685471ba51d361c289c7132625641a1874d158615442758f568f17271c4ac8a5f0c421e2c2a38cff0a92115c237864911d61a843658b250f6a1ee442f88cf00521ae46574b258a5a13ac384454781b614d42a38b25166714bc5164b258c1e06ac0eb87ef1142179428684af145921761038f571eb614b43f7885c8f170d0c2a882051f211a2e53289f715223f6c7a48385138e264c4ac831d164a2ccc52f8cd701aa1e2c3458dd399fe152430d86191fa91a2e4fb89c71326256418e85370eb61a2c1e686ad1fc5335e66b834096670e144e489c7132625644ad831d0c421b8c1e68b5f067e0d0426d820501aa3d5c7f1864919fe117423785491e4e28b2592ca9113ee271c4c98959063a1aa435d8a5f0e9a036c06a878b0d1633fc30d86190f1a1e443f887b50a5a217630781ab03ad1a2e2ea89c71326256438a8a510b4212ec3458685051e0a44288875d036e21723c5c545164a186c67f474d94be271c4c9895906861e2c3a6854b1fa63d5a3a6c5ad0bfe3da42a187b50e121c4c4328cff10be144436986cd04ae18640148a77096e176c24c42e980020ba4001468394de120a174c9f714c628ec77888ef11e22d445e088f71b1e23e43f18d6f05d22a444238fdb1e920e144e489c7132625644ad831d0f2a16ac2d6868314a20f343a68b5f067e0d041038f5701aa271c4c98959166633fc52f8611099a1a942d3828702ae0eb23cac9c712b23ea430486070a5a1e643fa81d703520db2341c6e314be27844238bc116a23f6c7a489c9138e264c4ac895b063a1d6c35486c50d8e01c40ee8683019a03540d0815716660a443ca83ae96672c94303852d18f23d6c550861919fd2c962d685450f6a33fc30c87908f2b271c4c989590812102c7c186d11dbd1a0e7ed8f49070a271c4c98959063a0d0c3c5900f19fe2b0c7b487f1145a14bc306870903ae1a0c0d481a5075d0ba67ed8f49070a271c4c98959063a036c62b8343079a1e2c8078c5d0b5616b437187b514be217c3ad8cff0d521864014852f18761c240e986d10da63ed203ec4871039016e0008a6500fa016c2ea800114c627dc1c2872511de2a4418e879513c20ba475e858920211e560008a630f2a16fc5284795800227dc1c2872511ee307c0f781210baa158403d85a314a1016e03e800114c6299402d800113c227dc52882e9870a1c944778a9111ee307c6c788f1178227244ad831d05d216fc1e68b5f068212040d842e98b7e27244ad875b0d521b14363807101e615842378a2d0a5e12e438982531d71016e0008a6313ee0e1439288f7183e23c45e08a65063a000c0f7805b079a1d3c1a081b1819a158202dc00113ee298c1c2872511ee307c4788bc119023d9447c8d6f1b1e27dc0f7812114ca15044e3895914a216fc2ad85610dc61d6c03d8a5f0d521b142d185a70a2e1364227805b03a61e5202dc9f7138e264c4ac8f830da21b4c366879b0f6e218443487f500b6165203ec00114c627dc1c2872511de2a4447b8c1f1b1e23c45e0800314ca271c4c9831d036206dc03e833f0682081406682e908de28b429784b9095e07bc12b824f0a1a1c4417587b70fb20dbc2b480af02210ba62b0874b0517192c324861f0cf507be2378ec3145901f60008a63036206dc4fb83850e4a23c45e08f6511f235bc47b8d8f14ca0c741d083cd07a20e8c0f7828b14a227840db85d5138e264c4ac85bf00fa1d6c2c486a9148e28b47c185d70a5e0bac174428b8002298c09089f7070a1c9447c8d6f11ee307c6c788f1118e)) (q (ReplayFast.packedGroup 6 0x17542ec895b211f1dfc3bc841d069325e41a4908e99b72af42d5894300ca00440078069001a1cf42e98deb0b1a24ec66d88b2a1371d044848d8f0e121b2c6e85099883a377284bc3990501425648c90939ade3442848ccd71a21423632c81090459422e20f877699b71c740188011001e003401786470c9219cc33c872d0d52229444d848f008e14bc25b8c1f1b9222bc46c8d110e1217542ec86cb0eea256a55ecd15127e00340078011211623942d789430e3a247c018802f157a1e0c4ad8cdb2067375c3a04cdb8bb216bc29a89071202242c4458897168a35bc6698cdf1bfa32ec36e8ec6957b250c68a893f001a003c008908b11ca42341e68abd12660cac1c789370e6e24ec81989071202336c5a28c1512b540ce2d7874499b714d4008800f001a225c57086730cf2229444d848f18c208bc2ea8cdb0cb5331667f8900957b345449f800d001e004484588e5211a0f342d78943066e0cd41db83b1157a256c3bc8cc50baa0e6c63b88b2957b16bc2ec874518ee241c495889720662af2662cd15127e250c016802b002201a400687790eee17544c6851f18ee24ac0a581db013217dc37a8cc4a11b16bc4a1802d00560044007800d211e22d419a908d12b610743bc87770baa263428f8c7712560e6c0a5844503b60bd404c508f871e2482846c9430bb216bc007800d066e0cd463b892b07362af408f81bb0836111a55ec5d90b5e14d4492891f005a00ac010839b0296073c49d8609115a22ac454888b112e2e145a285490ad61d143a08e1917aa327c23a848b05822af2845c785211341f43ab50878b46220a842c011001e003465586730d76229478d894ea1071bbc74f50818a2e169a83bc2f508950d264bc834920ed41fe1958884a0fb003c006907b87f60fac19a50798b0e37aa83bc97907f6248283ac5e9110541ce35f86bd00e141c6117861506de04343c8506f81ea0d6a836c56f1b4e1962835c48f008e1964834cbed096d40b62478047191e40b425b50678926125453d50658802100c0384b058eaa1d4c2008403160930363aa87530c8a067c606506382d2169a830c5d71d59417e1e282c7079541760d98db8a0b71c2482ccb3d0e490a4e17081e90525415e10f8644a0ab1c5c19f5053843e1afc35e835906ba066c038504f8076413a828c5870af5413e5549040a09b2a4467f836d06d61854082810715a5412e1c68bf8a09317c437b877ca08f1e0c76b504583820462821c6290c5622e2820c50d207b06dc53b503986da0b9c1b750378a76121c2b75029819e0c841a04b9d8aba157c0cf8b9c954b184c5524e9f8e3a3a7a80ac015002e00fa809c5810a362faa808c51d17d53f96051809d1fc9403e066878ea00b14ec42b4adb81b631a456d83408567079415982949b031b6c2458d80a0073ed4484500183ce082a6cbc5351b2e15b25f7c7250a6a2fba7fbc84b12193f6e5ac871a9faf0f346684fd593be28e45228fd38a6a337a7e8c61b0f213f263b18ce50daa294a7dacd8f0e113e7e05190389f23103c7bac6dd0ec92e4e3628b929ebb250c4d88c4114793d2601d80370add3d1636787649e4f184c42b4f07863a0f447e44aa3863a3c1c77f8343154631e2790c30508853836247885d8ca61c542b5425590ba07bc02d8a0b133e25ac49889e304aa17542ef85dd0bb227fc4fd852f081a3c845f0879b1de621a4483890912022e146858dc91b1e2d143b286cb0d9e1b545028a030c4e1f844e690150b1615ec2bf83230942128c081811502260dcc80b88b504a20a8c70687129e431b74184845e9de7364c7618c791dbf16cc35a87409d8716d41eb874484ab07bc02d885d1416278c4fd852f00a23b7c3b389151226245c48c8dc9170a211c6c78d6f1b26095438887091262267c35a8ec3061214bc4b5901b1a221834554873f1fde069470342558ece244c5c28d93123235bc48a8dc91a1627ec297899f12d624c436e86cf0daa1b6c5028a031de63c744e6858b133e25ac303860d0b5616d42d78f5113fa069c2ad832306da0dcc237825509713c762978d111e7a18342da8f1c9de7189c297899f12d624c480d8d111e7a183463c85af039e2f844fe81a303a6273438f839b0b1a054c063811e9dbf016c2068a0a9d8714bc0238f6b1a2212dc22885b50b5e3ad623c885f0f69382e18587129ba722b46c48f3d18f1364e1ea8cf98d6e1d0a631c8971116318c7be4cd79a621d0242ec1ef0e7a1e1c00147dd857e1d0a3cac6b30e8507be02d800314121e140f7445f9b261d920f7c05b1412282c22f81ef0f291d36191836d1da214e405780b70fba2b0a0f7ca0713fa278c39188ef168a2a4447b8c1f11e2211c5a8899f12d624c40f785d50bbe17742ec89ff0e9a10343b28ebf133e25ac498832306da3b4429c80af016e1f742a5474d8a5e048402385971c4212da0f7c52f0e4623e46b788ef168a23dc4088d8f1eb234443b387630b6207bc36d8ef306163aa415f87128d1708bc75c42298c2e08a432a445f80b6281c75f805b140e278c3ca872311f235bc4778b45152223dc60f88f1108e282c4cf896b0a5e1a2c22f8d191daa1d32345c52f141604847b5846f1d221754345479580b627ea22fc05b0e4623e46b788ef168a27344b58a0b08be07ba3a6c60f0baa177c50085bf0b46055c1918a7f1c22381c0c18f508d17) (q (ReplayFast.packedGroup 6 0x1214490836b168a23dc60f8b2116b6049c772893a86931e0460240078632394c85788ef1522431c1b688f91ade2d141a4893b164214bc66780068693048461d83190022003c00683491ca642bc4778a91218e0db40818979003e15fc6eb90790b2d001e18c8e53215e23bc54890c706da25e447b8d8f000e249448f81111da21f6449d87b70a5e41f6735871096b724ac492891f005a00ac0e78f51029608ac1cb892e92f330ec6eb907d0632394c85788ef1522431c1b6810b125642fc4bc8b5b12b525e66eb878112f21de2490ce53215e23e44908183031635bc84749219bae003c008800d20fa0c6472990af11f21f8c4788bc120fe433449f90c1068224cc490838b071a226c4598135008e24ea860c0dd01b2430283fce53215e431c4788847178206040bc8011001e003418c834112660ea483f50d18302334a867c18b030e334a866d0791bad431e863895b1bae30ec2038dc2a18f375c38e8031005e431c6558648a18f1c74018802f0c92394c85788f71b1e1aa438490c58a5e24ea84ec6db0bba1d8a61dc011001e003472990af11de2d146eb871d0baa30ec4ad8ce511724274862874b218e338c34f50c59bae003c008800d20fa175472990af11de2d1461d895b19ca1b8c45c509d8022003c0068dd70baa394c85788ef168a30ec4ad8ce511721aec84e8dd69877394c61d86a92189432e1da82a8a18f004403490c6a193052c49550c78a2e166426b50c59bae41f43c087549ca7375c008800f001a0d2446e837506f624cc83e89209877431472987731bae25e483e8c3b1241394e86290af11f235bc47b8d8f0baa375c3bb86cb0e160c1483e90c70eae073c72950c79bae41f422450c58f02375a83ad075003d375e008800f001a375c4724d818bc23602861c3130605375e6eb8011001e00341a488dd1b6e314a85ac3d304d9423e49d90898a5e183a003c011001e00341a488dd000e0dd41bd893312420f3483e88e51bae18766148742800f0044007800d000e0434082801f1256187447385891bd5187600380af017242d4008800f001a0d2446e8ac30b5616bc84488e4800f0c6484790af11de2a441b69039080e0044007800d215e23e46b788f71b1e23c438e8031005a00bc32486a9127614bc003870911ce1b2c2b087770b56256c3b08606800f1c74018802f0c921aa42038011001e00341a488dd000e001418c8925123e14e482d86cb0eee256c20a86db0daa1872847d08f127e42d685a895b21860044007800d0b5e4312861c011001e003485a895b218643163c088e4a11f0044007800d006200b42b085ab211e430e85788f1170a1d046ebc71d006200bc6eb50b58ebe0044007800d069223743c3907d216a0dd41bd8921126542d61a4875f0f0e0044007800d006200b485a8011001e00341a488dd215e23bc5a2875f0f0e41f429c90c3158616ac3ad86a919561b8c4a7905b0bfe3392861c0d501a24306499892b217f0e3449050bd94ee42ee2098e110ec942b6492891f00421d841758d89215a182285cc2a50d4142de68a88e6a16b220c47390b38b7e158261dc011001e00343ba87770396101c4bc841f071a026445985f11876250a858c2271d7142be008800f001a0d2439388dca15b06a45554def91ce00c40168dee92f310744bc50a78ba61682851c1cb038a0f1a843c40706d941e6018802d0022003c0068defa14a15826dbc5ab1a2a16bc49f4c998b52220a61dc011001e00341a488dd0632042c1c08c9897e30044007800d21450d265f88933187624841e6834920f224fc4938011001e00341fd88e50b5e1d144858d6f1b6e256c8238783127634442ea8c050ef2161421085309b6f2fc4499832b126e00340078011187624841fd88e5079a0d2483c893f0b5e1d144808845168a01a403285d31d22381c2ea8157210d30ee5f8838f12652fc6006800f002236dc47287851bde0d242b18011001e003433c889b214e19cc4528db711ca1c74017806920f22e2435d894f0d9a184c49d893f1e0a2fc423a8c3aa157249448f802106863bfc7ab4c3b81b60c64492891f004241f411787570caa16ac45e88c316a22f043f1854b06820d0c61d81831ead2fc61a49079127e158c78280db0022003c0068673114a36dc472871d005e01a45c486bb129e1b343098679113641f411787570caa16ac5f888bca14f0e0c782509da0fa1d526dbc011001e00346db88b69c471b547114db78022003c0068def0ce6229438e802f00d20d2483c8b890d5214bc6db8709213a1b543c1895a9b6f00441a49079127e16bc38e802f00d22e243548db6a13b1c74008802f00d20d2483c8b890d521c2436586d512b61dd43bb85f30be2107c04c50858cf224ba6f7c71d1bdd3cb62c58cdb87361cea4abc95706812af62d181571c0d0d264a1834912b60034007801119b6239484e8abd0b561c74853893f0a6a42ac4a5893b1a2222b444b856b090a421479650ab8022003c006893f213a42a645b8d098a6a3422796d09d0e3a199c3658f2ca10b24fc29a801100d200bc5c490851275429e55e800d001e004466d908fa14a23921a4c349157a0034007801119b62394847877f214a019403485cd0bda17bc2cd809908461ddc1f582fb078d42962df8882a14717bc4414349802200340078cdb06922392850c5ed1105427e3398646a13b) (ReplayFast.packedGroup 6 0x1d9a02dc05b1b6e02623a6c3d919f1149620a810706d912f6492891f00421d8c3b28709036e104c292852b155510c6679856e8133016c1bd80310022003c006802f0e4a23c45c28d690e8222e43548ff280b7092c0018bf112b60044007800d11ca016c459800d001e004447283a11bde0dec39288f91ade1f8c4788bc116a223bc18d89250042036c56d8343057a026421885b10b5a019a218cb45193e0af476a84310f52213425e81d507c512f630781350a5e0132218ca91124a247c0108f5b17c2078c0f284131cd638443e4409981b624940108c5d0a9a062c274806787c61e64427405b86f61c94007839700060fac1bd831b000e019c016802b11de23e45488d6f00b6052c0e781db013210c4189844107862c6c1554099801e003400183eb000e019c032802b00d200bc13d8285044a0dac20383c5078605d417b82ab0132092426986ef0cc624ec2998be30a41016e4778a91072e000c1f5837b0636001c033802b001e00bc081836d06de101c11283c304f60bbc15580071801000e5f8893700b6000c25e892b12b60044007800d11ba23946b688b506f61e4c2068925123e008439388f111de211c5a28a9117aa24843b28b210e991e4e007800d002235b445a837b12b61034191802d0056239c000839716620db408181510b121c9c7778942897b0034007801111ca35b4008800f001a23741c0895b081a00c40178b4b04aa252c33a8c4280070034007801100b623946b688b50f0a000c1bb879280070034007801100b623943c28bf1124e220c7b1893f1ada22d449b800301b624ac1cd8737087319e412a40038f0a003c00680111ada22d4441832312b612f44958f050a6a000c41d8b511782152c5d883408007256c1cd87851ada1034191802b005e0db41b58103044a394c3cb843904f6000a3cbc5d90f0a1d5c3aa85ab19a6221c5a28f850ed512f63c2800f001a00446b688b5081a0c8c0038b5906820f343ab87550b561aa425e8c6b110e39d467f44bd86460d041e783431dfe24ec25e883b16a2154423a90ab0f2738f449744bd8a7214dc1918925123e00841b6836b020e078c7dd8f5b0f261e5c63c87ed103e11d42948b110aa2221c446884509de0ebc17082b3097a29da5acc785001e00340088d6d116a220c2068323000e249448f8021106620b441a88cb168a2a444228b5906da0dac083810b020a24ec38f861119fe14dc60383cd079e0f443ab87550b561aa42a884750f6a3e143c88f8f03d21a1a603c537124a247c01083a9074e07a41708fbb0f261e5c53b87ed103e1774588876b00b23fa2172c5b70e81016e5f8895b126e10341918925123e0044007800d180e22d41e9805b1b6e35846288907120220c46858b45108a327c5ea8b2107520e9c00f82e514ee1fa462c895307323a141bc892b0b1639e2742c34106da05ec5884c599d0a3162603cbf112b624dc2068323000e249448f802d0022003c010800d005e301c1ae835f11ba0dd41e6872711e223bc5c28847168a2a443a28ec320420e9c64f8b2106d616cc63c82e117c12fc6008800f001a3f7c8038bf0a1430d74214835e88a7114c25f4bf1801a003c00890a111ca2fc486488dd1d0a1c944788b85000e0044007800d1b6e35a486acc011171434e421836ea1931e0c3bb50a19fbe2fc4007800d00221e043bb9007883e108485080989fbf2fc47ef877498b331648034fdf801e003400890c9116a1e0c46e8e850e4a23c44778b851782211c5488fdf0ef93f662ed8fd8a19b043c2b650078022003c00690071ac2239c2d58d149fbf0044007800d0f02239418d8925005600840178407083a10bc219836b06da24dc11283d31ac23b0c13d83a90b66226c0d68fdea193001c016802f06ba0d7c86484290ef50f763cc884f07b94326003802d005e0d7421b835ea17f129c2c250798bde168283ac61110ad394e016802b19330e6c0a54c07800e00b401790be97e30044007800d180e10845f887790f0623743c088e5012a00b4015806911063264376894f09b21aac2d48e530e8206e40e08907176a1c9c1ba8381219132666038093012a001c60086fe980f41e404b82fb083e1bd437c8c070022003400788a5129e184c86688dd00d2136464c8031005a0044007800d0baa41d447385610b56346445b50cd8022003c00687831c7a1de444d9075045e239c6f58ee70b0e24ec45989430a5e41aa863ccff11dd41d6008800f001a14d483a508f845e0dfc5cf8724a0f30044007800d0132147c28c86f70de632644524c078022003c00688a5129e423c83c8c06a1830fac1e14d6d800e00b40178d6c9d0b001c1ba837b1d0a24ca603c6130022003c00690af12a638f460350bf871e0d72857ccff151141e6008800f001a0c8c83c841d1109423e4a786130022003c00687810ede239483c882311b237cc49d4c99929e0044007800d19321e044728e531ad224246c78df3116d3266032800d193141fe20e877899331de464c841d02e541e60038011001e0034191831b110a24cc772c3e50785394e008800f001a16ac6ebc5a111053266008800f001a3262667c589023130ee1ba827a980f226c5adc6cd0c262db24bcc2f5062d24862088c068fb30e1c56d400786320044007800d1ca642bc4778a91218e0db44938dd71876040c4bc801f0b0a0d244ad8007034e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123c6d486cd14091a2e51f868b142140862d38de8903b114440e4b058dda199a001c003160940560019064a00f000c80a4b9380062e4a7f4c00320e53b860018ee09fbf000c8294c0d800630325cec0031739380e0018e029f83000c7e04bab80062eaa61ec00318793dde0018f769893000c6244e1d80063872047c003011d26560018994920b000c482408d8006023201fc003007d024600180908083000c0204e9d80063a72021c00300852476001891c9bf3000c6fc4df1800637c2620c00318812d7e0018b5e9567000c5594aeb80062baa55ac003156901c60018070955f000c5574a8780062a1a7d7c5e91bd13e3e23384610036164c043808b0baa12844d485f70b4e37041db83c1077a3e3c4e287810ead3e3e38e8f8f0d521a9435589bc9f1f0cac05480a700be42442d789ad0ac2156c07c814708853e160cf8193078d345638e8d149d0b2a2c5db4dd79f6a23da661c003214a375c46e88b71cea007c74286bb117222045c9871d0082010c2978f850ac211bc31d866d114a3226309848f1912330a7c2c19b0f0a1d5a6ebc003116e429474286bb11721aa438e804100861c8c47b8d8f1bae158431d866d114a1b346574dd78006429474286c51bae024435d84d911022e4c046818f0336169c3ab87810bf5375e00190a51d0a1b1404886bb09b2375a73ac0031ce93a168528e849e0b02bc5504eef89e2135a763c2c721953a1683d875a9ceb161c74e4cf9832205ca632c2af05a930fe16282a897d3000c67c4883800630fc3c0878511ba234c4418885007e010c39188ef168a30547488be9003d2be61c08724910739d461f878111a61e1446e83fb06562fe41ad8c2300060cac046888118ca1d6c0ce888311722be420387650daa2ae44524af980060cac57c83c31d0a05d2441c00311021b3c3b2840711060f0c742c2c51565319619586bb18ca1b3c45c4e75800630fc3c088d30f0a23741fd808f06ea0e34217872b11de2d147428885065639d41e1875b0d762c0a73ac00306562be404688811cea064c0ba83c315660b141af4e8580060104021840d14fe2d2c36586cf114a160c45c4e75833a429407d4c3f80060fec4408c3f17261d52729c3fb03321d5a61fcc3f110537be0ca84489bd706640ef4dc586f60c6c5b34db7871637126b6c50520793456376867099f31b2c36a891d114933ce36a8cab8a5e37ea632c003011e2c0c632876498b307a411c4c078bb2181a5f8c56f0a1a15b2084c1090ada06ac0974a7394e62c2a5d8c6270de242e25acc6ed0eed2cc62f5857e9287011c4a14adb8bc22f624adc8971ca1254e3c38446929f1b7c3b2494b844a0a024a1c489096924fe3c18736927716bc67449378f0a1cda499c5350add24be30a86170f2124ae2d089278a3e1a7a492c6f30bda1df248fc1a903561d9a41ecd4d0e211f6e2d587408f9312fc34641eb83d6078c19f47bb8c423eba3cbc3270a72215a3c9c0d50f75019608f898d038e1de202dc5af1ac100be2c4855e805b202411c4021854a108c1e54011821e0db2007c5e1091615aa006c5d50ee9001e33b873a8007000c006800f00220084472805b12a62fc4003895a805718c438f40078f0a39fc354800f001a0044003893b0e3e184431887370732226c655861f114a08bc41e86548043003c00680110006016c4a98bf112b600b44738d15001e0034008802f1c7222d46f5858d11660de42c389430bb2042c49d831b0b560194015889b004222b448389151e7a3b543a28bd519760f648564021808e17640858925123e00843ef8d0b1b92225c098852506de40e4805856d206e02d41138a7a805700ac0178399050208943c98d1080cb17648428011001e00343398065114901a609887db06dd01961178031891e39da016c00f001a0044017800300b6254c71c88b5005a22cc1bc85410e7a2fc44ad806500d216bc2e98031003e1f243cb88b68f93001c008800f00d200342ea88830b4230042d184d9208a14542c247978b5e003c0068011005e38e445a831b000e249448f80210f2e2d145488c9f0ec6384468888ab170a1ecc86a47978b5e22a468840318bb231da016c00f001a0044017800300b6254c71c88b517e2256c18d891f004204842d7802d0b1624ec4a185350bb23b7464f8bd5082600c444388a91d8e152a018c031005e302467f8c610c22427c4a5402d80b6254c1cd800f001a004401780031c7222d418d802d005605440aa8103039e1cec73c86731276226c452852f06ee08bc307879386de2a44454405b8006001c016802f00b624cc1f2835e897b090c338405b80062fc44ad8011001e003402d889b0f2623941bd831b124a247c0188011001e0084006802f0e4a23c447b88ef170a363c5a28a9101321e5c4a5861f0c9224ec354874d0e821d0c2d583db097a1b6c7088a77155216dc85b479786f61c944778a91168a23dc56a88f1170a0c6c49280310022003c010800d005e08bc1b58ca7082622e431086490d521d043a183db07b21b5482d87630cb61394827479386f61e4c390872511e223bc5a287970d52249a3cbc8c707d61e5c49388c70f91249e018802f05151f26008800f001a1aec655874b129e1a143b184bb0baa375a3cbc00716361d544a78cab0d0e1d941438c648f2700c401786110c921aa465590c520b5026620a836d036a) (ReplayFast.packedGroup 6 0xc6c29290bca2bb149c36d905a9acf0c6c05480a7014a37141a183cd019a110c6b3814aa2b71e9c26a8daea2b330a43a25157884e110a726c31b1c9945567738bc301f1454e00d80f8a2a335143b2514f8bb214d42d7856b1ce61d028a6c4ed09ce183a8a5c7a70e3d452648a88971ef9451e05480a5228b0a140f98282a287021c02f914300320a9c0b951438112018444081710551450623384a6a27f1b74388513d81861c7a89dc5d9158e340c75651398e061a8289bc5b90e8944d62db84750a9144ce05380a500be05540a980bf01fd44c629a8c12a25f2b4c32c512d8c861924139867aa25719cc39b51298dba384a893c6b70e860ae4385450f8a22143a892c21906bd448e48a891311162e146f28548a24311bc60d511f8f4e168c38f832b1b814476102825ca23703246e091198662220288bc0fb06bd445628285110e11408626a85a09b0f0aa43534c6783a61822577c469094d1e9e88a891501122bbc4e280870116361c3d389b10402319c7d7c9c90f023ebc3ba4c6780c6022c310862309b226f46338ce48f4f187c310902113821e9c4dc50f9886e09ea577caef2042270410090f90e4544360b883c8a1f323dc56a910c95df2bbc04480870116018c310862309b243e2889c0a9014a0224124837f06f626746db89a0a21b187c4dc8621137a2edc4d45103849209ea6e3c72313812bbe81089c115de27242ea8c231b8d29d639185af14e931f62ad856101d21652577d10320422704577855b135a16bc8894aef98fa40844d4911511b2163c2ca856101d22bbc4dc8df3221a26f288ad02118422702889cc291ad218844de51038112021c0458faf08ca022c31086251afe22040568621137a187c4dc89b10baa021c04585f7220640844e0861112ba026c49186cd0d561c8c47888ef170a231c42e8ef30d0e124c1488aa0a04340844d451118b5e37563558dd4a043018c04586210c4613644398089010e4084887c5d521f1408688789c90c3e26e431089bd1b0e40844399111138a1dfc3a987770eae18c42148736a22314bc6f988d911be2b846b78bb70c0e26c42d785871359443e297861f137218844de86cd00c6022c31184d910e6319c3b189171b1e37cc38489c50d5240ba886c62f0c5a2202817c7850ea54086439902f135a156c232855d0112021c04580630c42189426c888101824082885c5af1ad1371e6e38762a207269487fc1710b4d40be31089bd205e271430f89b91b3e26a2817c78510e61cd430f86210c6218cc4dc89bd0ea626a42ad89c5135a367e6f985af11ae33865c28d6898df02a40538c6e99b3112c20e8404996b396c1214a8d863e40ba341d0ff1372003c33a899d151a040c4d4895d014e029404d89230216043c086837f13321cac0a9814d11e223bc0668bc1168a302434185d900fa19ac5c58a7a8d070dfc3414b8b88261b743b446838112021c0458325071a40bc80b466b968a2e2a007ca8d020643fc4dc8ce10e4e23bc5a2800f0c4e367a007c9a921fe26e4546810319c21c9c4778b45181223c45c2895d013602244918cd9138a440c2ec87670ec6101c0d986cb05d61a0c354826d0e820f340c58cb5135a14d42db800f0ad629dc2428aa90cd60f641ea89a1134a396c6258242996b3f842ec856301161294335855d02163a444cc89a501d2396c44046838bb2158c0458ce5137a1a0c321864508fe129433581f3110215740748cb48d07018c3418642a207441c4d44f5f88de190a66cca8d0206338439388ef168a336435d8d9f997e26f266cca8d0206338439388f117822d4404480870116190c322846f040a440c80b8d9f135a3d7c066855919b1367e05380a50a6a153406680db1b3d440e322864308de040c05380a50432440c4d685350a9a03340a68cb4a2130894336510388fe22040778f5f957626d2670c0a7014a33826f2c46f1bc92a367af90ff1372158c2ec8a8d0ada15c4242872311de36945489103221208942b351098d9619ba7afc9a91ebe44244d691070ab5442629a91089ebf3d7c884c5d9151a15b2883c5ab220b176468c4f5f8bb243fc4dc872311f235bc3f188ef168a14d44d6847f0c7619d430f89a91b4a339436589bd0d4244147af855ca20b2674066910513320e240238130a20b1d7c07a80e904aa220415389a4a207029c052808706ea0e044cc910182a6055405f811ea1ff176439188ef135243f624786d510b943ee2d18de8a1f316846f450f781ea157213fc23d04fd385605480a71c2943d635e847d0d3e147423650f384c6110a2b3c7190acd43c650e8d2f142d43be0ce8c4521db006c07d50eb854e1a92872c35d06b2066c87250e986560d641f7c3ed07de01c2873c32d0c4a0d741ac86450c8e066c27c90e585a601c27bac2dd1ee9438e33b8b4ea1c31d043a286b507ae31e2846cb07181221742b585710dce1c5429d853d211921765838c0910b9437e1f48169034143761808427012a1c0286dc6250c9143662f5816d0b45435e2c3855aa1ab13ec0cf8070a1972a1c2018756a18b08fc33450b98be642de2108778a15b1e04845c6f9211542ae76185b31b262a9a852c7831721427e0e48118a10b0cb41978e74a1031e5c1928790982f103453f836b0d96305a83dd0810b4541ce4cc8015002e004c45950658a5a16b46035053833603e281ec9fb13fe)) (q (ReplayFast.packedGroup 6 0xd361a689c10f3e022433c8c75015202941cc8283228e09223edc67901520294642434d8112021c02f808b069a405c652899918d21f6c47888ef170a2d146f48bff01f201ec06187431cde0f344d28acb078a1754203841d0ece27225ffcca518ea26e40458089010e0d3480b89990fb631a44788b851bd21584390855d0b2a2fac4778a91168a2ffc08c8b3b13921d0c1ec90bd1a9317745ec4bff810e02240458ca513320d3480b8c6911e22e144778a91070e0c6c0438089011637a43a18e6f079a26941998bff0206421c6d84ca58f3e0e5c3cf8ca5042a31d4889820501160224043834d202e1c9c47888ef17822a446b34ca581160224043834d202e31d44dc879f12ba02a4052809b194a03341cb827b044a26a4297831b06f6416c39388f111de2f04548834106de0dac1e9905c994b1e7c1cb8c751372029c05281550b1226c44d48723091e23c447b852f170a307c65284ae869b1e7c10f834d11621c8c4788b850e86322e1e68d38869b31d43cf87a701520294044805f0036007423f8c8b0ac608042ad85610b1203e410f871f069a440a65bc0f50b29322e4d88c7513720224043808b135212ac39188f715aa2edc4de88fd1bd11f6e3ed8c8b120d32462d58c5298eb1e7c3d38089010e022c63a827f1922006c23f8b53202e35244e08b5d0b261c7c19a8cb71ad61dd25aec9c1011602240438b53202e1e9c33a8647040a15840668b5c9a9321cc86b8af4992331d43cf86750e7a1e9c044808700c2022c0318c91094a199c37686c920ae405c8b08cb786f632da648c79f04fe220433a87a70ac608046e389c11a92324465b86669b8f44f46f34c918f3e12142b1820104fe22044d486750e7a1e9c03080631a921c9c47b8c1f0a5e12bc23786430ac21b240618ab884ff19d405480a5042a09fa536c4a514d931d64e4879f0112021c045914b22b6405c88c801b003a31d419a4c8b976a31a263ac9c92296022c04480870f3e456c80b911908fe006c33a8c91076e0ef487d89071b8e2ed46458c75138143ee3cf80a9014e017c3a085ab088615841cb80f8992327248a5808b0112021c3cf915b202e446423f801b00be43ec6e387410b56156c2b08de901f2168c2c48c909b8f006c33a87a7120e24045da8b450ec61b2c33384a115ea371a87dc089010e022c2ea85d9040243ea88cd11b22fe26941999118a2ff0224043808b1cde10344808b451bd22f543b3820118f5456e4588f8f88fe2d4a642c21f190939be1e987429b83087c69cc38b06b12d761bd8b5c95eb022c4398d390ac211fc44084a515e934e602f8d390b1a155c5a980f89a7319d402f8b7b169e0e7407c4c8b90e617542ec89b11bce161c39d8d3915fd31fe15e82b904b51e7e3cf89c1191626e44ce837f0e4a23bc54888f715aa23c45c2822f0f4e0224043808b0e861d0438f85ab063237a41b584071b8226f43098ca71e4e195432c89c90ace1b2c63f877c9b831e9c38f8dc10f4e0184199833106562204111847f0cf6191a645c79f138226741bf872511e22e143a0879f138226741bf8c8b196f1b2c65b905a991702243d3871f19ba0c643cf89c1133a0dfc39288ef152223dc60f8d8f0ce212144d48c8b0a5e32b425b825306de06cc1b54cdd83fa090a645c79f138226741bf872511e22e143a187a70e3e0c642da88ef152223dc6c7895d0136248c66e8f831c2226743cf89c106fe1c9447b8d8f013616d44ae89231f061b2c2d98aa9079a322c4e487a7010e02240458de90e3e16ac53b86d1137a34546e0c9a51b820f4c2d3915b13413456044841d06660cc465a877d11023e3c68a4cdd9b261d344d2832b1341322e3cf89c1133a0dfc39288ef168a23dc6c788f1170a1cf44ae80a9014e026c491875f0e82327c3a185b30b6a0f343c3915d225229dc554830b0e2617fc66e84488f3f26743d38089191639bc4dc86730f3e1214336916f048545ae2b38cdea1a707cc121479f933a322c73789b90ce6161c4d4879f1332011c3d38089011614bc25b8dc911b21c243658f090cd245ac2524e6f8b0e26c44d4879f1332011c247852f1cde0032676d0d31189322e4ce8c8b16f626e44d4879f1332011c439852f001a37247b584b708de33b486b89b0801b14bc45688d9195a1c24184830b0d96257404d89230daa1b5c4e48f1d0f060032645c99d0f3e26644d4895d01360224043892301160dd464586730e5e26e4297838f202e459445688d9195a1c24184830b0d961b5436b8f1d001a27228b2c22f063614bc023880f1a16372412f825d06de3dac25b8309040e114424691649917322c3c18734991702241c7899d0f4e272412a89a5191610dc217917f0d961b544dc8cb50cd145fe4d4852f0f3e26644398709121e23644d88bc79b922f1c86b4c8b93522c8c7a389b913621b54487479f81160224043879f202e16344d480a7014a14bc8be839b1392054c081873b0ce626e436a870911b2342c18d8377191545f63c18ee6a2f7162c08f517987a61d0c8bbc907176a31d28bac0f50ac145ce15386a099b302a4053806100be33642265061892a41828b8c41d0eed45be0fe871ea2db1e045ed516b803a090a8b4c5af1ab9459e18d836ea2cb257404d8923020e041453d5163904a0c328b0d0a51381457e1f5875aa17b38641c3895d0136248c3a085b31552) (ReplayFast.packedGroup 6 0x29ae4e486cf1aa232fa4dac06100c61e9c3218c850d92320c32385610e3e0d4c0fb8b5d1e71003e4e0806100c6321436486a90ac61e9c0448087011626b42c785350e46003c47b88ef1392363c60487090d96199c24284a50ad6119c2ea87751f0e37a23cfc2590f4e190c3548c85137a1a0e29786cd1c522eda12cc7a70f3e26c434189c110e619e4339899d1372123c12c8a6b0c92086454789b50ad614d44d6856106a61c7a4dac08900c222646048ad5176e26d46af89bc951f0224043808b0baa447c6f44a6b80c2018c275cc85161e1b2212cc68313821e7c4d88679133a19cc4dc84eb1392123c29787a701120184045806314d619243548c85137a1b2437f86cd0c262edc3bf8a8f1186231457087770baa2c7c42188d9080e36a425b870d0e32094c12c836a94d719e46ba49b5891e14bc43584b711aa1e9c5db89bd0d421b2c813871089d7123c297895d0136248c2ec86d510ba22a446a886b203618343888709096e12bc184830b09d6011c1298aa90cb63fbc56a81a9122e1da2341c79f13621c844da867514d618f459789bd1ace2724341858f0b2a441c8ba8d759a0a452a6b3c7a70112018437686a111d607d46afcd9b05512cbe102899d0a5e26c43d38089010e01840458b2f202e088c1c28ef1003a07cc47888f711de12945e08d8f168a32fc4e486710d961c2435589c518ae1e044d28fd70ea92cbe4d887a7014e02940438d5f0d56271439188ef15221c7c1bf831906560cbc1a9834b134a047c0a58d75165d357e0068593138929ae3cf89b50cea26744d887a700c2018c32486a9190a26f43648a6b1342164e740852f0e123d3c36589c922da1e042c9877494d714bc4ae809b070a3bc482d88ef11f21b2c36786d30da22a446b789c918ae1e044d287770eea0c7420385d520361834535836d034e3d424dac79f13621e9c4dc89b515122c1c5db89bd0c92321635486bb1acd26d6390867b043e357c3cf89b11372123c29787210cf6087c39188f7183e12dc74289bd04e618f41028e151392022c0448087202e1c8c47c8d6f11e22f0439080a9014e371418d83cd068626d44e28b0b134a107422149b58dc616ac4da85bf0c1e321409589989c2b176439590fd11dd32962b88b1717a9204e00c80f88f3f158c1008089010e022c65289c10cf219cc86b899d1f5e22b446c89151026405c1bb89b9045e022c0448087202e0c6c297879f0d5200344e286bb137a1b34384479f811602240439017135a1e9c0308ab50c9200641028b990f3e26625ccc0471732344a409c9b9133a158c10090d7135a14bc3d3895d0136248c1178e1513320df40238b0f138a003435a86b70b5e1aa4688860f0c9206ac0ea8205155209744098b1f096e123453b86d91de938561ca904713921b543b28a7f1c293ebe2b18201194a270486b89ad0ce626e433c899d014e02944458ae11f5e421c1ba822f06fa266458790470b1627144e481550b5e1b5406686550e2a152a843cca5138219e433985630402435c7d78d0b101e19cc4dc8679133a1e9c11790871332011c12e8205161e19244e286a90019421e33c899d0ce626e411780a7014a0e542c5815302060dbc1b883231c2b101c70a89a49f5f342c4dc899d014e0294044808700be022c80b8377063608bc8b2836f1332040c2c5814d01fe160400d84a6994b30846524d67801a2712652cd67122a1aa465289c50d5626f435b86b50a5e245465289c50f4e02a4053808900c219247d789c9210e1a840fa82a9083a30041da832b088609cc47550878f4e192410287210152029c044808701161bb433d912d043e405c66c876f088641761e68dc49f5f158c7b6c2010f4e0224043808b1b8e17546f485a10b46135488d871e9b8f245484e88ad12ba026c4918d890c1a1d8c554891f1ed932962b182010112022c39e8b2d1b621b8c65283fb07d61c0c4d2867503dd36c62b18201165a2724044808700be022c03189bd19ca17546f485a30b421d6c26c83eb1ad7006c0b94d6791b214bc2b182010112021c045800d0e1227143658ca5137a1b3c7d74ca58f4e022403086bb0d421b8c32481f507d60aa2642c7a70c861924139858f2265315e3c083eb18dd0036006914a96ab44d42388fe2869b16bc69e400d801a27041a68a7513591f6e1e98956801b0c641a689ad0b5e0224043808b001a006400d80c30666031c19789a5202e0f4c3a3890710621f6c4cc88e381b60de41a047db8f4e029c0528061029605341ce873304462bea006c34d135a16bc3a089091216363c6b7800d0ce626a44dc8d110a5e17544718708801b0d344d685af001a0cac4d2874112022d143ed8089065a090c3d3838f0e6e1e0c4e48a7f0d961b5433489b8801b1f6c4ce834d135a16bc3d38089010e022c80b8d05194a266406d8c851ace191c2378b550f4e1f6c682899d194a26641a689ad011602240439017190a359c323831918ae0f4c4d283311102090c23089a90cda00326b3c6731352003600689b8990b0e0c06d83190b5e257404d8923111620c46358551190a21c47ab8475135132961a6879f8736017c07f80a7014a021c3cf47db869a26b42d780a9014a0224043808b0cf21f6c80b8399050a08143a08907106232145ff8998990b0c6463ac3791a252ffe02f87db01fe029c0528087073a1e7e899917b0295))) (q (q (ReplayFast.packedGroup 6 0x3ea2535c717210127263af8254938b00ec83349c1866e09524dec0271ead00063af8000845b00e411644c3898643d24dcc09f1ea125b638e896c936b252477649b18a3e3a824d6c613198126a60518d6c934b00ec82049a18c563a8a4cec62f21d50ade376858280f30adc03c49998c463c0a491c2f71f4922c628a9140910307d461f4873818a41123d3c62720851e7e00680150026005c452427f801a004c00b8015123909660068bcc840300547bb41ef947229947288a44815316bc5ab40a78c26423a006c00d1351026e2068eb88117006410c8df0811303342a84063a0ba1d6a030c5d9091e12bc42e886a80bf0cc438f400f9b1e3d3a006c00f00c2018c04d81ef001a120c02f86a9190a18ec36489bd0a5e1e147a38a6b1361017e04d887300be26f412c902f1389017e00681ef0f4e0224030808b00be1c0c8a586a103fe220419982a880bf00340f7809b0f4e19cc322914b10e640bc02f4087979e301a02fc0a9014e0224043806100be22c40fb822311020e64199840522ad00360f7809b001e1e9c05480a701120184045801d08c609fc100914b0f0a271400686ab137a29bc352870305523b1c339832b077619141118399088509fe007846103de026c439808901161aa464289bd0e0214bc784879f1371080600e81ef0136003c3d3808900c2022c1008a6f0e0619cc39b8645071e2e441114201813614bc007846103de11bc044808b0e023c244dc8201095e12e424789b11dae38f46d58998840307bc4e489bd10d637245a288d914e237cc4e241ef8136003c3d381ef00360074231871f0f0621cc0308063040209fc64286c922da315c19a427f90e61e9c59686a5138a26f412cc6ab00190806044806105523b1c63741ef81361e0c71e899d10e6003c044805f00c6120c8be899903de452c66e8d05040218ec5968cd90e66157406191548403003c03184830f4e022c7a3864513621294642866d137a26e4297822f0c2641aa0f7c783071e2f0c45887370aae373204dc00f0f4e026c4d081ef08fe36ba0f7c9c1040227140f7800f08de0224043805f0116018c4d684830ba616bc2318c130a6a26c46f485e90b4108060f78923138107be4e089c9136a27244e0809b134214bc39188ef11f22ed45a28d6f03de08044e2800d0d561ad435b89bd1b8e17647b6420187f61b8c53841ef8b56301c100409b93820cdc04d872311de2d144e28923139226d400787a7011201840318a7104b21b2c36a86a114de26e42418c830eb60fac4d282a904fe07ba12cc8ef168a271449189c9136a096457ac5d91b4909664e289c904021d6c1f5825894e326f46d88cbf136126d63548c85137a14bc39186cf1bad248e007846f0f4e29c44da8b2d0c76248c365852f0e5623dc60f84af090a32144de86cd0cce26e24dac5ab0402320c39389ad11e225765a88ce892471aa42c9c52f20b5026e4e08593001a1aa4007846f0f4e022c031852f0d5626f439188f7183e12bc242809b0d961a8434f8a6f09ae450c49189b9091e26c41008b6e92471e9c04480611572160c33381ff1d8e3e9433a8d14813714bc007846f001a1aac4de872311ee307c25784b915aa363c4788bc1176a1adc35a809b1246257468c873f0b6a16bc6e987b90f322aa4388880510561f4c3d589b5061a0e147b58257067e0d1c19080e092bb003435589bd0d6e1ad4297872311e223dc4778b851782363c60f8ad515221c4470c895c951f0dec1a0495d8a5e003c23784af0a1a12e44ae809b12461ee463c8aa9100a20ac3d589b517c2410418681b5070a094c1b849b5890a1e9c18482db133a01241c389b5137219d458249b592ba248c24486550e2e185c1058aa1019e0d0a2c9c9c1001a257404d892313921c8c47888f711de2ed45c28d8f168a386429786b50d6e42746e38c790bbe2f847ba913e86ab08146e2425994fe2692052cd7f0b41003e12c87a700c2018c32186a9190a26f436483551382164c00789b1136a26e43d382590c860d544e0852f0d52191c1028201014e029404480870116405c39188f111ee2f046c787090d96199c33484a103e6220479c871f04ca0c6406380c3029615841bd89991a2626b24dac7a704b2190c1aa89c10a5e32144de86a90d9a13ae740870886ab1e9c12c86430a5e01840318c850d9226f43548647001e080427589b9136a1e7c3d3877f0eae1cdc1aa8ca8936b08043cf877f1c791e7e30986cd0112021c04589c90e12235c46a88c7168a1a1467284bb221d13ae00789b10402435c4d6806100c61e9c12c8643190a1b2432382050112021c04584eb202e1e7c13f8b0f0942220485289c90e0219a4132873b137a1b3c18d8089010e022c031858b0ae6266406d8379068620b45a28a7f134a358c6f4479f8f4e32a432344eb80c2018c3d3825909d6190a007c2590f4e018403185630c861aa464289bd0d9214bc007879f14d61dfc4da8735179616423cfc2590ac61e7c4dc87a70c8e003c547806100c6190c64286c9040a0224043808b202e3ce418d8b0f090a129400d8af5135a2ffc29a899901b60de46478ce706852c3e3d38089011619b478482650e021dfc7174a8f8f4e022c00e81f3094a19b24dac06100c61e9c3218c850d9221cc3bf87570c8e156c2b0858d0e3e030c1a99052801f1e9c12c86430a5e1e7c4dc89b5001d) (ReplayFast.packedGroup 6 0x4832911c31d17ed483623786250aba48348b792230e5a1dd2911c4070e3e0c64196921b244328ac5228a5d14ae32262978c88a437486c3918a551452296c90fca43243b2edc6a6cd4d1be5486e47888f7108e2b5490b8bf7243328345088a15176e285a90bca0313fe28145db89fa983b123c60e516fa2de19c2906cb3b0e3e162429851e9803a47a490652158c261952909ca350c2628ca908ca6114ba27d452b920f8d9a029a906d1ed012e02545418426a3e347c4523520b96be1d6a904ca110a6a283a903c75b08561d4a902c9150ecd480e315805ea4030e348374ff19fe2296a8f5ca6314ca47ac51d51ff8e4629528f7c67923dd47f61178da0a23f0e4c88f51f5a3ea28aa8fdca650bb229128fcc5d9147d47de2478a40a3eb29945228a5d14ae47ce7638bb6a3e328b451d8a590b5e342274dce9b13b547be1238202a3db189402f511194b6444451b51eb8b5e304a8f4c4c50905479e2ec8a42a3cb0c5416a51e38d9e243a8f0ca6123bf29145158a571d0a29728eeca09140e28144fe91db8b5e31528ecc31b16b52fa641d88f10e4627747268a428f4f2fa436a86cf0f4e2292826c32b00f53c068268cff08263c028ebcad306d547560e080c5023d474e2e08de6a3a301b40378404a39f1e348e451cd82aa39e402851cba31617ac6b151c98812102c53b51c7843e0e2c1b051c58c3e16042bf851b15dd462e00a918a982f184c60b516b912a20ec8b551c3a0f635fc2d351c1a2c20d7a807d00f0ac1450e038914122850ca61948cfe9c93392438451bf8e3e0cb41978042a37b14bc80151bb8e3a0d728c8c61f047a46428dcc61f0cce19c433a8242822f045c2c251b78c3e19d410a8afaa36b11bc5a951b3865e0cb48ca51b1843e19d457d51219b1e307c3849121095d46be2c490f6914f1e6c45385e4a35b06044dc51ab81ea00ba8d4c61f0ce1469e30f86750cd1469617e8242a34723c447b8b851b1e38643a68f82a34327d48cfce8d13bd46761e98e6f1fee0ea2596cb2d0eae0ffc5c9519b87a634da8ccc1df0895465e2af896501f146562508042a3272d5c33651918cea19b28c7c0471c3546362508670a317004c00b88d2a3131bc43778c6ea30f200c3da518589aa3db28c1c4a10946004c0215181802e004c00a801ea2ff41ac13f865f0b093e362d58f8ca2f7067407d4bb98c5618a401f43898712011c3958bb9026145d610c835ca2cb01442c7815097a32f443055161865e0cb4469515b8a6a345a8abc2f1062d455627d878522aa11242228199073601c41648e33078d455627d82cd00e23e141778316a2970e642228447062a0664038514788421dda78dc6df1e3510c629a84310e45450e078835aa2830fe41fb8070a27f379c86b819b09f201c289ec5a30b4205a426680709af3342c41186151af1224e1f988929b431b7c6d08ca6a2671e14770511f84260d62786c6691e1a19b288dc6a9195d0a8e1518014a23317dc3be51138c26332a887c4a50ce1441e37c8776a1fb2e4c3ad50fb87d20f9c03850f58eb643ae1fa83f300e143a64238e06a1cf0a6c1e150e58eee1de417d851f002543561df8f02801b003486a50cb801a4392863c00d21d142f600690e6869300341a44003801a000a80ac00d20292e4e0068b929fd300347f44ee1801a3b827efc00d1fbd30360068c0c973b00345ce4e03801a380a7e0c00d1f812eae0068baa987b003461e4f63801a3d8a624c00d189138760068e1c802b003400a4013801a004a00bc00d002d37e60068df8988300346204c05801a30125afc00d16bd2ace0068ab296030034580449b801a126a575c00d15d5013e006804e95e300345784071801a01c2557c00d155d2a1e0068a86a10f0b041ee50818a6e14e4569506b801a08040098017002a010c3375067801a17042de8070a0bb03d40cc855ca0a71ed40ac87c0a08f188c31288dc8f97003400b87caa08b033c1a04ddf801a17b42f78ddea08700346fc86c8a083003410f90570c8e13e487250279a5a2b5c1b643ef801a0fba803c2d305a20d827ffc00d002e3ffa801c6ab200635a27f7c5191faf16a459d85a11f6f064c6414faf817e0462134c1cb04d13ea62468523096d3e9638e866d13123e1e17f82429eef16f42d34f6d8d4a1a7c17d82a89eaf003400a8013002e22127a8c69f0d4618bc781c2f905513bb600690cb0ea53b4e006878517553b1e56a89171cd13a962ec8d829b4f123c5db8da70ae13a8e28a846709ad3a8600e84d1055538a633b86689c2b08547524df186660cc445a4dd78df21df2641c1c1190537363558a049b8f072c0e185a29b630a4c40b8c789b5f29ac1b5836d10ae02bc0f68aa09b57108420f90169b4b14d419190c69aeb071c0654d6d922629fa6b3c40d06460dca6afc25513f11dae206885712261daa6a8c2b90e1d345626a84a49a0b0c8c4fc4ce789e6136266cc535198333143a04ca98b5216840c98172990b01ac2e94c83818a05ca637c00d0026401a62bc2a1078530fe0c984f70ba5305e4108d2c97ff17c45e6c6f30ee92f2e37a877696df0c0437f4b5d801a005400b801311c92d5e17f8201801a0802597cf6f0e812c3e1918c16960b1c5476949c984962722000c3370001130e31684c28dfb19cc7db46fb801a063c03845cf8df6025c37e45cb8b9601b42e74a719dc6)) (q (ReplayFast.packedGroup 6 0x6b4833863f0c661c7c20f92a317a610cc21582d503fe0aba962c8b10e3e36fc2d452c3988a06b2960d20d04aa4afe507920918254ad620390a1256a0cb492452bd8406023a95dca0f147600044fe52b98f0231025b1cb6319d14ade1918b5aa56b0cbc85052b38a3e005a958ca45182a299272fc29d002a18bc72f52af9b0a391404652ad970a2fa450352aba2820d6a954d14106c14a9e953857d1afe071c94d52a78afa320c2d452a58036118c17052a3a54235fc00982e0a54302540e18d7f0b514a7e2fe929b812e109a77dc7851dad371e80a8da293031c8c51b8ce914850b862d48193038605ca0d6c40713023bec0d6863324660b8423f8dc725424a7c7ed809111e619cc381929aa5434a7c3b9929aa53f168c7e3c3bd18010b8693a81cb035a3bec31992331f8e2604203927305c2147c00b8d1f11e54a7636a8b48a5371a841dd8c00a5330fbc1af4fc7883a06b2170c6a3077e169a0d6d2990902482c94c847f1302371c77d8633246611bc17089b1002623940d6842691e7004c91641ada532371c77d863324662604237847f05c226c47ab8013116e010c019887f10aa09642ea84070ee617a415b86a1003e1c7c3cf82870552123c18c82b10a5e12bc436886b183e211c604885d115e0ebc2b886d70db23cf480d81ad15550b8691985a311e6055c0b9888502ee01ac0c88f030eb61a8447284270d9623cc45b803f0082010c019887f10aa1684269840716760adc00f879f0e3e123c18c852f095e21b44358dc9108e2c1c42e88d9075e0ea432d85d70bb61c2417082b51f8d4a6677d86332466260494c81cb1362005c94b52999df618cc4c09021252d23ce4798012a52f49cc241806f1ed93bee77d8633247e470a916c8d30baa48b2924c8d31172226c91c88a4a45b1d9c61188dca40f2b2c92785a09fb7004c28b90fe9df7481c916863f13023f6c77d847f090249243398427012e023c253928f252e17f46f38587017e160294bc67320a248a2924cefb090211fc7ed922d0c7e26042038427011e4a3c92485d5250e4a543b38913170a1c8c8cdca1914b629848cd8a06a52b298c9268724a4933f6c924529394be28b452c8e85148d49e63679278a523287453289f71416497c1c290b4a51f4504694c32f1a5149269169249084d3bee7ed863f0c66260477d86730cf2494492c85d5245a109c04b8d7f080e0e3c94283cd251d49ae29a926aa51f4a2c3b3891512262b845c28e7d251b297452b8d2f13e939f63a285af1cf94a2e52f8a65147628b46cf8a58a33b0c748ce52898b0a15ec2c58872a50f23c44778b85168a1d9c93bca1d24ee2992933ca3714b6499c5305281a502299293fc5d50cea483476088ef04aa2d143b38a1c9df726047ed8efb24fd3c6e29a8f1aa50b0d848f085a69df717542039285143629945308efb0e454a169408767122a245c5da8d8f0e46296c51492838d563d3a940ca5f1476476c531527f8c664942878ca1521e2279293ec70104fd3f0e7e18a0aa4f7299452b8a611412277c1c38b4aa4f323c44778b85168a1d9450e927794be466c5054fdb93023f6c24091c3245a478420f863f0c662604928871f0bda1dcc064827f066a45041b091c7071e19ea7edc41f0c663f6a93ac5a124e713c423184828d171a2c4f55271a2820d7a7edd22d08de494438f85ed0ee617a418c801700262d7413f91811172229447385af0a6a184c7ed8ce8a4df2864503831d075149b6508800113fd49ae3558a40a4d3297c5168a4714b2123c29a86130d9a36a2933ca291b3e2952932ca6314b628a45218a55129e123c62d89aca4c7008c49451a1a34228aa930c6ab142d497e3558a5ea4bb28d45178a1f1466490c4e9525ba412284466f89cea45b02546bf922ca4b3489492992550002283c92bca17141a367c50a5255940627ec5028d9f13f9494e12a8a1ca4a31c7c2d185a10192493e6bf8463012149361bd8a0aa49747848e15249812e0292923c4610949491633b84bca47f0ef438f522f845e2a92915cd0b190d2a4e531872306362a4a8adc48f22b547a667c875aa3c303049155111946e29845218535222137866119234930326048f48dc7083200524c0d1e9245e371c00a82f305f20c04312863f0d4248fc6bf91c30b4226040ab8191031a1d6c8f0872d1bc148c65158a5d14ae291492189dea3c3096400a82f90c4a080c180801d2436268419683190d420bcc20391e1246217f2921c10b1b4d48c62ea85892462013c13d8375248629845328b4b14ad490e9218a55145228645318a5b0a5e1aac36f8dfaa4871c8c47888ef108e2d143b38a1d17ee282a918d2310ece2d1c91b521b8ae612928f0c301003a101c2f484a51342486c8f052419d0a291291fc0190aba48ac8e1522fa3d2007491786250c7e48fc00a816f039616946bf84cd090548fe19882fd247b0a84101523b8846109400a5239929e316c697523784aa3b0450c52358ece1d9436a91f8a4670c0417c86a0a46327dc5318a0b070a27dc52c8a9514c548be00e848300da13c44c0c981245b072c0e185a4930300644c0522b831e05ca8f4c09523da025c8f48426a45319e412a8a0d143a284450a91f3142d489e50189ff14163b1c90b522584aa286a906c255143147a68f491ed012a00642f68a850b4241ec28a851902ae05cc0c781910eb6) (ReplayFast.packedGroup 6 0x17b43bd533f8c6649cc24185a700da4cf66df871ea67730b40c48c12a67309fc4d0891ca66f04344e25335817e00fa999c38b06b94cc60b982a30a3e1692981d32f099a4c24350829926054cbe34f82fb0d494cb636a932b9d22285275bc6f51d6d4ca65a28c14a64f024c3818f7ea64b024c38153238dea0a64350532182da023287cc31503fe08440fe90f905a94b7e00a92dea63f392c3138af316b217bc3b682b70d420bdc13f531d8df208fc338531b8efa4c4c2d05319881a285a10dc21b06b14c5e1898444a62b0cb456f53138a3235fa988c449088a0e346f5530f943a2994505930d87a60eb2985c581017e3a72984c62f05461a82983c32f01954c16317829d0d493dfe0b1816d1efe01c2981c071055203b404753018b4249242d34f7f9efe023297dd1e106bd4ace5228a5718c228aa682c31b1a0949260e291e097670dd45d9523f881a286a7cbca1b14ae3d2c52e4c99802605ca214ce3308910ec63918f97075906b623781ad09ee10a41d8924908c6119495992a108fe19cc33c923f193201ac73f85d288bf117c92ec6d50d9e294a64cc0510036101c559807102d206740cc85a9251617543b3891511162b849468419002e179c08f8c9924ba24ec21652f38baa16a293fc38f06b548fe93f923ea4930ec421481ad09ee4924319863f0ce62e24833841d1c0149261d88429080e18cc3398679083a1c7c199833124914a7e82892f30b010ec621481ad09ee16ac20383b108c6118495992a10c7e4bec55983f31f824bfc00b8533260210cc16a83bf0b52175494f5301a4fe1dbc29052fb876211fc21492b32542118c0d684f725f54bfe17c82f305a94b1651b8a5b14864b1453052fb8b56101c2e981690b52175493f929ea5d316a4961c1930ba54ace23284630d4a48cc53783bf0b52072c959527f884617b400b523fa47e16a272fc29f0d492d8e51d8b63148d0ec621481ad2586419c72f86330c7e0c541d84e5f835a4b0c2df92e920ce15646f0842909ee16ac2038419083618cc31f92990cf64bc497d8af31cbe004c8c0918b11ba176493f52fba5ee4bec52d8a291486298497ec6cf0d56243a97dcec124fe23bc5a287650d9e4be62ec8a40a5ef297c53192f598aa2992979c5e718dd4a860e592a0a5e31c7c19983311d394bbe439857ca5db296c5148a55148629846b48d57176d4bae5228a091c9a277a974c41d0851236e2f686f311b50ec61d8871ea5cf17a42bd529986564a62700d233053e1a8435284d30e052fa635283bf0b511dce5318a5b13e648e452a43bba262239a1d8c3bb07620b52214c1ad09ee18cc31f842924661dcc9738de117d219cc33c8b8900a2156421381c7037a3804957814d006309544f28a1d13f2283450a8a11139e08bc2ec8030a5cf007417089b10396005a5f4c773085218cc9198be90396109a936d26d148d4b962cc869f0a3e1c0a6f0c55318892fa63b984290c6648cc0d685ab080e11bc62285590aa616fc833929b084e071c0de92af25ca19d418a84a70e061e1c2be86a11bc20b1c226839717d22e149738915176a1c8c9708a60a5cf4ac491a8a1ca563358495852e580a2095491b814d13ca287450688f711de273c60f8b45008e12d45ea84850b0228426f0ca0b1bc2281a96ac03d04f51dce2148633246618fc0d684f70ee60b8496a8b890b82154c833871f25c6108472f92dea5c71e0c5e147738b321dcc34f52e19432358450352d5835a10a4170863324664b0c2e0906725aa108472f871f25bf0cd46df8b9500254b663198af30cea2ae4376924719ba19c296ac1ad08520b8496185590c6648cc27b92d5258e19ea96ac6750dda39148df84bc9ba32d8c473473986fe2a52170c01b09aa0b82214c63f035a13dc6e8842908fe1ce496c92d4a5bb1e1462052d983964b6433c86730ba606740cf925925b70e3c1b052d58e7237440d685d50b56101c94fd27f250f298c51490950ecd49fe39188ef168a1d9c33f4739885237440e585ed083e005a216ca211482367c51f44299ba2072c0d68633258615642a98429085a19cc94f81cb0bce1c7c25385810a620e6c76b8435239910b6214842d035a4b0c2df85591ba2175427b84070cf64b1c96792870e4510b62148dd103964a7c2148dd1039618cc20385e704b249f41808671237e49fa214c1ad2586419c2df85530ab237440e5863f0c6613dc2d585e90ee21dcc2f6924704b219c496a8739083e10a4216801518c94b4695a92d0a5b32acc2138c4116be10cc17c82d4a5af28e429a8a44a54b0cb41978e9c9ba306b49528dd0a58b14d46ea52b59ac24a9e6b48a04a547241c4808bb5168a1c8c3b28a62a4f328e48988a44a14306740cf835e9ba318fc0d692c30b8215642a98dd1214219cc33c929b256a129c9539228a14316fc2a985590b8213dc20390a10cf64b1c967929b094e4a9c93c529b812a4a6a93ccde1252542862df85590c7e18cc27b84070cea43748508255246e285c50d92791439428694790a1065a24726e8c1ad2586154c2e0863325424a8c962857b25ae1c7c6df85a91afe14646e852d7a54606b42df855909ee16ac96ac67b258e4b3c969c72311e223dc5c28ad52592485c6b092d19ad2285a967ca5b14c228a452a919b259b387c6f952cb9422042c4e752c994ba28ac5228bb714ad4b1e8a091c6a547)))) (q (q (q (ReplayFast.packedGroup 6 0x49b497e8a0c976711bc24092512282492c2ea85fd26f2145c5d9524b9b5e12049259270a4a34a448b09326976724545d992849b5f0cb49284c2da4ca120c26d863f08de30b44a8898b137e286452d8a6114c628dc9628a43241a0c8c20686cf0b7214d49518a7f1a6e364c48a8913079a31e43da888b1a163e042a680cd1b5e0dd41b04c2d8c7e11bc616927526f7175461193799d22339450b4c2d94ca28ec4fb925f1c0a4a441bf826d185a45841e680cd06bd499633a9297243249923b9ca19081a1dca907ca6314be296490789f6a6ef285c0008a04a6eb031401f5373963e237a9b2ca1b0b5e283a8f5ce0523d541167ee9044a433497439188f711de2b545a28a7f24314d2e97e8a42a64f287453189f7145a0954391852f2282480447b89e1183e3daa987d1e714c54c0e0e08584a4cb28642069264a52f4a4c5314e059c0a28ea916c3cd1a6d42ae9968762a08b02546bf84b29fbb00f431f8633208a3f74579930f090242ac38f867515e64a5c91b920d11de3afc5a28a91264e1a84984827f05ee48b498191a90b46486c2ae53278de219847ab8b0f23154a5e9478e4522c246fc99c888511ba226c365837f1e9948b69a5807126d23262855c633007a41147ee867515e606b4987848108de068c3c390ab0d964abc91b922504aa23c447b88ef11f224d44b789a3141a27944fc8a1d170a363c60f8b451ade14bc8d1903f1c3244a47b586b5178942ae0498f7f26c93f7601e90450c6606b4237867b252e092c240892b094e4c9c3c38277039e1c7c18c93710b4617542fe922d065e031c0098c3105ae0c4c0ef844502ee0dd47ee8a1914522954531852f0daa4dca7eec723215623c447b88ef0d962e145e08847183e2d143508b291fca4cb41438a1d14ca282c1e98fdca45b17543c3824b245a0cd498480150d960bd416b844506ea42ac50c8a2914c614bc9b9ce1714fd42ae5df8725138e256450e8a65141628b447888f70f1614bc5c28d8f21561c429b8c18d1b7d4dbe8f088011c6509de4a98277089148b6722922d22c14c9e4958093264e1c0c3c385a30d421c7c0df81ff05520c54224536d81e615729b5c58910e61612495c4d312554da614c936786220b529b2c95f089206fc2d1522d910a103491652bd85464af2493c4d3124d4d8e2ec8a10a68f4c9c8f05045807a18cc23783cd208a19d4579930f0902450412a9237244a483449a896f134628344f289f9143a23c447b88ef11f23afc2978dc5170a307c5a28d6f04da08243a28e191ed6327c89484ed17894c3e93984b3268d411601e863f0c6611bc33d929709024d8c2ea91411a0a0f3433e904512a226fc50c8a2914c22954531852f0daa10347488dfb2546245448989170d6e3bcc57088471b1e205c72383a70e220b6414a50458baa45041e6872311e223dc4778b851782211c60f8b451fca4da42ae90450d420a1c163807102ee4d949968959249a3f766828a1d14ca282c9878fdd01621e3a9b2d3671a0a2efc5949365143a299498780b11fb941162ea8d050cfa1b2c744851f26be16243818b57009e0b5c189827b06ea2efc5949365143a299450589e11de6035c5859045102e0acc7ee53699a0a0f34066819b080a0b1c35086cb26ca4d9e3b1924ca6cb2efc3c78a0aa6c716842d184d3264e4d72998c37b0f1d4a5e9398483252e1a7c352932f00da006499880950e054d860c88dbea6bf025499385eb0b454af63508b57257a1c0a9aec191267947de5298a271e2647dc257535b8b46169c2f68d7e807b4ae401e5359875a4cfe1d381af02b943e62448ad2a0f328346c58a149b7b27ec6c58a02983b28fc66f89d885771c4415d87088d370eb41d482e30529029650893491ac100f601e85ef0b4605b4046816320f213c403881ad014a3dfc34d86cb0382055c725867d0346025431f863308de1c7c3bc92af0cf6129c59d824b0632078415890f9062a011416a83cd183a36f44a8898b137e28645148a55148614bc24784b910da21ac5c2884710ba3bcc93785d708122f826dec72311e223dc5c288471b1e307c7cf935d075a0ea417182951036205c401820b1b8a24c477940a58bde025405249758026059c991807084f3007c46e88b7114a1c8c297848f1b7900f699f8279150a120431f8633035a11bc38f831926b24d6c2f4876d248e4c2434f86a1263e167c143867b007a02b4061832f002625d42ae932305de1654038839702ee077413d81a1008a0f349af8c1d94c2295c5228c1d14554d7e9af8951137e2864514852f097221b45c288471fb94d7e39188f111ee2e144238c1f1fca4d747ee8bfb12614d765a08a0c9fbb364c3a18745075a0e9c276840b0f323f72594cb29126100f6020808f007a0cd415483151b6d4d6e54285a30efa392c8f080c90dea19ec00a92c706694d665ac87790eee17542f486cb0dea004c6ef801523021e7c45b93578e46123c42e88ee84f34cfc0d691c323c209e42ae4839832220e213cd1e10c661c7c98d8dbf019217a42f6806b032206342ca924723aa4d5c33d8397029609e422153578cea4ce44bc93558eda11229a9ca17141a37cc50a53518d5642d29a7ca33145e318450f534da42a29726f7c19b1bdd4d2e0358167011e0aa29a4c5af145d4d1e9399297265e00529a2c6330e3d4d0e2228449072e38ca9a0cd7f2626) (ReplayFast.packedGroup 6 0x161465d801ea5b306b43768e3525b14e6e28d851f0ce148f6315923d048200529cac00f261618cc33a939523854e661f9875aa72f0a6c101539582e21c7c1db83310eb6237445b891d1172239475f86cb0d56164a9c9c71f27230cc49c5538fa4ba34fa752cea5144d2fb65f692c8a71b099c181538b811e0244046927ca713231c343538780e24e161f390e6a7070a9c1e5538186560f94900537f9d3a26529bec6ab20b54dbe898801ea6bf237445b88a5003e4d7674288b8a69716bc51a4d579aae34da91ed23d0029445e19583e52096445a985c00f24d318cc72c51f7933a0244817c69f265e1c0a743c0971d0d39b609b844280634c042ae400f801e00c473685bf205d22ce6e48ae123ee26b46538ae1264e08bc24789ea888349a451d4031801e19e402886730c7e44142378e6d090200c42d58de10ab2419c15888b324a64aa49a3930b07363b5c0aa8151087a110408982d51d3a0a7412a937721e2355c6b453479a0a286c52b89f5141248fc11786d514fe0ddc687530b9a0a4c1449a89a3141a279450a89f9139e14bc11786d51ed621b44358b85168a2c1c70c87410ec61d9432d86b50826413a982c0011406278c4e6822f0daa0df4967c40d1a1e29fa954d25324da095450689e5142a42162478ec7045e40c636a865a91670e3c95440319cda120400786790ce618cc88281ad116600c484292430ab900c6818858d0b0e00c2818c55d12564d1c2d185d5019a129c967935f0b024c2c94f8faf026e4c2417a839b0d96110c1e68d0524a61d8c48a883104aa279481889f8a59f24ac9a385a300a217f40df81c900620e6c0a952b198b62992921d301238635fc914c09523c142163398587245122ce7368481001e19e4339863f220a0e3c947914106c20d6407a831922c242141968885116e229444d801f1166123c206837d2275352e997892b1a95441600792430ce64412921c00f0efe3d8c3a9875509ee2acc1678633171144160078e6d035a18cc31f84810e3e1e0c8be87790eee17542f785e90bda4ac488292cf20ce1664982923124864a9650692a5142944163c18de10e66441403088390b4d490e31f84810f064ac40d687770ef217b42f485ef0baa45f4319871f0cf24b3c2d590670b324c14921934994063c2c81a5305a65e4c140098334a487490c6b0890712162b846b78d11264f289c91789e6a48727ec4ff89cd24862812967c55d2602030c9a083350dea0052958cbc3071e45042ab8360a54b28444e79243142d441639687790eee4d042f785ed0dea3bc60098015066939b6319863f17123114939806d00c21c7a724ce09146538869a48a449c1316bc52b40618b4e12cc6df400f801e01842df8c44986b1b645f04061801e13dc31f80610cea31142ac8e491c123924030800f188a156433a8de109ee16ac31f846f186a09549298a0d13ca27e4778852f1a3223dc2ea85d9183e284471084ae986b30d4947914124e24704196801f220a22da724c061001e31142ac84f70b5618fc31981ad256239b450c8a61145236f452d919b0a5e281c3558909206a363c2ea8e489cdb06b40078de100c218cc62292b10ab219d427b85ab0c7e4a9439188f111ee23e45c28c1f1ade39b495a8c55142d39b6028846f13ea28ac688852f0baa3dac307877d1bae277c0e786f726262d74736814ca563392c3768904a54b4a3c8df9315263e239483ccc551171382650c82551b7b4a3c938832d11b930d6952927080c341e40078de1035a11bc6de8a5514c61b546228a290b82419c29780610f0e19ec52a8a630daa298450c85ab062a30d41e68c5080c328a40308a429b7b41e40078de109ee16ac0d6846f188a19ec2e0855920ce092c15887871b7a0c5461a83cd22b2286c4c789c314ca295c51586d51a3214bc2ee85df0e4623dc4778d8f168a1c447c88e08986b09dc222839703be3a9c04a8c35094e15f26dec72311e223dc47792c7170a307c5a290450e8a36f450892b113fd41e60d6800f1bc23114925855909ee16ac237907914862954514848f14c219ec29784af10da2e1496392e0a0f306b40078de1188a492c2ac84f708de41e433d524ba5ce38d428e84a6a0f316ac963872311e223dc5c28c1f208a1d146de8a111ac227fa6decdbd07a641e2822ca57148a362c515400f801e1d6c822848116bd411631992730b4e12cc9ae4fdd8d4a3c6e0ff871e9b5f08b432c4c5ba51a316c7cb4d2f82163c5a691cd231a5d2ece5d991ff0e46296c5148a371e36290a5d9c8f111de2d445a28763007a1b7c52b8a3f127628ca01eca5d148224ec51a400fa08a3f7401e81ad1766492c6d7800f0cea4b3c91b92a3a5461c8a962c51b094d4a8e92e88f711de363c5a28f970eca10349a95237943a299492f8a0b249a42d2007d237244a095447b8a17141a003c50e4daf8f0e12048a08daf04ee4dbc8e14daf8c7e18cc23792a31b5e286452d8a2914c214bc36792509b5f120494791af1d56046439588ef168a4de42ea8daf160215fa951ca6313ee28b48d7852f13c24a46391927596723daa932c52f24a31aac6fd524ba4964a02007c6ab001d492e93a85d526f2245448b8bb51b1e1c8c52d8a2925062982616c6ab0e152ece6169265176534e68a08d38976718fc3198bb314b628a4530934b14c52ece240846f24a22ecc912825526ee)) (q (ReplayFast.packedGroup 6 0x28a2571c3f315c54a069af8981061e09e42cd85d509ee16ac0d6846f0ba606740cc819f24f217a492287870c7e4a049c693b30cea4ed41b0937906ea24544898bb5170a1c945308d6914b54ed6906922518aa4dda9d9d28124ce4ec66118fc8a71b0f1c1778448a4f3444493c872311e22d445c28d6900794dbe63b89dca6bf11fc1875355852e455e87d83c693030c3c232801d04f216642ea85ab035a11bc5378a9f124e4cbc3659245002e17bc0df915713023db416382c323d711bc221837523d64a1296cc52f14514a165b18a62a3d72efc50c840d250d26062f785d50b560a7c55991eb0ec624544458bb51301455e18782790b3211949978927002e17bc0df8a9f035a419c2df82c705861e1c224430f84f2166c2d581ad08de003c6f0830f22ae2acc2df934519f20ccc47388dd1d3a4dba8abc4f70906166c2d5906719f2417c1998dd19172237462a88e499f30cc414d83ca861f09e40d6800f1bc24c2c2cc85ab08de4b649a2871d066637c435288dd1d3a0dec14f801f20ce374213cc2790036118c2328cf9061e16827eacd9f141d33e63ad85a709661c7c1db8cf8861f09e4231846515be0c3c7ea928522ad4bee3c1844912f21dda942c5ef26b6006c74a806d08c6007431f9345250a0cd28abcfd504f2118c2328adf061e455c049847f08c618fc23e929f250b0e3c8a09284a53f19cc33c9258a2af17548f4847f22ae49162f385eb002d47be2f58587253d47a628f87009fab09e423185a702d212cc7ea85ed191a005a7eac27908c6169c0b484b308ca2b7c1878fd5191a175400b851f0bce455e33c88b388ca118400e924525163f2448a89191ade11bc4598f19146638246884fd588fe09e2646c63f08fa315e87d91ef00e10c3e13c8463061e16825b9ccf925f50c3e13c846300360c3c5b985a7096647a25b9c30f04f2119423181ad15be2dcc23184b30bda005c2f4801d0036169c74a806b055a063467c85d5191a1194230801d003611bc23f867b22221c8c47888ef16a22e145488c0918ae00f2646c26f06264d5262bc6f90ce24d1411282f106320cd4221838d06ea3f546b48e210b5e2ece64689d296e706b413c830f08c6119456f801d0036118c2d38e9500d60ab40c684b319f21194230846f08fe2dcc33a85a7031a01ac3c3844912f2455c3384b738b9e19ec5d9801704df0c4c221826f06050c3e13c84630b4e0c3c2328b730eb50c3e13c846308ca2b7c2d381690966315c2f685e9061e005a9a1c10b22cd0c3e232846108de18fc23f847d00e20a5c187871f0df20edc8d4931f85e20b52187d1110e4623c45a8803d170a19ec910830f1a6e47f61e682d498af09e4231846515be169c25991fd18ad4af61f783c2a3fb05a48fe52698f0e4d0a8fec46f0c7e11fc33a847d00e249a494085d523fa298452d8a370d561b3c67751fd9d8223c44778b51168a47f491ec3e723dd47f600b85e70baa339401e51ef852e4d9a62bc27908c6119456f85cf0b4e05a425981ad08de11fc23e867b176601c400b830f21f6315a873c2f70ce1432629a8c6099df16bc6a04c57852e4e3416a4b73876e1c7a56fc4b312564cbc00b43b986264eb213cc279001e2dcc62b8cef0b42168c90393a515ce35fc1dc8adf059e025c31991ee9d8f3b1c6014cef801e315c5b98f610b4e0edc9a24c5796e609e400781ad18ae481c9d2833121cd315e7b090ff096633bc2f690c90662315c00a50c9811e19cc37f90c899df33bc7b090ff0baa22e487f88d30ce619e48fe4cef866233bc1e151fd914a47f444d4b7384f2003c0d68b73263e2b2c2d085a3227a2b9c0b783b9059e48f43be86970e3d48f6269800f26be18bc91e92bca6bf134c0478d1f0c661a8298fc1ad001e4b642ea8b7304f24c7c0d6800f25b209e4319867312560ed46004b7384f2003c0d68e3f26be2b2c89e808f01220a7c5b990991a3d4d7e2ea81ad001e38fc13c935f263f4c7c2f493b1274f22949d3801ea75f0f0435253a788de19e444d88b70a5e123c11784af10d62c1c60493a6a6bf06b40078e3f04f218cc339892b1a9649cc2cf83c5066639d404685fca5b326742cf93829c7f0cc471f4279a75e4d7c96c930b001e06b423786330c7e24ac9db93b509e24ed42cf938304f23f6e9da859f270624ac2ea83b507960a7c152807103364ee49d98fdaa773237445a88a511a60dec36a8bbe876b0ccc1da808f22714ede9db939f04f317a49d88278a73f1754817859f078a0ccc6f888dd11a60dec9cf53b786620a9c72d820298330ccc1da88dd11a63afc60c86a0a76b169c1dc86a4a7070cc49c153b38392032a9d8c5ef066605c40108fdaa75f4d7c007913d053e18fc9d893af23c94ec696c867aa75f0f9c89e53ad84760c0a9d5c5351e214ea65489166976717542f38bb323d54e9e63087150cb14e962d085a309e205a4038538586624e129afc00f26be4e8e319805ea6bf003c9038f6121fe237498588b506f622e496c88a50baa4d7c7a088d2a6bf003c90392d926b617a40b8935ea74305bc1e5539586f62efa98fcaf3035a4c7c3768e3509494b669ca800f25b24e761988c00a5b34e540078bb125b219d4985939d0baa300419988dd11a63afc9cfc7a7177d4e769ca800f1762189c96c930b0cea2b2c89e804311ba00fc469829f1d821a8447786cb168a) (ReplayFast.packedGroup 6 0xb6418652ed98221d9296dd0670ac14b0696093850e3a497496d8a6114b6411c95f8acb080e16ac6d98764a5b71c7492e81ad1a3a4afa0d6c6250c4606b404888a51172010c046808f116e161496d52c1a4ba4e1497684070eca24544898bb5170a231c3918a5514c2296c30986ab1ad24b0434253858baa3f2448a8917176a363c391936f94aa28a49b3ca611be6296a985c5d527614bb633d800f0e3e44b4324821d04e24bb42d185a909e61e1c038819f08894bb61db9268a5d3168c2d08169099201c211dc23b04014b6e7429180a58734b452e52c18b5612ec2d052bda57a411a95fc1711596417c1e285a920ce067c27985d2a57b18943118611114a423c44d529f801e192294cc3e71cb64e5a762c4071d8a1d9213cc8eb04f2088a8a1c38d22854a160e392848f97004c3e55285833a032a93ccf850ba548ae20383c6a3df16148f5c1150b2d36464588584996f005c63790be8f2b0f643ca4c8d8ab632dc2b04c85a0be419a632c4cf012130f6267801696c705c41e247c980de3212232cbaf07920be4155430f86ee0c6c1178b9884f30b3c1e341ad8c46189401f40ff94aa26b452d400f877619cc07f830f035a1de43c081ad07760c3c07f8e4b0efa4c4c37b86611bae09e42d5846f08ca003c7eb847f24f1119627b85ab1ac611042d4934502de0cc45ae90790f95110600b816f0b5103fe13c84410b7e0eec07f800f08c2171418784630b52320c00d817316d206e4049809508ca007455984f70b5606b42378675258240548dc86cb0e022a7c161844323d60dd49878c65250903fe13c844115660fcc1d082b10b7e171439e83bb061e13dc2d5846f0c6618fc33a8fc10a6649cc24185a91cbe006c2308c8d222e05bc00b80ff09fe1484365934506320f0416a8305087e1f2461e91d522ca2d8c51b8a43261e4dbc5034b639d823afc5b188f711de363c5a28711197e14bc51047c9889e1614623810302421f244c58a3713e628a45318a070a5e0ddc38888d911be222c685922b1ade154481c84150c1e03744dc4d73a05628b23e4cec111ee307c7f28ebf11e22f0459488ef1522363c4638b510e161c446c88ddd0e2a154429789fb22ce037427387c8983335cc391444187760c3c13c81ad0c6619d48f7855320ce11fc007930b25e24a642ce8c19053e110294cc27923de0eec23f800f0c66419c18785a91cbe05c49c8934498cb4afc39288ef168a2a4458743bba5322f3c1dd92b925310eee1dd800f003609e494c85c508c60c3c2d4817301260254559801d0c7e18cc27b8b5f0cf640bc18a8c64a49f27ac51f8a411bc308bc90a43bba5324ae41dd4d918e46304c47b8ddd1b211f263dc805d103e233c43e82930f921ae26eec52f143d30f66ee8a40877730f4187827909ee0eec93985a9179e4b0a1ddc63f0c6630f4187827909ee0eec55985c518ae49cc24185331cbe11842e785a90a4205bc00b43bb987a0c3c13c84f70b5606b4237929f00e205a40cf8f85078a0cc419985a9249e135426982a51bc23a7404687cb002a0eec8c0529f987a09e427b8c84a53330f48f7c27909ee49cc18792e8a20b08bc4f44ddd94b644c451a4cf5a42a196c2478a26987b0c3c0d68cf51bba09e483385c10aa60c3c27b81ad0c6618fc23f8533001e0ed460c81710b3a05bc61e8c57220930f69d18c3ca20b173c2548521231600543cf918124ba22dc45c86131d8d371e94c832b058a4af267acdc704f216fc8338553061e13dc2d581ad08de18cc23f924b001e44149108c1925da05c439188f1170a41e4198829b19ea0f0a882d067053e397c2ce91569b8f09e42df90670aa60c3c2d581ad08de18cc23f800f076a4e1460c8171117230f49768c5524410ed672f829f0b3a134c67c905f076a0f1a61ec043007e15f260cc5a919f2417c199924e8883419c352859d19f2417c1e383331832007c2ec88d2858f0b1c352430f987a11042f585e70bd20c3c13c859909ee06b424186330c7e19cc00b902f179e174c0ce819f1b8e4b6c94f4dc7833e06647c282ef116530f6220827920ce179c187859b035a19cc9a2847f17d6003c8f78cf90666023a220c30f04f213dc2208c3d15661dfc3aa83f3220a006c00e84651b8d4d7e5138a531a1228d2940ca0d141e342450a4c3d84f213dc0d6830f088230f42e9819f033201ac33c92fa987b09e483381ad061e166c2ea8673268a11fc0078cf906664e9a5e7c7851879110622092dd061d26066888a2a91671124397844288830c3c13c85990baa13dc31986730cf23a24743869f088222cc241444184f2166c0d6847f20ce003c67c905f06662652187c981088217a40d682790b364a04559830f248a2b8c2ea84f70b561194230863f179e19d4873936726be48329b3d01526cd439e17d90e6a6bf095468c8a0c979f19fc5148a631a222f3c7e4467f8e4623bc5a28fc90cfd4c7e2f685ef220e005a220c27925022acc9af8981061e119423085d50b5606b4237863f088217b42f78017271a1be488386710e9e0bdc98f538da71a28dc5218a55276b3424514538da71a44c49d9cd1914414e3651a8a1f145e32245194441930209e49408e8723d206b427b830f003a11849af8441055e18fc5598b5f05aa0c548dc867a88832acc2cd85d507e62ebc57191e92372110492e9227272a296c5218a5523e6))) (q (q (ReplayFast.packedGroup 6 0x30865328a5914be497c3668613246e087c1c58c210d0a12ec6148d371ad20f342d5930106c1308661088c8a52716e42db8c78a50f188426a938d204214ae2d481931fd106c60d88a550daa00ac50c8a61137e25441dd840d14fe2454489891715c22e144238d8f1c8e19ec1258a29250e087c94986210c921aa47f48dfb0e1605dc29583051b261d0c3dc83cd10560e2c8e3830d239603c416b832d009e440a949ca291432295436a8a7f122e363c9b35287943229844df89512336281c9708d930cfa1884737922315da13b4354817f050e1a8435287b909a6207c38182d70529472e10f86211fbe1922865c63d0d7a432a7f9c63d0d7a3fa48a08f2581e20d826bdc6150ca51d2688a850d11b22b844d640a7942a27940538a16836306c401583bb0cf6087c95186211ee219243548fe91b5a35ec3a48a57247e4a723a4c21f1ee2188432487230d7a1aa447888ef170a2d143a085ab14fe4cb42ea8749258d35ee50d8a75141d21265e08b851cde376c58541b19fe600ac0d88d050c421c8c20688ef168a1d947e28f2511e22e145da83d31cde1aa442441b1805634140d84aad891e35ec55641b1805627e41bd872511e22f0450a86d5177e175433d8ff30c420eec8e58a0f036219247b886bd20ce3d04942c6fb0ac106c6102821d0686419c0d851cb8056285436a89f906f61c944778b450eca101c50d88f1170a3fcc8e592698d52328a8e5c67b0c420eec8968649040a09c46e283cd0f0e11127f9c02b1fe512c67a0906709613fce7f9872322274974626510d86f627ea838c37b13f93fce92e8a1b141a285c4fc86ab1fe53ed66c288a49b5b03dc96d4849909224541d38765050e36b2576c3d3063a0e9a549c61720e123ce56883428e931bec2d1459386fe27921ddc63b077509de1e98c5080570ed431e802b0d7a3fa413b816906560fbc8508aed079109de1da802b1fd21afc35e81690d5209dc52a8a6314c228a436a859321f644f42d3869509a6455c85184190f95164e2d585058e8224242978fb484ef05a435490fb04ee44f42d3869509a613548ab83c92146101c20c833111e509de33d81770b5606642e0812d0f0e1c8c13b88f111de101c20d841916a22e145488505138e25644c98a5914ca28b4505924d23161d247e68a9306360dac68c84ff07b206d411b82350eb914163a0850506f62822282c72511e22e143a08a5714561b542c9402b8a0a0cac01583b49fb749743b24d1d85920f0a282c5051a3a17545318a5b19ca245c6c7936e9a3b175468e8a65141249749ca4d1d87424c2c7ed4505876a141436484f5198313ec2d045058cf60ed431d806b07ce0b341648db10a0a29545308a5b1452499c68e85ab259a35a2648c6130d9a35a46a08cc1120e242448085370a722b846c78b45194e44543b2841515a514161f383b5059236c4166806b0cf618ec35485051a3a16ac97b925d192228ac5048ff386f6164a68ec5610ab603e41cb81430f0e1132282c67b076a1aa40968d1d12aa270c52b8a6514ba282492e837b0636416c3918bbf1696444c28288f7036e420456a8aa49a3b0ed416686a907423f6c33d83e7192249742d18d1d24d13f6e9c28a0a9e83419c2d14e01945631962d78a1e96c731945414953877a133c2d443b5801e254c5b186210c924e341da8ab30dc60fd403884cd21fe47da1dac621059e38041da86e29d8b23ac3504b6392a62d8c7ed871d0c46189431a88d30cf6457c5168171015a297c52c86cd14c6184c4ac89c70b56170c55983f320be4a4c20392ff0e46472c68c88f709fe312c56a8a0b249a2a4c5528653036a43e25b1c95324ba3f6c308871d16c6296c823817122be16ac55983f320be36c420382870eca4a1c48985d5118e16a425d868c96c73f6c92e895316c6457c55983f318961c8c4778b451a6a1c741e281710c4a188c45a837b1e8217540d64b639fb618d431286230e3a254c8af8ab307e63f045b1888317f205c4217905e96c74974762871d16c64af27edc953001e192433d821d1566457a7a0c8b91e82229274ccb45174a47e44a792f89b630ccc8864953801e36c43108e991fe6254c9c688d3066605c49428927205e13347ed92330396462a7f9cff3124e40bc266859f09aa237419993971fb73f6c1f783c4a72f48cc0e587ca9d331884198899d054e3a6426684d30d42085c038870302d248cc9c14ff3a71a4a1446e49539b62366c6d8862112a6249c81784d51fb6101c91981cb002a23ca7edc927205e13542cf8599099a4e0c7ed939e92a71c8c0078db11fe623bc5a28621271a4a148fb8953099a134c15382170d4244f4038870324663e12942c33302e24afc56585a91c0248cc26684d300e24a140094953801e4e34048808f23ee229438184cd0daa1a843b2829f11d6101c89e807104e6067c0cc8952a71b1354236869f258314748174e99933a0a9c10184d30d420bfc3814db1a582298c5328db10c4618944698c2714b2297c309925f170a231c6b48e990b5612ec87f4db18742298c9c28a0b001e192410f89f70e46297c52c86cd0c26497c4ac89c711e223dc5c288c71b1e2b546b48d371d321a1c81f86550316137c6d8538594be2964366861324be25644e38c27170a231c6b48d370e9a3a64343818b09be1ee440f882b05262a9456a8ae111ee2364392870b070a) (ReplayFast.packedGroup 6 0x192410f92d0a6a71c8c47b8d8f11e2211c33d871d0c4a18d40d6824906b209ec8ee8d05009e044c6c885a902ae2fdc9a952d5877600ac78d93ff095623d496a867aa7bb18849ee4975a61225d4047426f8cf60c4c31083bb157e174c0cc8193033e09bc22185a90d2a44b2937c015002648dc93751cb8716472a96ac7750efa108420f8433085e4f7c12c8015002618f496a53ffa7fe00aa78dc621012e134c9fe86a71e360aa274bc6131d2d50162e090671fd23dc416286a0a80300aca00877ca80736e455643d182c63fa447e83d11efd4fe61dd93f8a8030eec01593e1083e4fe62d593f920cd4ffe71a93d7083e32da9fec4d311d94fee7f493dea7f319ec10e83150e4623c45c287450e820f3435482af9ee2192415782d499731c8c65c88eea7ef2e14738ce710e814aae1c592aa957f133455f53f5883e10845ae53f3862a110a65cca1b147232e452253f1947229146368a08a7df25942b080f30b294fb6212920f01194fae110906719194fa627985a8a7cf283c8828eb8a7cb1a2c1bf89eaa7c7405c1e98f56a7c3168c2b081c323c10abe31282aea7bf188491993dd8d42220432453db866632129d1c4d327454f6666f81a71371243629e85db15a5212e425890d0e89369651a8a410e46369450b53958a7614f49ca52f9936e4be44d34c858b3632121b3c65906ce33fa664d34b14b9326664c801719914f5e2f481c7038636442d44cb98a6a32e29eac4231c3a023a9e9c5a323c215829e8ca57219228e256fc62d09aa2b7a6d6c06b1b594f3e1c8815504ea0d829e6c4210bde1dea9e5c113007d43563b890d50b514f265388f7c85d31b6438282e914ed4efe14f93bf153e234a9e3d3010ac14f162669300a7871c8c4778b4514fe27e29e0c9f9070e273a9dfc29f1b614ef6559874b062a1112787c2f703f6092276cced91e1d4eee0b88090a7731c642a553b78b861d4a9d3ca870eb54e8e4769136a73f401c83353979a76295a643c37b190d080e1538202a72b08d455043299eb60ca4550538586620f227bdc1cb1ef54dee17c83c4a6df0c7467f53678bb22882985c0a3013e183a97fc71515b2196297cc0a3013a26bc97bc48f096d4b362478eaca57f43ec63d4c9b8aa2152406e8c9aa57b024426c52a38e8239bc9b25285a0ce3d042d084cd2509461600e862d23090846108829d05a949be4428d61116948de2d788e69aeb0ccc95f8d75002548ae82f8f409c3b18bc1988e1ca433267471f84cd21f5483e19992bea26f419c89e504780263ffa709d0150eb532ae327856a99170fbc1958c7b878a0f0c0b48b32989b1d1461bc1830c1d23d631688f497af028404e822f04bd2cce14f80708ee700ec01c86588ebb2acc89e450b8dd2384a1e8c4cd09f90ed61ed913682b3142c22940ff8a1a159422d8496805703fc01583bb02b2188435d83b50c9206c45eb925282b303fc0158a6314b20eec52f86cd02b20fec1e8838b043e28b41ac852f0e3a192435484ea87a303fc907415981fe296452f86cd14c6264c4ac89c714161d7450e9253063a092c516852f0e4623c447b88f9108e363c56a8d6f1f3a35cc15d8d2d154a123416d830d104a209c5f08aa907a205640e883a9036e18323aec0ff14c6296452f86cd076a1aa49268b3320b510fe0778560836310fc3b940ff80560eec0d880ff0c421aec324875d17ae286443d82548ebb0eec01580ff0d76188432481b10eba2f5e10a821d1eda2acc54ac4cd24151d761dd802b01fe1aec3108649271a06c43ae887b87f61dce1108ab30dc51d7610286bb0c4223ac75f8d050d421a9436584cd09a6482c38185ab156616fc16b82b1042e1c8c95d808f11e223dc4778255015a2d445e08ad5168a2a4449a896f134628544fc89e51c8e37141a1822f152a061c1b781b3213a1d7221fc2cf0d76188410c9015099a3db21fac8f111ee231c6c7815b0d0a184c6578a2482b73c4c38440ffa4ba06c41dd83f514aa28643b98a5b06461034125861314fe28a448a8913122e2b8442388c71b1e03fc32a8e471f3a1224246823702b610fc3548caa887f087c4df898b12a2192438e9047015a1e4443d84bf0d0a1abc8298c8b0751056e11b8a19137e262c4a88a070a5e1c4415d830d104a209c5f08aa11552056c1e8926e87eb06c401583bb07ea10fc5eb8b930d8a1714963818f26f6168a5ebc21f0c921c741c58bd6887f0fd40d8802b077610fc5c9863d0806308492e80a722261c92610c3751e4a3aaa21fc43f0cff0fec3ad443f8b862acc80a82211f82192438e86230c4a49c41ac888306ea10fc06082d5055e025c26c85a90baa2cd49bc43f5836200ac1dd83f50cfe1aa45c986c50d8e17145af8c2326f23f6c2ea8407184215840c78f409843497490c872311ee168c2d08d8f031a22c4385830508860e5c2cb92ee8cff00ac0d883f5077619fc3ad83ff26f6168c64192191b22168233fc5ab0b862acc33f821d0baa192490c86230c4a2d7c18a82d5055e025c0498aef09b230da1fad25d1d82313405341b180560ed45c983f50b8a05a435d86a924ba06c452a8a2914b6184c297870911ae23544638b450d0e1d94143922a8363308c63d8fc8805706c4532802b143a298c1dd867b1842188491b821f071619248e586bd1fd2458496384d5033a4c0291bca631416493494a884911e1)) (q (ReplayFast.packedGroup 6 0x10b40d688bd19ea08bc9938bb713e13f5651a8fd5143d42163108cf3015642149db92d50e3e162c8df92af0a622cea842ccf301560eec33c8f049fff02ac3ba872d25c53c163c1940f180a1de43ba88f50842107c36586f3002a004c8c08fff10fe48dc47388b710aa00cc2478323045e14d4297865b1b9e22f446186b716a22e1442b885921c2334c30a86171e0a15ba7ead21d145d33ce055867919e64ac467980ab0cf232469458fd51272269c50f8a0d144e3194355832319213f5692e90851faa1aac92e8d9f1bba37ea842ca17130e27c46648c511e2610341918a7f045e0f5c48a89171232342c5708d8f1ade0dcc75c865b0e22344430781b506fa123418489b8a0d341a43294cf3815619e41dd902d19e6291451589f5210a2992816c621276e4a1c957871f0b1646fc298858481170cb40454cf381560eeca0b863d1fd21af433c8cf31c0a291c51689f70a5e0e3c8a0902d06c203c44f04cf38daa0eeca0b86a926ce33cc4878a10a6cf4d9c6328d4099e71aa467954178c4219249c6822104323db426994171b0a023aa0bc70327b950565708897145e1764706541381564edc39693d78ef23edc3ba93d717fe0c0465b54118f061de43ba86f327e9503e3c187790eea107c21086f31ead36ce6d98cbea81b337c9e44c0b891e302a9dbd3b70afd487e57f921f20a14f362068a0ea76f15ec90fc8b11efd458e52386df1481411651a86df147540ce2df8e029f6f1dd48228778999f1b149db48219b6e4f32157c377140d09be4108c9c815700ac055826f14aa296c819867b14523edc933852f055e36dc5778ccea08b2bbc5b74fb794c2487c52a4f7f8b423edc2d44f1b82160df41b743b9843a0b52137c02b257219ec015826f0b4213342d18a85204202ac1dd83b90dea1f2c0b183d100e10ee626686211efe3fa434a816302ce1f2c46e841f077109be137867a95330ddc539426f805602ac13786f30dea1f2c36585ab14c20eec52a9163145228dc78d8a43095623d4822852f1531411631092ae953314d450c89bf1316254450392e1063a241c484888b1046363c66991351f9a185c30a82bb15313c6e1dd9163208909be055802b1e3609bc3e5940988421df2137c62107765014015841f04dd3dfe7bf89750f95501e20f84210f9533662d78cd8a7ff1b1c10b8648a7f32acc3a593d18442192299ec51909b14cce2b08dad17262e865d0875aa5cf290456389da9b4700743118da2a59316fc9e9524b812a006c26781730b5147f637185a3059e064403840ab815640ce95c802a97571e045d54fefa45e278a7c6c31d170a211c9688f8d17ed380628e851908da02426dbc09501261bfa6d2ca15141a28447428a1698771ad454b4b278de62c9a577c51d1fdd02ae055867a953b18540144665818a19942d484f30b4506b65c28519012a06b42d485a10c63064c99e41ad8e3a18d42d485a123c216ac3a283cd06be4b42055d03301561b2c1dd802b26662dbc37f82ff05ea18c439188f111ee2e1456a81ad259238046d241ad8e4623dc56a8d8f035a1c7c54e8a5714562974696852f090a1c2497385850d52165c09f80c70c9236dc10a8334953b23c45c29409280d06b631181ad15de492c54e85848c6302ac81993330dfe0bd417f82fb01260eec9e985ab20ce0874667863114ae28ac52292c90a5e123c4618ad5163e23dc25b872b008a30ea318c21d0e4623c45c294070e8a18c48fe4ccf80560eec9e985bd0b824f4438f8dbf0b5222c426c8d9125ce006c66753d18c462bbc26c8fd6a66740cc05583bb0056147428c8fd727a21c8c47888f7170a2b549648e01280e1c7431a81ad0b52030499992d0a7a302ac28e802b0a323f5c04b809520660eec9e9872311ee2b549fc92c8a5ab4084942c7c90a5549061628a9ea3df02944ff5045a3de32dc3e485a10b4607046c8503380560eec33d9163049602ac37a86f307a247bc82283bb00561bcc37a867b22c60f448f784ab11ea1c8c4788b850c4240cc9378649042a02340b685a30b564902937c6a91fd21a443a081630b561692920c02b08420eec33d83d10c421d143a083cd0d5244b4324821504e23db422184cd03b201c2819c015002649bc91b821f206547be0158cb727ae14ac25391ef249514ae26a90210a5646128b1d28507a308747b840aba5aa295c0558a5d0d9a184c50d8323131e255433d8a2b049614bc1e88a390e4623c447b88ef10ae363c56a853705761c445528e4706520b6c8b143d1a5aa28ac297867b0156297452b9241055f1b341dd802b0eea38d4219842b27ae4f8420f85c120ce087415786a90c621c2438f88d71b7e231c2d484bb1d2d02ae33d92d50776092c78d80ab27fe12ac1e890459456295c522848f0a5e270c4c7895514721c8c21888f711de043c085810d183e2b546049045096e4f4423880490bae2b4c3d486592817185c55043d18c4250142d183d127a550066b48a52814f029c50a86cd142d4d4e38e863506b14b56a00867b25aa4d4c9ff940aa6a74b54a00867b26a6502e39188f1170a23dc56a8e01077636966d294069c0338047108e49176e33226d2c72311e22e143088da5281235a29a9c02b012e4b54a0087751c6a101c219842b085e1c8ca0488f1170a19ec1dd9353280d50262d58e491992168435586cd09760fd2a03c7410d52) (q (ReplayFast.packedGroup 6 0x495e87492b0992340b439b928b24ba32447248a53237a2892648cc91205b2af439b882125aa401c622902c99231cdc55e80871922208292ac43b0509324639d858b009e3244874d0bd043e42fe1428281062609227cbca1f24ca28d2410cabd010e1cec2c5893f217e4a2c92e8821147228244ef8a2b0a5e295c52e861314360c744e1898f12aa3e5c1bc8dfb122a244c35686af10622b847c087971dfe391c54b4821810e24fc85f88211d973b2c92b50bf957a021c31092d50e3e2bec0fb83350192031c5cb90be9d9716bc945925524ba09da410c087127e2af45078a3313fa28ec1e986d5200e16ac4104abd810e2af41c7893f1d96295c51c8a4514ca47ec29a8f1e9d97021c55e838f127e42f47658a3f1c42291c767c6d512f626bc4a08a1118a229fc1ea83d7122a244c5708b851ad21d0452086a90d6a188482b86450f6a27ac1108cb10452461430a801f015a1e42765cecb21d23b2c0438abd250e14d48138323182a18447675287871e24fc51d9287145d227e29e889ea17b086485e5287941e28cc928cc15243f245450f86d528293b2e0438abd071e24fc52c8a1d1c0a28ec90f8323147616bc4e3899312b229648f88a2d0bae176c297848f1d95487e19189c7132625640859217112a15bc2478a2ca42f16bc5a88b8510ae334c77986150c2e0344550509b8a5e40d27ffcfff14b13ed664e89ca957b341455e8a571472291429a8fb5208b29948fd8f1e9f6b1e0ca088e3d14ba2d6c4fa4abd810e426c7da8621157a283c508902714392af684d8abd147e38844ff8a470daa09da55ed09b1f6a18840438abd1466409c52c4abda1363ed43108d05010e3ffc55e90278a6a16bc2ec9123265a32ea55ec9fd07a6305436a8821122616ac4238abc9fff09541258e0512b2264c51d8a0b0b5e3584483888b1b92208c6368fcd0c2a185c55087a9009228b429792f69f6b34147da8fff14293ed68138fb5147d409e8228949130628cc7249026a08b485c51d89fd146a411465d83d3181e34da90bc53522c6497453f8913170a3c9c66492b4a2c7497c52f861319b1426e0438cbd8f0632f2813ca0314b2176476e8c149fff28449048a1d1f7b285c2ec8f109f6b38844ff8a4722c609da78ccc450b41357e3108d5e91c31e944704ecb9e0a22b4483860f0e823b0c6c981d70d6a3b2a782c5351116225c570882319a615bc30a8617015e2b643c6865b0db229da6d1c21915f5357e10f905715f633ce35f852a999f190c60bd27317ef4cbc44086a497db08147de4b998e3e07dc3224b6f8b4616a427984d90156368a4a5c20512951cde3c1873696ab0c741bc87da95af3bac3b1488f859e01c207dc0c1031e03ea39bc0870e6d208651c8a0f18a228ea1a8ca1113ca28344e7848f0a5e011c83440ab80364cf42d44087810e4b7405541ad9f82333c80a4087815606b450a8a57010e0d441dd9413147e208450183d315ae294c69b878322fa241c3bc89d91a16101c72648218156021c1dd83510f060e3c3bc93e10b7a419c1108cf286a302ac0d68a1514b219e41a884398002280a1a8c0ab035a3c2c52b8a59142a0d44529925d24a10d461dd80871b5a4a1a043c1ad142a02ac0438351140619e478c941313de28fc1bb8a330a6a295c1e9831d136e260c4a48e491ac2223c48380d501ba222c4188b5519d10d460d680ab1e32021c52b8e490a5e0d4452986ab21350d4605581ad1e3214bc52b8e49010e504c1dd86211ffe1b2c3798dcf09561aa447a864904323ed2043c1ad142a021c21c80aa810f06b452c8a15010e294c92e8a570d5628cc6278ca2810f06b450a8a59081a02ac72483bb1e1640b451f8087246906b605586791732504c0d68351145627d4522848f22fa50445f6919e86a30d4468283bb035a2e64a098c171a9a02aca09878310421de43ba93d3080e2dbc2d585190b52055c4258a11204e2832425c3d310962fda6a6c9fb242e35345024c1781562e641a883bb035a2b5e310871f0f061de43ba93e1083e108437985c125bd1a2e9278ad70d1506b61a880ab1732504c68281ad147228ac5228535091e504460b41ad81562e64a098679077606b4a098f050155305e60b8a5c973302ac954921f015619e41a8922506a2341405592a90cf20eec92c925304aa357c95d86210daa27945069365276e0ddc117852f0b16373c4e786a915a22e62954c0ab0cf20d4495450e9a6ca17649405027891e1e0c8be940f0ef2273c50b840702160de4813508582ae43a2803c5a30b4222c49444cf58daa2992464c095264918c69f889de86a302ac31883bb06a24214055838f0c62419c05582210b7a33cc1a8c0ab071e18c41dd80ab2832232421f855b0ac2168c9f093d30e5a1634719808d0c461c7c1a88446919302ac3189419077636b490f92870cf22edc95885bd20ce088480380ef228233d49a9924b0c9212ac35489990976506c74b88c9118e2b8446b8df3264d506e52f8a27121e2902a0cc6250bf1401e11091bb200e1922943c3bb1fd2505a842c55b27c21cb43bc4cf5811a02440478c9899e737648a0855506c12ede92e86cd14bd18c60558cf3176e50443c1838f10421de43ba93f50a3218c431a85a923c246ea318c519150618c42d44bb799e642140d680ab276e1cb47db41ad81561e0c05586790eea1b2c7ea877916de) (ReplayFast.packedGroup 6 0x2e22628cc51198b1cdc7448e870baa47c436a8d831d4a409c9b383bb0d524f72628cdab145d2f2e30992dd0e6e17b42f78783198a31449fa8a5d17962d72628c7370bda17bc3c1921f0baa16bc684935f1dd24fe256bd3df0eed195e96e87370baa280c4ff89fd141216bc68489fa83df1cdc2ea81ef146628fc50a853525ba295c32b8a59142a3bac9954657947e17b42f787830f3e107c3bb83230dea33643558a5283df1cdc2ea8d3f25ba07bc8ad8a1083df4b7432b87370baa2b5c5228a3912aa270c5328cf50a6a1d8c5f38915112e2b840f78fff0ad52b5e32b87371d124b7474385d515ae26bc523894112f628bc71086d518a235041918e9107aa0f5c35486b50d56245463c8a4110463d6c9ee81e1001e3b3a56bc6570e6e17546d5853523e21b5456b4daba4a228ea64ac88b0a95195e96e838f0e6e17542f685ef0f06195c9408f570cfa107c64a8777039e41da32bc38f0f0636ac32b921f148a19f42164899920e2b8492746578f0614d47178fd527ea27d49598a2b0eee08bc44c848f0d962b5432b4fd58a6a16bc68489e727f20c8c5ad841f17964d7a6d5c78327e228e420f87770dea3f5269fc7370baa27fc4fe85351b5634fc5054dab8e6e27fc4fe85350baa17b42f787831b56405c3bb86f520794966196808e9fff124c56c865492b7256c48a4ed9912a22f47be8c5f95b22a9254acd311a21148e7758e90814b029450c8a55148628dc9de8ed90c22184c52d8c5f1d0e148c35d8927205e4b9454a4c5f8a6a28644a885d5066e4ae453085af25c240d462f89069db3029476c4fbd8d76297a69fc6d50ec6496448a478b82162742256c051220102969de878b25ba029451f8a33142a1c542ea8e0914ae40d46b08907144a222c44b893b095a15aa052c7170baa3ef496e80a512de284449a8a0f143a4d9476e8d58814b3ef42ea8fff148e291436a8d3f01493ffe38a8fbd066e09549a787170c22175433c8fff1e3f1c5478f8a649fff0cdc8138ffea69f175451d86d50ec6245444b934ea82322043504fbd8c2617542f685ef0f06487c96e8fbca503285c7748f56a43f290477491809f7b1e0c66286131f7a107c3bb86f5199234245134fbd8026005c00a8b5d246e34249fc4cc5a4263ba49f84c5f9116225c582856a8f171e2c51f8a33142a331496e8a568f174ef42ea83370f16317c52386d50ec6244c5c291ef25ba291262fc78b0baa317c50e915b1da60c6c7de515ba6ca4a0262fcc5f0a6a1e2c2ea831d22b63b4c4118857122a225486485d51f9228b28adc5d522b5317e3c585d514761b5490f87628f171e0c2f785ed0baa50443c58a111eae107c3bb82f50dea317c1cd844b039e4b7464aca1714364d943558ff90e81317e3c1841f0eee1bd44e792dd142e286c9b286ab18be31b23c5c5ed0bde50443c185d5192a0e6ca0a9181083e1ddc17a844b039e4b745228e210f15505696e85350f0633149fa87770d9636a42478a2a9dd3107c5e54c958bde17b42ea92dd063a1e0c64a8a451c4246044ea83d3083e036c6b0878b0eee241c0e782f510623ba42254c958a6a331464a89dea8231e0c9f8841f0eee1bd496e940f9faa28e28adc31d198a456aa02cc6d13c14ffe66f89e0a7e3004c00b93f0a7f3004c00b8015116d4fc600a88e6a2b7456c51553d78036007419a4cc58a6a331268bc53b0926345a9dec737146e286452a8a43010e4ef43098a5b24ae148a9eacaa10fde216c95484e30a5e00a2291c98b137e254453085af07a6185c30a85350e8a241c480890b1116225c4228d6f12764e447e68aa10f221e343f7885b0fd64aa42718b05005215bc2918b112392488a9dec7371db328dc76c8a18a72303742d8854a9db3290c29a8a55198a298495c8a63261e1b5476c5371a4ae29823d9c6e50f6543866c990e0a66706b4999529986664a623a8c7511cfd1e4e1908792a27f003489f51d786da043c08691d69f073e7c7c14e438c46390a6bac1711ae92c1601d8b049a9b19346a6466b8bc219aa5f3c49517cd4d8600693bca5331c749c84d1f8a32347a232c32b08c945fe1989298a2df18ac8b7515598de45fa3a8c75122a9272619b89c88467185c11952438c4250120d6d3f9035930866108ebe9b8f01bc6e351b78ab2490a7ebc01d236d3e9600e8fa49e5317a47eb47db863a1f6a3c9c5390f2531266248f28a65b1bd49ea4bb78c9a2eda986c31d26190b861709020a23f0cb488f513f85a644fa821c4fb208538563128e14951b0e145464e53886a394a992c62527fd13762df855a82b313740ac521b8a36486a8bac32d22e93a8604b8ea088a7137422950ef8ab243ba97bc3b726c106e60dc93709be30cac6f84eef88c63bba006c2d300194b7e5548c7914ee08cc5504cc5863a16bc6628d60a55314d463586070c1e176c0eb5287964a00a2932c6bb1f7108ce36c82330ca91b86370823724291a6e2ec8e40816302c434d52599a0a208a92bc6210d7640b63218fc1982e1912701c6210d7606c432247378e6e1e147014fbd942a28449048fbc9c071cdc7018737010e170c2e28ab31f822e4c1678c0d0c962af63118c448e6f1cdc55e8c9107320e3c04392590c424b54803871f15f61f240fb822299231e0c9eb48219a1a3c5a39bcabd010e1cec2c5804f10421cdc8168c9124ad390e3218e4308d9))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x7bc39080a5124e312c52392dd148a388451f86d51916290444c8d689917312c4f58a4722b6322c8fb840713aa0df4996492783de4b745178e210e42029449389fe97d33de43a24927948e4b745228a3f12f626bc4a089271482184c3558d9f1ad2241c484890115c2232c5a28eb119ca48d417185df0bba1f04433831b19fe420407f8ba2924f4b7452289270c42291c51f86d506620ccc00f84d526ce1aa47f48d4102d24bca493d15b0c42291c95f84070836106491a91811226134c5c28ca30d52249c5f44d09883a1e0c1f58de30b8631468a5875091a70c6c76e41ef83de0e3c39080a506560f941ad8e390442312c469878325c6107497d81431f95234e0f7838f0e42029419583e506b638e41108c4b25ba31444698d3f1465234e96e8721014a07bc71c821904420e3c19583e506b63144232817111a603342d78cd3110e222c5a289070e82497c5f3c5d91f91234e52b8a3912aa29948fd89c314ba239429a8be711a6113c56c8da098a303341f2832b22b631ec03886fb080e106c20c819d0c9e2d748c593f10b5e17643b38ab719a5193e26985a683df4b740f792810e4202943278783083a1de42ea92dd1a12280c7248c7713b20e6c6284d09a5ba07bc32787830e42029420e87790baa34242d78e3d26be184c2d786ab1ad23364483831b15c23fba684c5351c7a282452e91d913e9193e0f792dd0e420294684864f025a34fe51a8a3b0bb2343e8828da09a1329645298a571c9236ca327d2dd03de193a469d1491c81193e3278a0b14ca0c6c8b1464f8a6a49742ec8763122a244c4458897170a2e6c7a4864f0b5e39f49538cd306723b72327c5d90a6a282452e831b1e2107be96e8721014a07bc3c1841d00423b3c69f89250ef24b849f88b5d002e004c2ea9237215107be39080a503de28cc49e89ab025a27f44f48a3b220a1b541bb831b1976343c48a84150826342c570916704524cdc32d41ef8e4202948ad90fb25ba188432789491306280c52c8a571c9247e418d8edd03de48d465d840718f60ccc3d38a2526ce344435491691155193e39080a522b643ec31090451af231ec71f83190666193c50589591326234c2d7844f09aa4d9c3548fe919b21d040b48617120e242c2d4888b1ade175449d8fcd1a12181c271800a9af339a482285350e420294203841b0832193c50589591326271c4fb918b0b5e0c6c1bb822f09fe0dac6bc883b120e2d4442b8741076a1d347e686150c2e30ea687cd0f2469193e8228721014a47c4203864f24324ef49c1464f8c4241148f884071cd21c84052915b21f631ec18c83330c9e1aa49b393b50122023c47591388c9f17642d78cd9229e193c6a053b58c421c840529367171147c62ec85af0a6a48d46058915122624644458897170a35bc5cd8cd31ca2328c4fd80dd01b61adc5384e69a08a1c840528621276a0cc41998e6911a613549b38fe902d216a42ea91f0a77b05a47f453b5a08a1c8405292dd22b643ec63d841b083239a48f8918b0baa4ed2734d0450c4239a29dac4d3276939a633c85350b5e448c73453b58b4216a40b485d2a08b14d496e9044a6cf13546b28e890d3d4d3e9708afd23014cb651f822f246a1b5448a8d0b15c2354e6a9836aa5cb48bc4fb52e18042005491d8caaa5ab17bc9f652b380da01ac3645281a81e28ca928c62106560864101521f87de01c40b48464a42f43fc46951f7872a41da8adc6210d7a1334997902f1a964b9426185a902e247da86ac6790726410283bc32b07de431c1ad822101e201c281ec649001e1912813c021124a32ac8c04fff8b3a0f1a767c62100423f542128ecf0f3d3f56010892519561e7a782c31f00153bae40e84769d9f17b437993fd09a61dd457b8ea5a1aa1a9a746d05f055535ee2498d7a9c07123c7464de59542216c00592870a5a35c446f4d5f8c861aa46e74d3f8bde10943bc4cc58b6207543044657884a32aa010c657066605c40104cab82de4e0c57ec0930bde4fb44e2c4d50881195e37a82a5265a18b42b4c4d50d4d148e57e8e9683df1d9c3b184070d9638720d8c10f266d029605281ef146e290c52a8a070a6a15a4531802b261e148c308861314b606c453085af1b56448c44a8cab0ec5148e0f7856914c628649878a43146e14d4291456983de02945038a4314324ae452a86570c26296c30b86150e2e18445308a370a6a262c4df8951198a17542ed80871abe27cc1178d3f13ba15a46d5883b112a0dcc2b789c5071a42f24e2c951137e286420489c5015a4b5446e4dab8b5e2d445c28de5127515a62ed85d70b5e15a40868f051542241c7794d3f845e14d41be810b242e20ec1b74cc58b5e4ed232bca3714324ae453085af0a6a29544c589bf12a20c8c42b8cff112a22ac45e88871202152c0668cd90e8a364c76186b5079a2aa48e389f316320ba465841b18d7606c470183bb0c9107be05287370baa4b7432b838f03de28cc51f8e0914ae314452c8cc516a22e1449d8ca308de1aa4a0b9400998b244c9954c51a5ba295c2f685ef0f0624fc3cf841f0eee1b2c37a8a5317971aac7858dce83df02940f792dd0e6e17545e58c511e3e2912628c0a503de2f2c30987150c2231445088cc5141d31465e587371d124b7474386130e2a18442ea8c51148e388452086d51a821aa4493902f27ba29bc35084cd1102) (ReplayFast.packedGroup 6 0x3a3494c833323e2025485f84671d0612ca940c05f03de19cc9458fff250217f2945c51b0a3e199a940c57309424bc293cc5fd232a3ffa746ce8d0795486617a82f10cd147de17b82fb0cd1458e5238a0b1c9a27825d9cbb3145d42a651d9405148d409e198801d0032024c20d8701204d36c63678a269ac705c46b18aca80bf07bc8b1809700be18a43158627012205c456585a909e642a43e485d30556067c6d850a9a2c6017c0f7862b0c5202440b885a9159613cc313809721d636c45818e7e92a7134c3778af680bf017c85491631cc61c7c4a98090a2c7458c8fb4d63a7d2358a8fbd0a903de106c12c8af18ce607ba12ccfff04b22bc43344d7588d635d289ec19f0b45010602080430cd942a60f791f1241e458c89e91f7215129f624f8a7ca3ef025c3e486731fde47dc2ba86450c8607cc27b82ab24f147de3778e1d1e12127c48e50a9a15207bc8f8920f227a3a0e3e485750ce6191432190bf08c213dc94c804321f63a0a854d13d03de47c433990a91fd205a47c286950b5147c63a891938f0a2e4289ec1ef22c644f48c985a0a3b3288465f8a26a327025c28c8ff3098a145433b90fb196a19c28b1c61f03dd456e63589fea27b2b2c0f785a1227a4e4c2338673217d44f656581ef204244f41f38e3f2297010402186730cd945263c28de2a273005c00a803ea20b025c04a8c3d0b4142a690788991762005c00a8043215142fe336866705fe1c02854d193267141ae3678a34a08b19a412081fb274241aa813c671267207ec9d0442d8b8643ac55985c5150e0a7c21650078e3e1d7457386c30eb53ffe3368b570ccd3fce28c85150ccd3fbe334851d0cd9347619583ef1a3a1b22343c6130d0d3e5e1178b149ef311ac6d88331011d3bc63118ed38c4a023a765c6230c4a02425eec33317b9393e11786d5162939161e68dfd9c9e1d9a6afc01d1e710a8656582a1052e4ba40474d4b8c4245041fb84cd0d7a3db2687c399262d33be310829f1fd21a92655c95f0c8613d40384bcf968a37f2471c31b11c5257e32382d10c85226639b816f241e4e0c0464737812602544e24427873a39e20f7c1ef020217a484c8736847702545678425195636da080c101084e07bc39b85eb0bce175496e928b179e4de41cc8e790cf224542c58831009e36cc4af8899040a0a0411d90be92bf497451c8f97141d22667658fca884f07bc310871f1da6040439b85eb0bce17546778d0f071e391419788990776505c7f4863d07f20d840ce930109aa023c213895e913307bc08087370baa3b4c310871f19de343c6a5832f1c8a0e3c2f3873b0ae6226404784d511ea40bc23e864122820d848779300913318842f388989a970e3c5d683bb1fe6505a687d2532576489412a90ab0b5e42545064cef9da60c6431081010e6e17540f783991cf219e42c5804f1b66343c1898283050a089417b82ff040a1a843548d4b1abe3bc41e989fd14163f146774ef1942a28749b286d51a81357e3a18907120220c45a290ab1476278450580db0689352e52b8a651412277c67a923f06f22c52687c5eb0bce3bc244cc7030eb2357a234d38f0e81040608092dd08d222642ea8bcfa5163f2448a891915c235bc6a58a331a1e28d2493c94d130e26ec5554899a5ba07bc80387c908d204048f685751132188c01f8171241e16a420c84f3055643ec6d84899a3da1c7c19582230c8a0eec55a457589f61b2201fc043007e1612234d2dd03de30048f6862122b60ccc23485e70bd62f3c2ba84191abe005c399937e8aeb07bc96e91ed22b6300419984690bd62f3c1cd85310c42040449383bb0e66160474e88b1248a4e3444c82a50ae92f3e0f792dd23da456c600833308d217ac2f3832b063204045e784070832462c8238017202e1e7c1bb822f0f4e2c525e7c1ef25ba47b48ad8c01066611a42f585e721f61884080892712be0a9404783c709aa166c44c495f8e06005c4af937f0e5a1112493c5e718020cac199915b0c4247b479c8d5f24e60a9481788990aeb3e147f4446983de2f3c8034101989607bc4938399025a11a42ea85e70bd63de49458fc91cf219e48f689150b1615d42b98831009e42fc102821d1ffe3f2c7f7833302e2004c23580cb07d204027e5ca0906363f2a7ffd24508323ffa7f7cfef11493ffe9228e43062611f414190fb00e20bdc0b483c69fdf22dc6cf88b89f97282463a89de9ef307bc9ce8399124e300473c86790c420ccc2c5915b009e43ec85f821d00e205a46af8eb188320a941e34d5f8bd6179c922918b16ba4fe491b84830a5e1e9c6af44699d6207bc1cc9007124e38f473c867923da162c0278469083210cc124828288d307bc8f687c9241e3b3c08c8d910b0a16a4021816908d211842e984fb0c853b3e04a809302de023422082ab09e6455a758c1ef273a249c6008333200e456c5e7c5d302d216a46c884d5007d249e1cc8785179e0fac6f18ed715664d8418a89268ea31e143a88de288d74dec1e4446988d611a494485a89cd30e545d64e49873a2eb26d9c679072643a26a5d28d0b5e352a673c5a919ce168a27ec75b09fa43aa6bcc5150b51352e6889327144934fe26490ea99ff17145598b9314f1322e2bd88b10b4122663108d4b277a169a216cfff1cbd07be39080a503de28bc44c841d1a122914813842c924f113420d8dea9133)) (q (ReplayFast.packedGroup 6 0x35dc23f8d5489d702ac2f685ef1342175411184eb0b5616fc30f8b291302377c0098da6930302ac2ea84eb0b5616fc111861f0cea17b42f789a10e3e2ca4047832f130228a45308a192136281a4c0cec111e223e45c28d6f25a22602594c47f165228a452d8a611a221aac66b4b298e6a1c8c4788b850e824b4435493eb0c911cd668c8a2a89d717b42f789a10e6a35349fc8013117214bc275861f165113ae0558ddf0bda17bc365876d1ec62d7435584ea8e6b187c37c85ed0bde268411180ab0e3e247425293390186032439a491d803611fc6468334844724741114b298bda17bc13f49958c5229f400b495788464f6c0474223932a02ac11188c10c3e47b433a871f0666255c2d590670b7a16fc68386f71ba22bae38f832b23da11fc00b842502de09e48ab82c90c91255e38f832b0666230490385a10b4615842ad8b6315ce05bc0b483bd01f2005c26c827f028e050c03789790885198e1988cc28447265405585ed0bde268430f86750e3e0ccc19582231bbe35349fc827f1d7e330c45c852f0d964df45ae42238c3e1c7c1958333063202ac4ca86750bde17b44d085130baa150437c8423011e45ac227847f0ac2156c0668595028e03cc0a18d3f12e601c411184db09923ddc324846d25ee1aa43318485088625444df8a2914c2281c4f983050a5e4244656837712ae16d446c83d90f6a372442f8479095d25ce1f383110885198e2ea86a90cc6167c2648aeb22ad198e1958ec111f235bc7718ebf063223c45e088ef181223dc6c78bb508da169c242866307820c0c182831100e2136c6568b29145625cc51089fb13ce15ac1a18207041236246874d3f97261d6c69f84fca2d7419c2de859b26a926564ca90e58c3e11fc8f690e50e3d26564ca914b8c3e47b4321895f0e3e410c97490e586660102819c78120653b4e7f9862b16c51416514850514c1369e83c8b5c932b17b42f789951aef17bc2f680ab0c3e257c3238d551ffe4fac1118d4d0936355e11f91a6938b296c68c8a26923b2ae43768627273a008419988b5123a35344e24d558bda17bc8f84d4d8bda17bc00b4d0f913e31e257ec58d084d22d62f686f309a64e8c2d4862d2775226e45a80211136405c31685ed0de64e8a45ac09515f9226e01092d5116a405c0b8889a99db1b3445f4c919aaa3ab25e6c01b003a0cd44c84b9581d2157a534c58d21ee03d41ca939f0b1a0e54534800f0e75212e4838b85112e45ac7564841809e36ca39ad35b0ac10d466a68a0281571e0c05583510d1717b45e943518f0602ac84590b7023b004c00a80170c3e452a055cced22fa1e0c0558611023a17b484c87790eea324404384070d961bcc28c8b79127e2a0c2d48d0506ea0e642d581570d160d4452b89f5145632744ef43519a0a0d4450a884b14050d466828d4d10960d4208ec84101561c743088ced216e45f43c18013083e3ba468787790eee43942ea85e90d960bd45ee811d003648c49528b9516f21cd46828bcd019638cc2248d57079a294c51286ab1b4d355e6a683d31aee289c6ab93269aef35dc6d3c52f117d35de3558a4113e232744ed4bcda3c237bc2aa81df0b4e11248e884d8972b4a9491883bb1aee03346f780ef03be3414225844906ea1ccc1e6855b0b564d245f48d4c908342dc3c188410bda42645ca4841908202ac85b917d179a3b4c31180aa979b00545e64ced8f063d8a5e6c783002e1bfc3bb8e3d083a33b4191888490831884055d0b70f061c7c05580190662210400a85ed172b1dd428c8ca890831e0c85b80ab10821c7c1988f6303ee0cb400c917d083e1ddc17a8b951aee1cd4322864725664d042a98060972b37bc07c48419dd200542f68bcc81571c7c85b8783108203245ca8da70bda41ec3ba85bd0155369e3c190b710821c7c0648b95018636148be8013083e1ddc68782f51aee1cd479c8553238535de1dd85610abe37ac6bb4b959dd2004c44dc5ed1729210685b88410bda024426790991951210638f90b70f06369c77480170f3e210471e889a908345f483980171cea007c085831906fa08bc1b7884110b24fe476dcc9d091e1c546474da7a16e45f43c18edb073237642c38d0f002e41cc3cf86ff23024fe445c8775021617546d34d0f87321e0c20f8d0f06261de422581971d4d3b6e38f8319216e45f43c18ced083e023c3bc87770bd20bd42558edb16f211fc79c4edb93320eec2cc85610ab637bc399919899db411c00b90730f3e1bfc45c922f0eee08bc1be88c5080e3b6a64ec48f045e0df40858ced193942de3c185ef216d431637890c4a3e312947ff510795f63ce4111806f090541167f984671ffd409e37886a69d0716a42d081932495342602f8d090bde4262684c05f03de1e0c20e8d092132441c98f8b590baa17b49f88015002622e45ae85af1ad2242c6b78d11116d268600e8015094a1be44d049958c560cc400a923b0df24112460c4231bad017e0f7861f00bd09ae049808d06663a3202fc1ef0ce6017c94081cb02de3a0c9c18a81037e07242f581ef18020ccc4ca84d5096609ac23086470c863ce47f4800d07323e142218693118109ae8f8866d1f4a11b41cc847d1cf243ec2e9859108860674135814a9a8b35143b1480d901a3442741c05f250217ac0f78e83012a007425290269d0707bc339805f250207bc04981cb02de) (ReplayFast.packedGroup 6 0x6e639188f7183e4be4589872311de302447b8ad5183e123c6ff807d18c212bc42e80b9021e1c54283912e818b031411180ab037228a452d8a550476298429786cd0d5637cc46b88c71d2e12ec2d085ab1b9d08ee06290328373031411181b920ce16f4188835104764edc0438553044250644af8623251e00fa1a8c3110372419c15885bf0b560314111823b276e1624687835088830c546c6435194ae25544e1898f145629745048a1b13be31a41c388f111ee23e45e08d8f15aa35bc640852f0d9a34647ce902b1a5a2a943078aa905b612340d58a76847702ac0dc85bf062216f483385c10b560314111841d07ce38d4907823b0d960d448f6803f0c4611fc700895f196e19ec391821d11e21e7462b4351945614bc39188f711f2363c6b791ed20561c24307803f060a1aa40e7862308fe44b4221431186a206e42de85bf0622088c062808720ce16ac8ef8c530d52088494784fd0c890d460dc85bf04460c442d592d2862302ac0dc85bf0b7a419c111841d07ce0c4468e832b1b8e0f0c2ac82c51a7219ec32543118156088c06281b920ce16fc20e920f0b560f9c1d091df06a20c4427e895f08fe110410b917e89fb1894311844086230dec39388f91ade23bc54888f1063619ec18a831119c23c4c973860f072e3972188c37b0e4e23dc60f92f911f235bc4778c0915aa23c45c28d6914a6261c5208a271fb2500a150c05102950a5e31282170c8906e611180c50b4222c42d18311054203142d181570b42088c055903309fa144c23791b709e215748ea8595052e45049639201071a01440dc814a852f0a5c6d24513844603142d085a3054240cc27e93d31b6e2ca227ec41d159605a40b78c3d08820cc400a84c5270d13ae5c980710eb60b3c32242a1844603142d088b10b460c4406285a1012e35fc04993d3018a168404b8d7f01563234819841f0b46088c6b1816905423bc42b0855b195601ec33d814702860c4c4b9844325d22b9c2208e1527590ec65538cac86234dac64542e181ea0d82062c0ab0bd2088c2f684ab0baa03142d590670b7a16fc2cc899905c20c4439a82e11a1e50648a082211a521102188c0c50b36419c2f68311247633e2188c2230bd217b425580c50b3226642df85ef0882255c00942978646144c3b888b90e461b3447b8a41144e3c4c60f8546818b17a4055829709d646dc2ae85952386055c240847f04460eec23792b905c217bc2f684fd0192059c06280130e3e01c430886390c6e107c93883111b4a0ec416a83cd114a1ddc3658d051171241642e8a8891731dc4391922111e223dc4778b85108e2b546048d37075229045568a268ee31dc452948a5883e0b843b68303087a10dc112814b008a22945138f130e462ce425c48a58ee21c8c3668b9e8ee3280c52b837b26a10ec66d282871a0a0ec4289d22107a60d42282ca0307a6295a27ece9508824acc3128b9889d70a5c2b093010bda13ac00e862509b21c7c27a8d9489d715842f480ab0ab6165407482972572088c2208623123a1c7a14bc5ed0bd2088c27582971ec211fc24091c321fe05a40388441042e48ec312917e888322e400f88b7114a487447242e194b6298435582e0852f15842f480ab0ab61654074822323da0a5c2208dde852f47b42f480ab044617b42558423052d11062f785ed0bd235343cf844123010a5e2b0855b0b2a03a40478ef1052d13ae28985e9044602ac7b1877123da13ac2378f6108fe43fc45c801f116e322445244eb8ac2156c2ca80f301d22e4c69f84fd0cc6023c2cf8e8c897b1e047b14441a6ba4fe2170ca291486296c3418a54852f11b42cf84c922ae0a5c9f780708447088c17084410bd229b47258627150a168c9f081c31aee0962220c6ed0c4e17a446093a3159e4552170c61f044617a417086f70df2110425e90670b7e13ac6bc895f1efe154c2bf44eb84460b8437b86f9088217a425e85bf0156419c2d586cb0c3e35dc3308f290b3a2dbc11086490d52141225ec61f0e3e16842d193131b4e03249e991952605110630f871f0bd247b4199832b232a00fc2c2847f0882132400b8115229612c433a8aea85c3187c38f82230bd238d417084eb0b8216f425e8b630cea469c11e84212306199a275ce350c3e1c7c2f485a10b4635549f081c3019245546bb8ed285c317a4683422389d6241453684eb0446241472582e10dda189c54293e1094a35dc333490589d62ae43768627044617b42f78905130225f425293391aee030c2b04a6d8dda392c313906727fa2d8c4d0c42104fd13ae4d0861f0e3e3264275822316c635e42d085a90b82419c0648dbf12be025423f924714da33743364d798c3e3fcc6bf8643256632aa687cc2925a129b666b8a6d0119335e314862b0119326627582230156187c33a871f1aee37442e085bd097a1bdc64c450599ae1c8c2824c99a0ce1c7c64c86a90c924fac10b8b6f01920cd264cc6cb0b7e16ac28286cb0b7e16ac68744bd96c61df425e8cdd193236fc6bc91a89ba335dc30f871f09d6088c05585a10b4603249f093d30efa369c48e808c9b4f00740fb933d09ea19226bbc63b001d35562d08097012635fc9e944bd812a070c67385a9003a18a423384bc9a1f1c8c66bc8f111ee2e146c78741195e28aa5b1c41f1bad2ca69f0877c934340cc275c4eb130317b42f789a10c3e))) (q (q (ReplayFast.packedGroup 6 0xd4606286210156045c514852f044629543e58513148612ac24788fd06a217048338fe926450d4611181b9097a021c06280ab022e1f2c37a875906a229843108a191452168c9e9897508de12a435484af140e372c73744bd822e06e406280ab226e008425e86c309fb195c3e544a98c4225d47f4864102ce49645b943ed84423dc208bc1b9018a088c27e811707da021c25493b70e6a025445090670aa61a5a39ac0c50372088c9db8cb717fe2a145cb89250b8215546df842b085e0d6a254c117018a06e41f6822309fa12a439a84ab0c4223f49574735810e46049fc879f091e14bc39188f7183e12bc23793d320ce1a5e310895e87db045c06281b9226e0fb4037832b083a31ea25ec6f309a62bdc45a411789fa06e406282230e6a021c25e86970f3a1b2c3798cb70e4623c447b8b851b1e226c45085ab022e27ec6b08a0c914340842d184a703822cea08bc0c50de61b2c11181b9010e045a44dca2b022f14bc38486a90c42190c322871f17d611fc0fb811701191e7634b82230e6a06e49db84fd018a38d42108cb7150a17042a993fa8d2f1cd425e82230372021c27e80c50ebe12a445286cb0d2e226c39188f111ee2e1445b88a113f628341e9879c91431c8c47b8c1f15aa23c45c281a30d96021c45c872311ee307c97c872311e22e1476188f91ade23dc60f8d8f178214bc6c98bbb0e123bcc35a88a115521fc43108d8f0a5e1c2435491210c8a123c246820513fe1794585860d070e075a45cc6cb1422123c601852f095e1844237926f0c8522de56a8a2b148a123c601852f0c22448244dc223018a06e439a84bd010e226a34bc6cb010e1e7c9fc8013230232a424787230d2e14bc89088f6914b1cd425484bd044606e404384fd018a1c8c4788b8528123d5c5ae901727c61e76737879d1b8912a60dc80c504462a142698e830b7a12a429988da9137280c50a8a570a0a37141bd826d0f3b08143548fb88e6b13f40dc80c5044644dc361841d07ce22649078e3f116a226c3cf801727f20dec6838cb710fe007c42a87270d96123c47b88ef10ba2b5460485d71af6196c56c8e248d8716fc36193988dd7176c5f04513818a1bd420f8e348a0f2f8477944fd8372031423cc6f506210d462df92c9090247f49324311883e1df20dcc0ab037228a4297822314aa03146ef8021143217a4521848f05ae08ec53089bf131625442ea854106a212bc188846f140e32342d590670b32144c848435190da21ac60f8b85181221744578ef30ae21b5c47f860c86230c74188852f206a16d42d9848f095e12dc1a889071202242c44b885d1ade15c436b84fc86a3364c75a43118c2a345a11dc7811dc106e62f482230bde17b42ea83510e4623dc4778c1f15aa302497c81b91a9a004c9fc80152302383442a848f1bfe318403e823a837317a41a88723062223c45c285d5018a0b5c25e8507037211e42d590670b321d04289c6a91d6d11e62f480c500421bd405585ef0bda323423f8479261222dc19780ef0aba16546a5920088f313e47f4864101ee4a3c92c9270837317542f480ab06a20b5c0628021097a141c37a83110e4623dc60f88f1170a088c23c81b9191a16ac83385990e820a6435486a28373141c39188f7183e4be447c8d6f11de2a444788b8508de06e44a0897b1e7a3b0c2978d930c1a12bc25c8aa9091a1eac53b8f1d0352012412593e488f32844247852f1a3212bc2d5846f19190c462f483510e4623e46b788ef181223dc56a88f1170a17bc2f685d5018a11e425e83111a9a3d5c00993f9002a460480b8b5d1e7a3b0c43f8855006637fc630807d0a263832188c0c50dea0b5c2f4835108f212f42f785ed0baa088c39188f111ee2e144238c1f25f2141c188893913f628347798ec307a60c746b08e6f0fce16ac3548adf261222dc31080ad0d42151e1439358862317542f48351018a11e425e82d704461bd42a392430621151e39188f7183e4be4283854711f235bc4788847170a11bc0dc894112f627fc79e8ec30a5e364c30684af1552123453b81a9034a488a188c5d50bd202ac1118351018a11e439188f7183e4be425e82d70a0e151c4788b850dea17b425585ef11ea1bac4ff83111cdd1bae06282230bd217b425588f50baa02ac1a884790e4623dc60f92f9097a0b5c283854711f235bc4778c0915aa363c4788b850dea17bc589848f18c21c5432c86eb06231aa498483108dd71d0c79e8ec307aa14bc65684b704a62a9a2a3c72311f235bc4778c0911ee2b544788b85126a25bc50889f91e7a123c6ff885d18c201f480d85138a5e1b5c38a853d0c1a1d340d392de8a0f1c8c47c8d6f11de302447b8ad5183e263c5158a451c1a123c6ff901b0a5e1b5c25b84fd8c1a069c09389b888f317bc2f685e90baa00846a6801327f200548c0901700660dec2478dff0e52042c297810f11de23e442e8d6f0dae1b6480d8fbe86a302ac2f482230bde17b42ea80c50cfa15043af8949136e289451f879f1a3214bc16b80210dea16ac39184bd142a23c447b88ef11f22ed452b8b85108e363c60f8c091ade36242d98d931de601f430688d106a2323423784af091626d437581a9034e0694384856d0e7e1c641d44351929226dc3da885f14ae280c282831d1cde1aa423c8621095e1a842458287136a06a41d3431198fa023a11dc6d725fd) (ReplayFast.packedGroup 6 0x25d4482497d970a442a45bca5d138625544c78e850e4623dc45b8d8f15aa175c6bd840a92af29743098cb891b7295c46886211b5623c48ff48d192e6241c5da91fe8dd728e45078a3312ee26ac49e82d70e4623c45c28ef311b6175c37548a5815617a42f6802112ae0b5c39188f116a22e144528cc914ba1d043a288d10d6a1adc86785db12eb175c49348a58e4623c45c289730a6a1c8c4778c0911ee2b543098b190d9a3a146968d7b0a6a1c8c4778c091e9223c45a88b9b11ee2b546c78f9f081622942b6497394ae442c52949578bd200842f680ab0bdf17bc51c47b18bb643322f7ca35146626ac49e87230d561b3447888f7170a231c6c78ad51ad239f474b870b0e1235ec2d985b5057214043d845ed80162d8a2f4c00b083e370a2cfc00b0846370a205c5db0f3629dc4309287226217fc15d8f68801702ac2f685ef0816353400980150086002c0f786730c3e3ffa005c5ef0bda102c00a8d4d002617a48c080ab0baa377c2cf92b916ba48dc3cf80ab27e200540098855006614d43918d1911e223dc47788f918262d4456a8c091ade207408b8cd31efa3ff466f8ff50c12043c24a8181137208cc005459f8816377c05585ed0bde00546a680130086080415b92b916ba48dc249c013002a41e2205c493081602ac0f7859f0f062d624a4c6270cee43122cfc0ab03de189c37a85ed0bd20bf417c82b71a2a1a9a205c493004217a4055859f014a2eac37a82d70baa25245088e21148a0c8c4bd89410e4623c447c8bb5170a211c6b78d890c421d046c986070c121aa475986a10816069414383ae9293252424980210bd202ac2cf80a51756175416b81b10e4623462d7853511e223bc47c8bb516a230246b78d8919a63ff47be8f490c0e182428188d08363270c52b895514360c8c391853511e223bc42b8c090c2e3ff40d88f7c9293124c01085e90156167c0528bab05ae175449e89ab12ee28bc5198a39141e236e191872311e223bc47c8bb5170a2a446048d6f1b12364c77988db092a2f84087840b0ada4e541b9459f89262eac2cf8a61015628dc2d785e9148614d44c582d70baa252444a88ab1efa337c3038609021e149c4dc8d89030232524a4c0210bd2189c37a85ed170a1d0435486a126460bdc8c284a5056d24162d7853511e223bc47c8bb5170a30246b78d891b2650322cfc0ab09262eac2f485d50b3e38849d9459f8e46252429a84930c4e02ac5d586f500420b5c2f785ed0baa23c447b88ef11f22d445c28bc11b1e20446048d6f17363ff47be8f49090a0adc98e822505ee1a8435386a909aa167c99c895719463df4081853513ea337c08789df12e6241450449738a6a3d249c88f651d663e0c306850f1371255e5cd8a1b26ca164c4f287430c0e043c8678c7f1d65252624980ab175600842ea8a39141e1c8c47888ef11f22ed45c28a91181235bc6c48d930156008450785e9145e25dc4d5893d0c4e1bd416b85ef0bda175419188db090a0adc98e822505ee27a435086a706fe1aa426a859f17660dbc85a9339020627f4482c0e7260d236e2b88ead021e29c47598fea91731aec94f9264892702ac249868583de1e0c84544938bd2175405588db092629540528685116b296c5308a371486442c5c288b4892702ac2f4849314821c8c4788b85257222e247fc445089643ec8a082d3032e1012249c8db01560b5c2ea8493257222dc4c38a5319921c8c47888ef11f22d446048d6f19a63df47fe8609024612540d391ac916f1c8c47888f711de23e456a8c091ade3df47fe8ee3114b2d445cd8b850a6a442c52b8613116e295a342c781083e0fac4528756892702ac49e89ab146a484c51986cd120a125424992b914721c8c35588f111ee2ed45c288c71b1e36246b48d370d0a30b42d982b90f61236e05585e9215a236c52188f5948230a445c48dba15a175446d894911b642b405585d511ea1c8a46dd0ad11b602ac20f82d70baa28dc51a8a0f14721aac4bb89ab127a287c6ee872311e223dc47c8b851b1e35bc6c98d371cde32b4384860d079a27f418286d1039e110c78e838d13a5236e85685d511b623fc4a4ca5b14c21aac48ec5af0e82242c6b78d11145123fe39188db015642b42ea88f591ea23f666489c491eb23c45c2910b11de30247fe85351e923df447c8d6f05ae28ac80d852f09164f6430648db874202ac85682d70baa28dc51a812d147227a439188f1170a34dc6b485b3176a362447c8d6f11de2a4447b8d8f0d5625dc4d5893d143e3774656860d0e120c2c3688dd307ba2f840d381a9190d23460d38123137122e67108d69148922de58c849318bd22d636685350c2636a42498495137e254476c48a59566166c57143ab82ce0eaa282c5050b51226e52289df14120e1c9a1479d812a134c654473593be42d44e746c394ae280c85a8a148d2f0dec1c089cc8aa7030c66145139c66110a282c51508ce339a254cdb7095105ce03684c9011a05ca274c21921b5138e6e28a08897b1aac48488cb1d2d0d462828a148447074c75941b9890a3ab208bc4e909c6181a062ca1b26de2822055c0ab022e12f450c82230372021c06283510c42144c2d585c120ce16fc7f48a610c8a0814110821d140e2a644f94513a04216842d184cd02c605b40388fe9052e2372254c1c30ef90d46062862106a22a1437993fd20cd)) (q (ReplayFast.packedGroup 6 0x232c29140d3a572002c20e801114c2296c52180ab146e14d42d7898b12a200843be91110d961bdc355910b0f96241c48581a302de222c6b78a81140e0c6c63593911f9a33647c0861b15421fbc0eb92a90a5e3792008c0ab257223d4008800b01a6021c95c80ab05190e965a690bd04910a362f7828d0a6a138c191872311e241d46d5428d92ae295a069d2b9015623d405592b90022002c069828d083a483c01083a507ca0cac54083c302d2445c10c822105550e9639185af0a6a23c447788f916a22e146048d6f171a334c4b992a7076a1d343a08479261603541bd831b0d6a332c49787b4851b263c52e85e914ad034e2f78a2e817b222c7e6930b1f02186c3f58aa10a5a1fbc9544011802202f42d780d318aa2902069c0ab2572004405e80d3051a124c30f800b01560dfc8ed83a513e1124e30f85350b5e19343938ac311e223bc47c802516a22e146d58a91181235bc49d910b0e8239f433a84792616285c35a86b707ae27c44e28a2706462aa402e85d708e233343fe91c921610e9633a8b5320ae35e495984f9214d0a362d78d0e82f70dec4ff40d3817a004400592b90042341c37b80d307ca0cac3b885af0519034e0698a4113fe45dc88540d38016107490780210156187c2d780d3140a0a341bd816f0e4e168c47887c90aea2d4476788771275034e2d7853501a63afc33a861f1baa11bc0bd816f051b005c249417b8b46190c4af857481a716bc29a8727158623c447788f9004a2e146048d6f254e1d0423c930b06363e6406e86b10d6633343da86191fa103166ad8726817b004495c8a450016297401080bd018a286c06985ab0b5a16c40bd86cb0dee2d749fa828d06fe27d498d8b52851b068c1918535131e25544e18727199a23c447786190c36231c5488c09114a0a343578689097612ca0bdc0d30b5602ac95c800b0022291405e80c51436187c3be8775080e10849fa842f086a44142c7872311de2a440bd837f236227d20bdc323148a3ae4563822513be469c25640d381564ae40058011148a02f40628a1b0646187c52e8021074a1b2c37b8b5d27ea068c069837f13ea19d45a99057256613e42e9931a81a70c8c29a898f12aa270c3938ccd158623c447b88ef11f2186430d8b51108e363c5488c091ade33a42378b5313ea116459288a5219e05ec069818107521e346fb91c8914b1ed463c879107ea043481c43a5948a14d43be8775080e108421784350b1e1c8c60988ef08de2a445a989f500a20dfc8808ac713bd031600580211a0e0f9419586f70ee22d7205ec53514ba263c4aa89c314120dec18d872711e223bc5a88bc1108e2a446048b2b0f62229450d80c50c32186c46d85ad0fd6043406a80bd074a321a3f5caa10f2231e43f5828d079e0eb60ae83ac91b71c9c4788b51165623e46b78f9927aa33a2452c0ab14120dec39388f116a2002c010841d1a0e483c37b8b5d02de335c2d185ab0f9215d46748ecf10ef11bc19889470795004605592b9145e02ac51c8a3500161aac4bb89ab127a008443b88a5141e0c8c46884ff0dee1df42038c550b6616d46ee872311e223dc4778b851b1e2a446c98ef30e121c4c3698aa717c20dfc00848d1815628e451a800b0d5600849f884210efa1b2c62a85ab11a235e425948d18cea27a46ee837f20b5229600580210156341c1f2832b0dee1dc49f848778d5627f48388727216a283c4bb89ab127a1074096877d13d21b2c37b86ab27e2068c8d145239b3e1aac291477182de10941e246858c3e36aa332d1b51ba917b63c0907e892b0b141554311892a0c422f4c72311ee363c3668f9f0a6a184c4778c0915aa2c646bd8aa51d0a23c45a88b9b046e2b642058f7c8b3f05a45c94501884a1df225fc6d31de911e601d8037126625ea22cc6af06161c2a1facbe1154204345f843118bae3ff201ec475155500860558685001602ac01085e9083e375c3be86f524cd008600584790156008495c800b16c6138c01e88f506220bd404b809316ae1b2c0438459097e1c8c47888f716a22e146c78ad51f3e0fd4056866516761214961865b0ca62e3477980390c2a502a1fac00b012e00845b1809306221b2c3918ca91de235fc0058ca90976021c60d83f4897f25cc3b88907176a2d34393837f13dd116649e89ab146628e451a87230d5623c447b8b85118e363c56a8ef30e823a5c3848d2d10ee16cc22c8501097d138e5078a1b23b6285a211c7811f6d00862cf800b084602ac01e80210bda23d471a82f5012e024c5ab86cb241e2304452872311e223dc4778b51170a363c56a8a911f3e3bc42718cc914ba396495388b79c8e29740558cc9130e25341bd831b1f9a22dc30a83b50e821d3461d48b7929a02ac3298655090a2cec08188fd144e0db428688b5836e43e2271c0ab1c6a1b2c452872311ee2b544788b85241e442c6969211090a312c59d857b023204fc1cb813d04f6110c10283cd09c52296909812d211e27a22f6c00b0b3e02ac460802111a228ca01ec2d70156158c2f485ed007a2954052802108a7298452d8a37137e262c2b188b52222442c35585d70bb624243cd88cb10fa114c74b403d801611e401e46eb9b56309a01ec0ab001617a42f688a5010e1bac46d82d706221b2c45b872311e22d445cd88ef181223dc6c78b850a6a158c4be803d142e3b0c3d88b251b26) (ReplayFast.packedGroup 6 0x9243e581c702a62cea124c0ab124a1bcc2698b97150a1e740b387c90ba633047a841c7814a007c01087cb038e06c40b6801100160e8a0e3c1b1014a00440058e4b0946501a0d8c0a5015628dc0b68a61003e004452d81c71e5212ec0d88a55097a442a0d8c1b10022007c0e3800b15de00848b791b8838f00440d880a5015605b42519266836300440058021014a1f2c0e38e350d96296c0558a3702da29842d791bd145105b65d5801f0022002c0b68aef0f021dd20b6c0a50016004401087cb038e370a00fc0a50042002c13f801f08a613f200fc27f014a002c0558d07003e1bdc933401f8016341c010801e814b002c052801103622bbc0b680ab04922e5c54286210f3a059c2164249815605b40058011014a06c4577877507ea138c04382491e52133c262857b167638d4219842f080e0a3409f811302764af48ba91dd228a48447608f8d11e10fd6008800b04922cec08181b102da02945778e35080e02ac01091b9283246448ee8cb31d8109260d8816d001600440528aef0eea38d42198435085e101c05580950042121428a84a32826138c1468ca90b4216a47bf80190b56478412483f5029601445a691dd0e4623c447b8b851f1a2b54961897283630294005845303620044052800b02da10749078e350156412428c85a10b560fd47658e590e4623c45c289731676040c2d4815723ba23ec3c988ef152223dc56a8d8f16a21b2c27f8f9f0816442c45b440b92aa28ac961934d190e22d468c43f59472315451a41b1814a002c28e8d0682db2eac0b68011001609fc211416d814a1e0434540a5801600440528021017a06c432b816d07470e8c14643a588de15421d1c6570156045459d88a1250a129a146c0ab0b2e4eda0d8cbab014905b600580210022029405e84211c9502960058011004202f40e38e350dfe004400580ab004202f40d8861f014a002c0088021017a071c14680ab11a238d43658485094246fc6738d0523ba05b48ca81e109c60e8c7d38a5c8747476c4e18955131e28ac1bd87230a5e23c447b88ef20b62f046c78c1f15221ab43578eff0e2212bc25b8e6b08e22a9c12b8aa2838f071c0e1850516750a360058dc283632da40a9d1eb0af502f60099138814b0044010800b1ac6029471a827f003f1bfc008800b0042358c0528e350156007c0b78ce70b4600743e48ece814b109491d8017007d007e637849b1675004600580ab0022007c05e8a37014a392c37686270eea101c0d8809509a62bcc9fe86a70d52248c78181ff0cd200642c78bab14c219d42d7842f086a047c02887412196054c95641b18022007c00580ab017a02943138021051902f60d880110016008400f86f3124a101c3ba80ab017a0e8c043842f08660fd45178a45142228fc19187391f4e27ac1d289fe87eb002c008801f017a06c437980210eea2494219842f0746021c20384d301560fd431093fd164e1a9c354888112463c0c13e90bd1d7e1c9c361864711e223bc2378b51152224ec9f343f58016021c01086f3124a101c2698a5714360c8c39c89f50c424ff43538881124609f21d1c00b0022007c05e81b109a61bcc04a80ab0042392c3138af30d16101c9fe86a70d523304217842b086a22044918f0300e219a433891a7003207fc61084850b1e014408f90cb0e4e054c68288f111ee23bc5c28c1f152246848f78ac70e6a27320d8c0110c4202ac05e801f0042002c146808707ea06c44a089af12f638845228a11147e0c8c7d389ff0e4623c44778b51170a2a443a287411de61aa432190570c8a11bc4f593e5040a152411783a30e2a1f147ad41b18156004400f80bd0362002c0108621051a0fd4310828d010e1baa188cd93252643820d8c00b0042188414680ab07ea2d749fa800b010e11e439188ef18120c4454888f715aa286c1918955138618843be86cb1af606c439c91d713ea0dec504905719e64aba0d8c72311ee2b546bd88ef18120c446c78a1b131e25544e18409155a102c0d844798c421bac52b43f5927a26ac4bb8a2f1472283c9f88a3303461c8c47888f711de2e1456a8a9118123bcc1fa86d718690fd61918e471af6227c1fa8aa1046e10240868372851b392c37689a083f707ec12140d3844a443a05ecbab0021007e0088021001602ac00f80bd09fa1bcc2698af7150616a43e4816902e201c423c88dc817b034c3e58737084a0a34280401f8022008400580ab04fe02f49a786f309a62bdc54185a90f9205a40b88071003e11e63168abe88a71bcc68340bd883a02f2216cabf0ba502f613f800b241e004444c80ab004202f47ea89250efa4fc45ae8017002a1b2c42a8033246e1c8c89888f111ee11bc5a88ad519a635ec72380cd0c4210b46f89017257e0f941ad86bd225910b61bd88da81a71bcc0698774851b05bc9c1828d011a1a645ee428d885a401a069c4d301a509fe00585ec81a72a0c3ae874b053e1a8a05ece4b0dda189c212877504fe134c4a993fd1d49004605592b9002228dc06980a5143244442378a610b5e290c52d910b120e222c669890b1ade240442289091b1e225c3558535137e262c4a883230f62336405e8a0716a627cc1468a290da61b442979135195a29dc307830b03022aa205ec88b0a6a4e4405e428da5b2373a069c011257202ac0698a5514c2296c5218a372222114c88580831212)))) (q (q (q (ReplayFast.packedGroup 6 0x24be2ad859908d924962af84f71bcd241651d85af14c915e62bc81c91ffd23f69458fff0392160247dc6af1c15036606c854a90b31e1442c48f58c3e3c2446ecf870cd9236e27b835f214215642e648d1970e1c8a26eca51157646dc26e42c7801a067c316864909ee118c1638070916f11fc2b0800d0c9122d656f9216914326cc00589c691333614a0c8e591d3a11fc1d18fe09103161c86b855d0e061db47d785eb0af521de36a8ec70bb21c546c148598b1a124453491ab21ee13dc2e8482f9e12128430f86730dfa07cc1329106901701ac2e84807851e0e9a3fec95d11291fc6242913a8f8b17645ea8b171ff91e76702800b0a011e4e64789d68ee325c451e45018a0228c23b7c4f700e11db63818beb012a3eba3aeca6519ea1d8a39bc6ff1f5d086e10d80708e6b344450647038b0e404c57f46ff812a07245f59050817f157c8cb80bf00361bde57f92c50b011bae2c68b9488ab115452846a383de2942331c3330cc51a66244848d14f51a2e30d88568d13287450889f9105e273a32bc46709b33fcc26c45f7839216ea2f7ca3b1c0a15322f6c71d08d917a63c08421088d16ee2fb800b0bf915be27d85cc8acf29545528a5a8057002c01545238a0212f42a545018a6a28f227ec23f06260a0a262c2630cd912f67b78a4e895b002c2fb877a816702cc0c38a9689330e3c757916108fe126224dc38f1d5d12666d68a5089272bf4028849181ee0e542c6905d02a911e62d084b324f111c61fd87850ea911561cc800703dd114e195835b218e03dc16880708867342452842398472201c405878d010a14ec2eb84910ad510b631086bb24ae10b428e86610e0622c4997442d8c421a7c3508467116249cc33a8649237e23aa212c1ff0e3a25b435084f50d4d108e0f78a128817002c50941fd83fa1c747f786690de21a44259801487eb1db43b781cc8757002c35381ff1d3e3c0c04b809322310e8e3108fe90c92088410c8f6d09e601c2172c5bf142506c69209184834b002c0158d7721ae07ba045c08b14c206c451b800b14c6175452d8ce5123235bc48b8d8f1226211c48a88310d9e28a453189bf12a214bc688860d0e120aec2d585b10d523da43ad915f0fe20f341fd8a19140e381c47181a503ad06c62ea81b114b50926112866e838f002c2f38573217d06c62a0800b14c6339448c8d6f122e363c36789bf12a24b6412486068117175400581c703620b942ea808b0e4623bc5a28ce5144d0b962ea808b001628b2129ce050f62291a045cc4100161c8c4778b4504a60fec172937919ca0cac4e285ab0eb62e4c36386c502d2487c8a18a81085e022a172c3fb0e4623e46b78ee311de2a4447b8d8f14be28ec68c852f1eb216ac2d8860d0eb61aa45c986c70d8a1c243898bb70da21b4c52c83a313c20b94078837f238e27da1d1c3051326256409081d3009e2f8463c830b13ee19d469242e5932627844dc9143063209fa129c72311f235bc4778a91168a23dc6c782e526f233945c58a35130e281478989c51eb20dec18d860d0b5616c413f825322be1b6c35489b9124e1c4c15c87d885cb1c8c47c8d6f1dc623bc54888f71b1e23c45e089591326297c51d924d141634642978f59063616ac2d8860d05ca35cc38482bb1cd61aa4553915f0496494a172c31b04fe384436889b917c21f6468982bd18f109fe0d48f348363175400581b1038f29946908a5c836306c40e342498e1218340c28248836317540d893b084a714bc39188f711de363c5a2870926f21aa48af41b18baa187c0d885bf07f64ccc3ad848108fe3d848e1864117264a3c44184b302d20cb45b941b18c3e16fc690894d130e26ec502837b0e4a23dc47788f91b1e307c5a28a911ade4de45c58a271e2627141f5915f0c1a1aa45c986c5039e06140ad915d0e2605a486f83ab0d96470c83d85a701e6465c26c8595089e06c20e3c5d5038e002c52c8a5f0e4623dc47c8d8f15aa35bc370800b14be29643098bb7211e271c4ac8a2d1a3214bc8158f9d0c1a0aec0c28aa6838f002c30f825314160c6c9268a5f138e264c4ac85bf0a82175494a88f111ee23bc47c8d8f183e2a446b78a2d1a3214bc3068185038e17ac2f3918b05ae092438487130d961b4413f81b1051b186442b41b18ac6183418d864d036212bc24284990ce221a4112879b03520daa13fc5631a3214bc30681850636193438487130da209fc257848508b619c424c822510d20dac8b381b30f3509fe22a81b0838f002c52f85d51d0e291c8f481c684a716fc00583fb26661d6c23f8f6123862e4c32091c102d24c020e3c72311f235bc4778c09152223dc6c7800b132616fc9268a0b063628b4297901b038e18343d8856b19be122c4dc86d31cd635ca0e3c72311f235bc4778a9111ee307c6c7800b138e25642a08d190a5e406c0e3871304931ab435785ba838f14ec18d89c712b206c42578485038d06c62a0846f03620ae480741c7897212bc2b3822504a619bc33a89f68363045c75a4173844219120b6c67520ad054e4e788e313f102ae35a82e48043241c5708d2c8023187c8df400b8156002c00881ef15ca004485b8020814b040c1b9402182a600440558d0903de00840058bd3002e005405241538f060042052c01319ce32a4009817309b1007e42c856e8023004400580ab02da06c401080a5003e) (ReplayFast.packedGroup 6 0x21ba28ac5150d4d05462c6839501ea0542589c4a32516414257bca3b15eb163466d4aef9a1228c2575c5f300252b9e45d860695cb34242e58ae387321e147174adba056288a56cd0fb0f0a3142567c0ed01192b2e87d83c495870c6c63a45078bbe141a560d021159602323aec75d14ad2afe15393848dd31ba420787648067108420f8032955b06ec0d042418026090415186f1060515e62c085790af52a8e3228643044212040384a9993c21b3c4ed4a97a5163ffa544c6270dda221415b488d8c4e025c3778d86898b29b43138677098a447c4c089a11cb222324d0c62709ea3a8c4d0488d8d7a29b4262911f1302023c020838b258e3f7c06684bd0cee25243548e9f06a61b2c5a9846f009e0a141828a310aa222346c78f310e1d260633b8b790f062524313804100be361438f808d1302135425984fb22f64b1a262c3f91fd109c613884c4950b106c1e14a838dde29c6378801294db0b447f442f99e060be44c2c41b00250b461fc80f1238d023e1fd91c7011e03c45c940eb84e21132047c3fb0716023c07582d0887f19a47f7870085a30fec8e3808f008245ec5ed40eb865e30cc1ac80eb05a201c427d8bda811f19d43c083fb0716023c35d898519fa1c74197843f232a42fc04a928b188d29ae0e58dba811f1aec04749818c4e004c8229082811f1b143c0808f00820e2c35492c7019a260430f904093032d4c10f871d06560cbc21f8981248e42fa4c0c71d012a3fcc945849f1952199c2f68ebd0a022934365846f009e0a1418289c513024de24e2c9e1148e28ec1c0810b1b2d260648a89171116363c2a68ddd0e1d10fe38e832d065e4e2a047c677136d01061c58041012213e427a84fb087e023c1fd835904260234314846d0ab646544c08c8d136f1e145bc498187160fec83786770b29023e04783e5079a010404884fb09ea260407a8357009e27143549301136d27161c5867724aa2de24dbca4d0e4623c45c28743149d023e020838b06b60d6407782131f1e0236046808e8437245460a409187163abc8a0821a808319d4197832d0e3a3e3c020408f8122023c00949a18d22199a4c0c38b06b64aac00684f90ac125f60b185a692eb38b40d049578f3a291c8548ac127fd254e5308d4514c524ee0058a4c85870b0c18b4933a60241342d348e796d63c5a472c01b232d221649186a6910717cc2f8803290ff419c9e34855806e00e48b347cb8cf224fa3a8c41d0ea11e9e31086bb0ea6190c27b8c0c8f3f13e42ad45e38daa1da22dbc55b0aba13e437d45838f0a0fc2244c6230e3d11966ac8a3e87e30cac1f887550eae2c6c5c986c70326428410c846484031dfc1c7847107f645b410083fb08e20e3c1b8cb9306cf18f479242018402111c3bc81991d4d0806210841f1bd611341668316817b1e0c7748bff217224ea021c4010ea9004e4a9875f002600cc3cf861f24f900fe2db80178d621d02009c11d0f961c8c4778b4500261d8c2ea80bd023a1f2c391801315e900561a1833f030e0b0403340138d96004c00b801500661e7c02182010b0500ce08e87cb0f4e411c0098017002a00cc4728883202e0e1439488ef168a24ec8c5895712761b548c540338912005400b8013007e239c08e87cb0f4e411c49d918b0e4623bc5488b4511ee2b544788b5110aa00cc2f1876706fe08bc39c8371045a1c5c535836708a233aa2f1c11d0f9624ec8c58d3b0912005400b8013007e239c08e87cb0f4e411c49d918b0e4623bc54888f715aa2154019876104520dfc117822d19621c5c30a836f0f2202bc2d78ac2891304743e5872311de2d1447b8ad5091224ec8c587a7208e005c00a801310fe00cc1178413082a1b9c3e044899276462c00b8015002621fc01989330ece2c8437485df0f8100fe08e87cb0f4e411c49d918b0e4623bc5488b4511ee2b5400b8015002621fc42a803306fe08bc373803f0e2e0c6c1918327064a32c480b88850dd24e0483984890f221f0420a810706e1122601f811d0f961e9c823822f0e4623dc56a87170cb212249fc403f823a1f2c3d390471276462c39188f715aa23bc5a2822f0dce0dfc01f8a9111e2005c00a801310fe215401988570e72026430b86150826178c3e089750f211b9e5ec86e70a1a196a4bad1810f4e411c08e87cb0e46005c009801511de2a44117837f06de010c6378105186241ca2f1c09915262b6c3e0422d8e321c5465887610e7100fe38a811d0f961e9c823893b23161c8c4778b4511ee2b5400b8015002621fc42a803f23022b6c29e853b045a178c2b28dae845b24ec08e8013002a005c01f91810a7614f43e5918b0f4e411c39188ef168a2b6c47b8ad50e2a21fc42a876727f2123c6ff8659036608b201fc11d0f9624ec8c58015002e004c01f85d51a7525c635d8621204525b65a88f9310ad257633a861f0cd924ce08e8b490f951e9e08e87cb1276462c0098017002a1c8c4778b450f4e221420689328f4f312c08e87cb202e0dec3d3893b231604743e5872711de2d144abc7630baa176405e47a79276462c00a8013002e1e9a05ec0bd230124ce00b801500262f543b391810baa00fa444c8890cb504769fc8933230204743cf893b10ee462a499c0150026005c73a811d1265254e49d918a928f08bc1bb831b02163b6c68191669277002c6f4493383de37a2146c53b0519)) (q (ReplayFast.packedGroup 6 0xf341e382a5025a169c18b8199089132560058a3b0ece24545da812d1d81322635484d50d2a0ccc1e583c9080e391263ecfe902d21afc63e40679b361aec63a8fe902d21afc5308067147231f683385a709aa223e1998c0080cf263c0058a65141225542ea817718fa0dec39388f111de23e45e08b45152235bc5c58c890b5616b44e18955074205dc44782bd00cd223e504837b06363f2c1a180cd111d322618d86090c0e09fc2938eb3057a2b0c4dc4c7d8baa263c0058a6502ee0c6c1bd87d90e4e277c47888ef11f22f045a28a911ade0d045c580cd111e16ac304860704fe149c4dc4c759fd205a463a913d157d31d67f4816916ca0ccc35f86bb158231d4046800d033a35d263acac109a616a40c9817100e2130c046433386620cca5f3c4fb088e11140cc82cd00e12a2631388ed15112f2e8c891b8977345b427d87549613104c70887688a073ff467486090c0e20740eb85030fde218c23b49ad8c3e19d40479056911f077486f46eb808205b2248c0f30b8215720ddc0f5072a163402884911a8e05440dd86eb125e047c197848120de223c1ae492f90b22fca375c151072a16346a381bb0dd646ac08f44698ba213cc27d869f258210b2089c1131771109e00e84a111e9085e0e58258826f162c21340f983de1cec96e800b1aee156c2d580f914be299452c8a2d0d5614bc5db8dce81f31cec73c892f24ba07bc6bb855b20ce0ac42af80cd0b56259496e80f91376253452e8a5313e23c4c5138a0510ee0ddc117831b14822fa458a8dcf017e0f6c20a84130d6a048449387990bba1fd40eb8bd081f3497406681ef20ce16ac6bb92dd1796184c23489ad15aa081447582cf0596085c48b8be71f921d942ea8407010e483c1e388b301f202342ce8137078617b457f848513fe2c244f54bcb9796295a4d6c00b24ba35dc0f792dd08d22b54570891711b22f9c7e487650baa101c043920f07ce47b407c808d0c46192416688b3026e2bfc8fa8df3144111a692e81ef25ba4a344d6848518ea1aac2344c758baa1764828924e925f07bc39d8d770ab6419c2af8c7501de0fdc110925d26a60d645fc8649065a021c354808d0baa24bc9bc8485122a245c5708d8f0e12056c4d68f0a98eb07bc534804f25ba002c52f8a6514b228b46f988d915c236cc9724c559c8231544d64c6f89163c72341c68314bd317e2c383990e7531562ea848520a12aee38e8d1b157531466869166988f0e640034c418b1a0e740034b318b1604545984c3d8e3a30d61968c3496bb28ec6ee906b1bf52aee314862b011929ce25089888d0728b43418a588eff1dfc6f18e7f083a13ec56c42fd85fa091a331cd9f149500f6184803d1ed5160e36e82ba8aa700044e7430f93ae29245188a2314020c3c4f643a38636215c45e8cb113d9046657186210d76154c339811903de0e8c163877f0e5a10b435d8621116225c4808869e885b15ec2c081c91d1617ec28b869e874704642a9858300061dfc396842d180215ec2c0832f213d04662a986730d76161c7708c010efe046486b80bf12ca160c1d141198ce6188423f8703018e39d40ff81190d4a1a840498d1e8aa71aec571926514e630f42c3873b18020d2c0fb85530cc62aec5ae4c3d8c421aec321926524ae49cc2c1901894e7188435d864324ca11fc23e846324ae160c5394c3b83d21382420c6791c92210261ac32f232a2372252c4a508ce007474f899098631f7c0994c279d72284a610c7190e2a288c4f689d7193a2922609d3cd1475303612a8a128197032c046415382a6283a124c48504910a86150859098071e0c8b84beb8ef210840094bc988fe192245cc72317922fd20cfc6bb0c421eec45c819e91bb23743334bdd8c8a192c3118c450eb52f6e201806b0d761b8c3dd90a116c70cb45b14bd987223c924c0c37d1f2d088e30482230c0d15be3ab856f0ea9256e4ff8a010bb2002c50546c192b632fa163c6c1058d1bf61cd893680bf0e3c49f805f0c3e39a40278bb3043e05b45a984fd13022bec37e927323d23a0c380436786ce3fa2008c4a100212ece00e86251b452eae33c8cd4973f07bc5274b99865a0cbc0464b978056293246dcddd20b5067e46d875a80070fc435d8eed1636000c0cf83a2972b1b1c0b94b8981f60d6a5c3c77916e71ddc6db8b6f8a3e16ea5b5cd4f19c92da623088f496c70cac1978f6d08c60232572c679009e43a2179c447089a0bcc18b42c78c421aec58d8753033e01c416782c7171129ce31086a517ee23ac8758ae50dc51c6e33b8e488d831b043a98ae909ee25c22b2cf7908d607fc199c3330119007e00f871a890f242c6b789e1145a14bc1bc89e11b92342c4188a1d07a60c7419b89c7132625645858341205203342b0846f097212bc0958487091618342b2882322c6079c8e749c1943a270450e86210a822da43218645090211fc102821d042a01c404680ed0aba16ac2e48a6514e62bdc5b14b69943a0c7433e86a91f7a3fa453283d31cde241c4188a510b82157406680f306822d8e1bc89e096bb1884321864517ee23ac77785190d412d5e1cc8337169b18849ce8c011e720ccc23f808c9677439479c40e3826604d405780e296733fbc3368f0d248e357a594d2dd14a12c8e3398c971645255e4ab8a0a964f0cac1e44b19918a210c5624b178d421464352486f8dde) (ReplayFast.packedGroup 6 0xdc1129021066a36b40fe8d771e190cd61a6893d1356141a13bc00b01da1aec03386bf14ca298450d923f0482295c13b8efd03fa47ea13bc38106fe277c53689f48483299467a8b4883fb188409b84d50a5612849228167a1ce409a09bc62102532e6438f40ed80161aec033827701da04dc53092250d862822076c62104ee04a435f8067123a419c0058fe90ce61c7c20481fd066a059c0768f410aba474c44685fc826f1aec094806700163fa40bb86a9026e048424885890482092c1a8861d076249340bd87ef8e464ca4477461d94c6479c30e43b18e4e42d44778a0b265227fa1a8c9351346286450e89f9141a28441bd87230bb2243c13688f71a321b741ec8d8f0b660ec2120d20d04aa494c9368ebf12de28342ec890f0e4a22e436d86dd11de26e45a2891e826f002c0338fe902ee1aa409b9253241a09547558935134625bc4fc872504da23c447783d9170a2d143a08c9f213a44a42d98aaa826f1afc094906704ee19d409b81fd19f904de35f80670252247483382771fd218843f7808d02ce03b47a0855d0b2a486c86c8ffe82531aec03386a906a204dc0948a611432281c51b824113b904a631086a90d76002c033813704ee19cc094839c910339bc65189fc8aa716bc635439da44a0e7450e8a3b13c227dc505838301b61f6a1cec2552576154c9b289f91946036c4838259911620c42a88bed158504a635486bb00ce002c13b81370c421afc33984091fd205dc4a4811d02c6311c2c88fd70e3e17ac18c852b0b52168c57d808d0d2216ac0cc8205018e38a40e68225080e04a451c8a0913be3f2c1bc8b7682531d044838831025228ec4f08ac3141504a63a0890b1ade240442289091b1e241c685836b06e600dc09489cd139e274453a89d282530de4094908913f5090606d8b54826f04dc1a8800b00ce483409b82770d76019c35f86210ce60e742048259023a47dc90c902704821354883440989a61bbc4428fee873b002c5989253244a49b42ec825525764d945068dab1ea904de1a8827700161aec03386bf0d52188433a888108122554532898f14c2286c51c8137073a0c747eb873b23f629144a4871f0fde047491f93d7111a1d9c2d58edc911b3fa40b1897d0b461a4490d8f088fdf134c44644098d76048400580671fd205dc35492a3120e242c4458d6f11a2264c5318a1d120a28ec09b8a47145a3f342978d112552183c2ed85d70fde26e43f3815d08124672468c6a90d76019c951890b1ade24045a281211fd205dc4688a37141e25dc09b8a2f1bba24847c885d90cd63efa468c6a90d76019c951890b1ade240442289091b1e04847f4817711a2262c50c8a2914eb16bc2978d110c1e177c2ee89b90dba103c38782d915d923462d786a90d76019c951890b1ade241c44581210c4204dc5c6871f06322344510914f180e2c1466c48d1921635bc4808b4500ce3fa40bb852f1a22301c30785df0bba25ec5088f91137122065048a0713fa04dc65185af12b62a544fd43518d761aa41a88a0914ea27f21a8c00b0d7609dc0338351244a1b0e50d8a65247e0dec39388ef168a2a443b28eb9079f1b2c11291a686a31aec354806718524a8a13bc00b0d76019c7f486bd0d5209dc63e81770d520d4436183cf1416282444089f8879f1c8c47c87e311de2d1447b8d8f11e22e149518a65131e286c51c8cf51f22248438489df063a0e1c01187d9079e3aca361c9d914060e1c36143518d5232645198a571c120d444684c998d5232646548a1d120a282c1e988d09953326439087870d524a742038ca906ea0e5c1a692ba99531aa40ee88ff088e0c141e68e2299331c843c386a914ca33d4912872311ee23bc6c78b450e161d941828397080e23fa63ec00b18fa299452b8c990922162464a4c998e42002c532923f24f531f60058c7d143a28544fc86d51932273c9e08c6920b62efc47885ff1ab9326600584910b12322263ec00b22f2282c501888192d624c44cf84878e4634ec47888ef0bba2e145a28f910a0d09de00586bb00ce3fa42438277001612442c685891452298c52a88771485121e243888098eb48fc975488180161aec033827783de28dc5308a631432295450386d50b5e09da243c00b0d76019c35f86a920ce31d4440800b090e285452b8a5906a247e42068dfc890f002c63e8a1d14ca291c5058e6f090e241a63ec00b192a31f46444c958daa47ec64a4c9794ca47ec52b8cf5192b29145158f1f1d8d322650e8a0d10ee284263ec6d514fe244c48b8b851b1e39bc65789fa98eb29845318a1914aa281c36a8c4f1cdd2ea67408f9e9383059c04645538aa6273248ec4d508fe21fa30eca61140e298c30e8a188acb283c4fe8a3b1826159230ec40d0acb0f4c6fe40c59382282a033c06718fa3422033cc750baa1aa40338c7d018a247451b40c598fa019c00586bb0f0e366c63a85d50d7e3fa435e86a90c42322430e80c51bfa241446840c58016175435480c5249a1d9c8b48912818b05a41e686a9192a072c062864f00262ea42b24c95879a1aa41e38695018a169a30ecfe90d76002c3c3806702d21aa4203861d079a0f1c34a85a70b5634f41ba8be68c3b019c354861c991305a400586a913fa28ec6448c95080e325c3a1890712022ed45a287630d961a9c152840718d2274c87d812d03ba0c5c2244c9782d2))) (q (q (ReplayFast.packedGroup 6 0x1bb4544426b82d609aa0b8cad9229103be6b28332811b03bc046416582ca02320afc15f011905ae0b5808c81cb039404640e981d20232073c0e7011903f60b8808c8193032404640c381860232063c0c701190306060808c815b02b4046401b803603f20bac01b02e9046e00d811a803300640ba440993da288c7b589d6822f353c65740658d760404527402982023fa40bb86bb0d5201940a283ab07ea12f41cc87cb1d7a11e43a08901168a045c014812d0ac9045e2328a4680533af44858d6f120e225c44584bd0a0233a42b5856d08123fe440e81171bda069c01481d70fee218223ccebd097a25544c78a0914722914469875c88133af425e8501024211e43a08901168a102451d8d59146511e63188ab70eb9102675e89071ff2222c631915a87eb040435d8a4f0d7604041d586a9017a12f43a089091b1e052e0a58a508757051433c8c5f020205141cc87cb06cf2944524832f944621dc51e40c596ae03120feca010002284a0a5c14b1491047e080811f14a106360808a50829b27b47278a48828b051408f810100ca29445008a490daa1d9448a8d0b13da0c6c78a414b9f46288a0a2c11f0d76040403286bf1fd21af43548621080e05140a5814d0b9612f460690fb1c7e07f479c910724e6006c23080fd14a20634197844303421cc4439858118023af452783c11a861a9a0c6c533097a1aa40e7818d03b2455c1528693023a14842ea8ff90e82295c7978a2a865f1afc35e862121f638fc2248f39062e25e417792730d4d05360a58145080e047c03281010d7e3fa435e86bb0c4218ec60690fb0d5212f40fe88b3031a07641e2915706660a9434a811d0bda12740a641fd897a0c5c4bc82ef012e024c1e186a70bf614c46c8814d9d7a255c52782771a81052e203811f00ca040435f8fe90d7a07740a58c0d073643ec22182f3062e0bbc39683c70df647320a5c39b1fd207740288145080e1aec080811f00ca1afc35e8621175a172c25e8ebd0a02053487d814b0886398418b82ef22ad05366099253244a448c8554145823e1aec08080651fd205dc354814524a64d1c4b489091202363c5a290ab036e1d844f6840d207e24d44b78f82828b1af4203811f02021aec354862121f638fc5278a51144605142d58a4910ee28f473185871fc239d20a2c52f0e82373c4858761212504fe6788afa823f053408f86bb0202051425e875f0d7e1aa431087831dd237640cb80bd062e0e6c2ea813f0f3a0f345278a3d024a39cc3a3414d817a1afc35e814c823f02f40a286bf1fd21af4310811f029b1e0c77483170299047e2c887831dd207741cd8197062e0bcc225819b08420a84009811f003226c20cbc7831dd21dd43bc86f30842047209fcee91ef6004c5b7813e829b1e0c84c8c0321f63dec5b741499c3e32b20a2c78300ca04047f486bb0d5207f402881450ef21ddc2ea86cb0de61a4c3488b6f095617dc0e281bf1332293c0a48a3d029a0ccc1e5414d829a28944fd89d1141a279c1e98377045e212c3a1414d9492123c42e87bc829303cc2c6814c828b3fa40fe86bf0c421074774842100261bcc3ba813f8a2e0eac38f4125983a15b4630878a80cb3004195812502021afc7f4862100ca0e4c6d9821f15ca39e45d586791082052409f814506c22bf4323819124e60eac37a86f307ea37a2032cc01065a0cbc04681250d7e3fa403280f708fe15840068199071e1e0c179406598020cbc0928409072a0144032893e829706848ea814a80cb11e41ca8fe901e20d9c0cb91cd02961cb40324479872a3fa4078858b175a05540cb83668813049405e859125c50ec66c28991011904963108e590d7604047f486bd0d52049407b8499071e45049638361092619042b089650b56161c75e83b1182242aa0fec5871e8e18ec4b241258d76040452786bd22820e3c29583190d7604043548621024a19e431e8361019a11e2092d141071e1cec25e8741120e29440fe88410b1610240668361040a275c4f68a49045e342c407837d04ba04941b7452b8d76040435f86bd0d52188486a838f2282450c1ad80cd076211e65288409897a1d044838ae1111628c42a5871513da292436a8cb08763299450d8a5713ea277c91f832319ea260213bc6d5149107f625e8ebd0a0207f48559123182507f691a84bd1821040635f800b00ce03b413b81fd076204020fec27701da019c00586bf1fd218840fe86730762361420484c5071e2dec85e808d09aa14ac23c859100a226342fe81bf033a052a19ac407088d09de19a8277001603b435d80670d7e1aa431083b11b0a5064046852b0baa18743918a5514c628dc51485af1e5d187647888ef170a2d143a090ab12090ec6310891d02510cd613b800b01da019c7f486bf0d7a1aa40fe833514c628648f38e9112262e146518a37123a36b407b86411b790cd6354833518a60d4600580ed00ce1afc7f486bb0b56241448e8dad01ee45843208b010ab90cd607680670d7e3fa43548621066a0d441a68a0f123a36b40fe8d77255e10248f843518b260e0453689ce866b0cd41c0837f01da1c8c20688f111de2e145a28a911f223a4459083510762141c01b80391acd0ec64cb8a6d13350d464948a6d12590cd635480670e4e23c45c287410b5623bc5488b4501da1afc7f486210646103477e8a7f1e2e2c841b585d51c22) (ReplayFast.packedGroup 6 0x1b3c5254a17a15a179a4c6c5ab178d25f6339897c829305246b4497da4ba2604005897c93032edc52c497d949225de3668a4a92d32244319c6330abd255e67a8a56884f19cc213439d87a6238a0e3c00b1252162c0f7861f0ce6071c96e8d791a1200b421389571292306c4af85750d921d042d284db120e24044858157251237245a288451ade12141ce8bb32642460c16b8e8f081a327c7038ed51e8a0f541eb892692af07bc33984270c3e071c96e8d791e3125263398ef69253161c2c588810b5e24a2440c73d1ede255c684802d120a103402789491ede3424016934b0d563d14607888092933dbc68481ef0cee16ac31389490e3e108c2d193d7019207dc11e909692af07bc33b805e92533dbc684802d03de095448e934b0d562d7248ec6270e3e2bc461a48b7916e11ac2d185a70a2e004a45bc16f15991f761ec87dd20a922d62c38673017d00860108d68911b15641108b9d0abe0d6c23f8b988ab30d742ac83608163038400280b09107042c24291091acd156638e88b71731100e20184019bf210042ac440391062e4c07b84030ac2190423f87f6910722344418ba11123189445a488d8ac2220e2408e128ab317246fc8b93044215641af884b8e3a2f245cc45599bf208842e48b930ab2192499288b4906f3424016465f8cbe128409448358c4e4bc2407c2c9078d05d60ba83328fcb123c6478fb4858f000c163475d88c23ce237ec9d701b628c237ac6f51ac11a2e40c88268d0b16d463945f18e4623bc5a28c9e8bcf17c457544238bd6179c009440b9a5e343460a427184aa00b2127c3250d15044e2c0857b022a044c54b41f383e6070400c41f3a6ea07040ba41d58cea00aa09fc9f9005a2864682933082630dec18d809882130c6c1bd83db156231ca069c03311061de2063cdab115500b62118673005a07545bc402d818e283c20589cf027e2844965920901a6108c32689a312de27e468280db06f231b44438891152230243f2883722ce40e45f8813102122b0c0f187c1049e00b20eac40b027e4b2c50880c7141e108c3c28783143628743608e51142e22543138daa827f108c506852f027e286c4db8ae3084e07ca09fc423018e075409f805f142504fe211861f0d0a19b411286670d9607541cc87cb143a102c506852f139e031c50780d313f2341406d8379162a2fa420383cd027e08141388ac3088620d40e78d708d0b108c0ea840b0e7a187c4e780c7141e128457d8205043e27e456188311426241c40792a283ab108c2058a0d0a5e031c50789cf01a624d44d189e5084e011c0f98337176623d424284b710da307c5c288af01561d143a0860f03aa421a0f9c4230c3e031c57d82050816273c50689e5008e283c4fc9107158607cc419866d183e3e52252c6851155102e20586fd1435102e0638a0f01a6108c30f839b141a24fc5d6852f143a28446d588ab180d031e42584a50816108c50d8673018e0e6444640c794361d74506852f094a273c4f280470846187c339840b01a624742c38427162615e424284b710da307c5c288af0e82344435485d50c8a1c7c57f81f7018d223600390a50b0e287448e8a0c894b1294211440b8846102c42ecc410375102e1c78423141a14bc4e780d310ba279433b90e30b0e28442058a1d180e176445688a9112e2d147569379197612143138c9290bb273c205824b0846283429780d3143a19cc30f8b81217a23745088485180e176464846898b1a454a069c40b143a1a2406985b310b91a262da885c81a721744468a0f0846034c252c58d04630e6c5bd40d3939e22345078a13094a27942d58423126a268c4b78a0d008e0df44948a1125964bf41188a170d96189c38f83190d121584066930100d2135426980d28d13223450784230c4e1c7c23f8b990ce61a22494c37d008e14bc2d58de721ae03342378f6b10d621d460f8b450fca1e944578135026218045c587630ece1b6c1b48f1d0616097a252c88d141e284c21186770732310402784fd126e286c5068c5f1422273c49a89a312de4b2c48e804104621b2c3678a170c4e2bcc2528666846314bc2ec8cbb122a244c48b89191a16225c5c28d8f1ade01f42b8856d09161c6429e89290f6a3c743c8841304620dca494c6b71aa21d0a48ed2cb142217644e78935134625bc4fc8d0506f21a2465d8915122624646858897170a35bc81c85710e9a31ba344c75f08461b2c3678a170c4e199c3348485044a1a22446c54110964d92211c88d084523465628717196122ce1028ac2911b2854446858708163222446c8b3071e28549718c89111a2e02459ca1511a227944fc840b1166273c1bb822f141a32242978587017e11bc38188d39ed6040c9d4886a91a30e6433c8b811422102c2b18c89142922d6311808c9167108c1cd8a1522fa16346448bad111b284c07c8087034a0fd43108599110b2fdc81e485d9436212e96e8a128ca31c5c328836e908316fc905480f8d5207bc96e8a1b0d56187c3398a17199e40f23fbcb9906bd1ef62ef8c668f170c8406a83428ebb102c50e47479fd22a8a37dce6f0deb3fdc57646c389f21b22348c08d0ac118c602090568c3b07248c445fd9fc203a22e5cc9514c9148e2a085228ad71c5c54941258ac60492059c025016515962ec8ca48a57002c45a44a980164efa249c00b271911e60e284a888cb)) (q (ReplayFast.packedGroup 6 0x3c1476e40c593ee031408f868314160e3c4f08a2d0a32187c3398b7b0aea164424c87468d0715d431089f7023e27841c18337145a011c06286830d521a4443a87a50a3219cc59c8645044a4472348c11f13c228b40628a4713ee14bc70186911ed51a0e4fb8a2d023e27840628a470d062c7c2978a511c063dac08086918e0a2962341c621066e28b446f8a51195e04043658ec52079146628c8a588bb714ac72f9066823f176c0dd8575141627dc1bb80c524a60e6c516831b0b1a291c5bd8a59023e08bc2478621111e11fc2af8649019a081447583430d42389c41945db818a10ce51d8a47145a15d45948a65120a188435186731b5622ac6888ebd1a1204042ed423188de1eea08cc0f51119031606281191df6299208cc0c50b1608c402880c5023228ec49792530e7a28ec2c58af70aea0eac310888f08fe3f844b2849308d104662a0857514a234240f7891d24a5031659480c502320c6c51d89e101b627dc1be890514ca10cc25ac4b5005910ce0628432896b0f4c5f441199416031452881ef123a15d2062c58713c228b44fb837d0d0612140628a59045e04642af80bf112227dc02385750a5e047c25b864910ea081440a4119818a1a0c08c876d1bcd03162c38b7b0aea0e3c06241198d0612144fb90ef0b5611fc2378587145a27840238575111e046425a802d14ca21b45c28d6114160e3c44646838b0e28b44f089f720a216042ea81c91f5e379c2af85ab08de14bc4068f6a8bb73f044a440c5941619cc0628b7a8a33291c28c87150e32327228cca470216123c1178c8f20da227438b8843105d135e35086a50a32135a020ca5f14ca1aac02089091b1e06e46578a2c8aeb06e452f80411212363c5168b2914ca077e3558cae80bb0e4c73c40418bb628ec59481df13c201740208a2d13ee14bc02381b914be29943558caf11b2372425b8485097211bc5708a3b0aea19cc3414575837228b452f8a650d5632bc46c8ae10aea1a0e6f08a588aeb187c6bc8c431292257c4cc82190aea1a42020ca5f14ca1aac33c8c5f148e0104341405d8bb628ec59481df145a278452f8a650d56271c4ac81b9141649dc3a68e190e8216ac52885b300ba218438389f70cf2317c52386830c3e35e4872871f12661582383c52f008e32bc9b98e1a83bf0e6c2ed8a3b0b1a2dec07c8a50837b1e141c783fb088a11340de8e5303bd176e2ed8a508e0b11bc4a445db94be442c2ed4665812e024c2dd88c08bb7002c96e8a6486931ff47fe41498d5605220dcc7db0e0a06e44be86cb0692199465e8a5f132628ec4fb8a470da61b44516852f1652187c784890514ca36ac2428d6910da22ac48384b71a22183c44580470bb643444dc46658cca1c144be8399126e1f6c1a481b90f3a187c3e58b7b14be264c51689051476291c5328fc30b221b4c368852f1ad236ac0908907112a22ac44582530c1e4e444dc46658e0a25f41cc89370fb60d240dc879d094a297c4828a3b0cca29921a4c705037225f457a8349214a0e644f089370e0e282c020c0410ef7187c82b47078372299492f87db148e1c144be86cb14a23c248d38d79090a08940858e7706360de41b785d527ee20ea1a4c97d0e0a2bd43ed81b90d96187c7848669090a08944538375071e24fc0058af513ae002c1c7837514461e0c3658c03005a3c2457a800b13da14bc00586cb0c3e19a41128485008e12dc436886b10ea2e1454887a504ba097c10287071886491c28d83490ef6101c4b092ea927f28b44f089f7148e3f0c29780470216459c68084b6914f25f438286cb15ea3c2424281b9126e24fc6bc8a6514be264c4ac89c7145a27844fb925f0da61b442978047096e21b460f8dc9170a22bc46c88fb1e3a29442ea8e70905f3c6c52347db92fa3cb4365897d0e0a1f6c78484850c3e29cc0dc882f1e8e2e043c1838f073228b44f089f70a5e011c25b886d170a49dc41bc3330e3d20be365897d0e0a1f6c30f86690ac606e4417893f14be264c4e38a2d14ca241436986d10a5e35a44858d6f1a22183c0d588a6905f0e3c41747db8c3e19a43c28937136e3d1c4174705837226040058a49037226040058976894b0e3c49f41c795761c7a0dcc97d0372071c57a906a838f1b3c0e381b924ba162c11841c7948215043678a8914ba49744be8db1199214bc2528c0683731d7c3678a8914ba1b6c36e81c71f8606e445688ab115237245c28b451c321d3438287410b66327c4934705a4ba1b2c354870512923c242378485095e36c20dcc6cf151229743af81c71f862a6436d86dd037241ac66480db0f7a0c6c1bc8be90fb60f6c1ec86b5124d1f6e3ed8837149506e63af81c7153206e43af8fc30d9e27c41c18a8914ba26ec4a689870db61b7492e86cb1e12187c2428d991b623c4c1128047096e21b443a8b850f4a38643a6825f1e3a1c1c2ef87410b66249a0dcc75f038e3f0c54c86cf151229744dd894d130e1b6c36e925d12fa1b2c62f8a411b62176478e874d120e3c2444b81b8838f1b3c92e897d0d96071c4f88b531e12087c30f84610c622bea0e3c24b12fa1d7c54c838f0e761b3c5448a5d137625344c386db0dba36c40238a93183e372446c8a95115e3c742ec8a4b14822e040e34a9586161adc65641c78d9e2a2452e81c70b212a4e3678f131b62497436584b7090a3c22544d2dd14eb) (q (ReplayFast.packedGroup 6 0x26ac31889bf17822e141e98e6f0e8a34dc35485ab137618844068b0b040a40f44d9480d86f2265c2c6855c8ffb14144d58631137e2f041e9831d06820dd41bb83791336265c2c68e788c632f041e9831d0c62033454746318a0a26ac5c283d30e8a16ac2b0846f06f618c4393464b819a0d14102903d0c9618848db463191ee307c7f24505970a016a167c00b12fd04ae8338c8520be21cc57f408b81fa0f2202fc00b00be29640d6812b14ca16fc55985c5059e4c943fe808b03de088410e871d0c46298c50589f706361ce4929840701fa417a0d6c00b00562034062412b801604ac3108575001616ac282812b0c4206b452f408988de02220d6cc7114c504ae005805f025606b40f7857520ce040410e903c835b002c39e80ea8257002c39e80c501d5022e55982cf12bd017e30f800b011606b409580c50cf218c402f8432835b0b3c0d6412b801603aa045c00b0256022c2df906701d6031433c8399009e1102045c00b14160c6c09589e10c3e14142d58a3b01b6205455985c5059e2e4c1fe92dd264a257c04581d50952494a40ac00b14ca03ac68484b48257002c5058815018a27dc090831b0c3e14142d589591326228494a88f111ee23bc47c8bc11b1e2a446b780eb24a616fc55985c5059e2e4c1fe932514760ac481e84a9145a081452f8d110a5e0d0c25f860f01ba09fc4dc812b0da23e7240ac00b102a16fc62080ea902b002c33a861f19fe03ac33a800b1c9210ca282c00b0a0a1e8e50587a3249a0de453189e10cf2392457b85410865203633c802a8ffb0b3c5c9864a8f4703144fb838514c514161ba800b0a0a1e8c10f80c513ee0dfc53147a3a3760d84006903c8a0b002c2828a63018a01742aa81ef0c3e05b426285748a0b002c390850504422acc0754505833a0dd42d5800b0a0a0d6438e903d02022e4c97a8a5e8a0b1c84006903d0c3e00ac32584f722810b3e16785bf15790b3e6bb8ab30d8e0a5c005903d19fe2e5416782c5018a27dc5058a63070a494c39384a911e2297c5a8831b0f4614141e4880d078d1e8e19b800b14c616fc6bb8abd19fe27dc1c29253001616fc51d85ab08de154406d89e1019a15243ce8d7715661b1c14b87fd0e3a188c3d1480d880e0ccc39c84611f4a29623fec00b0b7e11bc51d8a630b5615246bb8cff13ee154406d80dd0e32264c516872711f235bc4778a9111ee363c2978d190c1e12fc88a827f1371141607e847f00163424531903d02d211f40388221141608744fb838514761ca44788bc116a2297c4ac88a1059e11bc10283a124be1ab4532875b0b56152438c80148673481c7b085a683db0ce49dc40d182de2b22045c505019a28ec06d8a0b01d60fec8e389f701a2298c1c0872711e22d44090861f0e7a022c3fe854908de06b43ad8b9314c60e0439388ef18122a44478812114be271c4ac89930b4605a44398a1d171e0c8c5238253138a20bc42b828d0bae08ac0f68a7a8ffb187c3ce8cfd171e39645cc8f7f08ce165c2bd450594c60e0439388ef152223c45a881210c3e03ac51d873d19a64ee45238a5101161c7c5c7810310e614c41b78505012a024c11287010ce11fd6113836e8f9704141b747a381fa4f2c065427388324cbc26692be82872e141da412b8f3206ac3d140eb94c628b439188f7183e14bc3c3814314ca497c075846f097223e46b788f116a21adc35a86a9138e2564139873f1a32183c2ea81ab03061e643fa81d7008e04ac4fb8551147611fc2408a510edb1884348903c84e7050c532925f14c61c8c4788b850c421aa4528903d04e624143a24273840a29940a1925f14c628b43918a510f0e03ac6bb88f7183e14bc23784b90c421aa423f8273040a011c4fb90570ed909ce53189e104e61db66e28a0a84e718841c68b990e8e0fe483740eb94c628b439188f7183e14bc3108a650d6e1ad435489c712b203ac2d5873f14a224142d785b50f6a190c324856110be07541028e1b13ee011c6e289e101ea282a075ca63145a1c8c47c8d6f11ee307c40888f1170a14bc3108a65138e256468c860f039e06ac3a283cd03061ed43cc885f0fea075c1398a3b138e25644c986430c92081407589f7008e3aa425b850d007909ce4ac85411c36190c324804713ee03ae13980ea828729945318c53028628b21a8c4b30b76168216fc723028f2cf43894143920a1db42d58a510ab6158453285b30b6a16bc3c38a63138e2564297872311e223dc5c28d8f183e32b465782df0d961ff41a8806f0e860f3415c8aa70f6a092c42f8e1b008e27840a3814305e50d465318a650b56156c39188f71b1e32b429785610b6616d42d7880d06a22b7c3e5480d860a298c39188f7183e23c45c28a65138e25643ed81d50e8627dc1e682b90f6a217c70d804713c2051c0a1844c8fb7190c4af86c88edb1e1c531846f0eda29444828d7708fe1204516852f0e4623dc6c78c1f195e12bc3ed87fd8c3e18844c047db890a1b2c3e5866713011f2e532872311ee363c656830511f235bc4788b850b560d4481e86a1125607d416282f900e237bc4e085a30baa2fd40e789748edb29946298a628e0f1884080903c8e0b03dc5c941358306061c09a46a3803a18bc26b4691842a087403889c11e811a0e20692ec8a33341498244998002280208fc9191ade245444b888b19d22e6c832881d1f9a) (ReplayFast.packedGroup 6 0x6347d882051886191423786a91fca4dcc3864149842e0ddc4cf837f137e0dd4068805500ee015c03a805300e6249c12589a7037626ac89580a10f0a270c2d78148842f0df44cb418d91c23e7a068c0a1013a063415f89c301a20e144df837f0e4a23dc6c78811183e085c12f82250cde121404e80a3201904a639188f91ade3b8c98585d50b5626cc8108128870b0284051838f094a1cec0fb88ad115e37246c787130d5225242378fe483ef271c771930b0bb224a44d741478ebe228208ec1470e490346068818d0c4e191408089b281a3267c12588eb01a2081415f89c3031a189c05080a3070a26fc79c89491e6e07dc35486691fde1b2c378811d0e1e235c5c280290e86268c1e68a8481a3190415f89c30c4e092c4d9800b01a22a7c41b800113450afe0c692650f4e08143c289bf057e267c1c2c38506a31c9459b8fb0857f21ec4d94283a4ca2e5435d864317ee13c49398df91c2509ce4df92dd1365085e3658f9e835f189c25086710af618742c0418d8ce6269c0c689bf0c4e028404e80a30e5223dc6c78811183e3ec425c820508de383c324418d8ce60dfc4df41898eba3e920b9cf75061903ae310817281a31cf4062c07901d502c6062862d0c5e03f406880b11eee419c87d84a881a318b431780fd0e3a1a7426690fb0791031606282730312133426990fb01a2004a0c4c99d0bb50316199833109aa176a05dd06706a102c64ce852a80f3031403c8c47016215d403c80c50cf20eac31086450c86085410e847f090201c4567855d00be2942058c07908aa031203cc0bb016201e42ba8627018a19dc2c3818d1292191423f82631e1902ee0588079018a0e6433b893714ca163402789e10a8230e41428283040a089408580bb14160c6c1bc836f10762f040138343143a2944066805f21ca158205dc21f018902c603c858d009e03140588db3141501e603c858b086501e6594804f018a0e64532867900f2282c2ba90e9098a1dea058ca5913c225644e38541187228b4058882d10d6123c4f0837906360cdc2ba80bb0a5e44cc2578a6508de0d041e683d3143a294402f856100f6169c0bfc8b709aa0cca05dc0cd0a5e12bc2378a5100be1582058c48f02160de45488c0922ce323c81b92cd20c2243203cc43306361cf44828a3b0cf239244f080db06f220545284027816a0cdc013824b04a9009e01380b1170a0f4c3a2874d1a6e211c05d402787420cdc39e8b85005202d473786a907a61d14013854109da1d3469b8505108e2f0418e8951149a466c906862103aa19141028cd1068a06243cc87b90fa6207c4174027970a1414014817f12a202d451b8311102e1f9c1da8a6307a61d14737884717820c744e48027068a151406a81af10ae01e41d4417f970a02d43a683d31a6e1d1442380b1075a28ec4e480bb804e05fc986821703ca3eac40d4027804e2e1473783d30e8a13b43a68d370a0a211c18e87990f7201043f68805103e215c105821701760afa1d6c0b1004e2e1473783d30e8a13b43a68d370a0a211c5e0831d076a0c443dc87e7102e201410b81af06820e141058005057f079499f41af970a0ed41e987451cde211c18e854501aa215c0ae81af057d02c65c283d3016a1d1473784ed0e9a34dc282884717820c7419b8cd1068a0e1c01281890f321ee43f687d3103e02c42a280d510ae0afc9268079881e104403c83ac857f2bb4911863100f1085e1e9831d07524c3417182b281c3262c4a88a7a816b2e1473786ab042d00260668541201e02d4237855d01c2288c0908c690b2a23dc2b18c1f0ff200244a1820a842f2e140058e1900520f4c3a28a4d0e7a12f4525821706f618844a28b8507a61d1473784ed0d5214144238bc1063a2c2c1a08849057e02d4240847f18f2135c3f38546842f002c5c283d30e8a292c3108e19128a00a4526873d097a150473784ed0a0a211c5e0831d10ae0dec585834110921f74020846f0f721ed4511881f0fa21c9429792750161016e2978e1a80830afc8c390008053016c5e0873d1042085c005886d0082002c0f7858d13c20f4c0148621207a0814406486d842e002c02d88211f12031433c8bc1170a1cf419b83a10c3e24142c689e106f22c2c10292770202191210bcb851ac225144bf83d300b62084528850517821cf418e84bd0b6a16cc2c3858d144628f44eb837920521e0c71e89ed1fc6251c1468a49149619cc30f8b59032e4a2c10b44ad88920c5c4bc8097012612b2410cbc107a60c7402d876d018a37641ba8341019a002c5c2873d0e8a16ac2ae84bc8edb0e6473c464b86f22084748405b90da2e141e9875f0e8a16ac73786a900b62f0418e83a1000219e462f83670c961584240847f10ea18843b686451d123a1ca08487580b62e141e9875f0e8a16ac1d080010cf2317c1b3831d178239bc354864b0ac2211c7038157238521b602d83d31782187c5c28e6f0d5219cc322820519a20c741a280250e8a16d427685410a0a211c69b874d1de61e6440b87d3105f0de4058480d86f2334202dcb8500b6203240ec949182e40f2406c7fd0ebe2e141e987450b5639bc3548e190b6624f40f7850517820c7419b83a10ce6187c322820519a20d1473e874d15be4aec3cc82150fa602b41bc80e08ffb2e143fe439d873a275a3fec73d097a3582318c07f02b914163fe80cd0a0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f762e38df916be1b1c3aa45198a3200b23e9cb0715222342137c4ed05dd038621982ee803f3084247801f128e09bc30989da803f123c4e589f10216184c00f4007800e0382020c0070081047e0038ecc8043008408f44878042001c243403d800e008401e42238042088a283c021000e141a34cc021000e1a62059c021000e02ca11cc021000e08e200ac00700291f3e00380210fd51f06010800711491ee601080071f650c4600383108f6f008444f47b5800e2a9a194c02106510ba6010800705d10f7600383dc8f67001c0108c9a8f4f001c01091c88f43008400391a28f3700840038f008f33001c01090528f23001c843478d800e42023c4c007004242323b9c021135115ae010856a8ebb001c4d2472f800e3bca389c007209d1a7601080071e3919be0108fba8cb300847ad4631800e3da230ec021000e3e6a2edc021000e26f22bac021000e2f122a3c021137115160108eb28a5700840038ed08a2300843c6450580421e42276c021154112a6010800714ed115601080070f8110ce003802117c1104601080070f350eb601080070f6d0216010800701090eae00387988753001c3dc4385800e1ed21b2c00715510bbe0038c78859f008476e42c380421e22139c021000e36e20fcc00700421eca0fbc00715a507ce4ce84f30d4506360e28b6e83130c8c50c415f8b5634620a4d32b14b104a64378a70823b308c068ca7f142502e65878a12813b2e6404e40b783b604540a740a383e61602050c0070042211c1918a7f1d22103478b90bb013214447688085017202dc40f88571c0e0ebc15a8fce808707e431180e6806f0fec17980370085027e1fd838d0f0215bc3aa81dd006d0276073835a80ef0bbc16140758e3217645ea83650ad901ce0c08502807700747b64039874e0ebc0be8b10806f113416682f2806b0764567815f0341008601080a113150086010897b059e264c01b803b0bb23e82010c97f006a00844c186730c3e00e41c98c350e3d00e601089830ce6187c96e898f006a0dd44b58855107600a4016871f1a120ccc1988077031100d601089830ce600e401b8b8112fe002c684899312de359c791883e804301cc4bd80750042193401c803b013a1844309898707ea00d432d86cb013e1b544c9409f8eee1dd491985e6813b1dcc01ac8c510861e9403a8021007200d401b809d12d62eac4b3809f04ba08141b783231c7200b204fc02100e625ec03a8bf312c62eac1be8966813b23144218075004221541ba83771c5e259a03ac98b00ea0272010c02111ee2b5404f809c81431e843e7409f807200ec818402180421c8c4c540218042027616789928043027c04e807312f6193401c803b0ebe1e144c78255005a1b5432d8ad5122e1d8c2ea897f03de161c2bd8c8b116216ac2e09067004233bc4c3409f80e625ec326897f03de161c04f81a50e5e35dc83383ed01f1027e039897b071e2e0204ec07312f6193403b81ef12fd01de2c3876c80eb00e401d86d51516196a039c03900761f3c4358b071812196438a8f4880af0a9c14f816b02c2132c0384055805a29fc48a89131a1600a463a40538c8e118457d4007914202744e180d1133604744df83990ebe04744df807300ea015403b805300ae001c4da80d11336028436a8e79134e07dc45d902a813b0474139400791421d7c068899b023a26fc33b8129138605244d78007133e2d3c0fb818d014622a45a28ce5137610343138e591345001e0a489af0252270c450875f01a2266c08e89bf013a027c1cc83851882001c4cb81f702160de461888ac870b05244d781291386228408e89bf136634244d183518052244c60a4149914204a44e1875f01a2266c08e89bf0cee0e645c089ab029207dc2c588ad1156265c4188b8519461aa430f877b0c8a22cc4cf4149823a26fc0688c47133504a6068899b023a26fc33b8129126d028e04f80a3031a385c5ea412981a2266c08e8399137d04760a48129023a0d441c289bb0c421c9447b8d8f1f3e1b2c78786a0870b01cc03a805500ee014c02b8351136a052411280a101461b3441e8aa486a304a4068899b0c3e047439288f7183e19d47af8fe4823b1aa409480a10146047215fc6cd20b5097e2008561090211fc80a87f68293269c094809d01461c9c47b8c1f1f2a03444cd807700ea01cc02b805300aa25744da88a10252052210bc16500e106ee0138b60831b1764450412981a2266c04f80a30252270c0dd8781138e0dec1c0899f132e0fec5d486cf137629b43ad85ab183104a60c680a100ee01d4039805700a6028c02a82170e3a0b7c09486ab124d085e068899b043e0dd41ac91410e4203444cd80a101460b7c4d986ab03aa399c4dd41bb83760fec0c641bb8142028c3aa86a905bd06361bd899e828f1aac67640d181a226fc1bf814682931b5482c8f9e828f03444df8b1d029103460a389af00e601d402a807700a6015c06889b5134e21dc4504147831a3724039807500aa01dc029805701a226d404e80a3028e271c36a8f9f11aa2d144d38763096e17544d9848520a207ba0c6c07300ea015403b805300ae03444da80a10146236438886d511410526039807500aa01dc029805701a22f5c4da40d181a226fc0a48cfd0e3a0284051872506a223dc1028d8f183e1c4c7d68fe481a3052467e871d01a2028405181b90ce6) (ReplayFast.packedGroup 6 0x223c054858b085a2eb2054c467015102f600f80bd018e046c0a6c38f0f0a19e410f8e49009e0a14874831516a61dec26286c28237007c3c180790236177c2ee803f1462288c297802d0f0a12f4527894513da051428384330952241c4848901121621e44458d8f108a35bc307814d152a0bbc1eb81791c0d05366c7852f0d6a11cc23a84ef1e9e13020a2d01d1a9e3e4208dc03f003e288c0168785097a1e0c03c8d111df222a2063c01f0f063af451e8785007e12f45188a4f14460d9c688861f0ce6031a05ec02d003e1e1401f8a4f0f0601e450087fd122602f460a8a3c817b02f4500802d0236007c3c18c0c8237007c3c28a4f007e12f46b08907106228c4724839c817b007c3c180790cf207f201fc01f0f0a1e0c03c803f0cf219cc3968367023600bc01680bd093100be31086731cb2223c7f0847f08d2067401788b48237007c3c28783149e00fc33983671492288c03c8a4b1166077a05ec01f0f0600fc339839513ae01e433c802d13da0df40a6403f803e1e0c03c8af5007e1cc42c38a3d06ce187c05e8393217a3964016877111ea10342428564817b007c3c1803f0b0e0d9c30f8079147a1cc457a804f13ae280405e84fd028a00b408d8771149610fc1bc8cbf044a31420a2c01f0f0601e43c28351149d046e00f8783007e161c1b380bd0e622bd402784fd1402187c2fa8a3d13ae01e4600888f0632046c23f83790c863fa44d088e1090a127c89d8013080e05840ec81cc817b007c3c28783149e00fc2c38079147a288c0fe92fd169a292a01fc01f0f0a1e0c5118af513ae14bc52780790eda1cec4f6838f03fa2d3452581b903be4bf435588d9147a26346e7401f9c7a27b401f8a2302e2292410081e10c42051405e8a3d091e007c1178a0102a2451c34f85170b7505462ea80510d961bcc44485f7184205442804201807e065c0f0ca4b144638f44f68171149200fc00f822f14021294100897d1c56293a0b8c171007d077e52581b903bd05c633984a51c7a422c3bf401f82e2288c01f8e3d13da2924117801f028a065c05e85d5147a251c24789d722fa28c425e85010692222423786cb18062b5a00fca4b02e2292419b8a4f0636288c71e81e11dce007c51e85871e8e1bfc05f41e19446367c5184171866e00fc71e8721120a0b1a01fc03f149201e471e89ed0e42251451181711dce275c0f0838f16fe28f475e848f1c061e2443541e18e4205c477387211c7a28044f689d7070600fc524822f06ce288c0b88f47116a1c0c297846f11a500fe390803e82e305c401f8a4882e328c45118a4d00f238f44f6864d04e2275c0f0837d02e20534016417182e20cac6008663149d0536191840d029909c603c8ed70a0228f475e8d8283c3293471e8271149a38f40b884bd149e01a65118a3113da28041bb831b045e193403c89d70dfa0c3c4a3804700d22fa451e810307b63cbc2ea85851b2212140f08a4b0dbe184c1d190690a52176a0f0c621028a223c054c49d205d00fe5268e3d0ce62de412a802d02e238f403c867316f244ac1ba839b13ae280430f803f1e8e28f475e87711672089473b9167090a342c784891519c500fe5278e3d0ce62de489583750736280418d89d70c3e251451884bd0dfa2c8c5f4842707b60f64447910715f6292c0f082050152344c32c883105de241c01f42c7949227b45118337149a1d44163802d0a5e292c18e8377256e48bc45288c3080e2c7c6b78779170e175477d889f081228c42a18d10920b42b43bfc77f0486337456e477f8c3e19cc59c866d0bce30120b8ca4d0efe39fc8a480790d5213ec0b88407058e292c7a289171b1e3d3c51142c79dc20b1a470c5ed066523461958ee488f3025c04985ba82eb002c8ab83c308f205d2048d1cb09020242467cb5f23c923063c28ee691770e3c5be47378e6e1c0a45bce911ea63c5a459c8d911aa2b845a28c54914f0e54074862315690e562c6839502311ae61d488cf0d71229658c922e9143428c2fd489f8b0e02fc44f86ffa68a1c0c37f8530901701bc40548858c42040444247478c421d1a44fc7851e8d22763a5936d150d22563ad82d51bf121ee2978ae7195d21d604b871f19ba3fba436c4a113310e4607a8391043e15621c9cafd009e36cc10f90e307262d4c2ab855890ab03dc44893d100e11fde3108bf70c911d2607981a083930724298470b8c821582284c6130daa1d243b1891512262b8446386530a123a5a171c6130daa1c2c48b8f451eea0b8c3fb8c2c8e171b546c78ad50e160b6c653433981fa0ce2424c6cb1f1607560dc81d481cf188c31280e6901f08241ec8dc48837296c1bd8a0484d7050409c855e83ab1b3c52d4067883609ac0ea8067153e2b7c14f906683ab11fc311801d1092106c0b780931d1a0cac0ea88551e8107564af81d5101d215600e809320ce0aac25990a3099243ea424c16f012647b442490671e8212cc0e588550ac209ac26484d500e20aac0cd90a284d747b4447826a90ab11fc44791c2909305bc424847f0666223c950905e909347b40b7841b20be1c74195895f0cf2203e13c864905a6203a045c6230c4a022a41fc37b16cd20f607e85a6905f0b3c3b348218bba151a40dc7411d86205635986b105dd203649d930e8fef4e2446b42af9d7e0abc4f9434797060d1a3f5c50508a90b1e6248679058d)) (q (ReplayFast.packedGroup 6 0x20da0a6c00f0402172a05ec00f040219cc64b40b783de19cc6848201147229940078a45016e28245d9923f0f8a121447a877b098a018205bca2b001e07bc297820123f6342401692d714722994000876d0b220484016831d1456003c522820114ca360430f867312aa48fc60a87c5017a245448b82cf090a22a444b85ad0b6219b4784860d0f6208943658547023e0c1c14482ec801f003c5cf80b70402299400f8d09247e00b43398e49009e3f5c51c8721172205341cc844109fa0aa413889150eca0754080884884e3277c50483791062342c7e5894b1d7102de3398f2d145627d429789df008e02dc6c78c1f233e12e4242846f1e122524365911a816f003c48b8a4f1a1200b41008a650e4229fc912891d03a900be0f7801e801f080451585870eda29940078b811e8e2bd41c78437085e00bc38f80b7026e0ccc23f80be816f2e041ba820113ea161c532802d0a322c4c2bc8485233e21ac5a28a91116d00be38e86230c4a188430f91c518b64dd41e2400f8b0e003c3118625238a4cd4319400f8ce608042c3802f04e20fd4142847f0902003c05b842c850b19cc100802f04e2161c3b68a6512ca22649a342718b0e1db410092b0805f1c7c33982010b0e3964199847f017e0e6c01780f9149d00be38f833308fe19cc2c3802f0202124a0fdc2f703f506c631184630c850276196912480ab1cf42ea80ed00aa080475e81ef1a1219cc30f8d790362256c1c78b79217a1cec030859104e2252432387db256613ec2d28c83013a35ac04990d3087d09c60f78673071e42f42d08b6918890276060809d087a0a82030c1ef0ce635e430f8d090ef643545a992b3173211f42e98060836301541008ebd1a1200b4076807904e2009c489891a80ab0154076873d0baa080475e80ef032e06c41428b9908fe36b44af8cab10fd0a160d88197071e03bc39d90bd0726126c5518285011a15542ab895f1956390c2d291e1012a024c2558243087d0a161c7927f06ba003438541b1871e1c74448927f23760fdc31c92da832f0cac1f28e59112249fa077c673010e38e431a8e5880ab007c077839901da19e457e804f0882419c0dc800b00f2256c39e85d509624e9402a40ef8016095401680ef026f480c30f8673167503be142895b001609540168377063603b403c82710baa47e436f822f162a101c8f680ef0e3e0ccc23f8f39026e0e6c39988e4826f002c03c85d501da09c41428255005a47e436f822f12b60c6c1bb8b15080e47b4077871f066611fc30980f90b1a195445e8b851c621a02077c71d053903b62ea81971d7a03b408087070c4203bc0d88bf70e3e00b42668b990d220952076c5d5032e3af468481ef0c4e04dc0768673205904de2ea81971d7a1cf409b81ef0c4e2d9481081010ce630fc32142c58f924612137c0d501ba09ba14ec62301fa48aa14cc259147d0a1612c89ea84e3290412cc5d9040201e2077c0ef18010806005801e82ff1aec01583fb08021d6a058c38d05c100ae899802b07d602c452691331dc2080401583eb01621c8c0bf8df9053e1d2c47b8d8f1446292429786d50e220c1444a81df043a19ea0bfc02b07d61c8c47b8d8f016208ec8af86a9029502c62df93a702d205fc831402ba26602c4100802b144629245268a0113ae284c29786d518d20e1c4e48bbf11ee23bc5a585df0bba363c5a2840f08660aec388882502e5080611d8a51005744cc01540b1847644cc018820114c628b452c8a470e4623dc60f8d8b08de294485985bf01e62a1c05893c51081080601891330402281c4fd8a031f8a27fc4ad9356840300c41008259226634ec5cb81de84b308ec8998ebd005700ac0ef4201a266295451291f91a321aec2d5915f027f44cc31086bb03be1b8c33d83cd16be12043dd820517ee08542658561019a03a434b8cc6816f3a8c253851d0d3d00c6770823b0b12227431080b71bf2171c2df874f027e00c412a82e4827f0a7c72f84d71d461344450857a816f3b8444e823b0eb615748af83cd019a00c412a813e80631884018875b0ab615745af847b09e23f7407440318c4200c46fc85c703b202dc5e680e8816f0e5c05b8bcd2796135c14c8013136215fa018c5bf092200c49d384cd16bd07861fd808f0eb5077e31086bb24ca190c240847f16be210426b86e3058a37e20ecc5c71bf216fc14e86a282e341ec2dd4161803e3cfa08dc5b30b6a0382063c6db095102f65a28c090ed2395c7fe40698f6a1c3201fd0d70e6e379a00fc0bd00d2312c5008679003e1e1401f84bd1462293c3c18079128a031c72489d70dfa046c3108c0106320de45f483db07b209644568907122a1ef40558ed502a30bbc8948432823700fc05e80691896280433c80c71c921bf44eb801f144614bc1258785097a28c45278945149606e4355910b120e242444588311a16363c2a888e30e1e0c6c1bc847507b60f6473587b480d302f400f8785007e12f45278a230a5e01a46cd8a4b0372400a034c0690ce6007c01f80c702a22eb44eb861f084e2bec10280bd0666288c5188785149e28045618c0102350546034801f0c3e031c21380bd0e624bc208dc8331b1e077a034c01f0f0600fc05e8785097a293c524811b071e0e6c034411b817a00fc518801f0f0a293c3c18a231492367c52586210a5e12f403c86d51b9e1aa40638d9b00d2) (ReplayFast.packedGroup 6 0x2a440db8325044e186c3e1836f10ae0a4413641ff93da105c4778a9111e202240db8a3d066e081417a820d044e079c1b7885703fe09b63b885012702284a106c01f149a02241368945054e08343db87fe84db1acc15e826c85eb007c52683190646284c1f2904b06be275c3b88388854f007c526808904ee105c4778c09152223c44a2828d0d561ec469e826d0b6a0af43e042778b661ac469e41ff836e28f420b88ef11e20c8c14689ed152223dc60f8b850112251442b85010a7a34dc1e680b113ae1dc4563804706de402c11385110f4d06ee35983d504d906de15381bb036e0fec00f8a4d14a2179c3c087550eea1aa439186cb11ee363c0ecccaf144506de00f8a4d03b20cdc4a28a4f01121aac20b81ff1a7a23c447b88ef11f229442d584bd170a363c5488d6f0bce46bc69b858513ae040c4398a2316e232bc6568a130da21b4c15c83230e5e1a741b681b7086506ee00f8a4d066e25140dd8a4f04ee02243558417044a34f447888f711de16d42d98b851b1e2b545488d37154a292411f8a2313da2a54657836507ba1b443d38eb8837706ec153c16111ee23bc56a8b451236284c1958c4b19fa27b49178a488377024c528841f037509de0ec8337149e105c47b8d8f03fe294413b8a491be6288a13bc6f9235107fe20b88ef168a19f448d83a283e70cac67e41bb8f0206ec17a877683b312140088a49003e29345458d2c83770fec8b68781262104fe8f68a12816b1e045964019827e08ec00f8a4d149e02243938a4f11e204fc3178019142602d40ec4019827e107400c413f803e293461181ff0032101c52882770ec900663178019027e284c0dd81d98bf228020ddc01f149a08ec5278089037504fe317801d003e29341538e3f27060f340c88fe9085a07cc240835703b2192200cc1ff027e284c70e8e3f27060644464801883b30d54500413f94a210945278065027e076410c8e1309021eea09fca51084a293c0ff806503b20e8400f8a4d027e2802212c01f149a02245b08089003e29340ff8a49128a2e1439288ef168a24846a486e908661cba109ce3f270607140c8801883ff084c376862f157245bc0ff85150849084e317801d14a2084c52788370922284a109c01f149a2944317801d04261c9c47788371426124c24c4213803e29341c0837f06f6275c4f68a0107f6084c05844998c5e2d145488c15013628f4112886f084a1c7a249c01f149a29443658f4c89230c8c044801f149a251477e87cd0e4e17744778b45152242ec283448fa36615ea234c0cd1b8d10fe02485110f550d5e1f784810c920d5c2b040e3808e038a21ec8c70d1910de00f8ba7149910b659984d686030c040e5851f0025109e18d90ba842f007c1bd8a4c80af0a9414f80570026131c7508216882f022419c440f8e4a2d1c48d4409883226121fbc6b501c10fd651e89d70ee21f1a1ebc407083a309a1c4c0cd07110e8e00f8a4d01121c9447b8d8f11e22e144a28a4b14ea1aac69b8d69185a416c0c582b909ca0f721cec72711f21f8c09a868487073e4421983108113007c526808906fe27b21b3c3cd06bb16bc8ac4089803e0d441ba8a4d0e7a0d7451884bd043e0e044eb80e702c223c45a88b850e8a1d041e686a9238e0224324435d803e0d4452683810722275a1a8c01f149a0dec50043499426009c47881608673007c302433191de302447b8d8f0a1e44546fa905a81bf153499d80de865b105c1d6885284070cc4101430fa3ee0aaa140c38b05010c1e1878561090211fc87d833318f60f0c1e2833911d605a4183430f8ac2120423f90fb066631ec1e2833902d20854183c62522fe01c217fcb9907610bf603b83c682cf24cc0b342f7a1ca29f419942ed88fe0ce2172cfe10aba156c07480f30902189427542e194c22be44ef416789aa189c8108561136211840b3801285af1adc63f87428503312c10f90572082191c27c831917324b1c23f90ed08c6118407d804f21de43a414085a703c2262411292b30d961bb42628a51149a275c509840d07022c52073c0e723750b1e18d9038858b021441540178b66005a017d12b005d091e339802e8403091412382fd05fe3872030c20100c1008648c8d6f1a22288401089fa80c3150400f81011a1200b40f7861f0ce601e42d781b900c2306c34140618a82007c08081b91a1200b403c85af00c2313c95a406180f20b1402a85d50a82007c08081b903de19cc39e8d791a1200b40308bb3084e23d42418c450946136c2d2932100260b5c53f85df0bba10cc2d789151226222c5c28b8d0e821d14761881b0582249a162c541003e04040dc81ef0ce63424016861f00f21cf42d782c526f2351448a8913079a0f4c4458b85254e1d040308c3518360e3c044835a820307bc30f8100858b16bc748891322462e14935874085530a840dc8a7e854307bc48e81ef0c4e3424262871f17320b1456f429d80aa3a42080cd0902022072144c887105a3caa142cd09003d09c60b583c4829b2e2c25440bd8dba08ac58a40b7a62a0232007c01f016e08040a68a570c3e02f457a89df009e003c8fd8a4514ca042c1388393073213f4504864b14361c7c033833321ca2652138c14d14ae02dc05e8af513be003c522820114ca27d41be8271071e065c85e802d247e23d419187f084e3080430f80bd001e2ce479b922508fe))) (q (q (ReplayFast.packedGroup 6 0x2c6a05cc009149e19340bf80b881a7195432d8615092d02e600f8a4d006628040048a4f0056193405c8a4b0c26294436a83a1128a0c6c1bd908f0e4a2efc5a588f111ee177c2ee84131782363c56a80851c8e288c0a588051f3a1abc105801481730fac11d8781083a378c3aa8df90b8e17241648174813f1e045ff8ee901a501060198350805700ac0048a4f00821e0405a85ab1446027c52586bb16362d7c57484f70fed027e00f8a4d14621c8c47c8d6f11ee2b546c7875f00662804509831d0c2642bc29a852f0d9a34b45528d112056183c24682db035617941d688a28083288c019801f149a284c12a824b14a21c8c47b88ef1b1e2d1437489211a92021436a8a668057284c0048a4f0c9a00cc047802b0082292a047c7810fba02d2020c01f149a1c8c4778b451e962942004c033140200241a440378a8e183a00cc1f722cd002600f8a4d00662804044872511e22d445c2800914621cf425e8019028623e46b788f715aa251459780ab0e9a0d941778037008201d6723865880832d4442b854b0c2e185413740378dae0ba200cc1ed0e8900260198a01063600cc500801f149a022439288f1170a006412580371c322f044a2874d00ea1e3c6398743067e16ac2d98041070a0bbc66587d11006002203ac0331402007c52680890e4a23c45c2874d11f235bc70c86d90dae251404786b50e7e01d2047c0331402007c52680890e4a23c45c2874d049623dc6c789451a7a16cc3da8cad144501d61b282e8806f0064125801f149a00cc50080890e4a23bc54888f715aa363c4788b8515b601cc3a68e19006d01ce296903a806f02244a287b505b60b746a94019874227b400f8a4d00662804044872511de2a4447b8ad511e22f044a2831b245e08bc407836b06de292c0d980190c4209cc723908f0c2a04243d086a90d6a0e1428280ad015e11fc479403380e6293c00f8a4d01121c9c4788b85011e284c01b8a4b00ea292404f86a90c4223bc5a28f6714a22d4438f8b99006628c425e836701721924322846f0aa219ec06691c681731aa4310801f17ee087c33d81b080672e6401b8a4b0c4201d45248073149e007c52680890e4e23dc408847f07da1fdc32484d1099608141a58353069e087c01980710ac227b40cc822f1e42096a04fc6210e822cbc2d5801907622e6423f856106a603dc7f48648811f00dc6cd8a4a80eb01cc5278037149601d452884911b36284a03ac07300ea12f4527801f149a022439388f91ade23bc54880371496023c11283d71c961754799408f80e6293c00f8a4d01121c9c4788b5100ea28c40478523019a140451e803714961bb41b3862711de302415b8669090a2fbc21887930baa040c1c68e4b1b6a163c8b28435279d023e0398075097a00dc5258627149e007c52680890e4e23e46b788ef1522288c68885d51c9610841eb841f044a21bc0094075806e292c3138073149e007c52680890e4e23e46b788ef152223dc40888f1170a25142a0807515721bb418c8b990656113c23f8a130e5e023c2b191ab231a128451189d7044a0f5c1b78e4b020a17542f387f909da2fd498e8857024e27b40f3825c811f00dc525801915720cac5cc83190dda189c0398a4f003e2934044872711de2a440478465056e199c265822522820f5c1b78e4b0ee211e4058826719b9023e376862708ce127c35388ed1d3e0be423c8dd680eb00dc525862700e6293c52884911cb2284a039c075003e293401b8a4b013e01cc313808f0e4623e46b788ef15222d14478884703c216ac5288a231a2214bc2ef85dd0c1e3964509811d1f220c8c20686cb09521a843f48287074e00e40c18f170702151a039c03714960fec03a809f003e29344f6837f0e5623bc5488b450c4e193452886e30b5610040398cfd065630d432f80b880e728c400f8a4d0e5623e46b788ef181223c45a88a51147a140475e8cf7179e337c68c80730c11027e03a8a51006e292c1fd801f149a251452486d5013e27b41bf822f0e5623c447b88ef16a22b5454887d30dc632c4723865b082616ac200871508ba19445188d3b0a961d740578510813f01d45288a490daa007c5268c4b023901d601b8a4b0f02000a01bc01f149a06dc51e8075149e06ec50983230fde0fec00f8a4d147a29448b6878117721d5420085cd0e461b1c0ce819911de471c01b8a91095a027c1ba8407158e275a0ddc075149e007c52681b7147a0fc4625878113da294465f837f166901d600f8a4d036e28f419b89450112105c47888f711de2e145488c0904ee01d4125838b1896087c50983231d8606ec14683a9100a083c0ff861b049e0a4428081f10ab208d444886eb149107fe76181bb05de0c8c3db82a680eb288c4f6841711de30245a288f715aa23c433e8089036e28f40ff820d04da0cb438b807506460bd45288a130432088420e88d106aa0aac3f2866514910cb600f841711de302452681b7147a1ec40448277152223c45c28945051a0a9c509835513ae1e4c3b88cdf158e122c81c8ebb06590d561f2832b01121cf400f8a4d071a4e041ad8a31097a33ea153c7b11d8606ec3e0426d803e29340448277082e23c45c281b7147a251438c85010a7614f43db851104da4e045098ec303760bba136c41711f21f8c4778a9111ee307c0448a3d13ae1dc456380472072402c80484a8841b) (ReplayFast.packedGroup 6 0x284c05a8019149e007c52680890e4e23c45c28edf012629442ef8019149e00cc500801f149a022439388f1170a1d344778b45213a38644a2815081270064527801f149a02243938a5111de2d1464f801f0032293c52680890e4e23bc5a28a51171600cc50088f1170a1d3470c88f91ade2514049854506ca16cc30340b5883a392a049c019149e007c52680890e4e23bc5a28a51213a0532047c01f0032293c0448009149200cc5008a4d128a17540478093034607140e580b514a217cc51e872711e223bc47c8027181235bc50980d113da203c06a93830dda46e42428ead1446406c5fa8f3d023d035600c8a4f003e29340198a010112023c39380d113da203c5da81a30baa251452586ab04ee36243d083650da61b4425440d1801229240198a010032293c00f8a4d0112023c39388f1004e284c5c2861f03960714049867501a2292c3558d37165e0f341e3813f21ca2c0c32140d18012292433a80b50066280400c8a4f003e2934044808f14a217cc39388f1004e284c4778c09152228f40df81cb038a024c2ea93830dda46e48d38485044a2fbc1fa8a31072e43943ac8c4321f643ca05cc0271d9102d600c808f0346175400f8a4f149a00cc500894502c223c44778b85168a38643a68b8b213a12a41b28a230b66346204ac8f111de2e145a281f90ec5023e04785fb0012292427f801914a2175400f8a4f011229344a2861f27364a2c5118339044a19d445c8d1911e223dc21b8bbf13da06140d485b3170a204417582d701c1023e0048a49011e175400f8019149e02245268033140225142f386f90636355c4f68a230e5223dc47788f9101e307c5488d6f1e7a34642978bf50b5e16d413f8385023e217c8c7408f803e00645278089149a00cc50085f508f22dbc2dd872711e22e140138a13083a146c00c8a4f0012292430f91b92736084c72d922d149500660048a4901aa023c51e8a170032025c74940198012292406a808f147a285c5288019003e29340198a01016a085c05c8efd142619d40df81cb012a187c50b83eb04d20ccc250895d217e49941318265088502e606a80b5039602540048a490c3e023c51e8a170032007c526803304aa284c1f58269196a0ccc8c680d10e0102d60048a490c3e03540478a3d142e294400c801f149a00cc2fd928b0cea288c0fe87231a320fac47785ab168a1b8c466408f81aa158c2fa80090f020474203877716de068c00f8a4d006628041bd872711f235bc4778c0911e22d4400c808f016a28c42d58fd3165602e208ec01f149a00cc5008009149203542b185f506f61c9c4778a9111e20c6c4a28c8706d6043c0868225023a08ac1138129084216ec27f939b0952184480285108253047400f8a4d006628040048a4901aa158c2fa837b0e4e23bc5488e4d11f235bc60488f71b1e23c45a88781003225143bb8b590d96292c22c808f016a28c42d58b2b279104760048a4901aa158c2fa80331402007c526837b0e4e23bc5488c870ee20434087831b06d63024478884717821e044a289ed072e04743bb8b5916de292c0ed85e9079a0fac0f58a13100e08e208ec0091492007c526803314020dec39388ef15220c6c1b582250602469a06ac0331402007c526837b0012292439388ef168a006404f8a511dfa284c1f58ce51496006400f8a4d01a31b8c0af8a228173346428140a9823e1832020c0770885006602080188057316401c4019801229242ea809f1d7a00ac511801f149a00cc500872711de2d1447b8d8f11e22f04528873d128a187c18d80a90742006467e8a4b14ea0ccc6578f9d08fe1aa4568801481530024524809f14a200cc0fe80d10cea077c53a402b801229242ea809f1d7a29440158a4b1462007c526803314021c9c4778a91168a23c45e08b510bba177c4a2831b217612a422a87d701521c5430d86192722187428880d50f160af41a040a990f200cc500831b1462231c5e085dd0bbe17642ea89450f2e215c29b866f01520484088836d22ce1d8461d40a9946200cc500801f13ae2e3c561810303c6459a04fc781215a2f4c5f5402b8baa0024524802b013e3af2015c5d500122924015809f8f0236d2015c03314020024524801f149a175439388ef15222d1452880191426000453f83cf013500661f580091492007c526803314020c6c1bd8019013e128c250802a813f0dec313857b0b0a040c39388ef1522459c11286710252070408a83c7053e1a4c8af8df90b2d00ae71f8333078a0f0c0b582a51bd1006631384070812240c4374009803e29340198a01128a0024527802b07d602e4518811d0ac60064203841d0812294427f831b06f61c9c47888ef16a22d14548894f190e0dac5258237013e177c3c684550fae1b8c2d58fcd18ba044204fc4070bc500660048a4f023a007c52680b9146200ac0198a01128a1c8c47b88ef15aa2d1400c8a4b0c261b3490a809f14a233946a485df06361e34857409f87d61e043bb907f0bce0bec3ab8f850add006605c801f149a0024527811d00560fac0198a01013e294469d8a511462007c526872311de2a444788b510c9a25142ea85df0bba1b8c44786210d7616ac22780a91f9a1614081837b0031047651e8009149e00ac326801f149a1c8c4778b45023a292c34d8a510f02050e20e8b7320fd04760048a4f00560fac1978a510f02)) (q (ReplayFast.packedGroup 6 0x204517800902024bf451a402f80520e3c01740d580520e3c4db83fb06e211c205fc0d50e42052c05f800f25ba28c205fc009010237744e9893d0052008c01681ef017e24544898917123237245c28d8f1ade1cbc0768055145e164430690e303a627a4023900b203a10ca076c73d005202041509283146902fe39e8029004600b41548023053a00b2014c0c1027e01e405f8023005a003c03089fd004e244c14e8023005a003c05f806113fa009c455883b063a377409f8079005203b438d888113a6183c1bc8f17024612d2076c0bf001e018409f8023257502fe0148023005a19cc05f878301da317c12a40ed817e1e0c03c8785001e00a43398af50c3e01540148023005a3a4448a89131a16225c01389ff139a220c75640bf817e002204fc09f001d02fe01486731c7a3d1c30f8b39044a44ac1ba8023005a002c96e8079001e103404d80551a164812014c009004602fc01480ed010e22142cc81a48053002400592dd001e01e40408055005227fc43b8a028053002c96e800f00f2008c0168029122642aa05fc00925ba003c0058079004600b409280bf1f92489c0148912817f00240f7858701da03e46bb839b017d03b6004800b00f207bc01180ec824b0024005807925ba003c0f780230baa015404380ed95ea317c28c40818102287c06ac06101a9020609f8081144201e407681250287002409bc587071e223407b8b8112d2226407c40ef8baa03bc00441258102288403c88bb01d903f62ee850681db020451089fb01da2e04011802d0cf20002076c023005a27ec0768785001e009c489883b010228841ba88b681db008c01689fb010228845bf83990001020612c8023005a02048be88c100f2003c20687671226009c1ca89fa8103008c016832304b2274449c810b0012002c96e8079001e10343b38565122a244c6858897170a211c6b3856d0a7a14ec3978ec30fce218c3db823503d211dc1d7808102b902ee2df8008811715ec0e4858080cf1354259816680bf009c41d404f86ee0c6c8b38525058e089c3f5402381fa03040078055009e02ec02f81b9028601e47e4891515c2493c060800f0286017c07e80bb00f201547e48913170a053470c8137122e363c48a83370e9a019c2d585b30116002418380cd00463a6c1cd858d01f1008e44b8d0b10621f7c18d812102160de40118ead024a0dbc1a1838508b614f40f185048117019c2d58409001241ec1de83bf0766022c38f40678182003c02f80fd0176050c03c80551f9224646b78d111c76289a027c285029a0cdc07e805f0eda163402783990012019c33c844123da419c17690670ac203b42584161912e4b320a6c143029a065c142415f83ea12520a6c0fd0176017c913414381fa02ec02f87830285052e09f809281fb03f4142413780c22bba07ec58701fa007423f8fe112ca04dc0a6814b172639fa0a6c55f00de0544453414b8176017c2e8839b01f104de2c380fd08fe157c4b286231cb2454a07ed1ed01f904ae2e0800881fb002407e93cb266a161c2ae855f066602ec02f83bb01f204ac2178f4681fb161c05d86f681ab030400740bb81aa02ec09b828481db01ec0b840d5850a0cac1f2838f038d02ee33b82851882017c8c983991702013c30f8d790882002438f82f70175030696e800880bf017c14240a383f646941e3405fa73a017c09480fc80bf017c9ce80c080bf035407e8991078205347c28a8709f61aa4051814b0d96003c2d580ed0ba2350402f414da73a028c0a5800900ce2dbc560413f8016002209cd063001103f60a580d5027e264419580fd0d260f1c006813908f6455a09cc5610ab6066c34440fda73a03540a5813f018300240a68a9e8147052c06a939d014603040b2813e8183161c23f8964814704e49ce814b01aa028c038811d018203f409fc3331a4e20da07ed39d0272028c038811d0182132c7bb8008818303044c8862d09964eba051c139273a161c06a829f0146156c6f3813f0e3a0ccc2318e5e814703542c3813901460fcc14f806f01fa417c1998a9f0ba103f606a85870272028c1f9829f00de4e741db80fd0ba1028e14f83c3078e1c741998e5f153e119c05141398b0e052c06a868f02a21a4c89f8e59106e0f1c0af8071150e0b3409c81610abe01ec405859b15fe09ac73641618b0e11842bd859b101504e62c3855b1bce118403d8581027239b20afc06b1f0a16da0a5c0d51c3a052c0a6800882a313ec3cf414d854a0a7c033913720ce004c28b907b107a0f044c8414b81aa387400480fd0e3a15a419940fd932203f41e5413f932203041e540d59f8e0352094c0fd0011035606a8008823b161c49240d58812193c26985bd20ce16a487d829f06020f2438e93fc81a318bc10140b587de114a050c0090baa0fac3ad859f0b4502560168a18812701e4531408f8ac2097c24086411c25022631791728067453473d401f96420c8c05080050a5500663118bc8802f0c842824009803e29340198a010032293c044808f0e4e23c447b80271b1e284c0048a4b002e294420e877d0d961aac0ec40178032293c0198a01003e2934044872711de2a445a28427003e00645278a4d01121c9c4788b85006628040048e19128a292c00b879506ca23bc5a28c9f012a177425440098066280400c8a4f003e293404480091492023c39388f1004e) (ReplayFast.packedGroup 6 0x17742938bd0854301e40b293aa85330a6404a80ef01aa00fc309800b04ee0184016822f053a101c20a841316da368465385390a6e14d42ee88bd118a12a422a80071782231c42188790fae138414381e511a201740b391671586044214ec0ef007e48e406a429981de035401f800b1a4509de13b80b2851b009c6b6428b8c4611fc32142778d5209dc142c3eb001d0a0e01f80d5245e03ba13bc0d50d5202ec13b803f0c3e02543ad83cd07f62d7c02e84810ac2190c32480cd0cea08140b38347123509de05d875f005a0354354864d04ca1d6c2e783fb07fa2d7c1ff842b087612042b0827700ae3d0c04391f300f109de02e80d50dbe0254090807b102608e415685d51c822454685840d06f22c54563822500f20c0c0cd42738c3e19d453c4269841a09a2133c0fb04cd09c635786ad05dd09be19b81650126457c67285ab004100b60a6802d0d520c6c02e83e5071a41dc05981fd0eb509b618d805c805b0c6c02e802d04da1004059426d829a0c6c02e86a917be02ce12c809e805b0c6c02e814d005a312c07783e500c20c6c02e86a917be027c2d780d50d621acc19383250646015c18c80ed027e024c67e803f001608bc13680b30baa177c2ee894f0472104c137402d80c2015c0a6831b00ba312c077837d07ca0c643548271013e2c340498cfd0b560c6c02e871901aa00fc117922f005a22f448a8b511fb607f4106854b080e11a403842718b56018418d805d064e0c9419180570632035407686b30d6204fc0498cfd007e002c117826d0bbe1774059894f080e104c5d7826f800e03ec227809d025102ce38c89151226222c5708b850a9615245d1874508a202ca136c6b11c82351448c87911ade3312135c489025109a60fe807084cf2c9c235815e84cb1d543a981fd16bd03662d880d8816f16242c2807b094202da131c1a52492002212fcf611afe48a411c425d8c564bc212dca410d56291212cc6ab01a908ce24b886510d214441198410807b0c2c01e40238112008a123cd57179509063108bda847701ac67740098b4e002211cc5a3001108ae4e08008842f16640044213899e0022107c5bd001108362e2800884071674004416382c600220b4c169001105be0b7800883ff132400441fd8b8600220fdc5eb001107e6269800883ef13540044147899a002208dc6ab0e7a1b34297870911ae231c09f80c505c623545a287630bbe352446c8dc917761a1c0a382b50236373a0fac629003a128446e41f1863a1f3a0f7c241013d02f620980bc83db236c03041eb89c602520f3c3a12155078644d809e811f100404741d980de233a012c02504dd074e09f84dc8397187c37541c98c420a0a0e3c629231907060068be6837f1c745b141bd8c4e21ba0ddc627218906e6313902681d71afc07541b7985603b20b6c61f02d905ee0bd80788363443404341ada0e201820d5c593012906a65fd80ec834b1684004419b884600220cbc5a900110626815808682eb4e5c04f400b80163fc20b8c00b05c105ae005841a82cf002c1574165801620320b0c00b12750576005828a829b002c0c4414380162e3a003c00b000d04de0058952824b002c9b841238016323208ec00b23350406005920c81f3002c94b40f58016163a077c00b13e503b6005895081ab002c52d40c180160e7a05fc00b0f0d027e0058a60810f002c51440818016165203cc00b1485019e005859680c3002c51b405d8016281a02bc00b13b90156005867a807f002c52a402f80162b3c0728596805b002c5708bb50e4a159a014c33304e1008e35080570d3d003e5fe800880170024040852f005200bc011800f001601e401f838f005a3a4448b89191ade181c2d58055037201741c98673217a2374242912080bb187c0074055805e00a4011800f10ba189c38f931500ce2e62007c009001e015451f8029005e008c016800b14d201e44ec839300c227ba02ac029005e050c01488bb005d00fe0178029071e008c2ea803f17024144004865f010d00fe2ea800f00aa0a6404f805501aa3af2007c029017e03bc017864d0052050c040803f018203d402e80ed001d03d602e864d017e00a4017838f0e42024c0d6878316fe28f205fc029005e26dc007838f17020154252864d00f2008c05f8915215502fe04080f5005200bc4db800f071e2e0402a8161017d03d6014802f136e003c1c78b8100aa129403c803f010203b605f8047004600b44a086d50a5e1d8c0a28915122e24646e48d8f1ade3ea481f869c817f0204326813f00f203b443b89d5017e0022076c02f072a00a201fc029005e0e3c01f805d1fda2f0c39d80f901da03d442c811d00a209d48a080b081db00bc0148393139502fe01781370051017609f807910ee020201fc13f010202fc297892d007e1c54090864d00f2017436a87631536245448b891915c2363c6b7865501da1c4415d800f05b61a7205fc029072600ba01fc13f0c9a02fc03c80f900ba0484326802f010200fc2d58f2e81f300bc014839313d503b6014802f0102008c0169133037a0c14206852f08bd0176014802f071e017496e878516fe3af202ec5d5005200bc1c78023001e01542c38b81010e01744f640bf804600b409f8079081a02fa06ad2dd001d02fe605808080c30df4205402f817e00a401782471cd100be05f80d5001e0184017878300f2)))) (q (q (q (ReplayFast.packedGroup 6 0x282c00680df00d21b2c7e18fc50c4e1a7c939864280d3058c1bd8113141223bc5a2813f141629fc4fc83eb001a07cc0c881b902d2083411c80690baa33940b541b980e20dec0b3813f141629fc4fc83eb06ea34d49f9416386f6044c50488ef168a04fc5058a7f13f223e46b78162832307f48af4163801a073c0d8852f0c1e16ac8af40df81be158c08ec16706f604fc50588ef168a44a447b8ad51b1e092c84e8c9f08aa0214433882b023a280c7e287650ff60d8c069411d8cea059a06fc8ef168a0dec4ff813f1416256c06f876282270d740d640e5882610542ba40a9891615c2052c4090885028600982a3037101a60b48abf034203940fb8008801b1aa400680691fd21aec1bd813f0d2e07741ba82c9036101a6034800d06f604fc7e1406983620034016c6a9056d003609f87a300ba0de402b831b00d21aa40b383750142027c05f800d03b607740098fe9062605ac0168901168a327c67280a90baa23fc0e084f5034900b604f8743023a0f342048444801b028409f80bf013e017403486a906ea00344898b85004e1d0c04a83cd00590036050813f017e027c3d1805d063601a40b38375193e00341898013015207042238113081a02541f490fb1fd213d40b58ce50baa0292089cf450ece03542ea81131fd102a6354840708123d143b28b21012a035436e83ad09520f4c737919d0df63fa43f68819120e0acc0bb883101510036226844b001a0b4c20384090ece10142ea81910471044e0b1823881533dcc1a240a18d7604fc05084070f4607543548765122e363c6578086814304fc3d186bb02d601741bc8057172607740ea83ff0d520dd422384430e960c1472a807f92361d8c050809480d304fc1628087058a01741bc87a30d520dd40348fe90d76027c05f807f0baa07e40cb8193034901fe297817709fe01fc36e80a90e8224044858b451ade327c2a3860a815316ac0fc813900124a6c41c407f9a821d8c0fc85ab1226009c09c809480d30b14297805d06f203b43d186a902ce092c1ba816b03aa045c04f80bf023600fc33a861f015238ec2da807f00d102a630f81670cea1aa43d182c500ba0de402b83750baa05940898ff30b1206b42d792ed014b101c0e081a480d3339471d8913122e16cc5c28d8f0e9a01a203fc52f063603b403f84130eca4bb448a8913123216cc6858b851ade02943a681650151045e29780570d522e4c0ee82ad022e1d92052c4a31fde4a2c11280a50b090ab65c983ff0d8a1aa4203840d055a111c04a83050e961c3c0508b6a858b1aa41ba869706f60b140ee81b105921aec7e182b6859314bc50480bf0e460b7c4788305170a38b422642c586f61aa47f48fc303620ade3918b3d195d044e33a84a302250abe0fc81a4855b101c206844321f60252155c6e3034a051c5af42a98bbe17743b0871105763dd41628172854f05a43a442a1a13a24847c88546853317549bc42778daa1c8c59f90af1a7623dc29b85350a7214342ef8ad50465094610686e2836f07e434f40df8d2e04840d6872311f235bc0d388ef181223c45a885350daa143c36e87b11ffa3df429a845506f604343e888671dd6037a0d3d0650bb21c8c297901b117223dc47781b71b1e30243358f7d034e047c2c1854683e71a5c02e837900ad057e20483c4828317540d2413d8c521284236402d8812111a005c46716e900060a5814101aa09dc030800b000201740168095027a057c0ea8b99081a03bc7a28915122e24646858d8f1ade07cc2ea81650942161408180871ace3c5c29782510e2107ce6888086828333f4005413d8d5216ac2d7867f013d00b6000800b03e60172000c15f001609dc03080d50ebe00b43548001012a09640ea809f0d5e1ab48af826f1cca1d3c10681fd0b560cdc077806101da47b467e8167066607d425080870a5e084c237863f24e6315c0cd8585032e15ec0818873028204f41de8443060a1c4446c888b1a161fd43d94213866605742f682130406102413c4291832e08e427984d8800300040afc00b0cea187c35482590c8609cc04f815f012a457c147c4f7041a01c20afc0d50d5209dc0058259013e025c7a289151062187c33a8645040a190c35686af02da017403080ed1e0e0e143d680d51e8a2454418820500c2092c561804901aa3d142378087122a37245a0409784e6187c33a86450c86101c147809702be0a448af8f850edd0a3e33a861f0c860a3c2308c4522be0a462068094851f1d7c33a861f217d08d6076807902ca20ba059c19b0471002e354802d04ee0a6405980d5007e184c0058061054208d41f5875b041a07f4038821d247a07640cd8287053609ac20383bf129e065c48984bb087909ae147871d04d60f12147c71f0c920f049398196846b00b413b829901aa018401f80b318960174005809f0c2603b411a8913129e352464f8413082210cc254887d102a0ed41ed80dd120e24244188f811046232c1a2866f03ca138211ac6b10d6603b45c28f27076a20541b28659046a253c6a48c9f082612a211ac91515c2391a059c02d04ee0a64005803f00c2035404a80b30c2629fc4898797108e24544118f811a16103407686af0d5a08d470383a7051e0a4432c850504e21e642d88179054d08d620686a9079a1d6c10681fd00e208740ec8287075e05f413887e70cb200e411a8d66854f) (ReplayFast.packedGroup 6 0x340b3816b041a07f4139807082fb0a7c72f84090406455a0b5c00f000a00340b3817d000a150409f87a300d2003c006816702d607540c2807f22be1d6c9398913012a0f34842800882fb1504313915f0eb62d7c1fe81471fae3db2007c13f0f4600140348087001a00fc0be809507d6003c0d6915f0a5e1b5439e806900ba03b40f9812102ce092c2d580e902f2073445689151a220aa43b241cd8daa14bc0bc82bb039a222c6e48ae103623f3472380dd0d722c94239843f097105e629786d511b2237c4458ae1036235bc7e680dd1a22183c2ef8178839b14bc36a8caf10f6236446f85df11162b840d88d6f1f9a0374307817982f21fcc0eb40e98daa03b433e861300023cbc65785df11b2235c570879701d1003e006800e837316c42d683e30756213a0d8cae111161b547e6854b0e2a3cbc2ef80e882fb01a4043852f007e1b5439e805d063603b40b3824b081a3d9c6fd89151226245c000888b15c2211c6c7867d02fe391c15d81b1035a0ebc1d3817d06761ae40dbc5ad164a15420d8cdfb0e220aec00082d9061a19f43458294830b187c6be4005827e00120bcce4701d2185428240e99c8e195432982370d31034689487630ee61d92056c215047a09f2041c215047a0342011c31507ce0a7c1dc40058f4601a404f808700ba00340f9816706ea14bc0418079000a02b42ef85dd004605e425491291226245c48c80271b1e35bc04a860f010e14bc2d585af01d201820bcc00d00d2017404f87a302ce07cc041807906ea00140568023010e14bc07681790b6a16cc1b283d90d6e22fa0bcc00d00d2017404f87a302ce07cc041807906ea00140568023010e14bc076824b1b9e1ad435b836507b638648a889091202055e6c78b45055102ce5d880890dde102400981db022a05bc0e640899762189c044869f03f207dc0a38409002643ec01440238bbe175436581d50daa1d84063803f0c4e1a7c35081f903ee051c14380b30dea0254011840906662b2a059c0ed0b5616d42d9823906ca055c01186b7233a0252056c0870a5e027c07680ad023a16ac2d785b300c205e41b283d90e9a1adc4808dfd168a10346728763012a035436586d5007e189c5d88023016505e6043852f013e04dc4898917004e363c04a80e90d96075436a80c7007e068c3138bb1036e004a074c5890e121c4400083051fc23d0c400848101e603a403890fb0421031e36e80c6826f44a464f80c70ec50476056860b17a222ac45486dd0db62e145a2874d0e82327c1fb40ad9c3216d422b4005817e027c043831b0242092c0e780ad00b20f6c70c81d1030a05e40c08907121224044188d0b1b1e2d1442283451c0e02540028137023a1d9c36581d5007e101c31384470d3e051c87d4005810e14bc5a291290bba115440187d7041600140f1811105520dca056c09f01da048405686010bbe17742a386dd08264bb435a86b7023d02b604f812102c6245448989191b922e143a68d6f010e14bc0768121049602b20b1d129193e1d8c36d8546823b1b5409b8763079a245c2268d8f060a40aa041c08701da048412585d9023a14bc041860d115622a45c28b450cd62f3c3a69129010a12a4415836502e61ad42d988e8823b406c6988e18810717642978083120222a4435874d015b344479e8365070a16bc3d5885f0092386a041cb450cd62f3c894854680d3058c1bd811d13f201a420481b1027e020c50480ad001a0dd41648dcd02f7189c37781b682c70dec08e89f900d2102405681b102ce073c391852f0cea187c7f9817a80d304fc0418069079a0dd40b180bf088905ee47c8d6f0c1e18342d5814082c706c41bd813f0106282403483cd06ea0c1405f87230a5e111c47c82df039e35bc39f860e823b0dec0418a09027e282c20689310e46309447888ef170a2d14089d12901f9020e1bd813f141600340f9872311de2d14041811314fe30547e1803102f5044e14289f881070dec0b381f300d206b409f8a0b0e4623e46b788ef168a23dc60f8d8f0e7a02b43268121049606c429781a701063f0c08983a1023a495a089c16706f604fc505824b03e6048403480ad0c9a1cf439188f71b1e307c4778b45035a14bc47c8d6f034e020c36d86dd02260eb442783df00b20f82089c37b027e17c4505408394fe0aec38883df109a214442788630f5e20a4024830d097212dc0418fe6815b0dec09f8a0b1f8a01a41e681f306ea058c056807103ba044c39188ef168a1d9420380bf088d044e089816b02c602b40388069079a0942056c37b027e282c7e28a03015a037c0b540ad8c420dec09f8a0b1f8a280c03483cd12621c8c47b88ef15aa2d147238f670a161d944fc840706c6105471f86550cb61b9c22a8615090a1414056847d099611b20b1c16706f604fc5058fc500d20f340068315043a0b54089816b053e4f0a089c37b027e282c7e28a0301bf1c8c47b88ef15aa2d1490a83630ec901a606f816706f604fc50580690cea3f12034c06901be0dec4988167027e282c00681f302420dd47e18fc50dba077c31082731412190c0d8848100e21c8c0bb81dd11de23e41648b451ade1ad435b8c9f0ae9037e39188ef168a01a41bd813f1416003453f89f901be0a1450440df86f61c8c4778b4502ce04fc50588f71b1e23c45c2824b0e8a1d943b185ff055101a6391837b027e)) (q (ReplayFast.packedGroup 6 0x23e43f1926311de2d144788bc116a233f418c808f26f20b6c95d89cf13ca42742ef8d13225212a4104820705a9023e19984a10117019c045402d8016006412a86bb1d561c9c4788bc1011e09a40fe815113ca273c4fc85ab11ee2b545a8802d25760b3436a822f0caa1c5463541518c4205f40fc823a811f1b8c17283cd02a500b612a8cfd063200b40a992bb13f2273c1e68d1301b600be37182050b560e943dd402d85ca08341574019880600b400c808101760acc2ae402d8032002c755802d24ba02ec39388f711de363c56a8b45005e33942ea8141123643c2016c01900160304755872711ee23bc6c78b450176054401693790baa08e40d2807b10e615842c284a31afd00b667e83eb23da0504199915f05e2175435481c719ca1b2c0ad401982fe02ec0c786e28017002c1fd89ad05ba087c8e38c4b1732006c92e80190e4643b4477806d033a2d14709802d02850066047801880370b745cc83fb238e087c05b824121d9002e125873d000a002c0d48185042a1c9c47888ef16a22f044638b45003617642ef85dd12b629044ea8a2f03e6104c48d86cf01b6238c561843308220af43ff887d0372082c2a8861b03ca05643464215830a002c002824b0e4e23dc4778d8f168a0b848ec821524ba3a6401782fb19c9085611b86c71726410c15641858016001405b872711de2d146048185001e079c17a4185816e19d40079256816f1aec11b817e8017061405b801b0baa002c0674143944a3d9c506414187d60b2411c40cf80ce0bb200dc0050e4e23e46b788ef15222d144788bc1003502de0c2800b24ba158c002824b0e4e06a447b88ef11f2363c56a8b450fc602dc0178ce5213a177c154852f0c0628944fd89d1019e34b418d823308b61e6a017c23d02b5006e9bc8e91044604b2005c02f000a1c9c47c8d6f11de2a445a288f1178219d40c28cfd02820874134800b05b627f47e18a7f07d6457c19982231726006c250828480171c9c4778b450282081467e831911e22f0430f833f06860f34066875b17261b1412881430baa07ec54b9379001604e20a0c61f0c8a310c3638b9304d2098c43981690532050a017c6750c3e0614002872711de2d1405b84070282085410e830f043a37e410a8cfd046e2e4c32083ff0ab6158403d802f078e4f5a0a0c61f0c8a310c36386c5208611fc26c90e502824de20f1c74b03c506160c280050e4e0c1c1478205043a0baa183c8ef168a3f1453f830685d70014175800f1a090bae39388f117820cfc1e682690dc50a3e0bf86210d761eec0339273205e1a7c28f851d05d615f20c2c6bb0cea0614139823724ca081467e8319051e001439388ef15222734183852502050c1e00789f8851f20fc1e6828f0dc50a865178a1f0bb22fd480d82a0803f007c53f430185c202ec2c4825e85f714bc15442f985f2278a157ca870c4e457c0bd81fd02fa01c214fc19b055d000e1f5832b00060b9410681fd00e20a7c4498b27085e2e2217ccfc5211e280a178ccb505e2144c051402b9ece026c78b8323081a00aa17bc5df05ed088e0d480050e7a33944ed8a0506362c243ec8d13198a0af40dc822285ef1c9c0818a0e855f0abc11c816f0025099e1fd832b17f2099c61942f5a6c6496a0f3ca7f03ce1d8491a418f831e2d7a176c57b0afe22c4175c873032d040e2b188ef168a3bf453f840d0baa040a174c1a5047222c4977400f85ca0fac10681fd150e01c414f83150422003a172c3eb0eb64e9c09c81f703f21a54199840921810b8e31388350e3e128404542e1a6f24d8c20680b685bb0fec6e040dfa4ba28d45198c1301be2d2a16dc005140a103c4fc41118a221f542548111058d04560cd81150b09040e47888ef168a2a4478b801f020604840a142d98d761a8434f88eb24e61eea16bc1630c1106a60d4893085ab1874337939085a7378c732820d17250b3621c8a14859305a487e412f902e0bba067c0cf020a04ba00bc31f002d0b162bd857f094209749e542b3810201ec131855a855b05a413185610ab603cc04042a38ab60b94240863b21e9097e12f855c84c700247b0823884bf098c12f855a850f20943fd408f8e0a023a142c5d50b0a09464398aad0a6102a62f080a8847b02ec000872511de2d1405b86a922be4c6211bc18504e612046fc920a838702540a6876a831f01bc03693a7150e189c1f5800c816f02ec0c78b5f07d60ffc3b3876517aa17540d2823909e2051c641855b0ac2497405b81f2831f1d9c05d875b0baa069411c84f50386002c5c9818f0ac23f6c31b8d7f262618ec123887483e73d1452041c381761b8a0a8c0bb080e1d7c05a87670baa069411c81c323c215842788b5f0dc64a6c6bf40b58176457c20484191bc610bc0f980810aba054405a807b0472145c00441f38176066c0f1c23902d22e4a0efc8fd0af5075e0a386a48123087c425809083a30d6438e864924e6098a0e2c009034a07146df41ad8d96075436a8089007d06360fb862d0d3d05ae3158d9c80d3051c81740319116208c54e854e801f003c58b817c801f1c743168129079100360bd81471eda00240d281c501410016007813f0f4600140348087001a07cc297816b00c206b48af875b16be074406a80310c4e051c34f8009031a06920e8c0950cfa1b3c0008dfa835b0014034816b017601820b5c00f000a) (ReplayFast.packedGroup 6 0x324102821d0522371413481fb079a1d6c0048a970d8a195a020c61f11ee363c4788bc10e7a0e841998a730d9632bc7ce86a91e76005201ac02d072e002c00180bb145a029c29781d30b1203e433a82370d522e4c16f83ff03ba03cc18287490ac202b423f822a805b000c0058a5f000a282c4ac873d13c231a447888f711f22d445e08d8f0fc600b44fb825524a60304516852f008e4a4447d846f006a28ec4718ac308ea06e409a85db18d500d61f580bb016a1d6c2b08b9300f6065402083c6805b000c50589e118d223dc56a8d8f11e22f045a8800b12b2092c0168a3b11c6036c5618205057a00d452c89811c8e06dc10587ff100a19649c883a8806b27845058a3b01b6187c33a806700a6310c0ef846f0bdd00b612580031416278463488f715aa363c4788bc10016297c0028959017628b4297802d14b2260437082bf20560aec7ce86a90f6a457c6408a1c805b02ec0018237172600b404082ad03a500b633a8003145a1aa43638b9320860adc1ff86cb048e355c539816b006a460a005c00300160544929400b801600141cb872711ee23e460f8d6f00271aec1328151000602dc3108a2d24ae14bc33a817d005a1b8c2d58269041a34441e885d524e631145378197119235aa005c0031416278463488f116a22f0400c802f1475000e00180130222002c39188f711de363c5a280df26f2175420183fb0bb2067409d805524ba050c65786a90eb604545ee413b871a0fec67e8011091e30f42c2837102761d6c1b08115844209a206fc38d20ee1b140c8400b8222000c00983fb1b8226b410f91c718960e4438e8bd9019a1c8c5c980df11e21d6c3248b51001504460018013071a0fec09086bb0c421b8c20185ab008a1c8c47888ef11f22d445a28d6f02a209a40e483ed044201542379273188a118453783610d4a2a0c06681db0aa201045078a6b0541011620183fb0c421aec6e089ad043e312c5cc8bd90f7649cc537902f1192147c6df8196802705640228255022a0014001812103521c9c47b88ef1b1e2d1400992bb1a0a4ddc4f28a0d13f2427464f80bd0d9e116429784a90c62075a009c00502b21c9c47c8d6f11de2d1447b8ad51b1e23c45e08045022a000c09083eb05a6056c2d5826903fa1d2c29981a70baa17642ef85dd03b21b3c7a284070222493c2e78055052e2f7412288eb059609e4181816f040604a4009849d0a410446022800502b21c9c47b8d8f11de2d1408a88f91ade056c2d581a7000604844788bc10bbe17740ec82d30e962d440d4811113fa256c4fd912919fa14bc7a78433066647b43078271094206041d282128223011400281590e4e23dc6c788ef168a045447c8d6f02b616ac0d38003024223c45e085df0bba07647a281e50bb209a41588a91035209540f18f9903ae33f489483330a8a113c06e8a8d0221075e47c8d6f11ee363c4788bc103ad079617d89e683c71b3c39388ef168a23dc60f8d8f11e22f0439e8ddd143e27a40f6831b22521c447ce80150866095c42d8e1a83b3001450289f1146a3c4c0ebc31b203a183c2a380dd03060d020d3cce51a22289a0adc3eb000a056439388ef168a23dc6c788f1178206a40228255022a000c39e915f0d522e4c0bf817703ba05a450289f1146a289c789815b03420c6c80e82df0db603341858341151a06e430e85df1a310676520891b142101161258115000a056439388f711de363c5a2804526f217540c7812d04d21b1c139418fa6f2050c17d8fda825b187c33a8fd7047206949398cab04564f5c67e4045800a056439388ef168a06a40018397022a0fac169812d031e16ac134874b04e6087418a81d91e1e0a6c13d8045034e28147cc819c834f33947a285d5080e09aa0ced25d0e4e23bc54888f715aa307c6c78a271e26294c18d8d190e2212dc72385df1cd61a620c7c159025a0fac1d080050e4e23bc5a288f116a206a4125811500061cf48af86a9172605fc0bb81dd02d228145138f1303420c6c15b82df019a1e3c36e82b90f6a06e423a8550830b457c0bfc2d319ca17540f1411582a200140ac800302fe095495d872511f235bc0a8862102420b645069257034e015450886f10cc2045454141518d760b9413481fd02a105fe1cb800f0d76099431092570e4e19d447b88ef183e2d140a1852f02fa00b43718269043a0c541089369220505f60228275046212e20acc02f0006029c0028b350601029e05d915f05462e4c2c482ac805f02ec05b86e316be12040a38970805b2d7c1fe843b03ae051c4918bf704f5006606d88e315860f34017400b8b560e92001c00b1d56006439388ef168a3024016800302a64de42ec81590116497453f80a682b30bd420681f282a70fec1f88267065610bc1e280fb02d2371c5c980cf84d2457a045ccfd0022022a001c02d07f600640058eab0e4e23bc6048b450d761b8c0018269039208840cf9369173233740c686cb00ce01540d78a7f05e900b600c800b1d561c9c47c87e324c635bc4778a91168a23dc6c788f117821cf412a802d02b217542ef85dd019e17640f9895b14223d7452089d513d628bc18d84130ec2036c4718ac308b22a340f184a9040a06e4337896c819f00640058eab0e4e23c45e088ef168a2a4447c8d6f04aa00b40ac85d502a6033a0accce5044628d20a9c02d0032002c12a8eab0e4e))) (q (q (ReplayFast.packedGroup 6 0x11400281a902421c9c4788b851c3223e46b788ef168a1d3484e80e52252327c2a380331369039639388f91ade23bc5a288f71b1e1b545a5807301c903e604b80450e4614bc07480f911ee055c477412590622ed41a1872700b9045e0618764822b065c0fb81f90666057a088c12b00e1043e095820f00e104363a085ab053d028e11f86f108320a9486140298c4e028c33881bd038e460c20480288003000412d40f9800205d207ac00102e103ce000895681d300040f740df800225ca06ec00103d503660008d7881af000466440cf80021f22066c00123f50326000928c818b00049b240c3800248fa05fc0010d9102ee0008954816f000452e40b5800202fa04fc001013d02b60008a08814f00044ef40a5800228e204bc00114ad023e0008a6481170004522407f8002174a03dc00113e9018e0008a1a80a70f4c18e85b501ae2fa200dc3851eea0b9c433801a80a316cc69e404b83f2065a022c00101890056000901d12aa0c6c04c8dc517ca12a40c38365002a382a01ec001145500d65488b45081a239c3b3402f800229144ef81e104923ab2016c001013e01842d7816500260b5a00dd02b01a5004e000809f0b5e059463b807880170f6c2dc80dd17d100261ed8ffb18e5001e0fb813c80070fa40054001800e100c00383fb0012000c0778061007a024c00086bb0dc616ac0a88269039202541f6822108de067c5cc818d0d96021c02a8a7f0a5e2a0c48a8919028a068c4458dc91ade15447b58d110c1e06044104001800600f4049800101aa004c04a8019801e246a009c00701be054a003c00302c2001c0178003012600d4003400f922e363c7a78086800f04fc001800f00060024080800301aa0004049800700f2478c04340078006017404980d5063600240778005002600fc0038b5a8027000c02e80610126035418d800901de001405e800119fa023c19991ed024212840438f4f0a5e236446a88df1116342c6e48b451ade0264672818502fe16ac109860f08de018a003c0610a6e14e418d800901de035405e8001007e0a0c14e822f0a12006445e88c5082a001c22a8bc10f4a081c3d68ac30095003e00980098006052c004800300f201140308535001e03540ea801b007e26b433a805d000a0c6c001807900c214d43af80ed02ca32fc360891512262d14167810f021a042c7c08847049e0a242d685b100ae03340f88095005a09ba00dc0090006184c0b281c31e22312c136400f8006011439e801b007e19d40078124803700240018165008a018403c801b2192021a022c009000601e405b80d5010e47cc01f89ad000a19d40ea8001017608dc03f8b930a5e245448b82ad1a16363c04a825f01361c3c0408225060a0e5c079870b04f900f60018160803700240018079001e225c10d8094801710242244009800600240b08093135a312c043803f012a14bc36a8dfb0002011400d4009827e000c049800b00ba001401e8061001200fc04380198006075406a800101d216ac00c8cae8013187c33a80030636024c0438fd719fa0104090839700a2128402980c301924f2c10e829104d215cc0048263029e077465540518006024c06a81d512ba089408b80971629010630f80610636015c03381df0942014c9788205012a344c206833c807b000c049800b006b075406a8001010e32bc05d801991aa2d1403f400b8006002c009c1510201002e00180b700c2092c33e809300ba0014005803f02a202547b38915122e222c4188d8f1dfe004c090808700061b54076873d0a5e073465782bb0b5a1ae2009c0610032015a005c6bb0cea09cc0dd826903360aaa001c13f0006004c4fb872311ee2b54005803514b248bc52f815100aa072201ac003006a004c39188f11476002c1fd803d01be28b40288a1d064601043ce80f500f62e4c3ad85ab04d208844b6407b871a0774078815480830e341fd8cfd027630f42ea83711942346201ec61f0006004c4fb837f006a1c8c4778c0911e22d4451d800b12b227840458a470f3a094c7e980d90bae28b439188f7183e20442978047252200f423782df1bb60982009c003006a28ec00583fb12b2092c6e089ad18960e2c5cc8a2d14b22874227872311ee23bc47c8d8f183e2b546b7801314be260430986e11c8e0ca414340358806002a016c2d307d62e4c3a581dd02d20682005c003001600b401a925314be27dc0028a0b0e4a23dc0538a3b11f235bc4778a91183e363c4788bc116a20fac090831b12b228b429784bf11f601043ad85ab1a22183c13f806308de11d40ae811f040a03745f24063895e154428680dd0a8d010639288f71b1e14bc47d84bf11de2a444788bc105a60fac18d86a917261d2c15b82df02ee07740b486d1034203345f28a8d049a18741b581b322cd00d6001800b14be00145058959049600d451d872711e223dc5a88d8f15aa010452c89810dc2391c516852f20563e743fd82bb104a1ed432c9390808319d430f80050006282c01a872711de30244788b51147600b40058a5f12b228b40208a470f3a094c595807b014a09cc3228269040a018a052c0050e4e23e46b781210d521b1c15b833104d21b4c096854717c501ee0018a2d0a5e00b41cb807b04e6033a03dc2d307d61aa45c9874b05be077409c8141060a145c05240418cea3f5c30f831b000a33f402093d715f6) (ReplayFast.packedGroup 6 0x2402e809f012602e404a852f01da04840138d11023a22ac4548b85168a38640b1402783aa16ac0d68fe903ba0a9a012c093013e008c14680950cea02bc06c8cfd10da0cca011c675013e1b2c0ea8a73234e223c112809500be026a00ac00901260174076809f007e1b5400a80ef004601e465d89151226245c6858ae1170a363c1148d7b1c321d3403982ef070a1edc00b856b1045008e0048015020203bc049803f0daa02d402e809f004a015c01180610b5e036c18d822f01822fa458a83cd080e111c2228e3305f9008e004801500460402012c56300120054080803f01de024c36a805d01da027c090831b045e02f458a8415005e01842d7800b004a3cbc0bc85dd207e01cc0704025845e1b54013891512262b845c2822919621d340558615004a00f2013c6d51a92009c22a801b10ce241c57080d2805f0024011c03f013e021c02a811b169a035200ac24b0012008c030803300ae002402e80db013e16bc049803f0daa03b418d800b00623cbc0d880150bbe2364483802e8063027c02e85af01b60c6c5f483d90016024c01f86d501da00c435a80ab1a824bb448385df0bba104c4458ae1024a10442a98fcd058621a407f878d0cb900f62d786d500621ad42968dce80631b541778365070a009c42f891515c201d401840338012027c01180610b5e092c049803f0daa017407681210636002c043852f1e5e373c2ef86b50d6e047c1b2860f104e22bc4548d8f168a0132013cc9f225235242544023801200fc043852f0496024c36a805d01da027c019805700460254029802711ae244c0c482bb00e63e443da4023801200cc02b809f007e021c08d80d50a5e092c04986d500ba03b418d8015193e44a46a487630eca10cc15488d911ae237c4188b851ade21c43a6802305dd00ce0048093007e1b5402e809f00660a3404a40338012017418d8121013e00fc043811b01aa14bc2a0824b01261b540768015193e44a46a487630eca104421982a910c21ea446c88d711be01246e48b851ade008c02d4015810e14bc076809f122a244c48b8d0b170a363c00a8e190e9a062403987b4805f44a40194009827e002200ace1120f900260048005011202b405d8045002a022c066872711de23e45a28a91181235bc84e87630d9600f45fa807d2036058c090810b19be00bc29e8675009e01ea00ac045011202b418d8009000a19342b18015014e03d447b88ef1b1e307c5a28a91213a44a464f84550866219c412803d0a5e1f8429f807b009a1b2c8d3822522ce0dac09382fb117100562b180450012001404480ad0c9a048401e87230a5e23dc4778c1f168a42748948c9f08aa1eb4433853f009223bc5a28c9f213a44a42548a9111ee363c4788bc10242025c052810303ae427405d86310b5a082400a40978c3e162401a806323da4bc416280e5042e21b2044c13f000a0224022872711e223dc47788f9176a2e146c78b451ade025c498895b1b122e2c4fd8bf5123e019435b8743057232b2044c0050112011404b89e30e4a23e46b788ef168a23dc6c788f1170a24c44fd9129193e14bc54a80650b6a30dc63940af911e07dc4364089800a092c0048045012e24c439388f111ee23bc5c28d8f168a327c84e91290866209439789f913f614bc02686cb1f86355c04486a90219025e022872711e223bc5c28bc1168a2a44617813122521d340848065a13a12a476f836480671d3401940518e4a23bc5a280f3022e023a026c2bb02e61c42019c0ab0036031c068401b8e9a02ac1da8364801300cc00480bb015a025c0538723070e23bc548831b003601ec1179167020e0414026813f011d013639188ef168a23dc56a8d3b1a9208b43cd401b801200cc053824b027e025c39188f90fc623bc5a288f715aa363c0568387008a03cc07480f91a7610542098d490552176422a86030f5a219c02680af01a5002603280330d2e0024498813f1406273450589e31d8234ec17c822f11de177c2ee87150e2e2a443e5879a80130194019813f0d2e011400d805118d21b5469d8b4b035223c447b831b0bbe17742098b851b1e0024254874d00e60d92032c13f049600cc34b804500ca3f1450189cd1a562efc3928b4b082a104c2ee88f711de23e421984551b1e2b545a287e30f52219c17d82a9009a034c30180af86d204ca032c045049600cc34b81a90e4e23c44778b85168a38643a6909d00ca44a464f8edf1369019639388ef168a23dc6c786d5169601cc20980d08047136c2d990fb0e821aa427380230c0e01c42ea8169022900ce019812d027e02b41bd807b012e1c9447b8ad5245e02dc0328621063623bc548822f06de1ce40d98b4511e22f0405d804501e635248948e47196212a430a8511015e2f9402a8f3a825b00cc090813f003701140b3801b12623f1450189e31a562efc7608b4b045e177c2ee88f111ee23e4209845509522e146c78ad51ade219c81f807301a60d9429785b51899006e0b380510daa34ac00d405193de0c6c39280bd001223bc4078b45193e42744da86b500a1006e0b387250daa2d2c47888f711de23e45df8b851b1e2b545a28d6f0bbe177470c874d00e606a400d8574806704fc01940e58bfa2002019c24b006603e401e4033808a001412580331f8a280c5df8725169623dc4778d8f168a0bec4fd40d186ca1ed406887108067)) (q (ReplayFast.packedGroup 6 0x26c78b840d064644540da8455018e20243f488190056008401c400980021c9c02288f90fc623bc5488b4511ee363c4788847170a003c0048d3d018a3e4448d8e911e2e035c88a81b5002a10cc931872e80130114000872711f21f8c4778b4511e22e1400e926300124de493089210bba29fc1c1906a80130014000872711f21f8c00e926300ce01146b788ef18122d144788847170a003c30f80090e7e007c17a8735002238da00fc72711de2d144788b85006100760008727008a23bc5a288f1108e2e140078121002a498460a801e802b00141c6816d016a011430f8009079a005403581dd05e50056002817b071a05b4011806f0052051c17981db014100263a280c514fe103419186cb20490006002800f03961c944778b4511ee363c4788b850a8204fc02280011a7a1d0c2d583cd0316007400a863b0c7a158405880f71fd24de42ef85b30c02177400483d5057232b45064009801223e43f1926311de2d140174015800a002400e800f03961c9447780011a7a23c45c2874303160f342d5813f008a23e43f18b450a82005410c809d188602c407b84f924c61d1c05f803326f10056002803709f211fc3208014806f00140e58561024607d40464035800a3fa407b856108fe0bfa00ec0050012003c0e5872511de000469e88f1170a1d0c0c583cd0b5604fc02288f90fc62d142a0800d006e007410c84e9013a02c424080f724c64de403880338bbe16cc30085dd056200be1c282ef07ba1f442198a7f0dca00ca00ec005005e158401d81228003001409f8045168a1aa40068037007a007410c84e917322c049bc85d9000200d4930403d800a1aa409f80450c3e00bc324822126f21764000803b021e158201dc005011a21540ff886c806f00140e5861f0c8a190c1458aa3044208642408b99011a08ac09591430196157401b8080801b0014006803b007a5064017403d800a0fb442a81110ac100ee002861f0c8603ac0df8cfc806f15dc46e40338012289c4ed80e313e100c60898e908043089c14a400d8c4e01bc107800c801f04fc02880450042003c39388ef168a079a017c005090211fc31f801480430014010872511f21f8c4778b45001e42ac2ea82f7005e498c0188621006601b403583f9006e0d343548f6d03ee2e646e0802700aa190a01bc005003a086404e8b99214203ec11c40339fd20094033807f05d100c64788b85090e037a017c005016a23c45c2838d222600b403583f901e207748e382f2805b00b47f48024805b49a4011402980de18847f481471ed9009e939803b0905007e49088ef15222d14478840d003d0096002806f0c42051c9978f6d033600742748c450349008e002914100e201fc110800503a20d82010c0130e4a23e46b787e311de2d144788b85001e008493189d9144a364c7c8909d01fa1a72010c0130e4a23e43f1800f24c6121a00dc0050716087c2ac80f71fd20242007c00f142a005e9b18d3a801f1c940078009141e23e46b788f1170a2d4449a8a15018a0d3463982c101560f740c381830a964ee430787150a5e09da00acb99011a49c2007ca15141a2d2c00989cf0e4a23bc5a288f71b1e23c45c28935142a14bc69d82fb001e40742ef8047073a0192009c005071a162408c400f8daa449a005d1f90291002619b8005800a04fc004809300ba03b404f800f00c2004c0b28015063604dc005801b1a6200b200ac09f0b5e008404940138012004c08080ef013e003c03085af002a024c02e80ed063602f40058023004a015c06d801707b2009c12c8ca31a82241c2ef85dd111604947e682070f71009e03382e2804b002404f85af010e14bc6e786a904b22ec40cd80b28047002436581d5035a3fa41f48169157e3ac4014401781b616bc3a28be9120e1c6444585528027002404f800f00c216bc049805d01da005c03c81650636004c11a800b059e104c20a8163023a34cc1ec8544802f005433a8009013e003c03080b50126017418d800b002e0104004809f00ba024c14680950b5e0484043852f004609646518d4125da242c2ef85dd082635bc01b4023872e028c14f819b01661aa40e0840725d9005e011805c801f0024049805d01da027c2a080870a5e0094077800f00f205940138cbb121e2454489891712321ad435b88311b92225c5c28d8f1ade01f470c87111a220e1439f885f002e0cfc12b805a804f0024012809f002a021c049800f00f24bf406a8165020214bc30f80b500ba03b43658031004e0304040802f1a22047445481cf066a2e92017c5ab035a00bc35f85b7157d00c61f490fb155e3fa42408910801f002400a8087004a03bc080852f0126017404f831b017a00c40198057008e003c6e780af04b1003e04980870a5e0174076809f0b6616d4057825901aa32bc45f800f11b20f643b187651b921c4c25b4033810e14bc04f85890066373c354825917624e744478243035d00ce2c485ab01ca3f8412e40318012024c05781d4804b002400a80870a5e024c02e80ed013e009403c8165063600c465d8915122624646858897170a35bc70c874d0c1a3cf413f811f021602a4163869c8063002402e8015004a059404f809300f202e404a8675010e187c36581d501061d6487d802700ae0204085802f1a2222b44548d0b112e2e943df9166805f07542d5855d1fc206b45678fe8804f) (q (ReplayFast.packedGroup 5 0x2c0008093012a021c00680610b5e001c03c8165212a3052003c003001233f4015802f000e07dc31d802900d6033c0e2400d8006189c00686bd1fd20094010812b006600d2004c0030012009a001c13f0002002c01f80870006046c06a4003800200fc0438093000621dc03c4003800200fc00a80ef045e015401880930daa0044030800f007202d40cd829f062e00ec03f81990326012c001400f8002002c007803f010e024c36a80951ece244c48b8919170a363c6b78189061216bc07e8d1080230004009802d00ae04ac1be801100720a7a00ac00b001e00040118093002a006c030814d007e02547b389130daa24545708e47170a0c4432c800b170a16bc65186a912d900460008095029a4b3a007c00101d9002e04f8001827e007400580010046023c0088a8b0191002e00780010016008c755400f801e00760008017803a33f2007c017001e1c9447b8ad51b1e23c44638b8500020e844ac8a5924be297c4c08d3d0e862a943438e97224e062c14984df025d005e007872511de2d147ed84070002002c00b8023006e007c03b80b5085100ee31081470d7a01a44ce8197098604a2007c00f000100460008023002100e620c82a5006d00165a18004806f23440024033813a0012018c0eb000900be61e8004805b1d1c002402b97320012014c1bf0009009e0b68004804b4504002402398960012010c0f70009007e5408004803b0cac002401787ca001200ac21f00090046002832b0c42080492883b0801f366c002400b800a00041f2832b071a0d6c1ac80430e3d000609f800b00020074000800b008a1c8c47888f711de2e1460f8b45035624847618f911b262ef4032400b800a00041ba80b50016187c0e5867502da2d4c10f8afb001e002416884f908c201c48a08247062a4374222400b808a0004005872311de2d1485585d900220e044ea4011800a0114000800b06ea005439188f1170a087c00b8011003e328c01686210d5201b403580270c91005e022872311de2d1447b8d8f0496006c0c7400b808a008439188ef168a48d4005840d002d0086002804507221c8c00f8a6d000a0e443918045003e23bc5a290ab0baa087c000837501ce19249398021004a23240cb91e1258d008639180450d3e007e88980dc803b0dfc03d40158702029a008c38113a5003e00286750501000609f8001011e018c39288f111de211c5a28a911f22030c191891b01363c5c04c8b21075a02143f6881f064600e40f48295056a016480f4009800a187c33a8a6d0501000609f80010e4e23bc5488b4511ee363c4788847170a011400486a90e861d040628c6507aa3e447a78e9114fe) (ReplayFast.packedGroup 1 0x9f8003002e000404a8001000a001c00c8092800b001400080d4800f0014005800104b100160018005027e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h32 h44 h45 h48 h52 h56 h58 h59 h61 h64 h91 h96 h100 h105 h112 h114 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z837 65),(R Z4054 u45 45),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1525,(R u48 Z2439 48)⟩,⟨⟨(R u7 Z296 7),Z3697,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1001,(R u114 Z1736 114),Z2710⟩,⟨⟨Z473,Z3873,Z473,Z473⟩,(R u71 Z1156 71),(R u7 Z1962 7),(R Z2856 u120 120)⟩,⟨⟨(R u6 Z644 6),(R Z3962 u45 45),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1385 27),(R (R Z2220 u105 105) u123 123),(R u96 Z3294 96)⟩⟩,⟨⟨⟨Z35,Z3536,Z35,Z35⟩,⟨(R u114 Z889 114),(R Z4103 u100 100),(R u114 Z889 114),(R u114 Z889 114)⟩,(R u96 Z1570 96),(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3750,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1041,Z1786,(R Z2748 u125 125)⟩,⟨⟨Z527,Z3898,Z527,Z527⟩,(R u57 Z1226 57),Z2005,Z3052⟩,⟨⟨Z682,Z3984,Z682,Z682⟩,Z1428,(R (R Z2323 u105 105) u125 125),Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3578,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z4127,Z937,Z937⟩,(R u96 Z1633 96),(R u114 Z2586 114)⟩,⟨⟨(R u65 Z399 65),Z3789,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1077 6),(R (R Z1878 u5 5) u45 45),Z2787⟩,⟨⟨Z563,Z3919,Z563,Z563⟩,(R Z1292 u58 58),Z2117,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4010,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1471,Z2362,Z3385⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3641,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z977 u52 52),Z4165,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u65 Z1670 65),Z2626⟩,⟨⟨Z443,Z3832,Z443,Z443⟩,(R u7 Z1122 7),(R u6 Z1915 6),Z2819⟩,⟨⟨Z609,Z3942,Z609,Z609⟩,(R Z1321 u122 122),(R (R Z2168 u105 105) u122 122),Z3231⟩,⟨⟨Z792,Z4031,Z792,Z792⟩,(R Z1504 u32 32),Z2399,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3501,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z4061,Z856,Z856⟩,(R u27 Z1545 27),(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨(R u71 Z302 71),Z3708,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1006,Z1749,(R Z2724 u61 61)⟩,⟨⟨Z481,Z3877,Z481,Z481⟩,(R u56 Z1170 56),(R u7 Z1971 7),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u6 Z651 6),Z3970,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1395,Z2253,Z3317⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3548,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z902,(R Z4110 u100 100),Z902,Z902⟩,(R u96 Z1614 96),(R u121 Z2528 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3758,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1051 u69 69),(R Z1796 u100 100),Z2753⟩,⟨⟨Z533,Z3903,Z533,Z533⟩,(R u57 Z1235 57),(R u48 Z2022 48),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z694 7),(R Z3992 u100 100),(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1451 u61 61),(R (R Z2328 u105 105) u125 125),Z3351⟩⟩,⟨⟨⟨Z162,Z3593,Z162,Z162⟩,⟨(R Z950 u91 91),(R Z4134 u45 45),(R Z950 u91 91),(R Z950 u91 91)⟩,(R u96 Z1637 96),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u65 Z411 65),Z3805,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1093 70),Z1883,(R Z2803 u120 120)⟩,⟨⟨Z571,Z3927,Z571,Z571⟩,Z1296,(R (R Z2138 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4014,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1479 u125 125),Z2374,Z3403⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3651,(R u70 Z276 70),(R u70 Z276 70)⟩,Z982,(R u65 Z1682 65),(R Z2642 u123 123)⟩,⟨⟨Z451,Z3839,Z451,Z451⟩,(R u7 Z1129 7),(R u6 Z1923 6),Z2824⟩,⟨⟨Z616,Z3946,Z616,Z616⟩,(R u27 Z1339 27),Z2188,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4037,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1510 96),Z2420,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3512,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z872,Z4080,Z872,Z872⟩,Z1550,Z2488⟩,⟨⟨(R u71 Z310 71),Z3715,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1022,Z1757,Z2729⟩,⟨⟨Z496,Z3881,Z496,Z496⟩,(R u96 Z1191 96),(R u7 Z1978 7),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u70 Z667 70),Z3976,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,(R (R Z2271 u100 100) u112 112),Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3566,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z909 27),(R Z4114 u45 45),(R u27 Z909 27),(R u27 Z909 27)⟩,(R u96 Z1621 96),(R u114 Z2568 114)⟩,⟨⟨(R u1 Z373 1),Z3762,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1057,(R Z1821 u44 44),Z2761⟩,⟨⟨(R Z551 u44 44),Z3907,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 Z1260 121),(R (R (R Z2062 u100 100) u112 112) u120 120),Z3097⟩,⟨⟨(R u7 Z701 7),Z3996,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1455,(R u48 Z2342 48),Z3372⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3603,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z956,(R Z4139 u45 45),Z956,Z956⟩,(R u1 Z1644 1),Z2610⟩,⟨⟨Z425,Z3818,Z425,Z425⟩,(R u70 Z1102 70),Z1890,(R u56 Z2809 56)⟩,⟨⟨Z577,Z3933,Z577,Z577⟩,Z1301,(R (R Z2143 u44 44) u58 58),Z3204⟩,⟨⟨(R u48 Z743 48),(R Z4020 u100 100),(R u48 Z743 48),(R u48 Z743 48)⟩,Z1487,(R Z2379 u112 112),Z3415⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3656,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z990,Z1695,(R Z2646 u123 123)⟩,⟨⟨Z459,Z3859,Z459,Z459⟩,(R u71 Z1142 71),(R u70 Z1938 70),Z2845⟩,⟨⟨Z625,Z3952,Z625,Z625⟩,(R (R u27 Z1347 27) u59 59),(R (R Z2195 u44 44) u59 59),Z3247⟩,⟨⟨Z814,Z4043,Z814,Z814⟩,Z1514,Z2425,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3519,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z880 114),Z4087,(R u114 Z880 114),(R u114 Z880 114)⟩,(R u96 Z1562 96),(R u57 Z2505 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3721,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1034,Z1769,Z2739⟩,⟨⟨(R Z521 u91 91),Z3885,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1216,(R u71 Z2000 71),(R u57 Z2928 57)⟩,⟨⟨(R u70 Z674 70),Z3980,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1419 96),Z2304,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3572,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,Z4121,Z921,Z921⟩,(R u96 Z1627 96),(R u114 Z2577 114)⟩,⟨⟨(R u1 Z383 1),Z3774,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1071 6),(R (R Z1825 u44 44) u52 52),(R Z2778 u50 50)⟩,⟨⟨Z556,(R Z3915 u100 100),Z556,Z556⟩,Z1275,(R u57 Z2074 57),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z714 71),Z4004,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1462,Z2348,Z3378⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3629,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z968,Z4157,Z968,Z968⟩,(R u1 Z1653 1),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z434,Z3828,Z434,Z434⟩,(R u7 Z1113 7),(R Z1901 u69 69),(R u56 Z2813 56)⟩,⟨⟨Z583,Z3937,Z583,Z583⟩,(R Z1317 u122 122),Z2161,(R Z3208 u125 125)⟩,⟨⟨(R u96 Z768 96),Z4026,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1499,(R u48 Z2388 48),Z3427⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3663,(R u7 Z292 7),(R u7 Z292 7)⟩,Z996,(R Z1718 u50 50),(R u114 Z2688 114)⟩,⟨⟨Z468,Z3863,Z468,Z468⟩,(R u71 Z1150 71),(R u70 Z1950 70),Z2850⟩,⟨⟨(R u6 Z635 6),Z3958,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1378 27),Z2214,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u65 Z828 65),Z4049,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1519 96),(R Z2431 u112 112),Z3477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3491,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z840,Z4057,Z840,Z840⟩,Z1526,(R u48 Z2444 48)⟩,⟨⟨(R u7 Z297 7),Z3699,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1002,(R Z1741 u100 100),Z2713⟩,⟨⟨Z474,Z3874,Z474,Z474⟩,Z1158,(R u7 Z1965 7),(R Z2857 u120 120)⟩,⟨⟨(R u6 Z647 6),Z3967,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1389,(R Z2221 u123 123),(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3540,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z892,(R (R Z4104 u45 45) u100 100),Z892,Z892⟩,Z1575,(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3754,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1043,Z1789,(R Z2750 u125 125)⟩,⟨⟨Z528,Z3900,Z528,Z528⟩,(R u57 (R u27 Z1229 27) 57),(R u48 Z2016 48),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z686,Z3987,Z686,Z686⟩,Z1430,(R (R Z2325 u105 105) u125 125),Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3579,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z945 u91 91),Z4129,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u96 Z1634 96),(R (R u114 Z2588 114) u122 122)⟩,⟨⟨(R u65 Z402 65),Z3791,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1086 70),Z1879,Z2788⟩,⟨⟨Z566,Z3920,Z566,Z566⟩,(R Z1293 u58 58),Z2122,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4011,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1476 u125 125),Z2363,Z3386⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3642,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z978,Z4166,Z978,Z978⟩,(R u65 Z1673 65),Z2630⟩,⟨⟨Z446,Z3833,Z446,Z446⟩,(R u7 Z1124 7),(R u6 Z1918 6),Z2820⟩,⟨⟨Z610,Z3943,Z610,Z610⟩,(R u27 Z1327 27),Z2170,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z795 1),Z4032,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1505 u32 32),Z2401,Z3437⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3505,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z868 u50 50),Z4062,(R Z868 u50 50),(R Z868 u50 50)⟩,(R u27 Z1546 27),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u71 Z303 71),Z3710,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1009,Z1751,(R Z2725 u61 61)⟩,⟨⟨(R u27 Z484 27),Z3878,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u56 Z1176 56),(R u7 Z1973 7),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u6 Z653 6),Z3973,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1412 96),Z2259,Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3550,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z903 27),(R Z4111 u100 100),(R u27 Z903 27),(R u27 Z903 27)⟩,(R u96 Z1617 96),(R u121 Z2529 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3759,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1053 u69 69),(R Z1797 u100 100),(R u56 Z2755 56)⟩,⟨⟨Z538,Z3904,Z538,Z538⟩,(R u121 Z1249 121),(R u56 Z2023 56),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z695 7),Z3993,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1452 u61 61),Z2329,Z3352⟩⟩,⟨⟨⟨Z163,Z3596,Z163,Z163⟩,⟨Z951,(R Z4135 u45 45),Z951,Z951⟩,(R u96 Z1638 96),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R Z417 u105 105),Z3806,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u70 Z1095 70),Z1884,Z2806⟩,⟨⟨Z574,Z3928,Z574,Z574⟩,Z1297,(R (R Z2140 u44 44) u58 58),Z3198⟩,⟨⟨(R u71 Z732 71),Z4015,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1480 u125 125),(R Z2376 u112 112),Z3410⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3652,(R u70 Z277 70),(R u70 Z277 70)⟩,Z983,(R u65 Z1685 65),Z2643⟩,⟨⟨Z453,Z3840,Z453,Z453⟩,(R u7 Z1130 7),(R u6 Z1924 6),Z2832⟩,⟨⟨Z618,Z3947,Z618,Z618⟩,(R (R u27 Z1344 27) u59 59),(R (R Z2191 u44 44) u59 59),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u1 Z806 1),Z4038,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1511 96),Z2421,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3514,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,(R Z4081 u45 45),Z873,Z873⟩,(R u27 Z1552 27),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z311 71),Z3716,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1025 u5 5),Z1760,Z2730⟩,⟨⟨Z504,Z3882,Z504,Z504⟩,(R u96 Z1194 96),(R u71 Z1993 71),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u70 Z668 70),Z3977,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1416,(R Z2272 u112 112),Z3323⟩⟩,⟨⟨⟨Z88,Z3568,Z88,Z88⟩,⟨Z911,Z4117,Z911,Z911⟩,(R u96 Z1622 96),(R u114 Z2570 114)⟩,⟨⟨(R u1 Z376 1),Z3763,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1063 6),(R Z1822 u52 52),Z2762⟩,⟨⟨(R Z552 u44 44),Z3908,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 Z1261 121),(R (R (R Z2063 u100 100) u112 112) u120 120),Z3098⟩,⟨⟨(R u7 Z703 7),(R Z3997 u45 45),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1457,(R u48 Z2343 48),Z3373⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3610,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z957,Z4153,Z957,Z957⟩,(R u1 Z1647 1),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z428,Z3823,Z428,Z428⟩,(R u70 Z1103 70),Z1892,(R u56 Z2810 56)⟩,⟨⟨Z578,Z3934,Z578,Z578⟩,Z1303,Z2154,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u48 Z746 48),Z4021,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1488,(R Z2381 u112 112),Z3417⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3658,(R u7 Z285 7),(R u7 Z285 7)⟩,Z992,Z1698,(R u114 Z2675 114)⟩,⟨⟨Z460,Z3860,Z460,Z460⟩,(R u71 Z1144 71),(R u70 Z1940 70),Z2846⟩,⟨⟨(R Z627 u69 69),(R Z3955 u100 100),(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u27 Z1348 27) u59 59),Z2201,Z3257⟩,⟨⟨(R u65 Z821 65),Z4045,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1516,Z2427,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3521,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z4088,Z882,Z882⟩,(R u96 Z1563 96),(R u57 Z2506 57)⟩,⟨⟨Z315,Z3722,Z315,Z315⟩,Z1035,Z1772,Z2742⟩,⟨⟨(R Z524 u91 91),Z3886,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z2002 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z676 70),Z3981,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1420 96),Z2306,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3574,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,Z4122,Z925,Z925⟩,(R u96 Z1628 96),(R u114 Z2579 114)⟩,⟨⟨(R u1 Z386 1),Z3784,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1073 6),Z1852,(R u114 Z2784 114)⟩,⟨⟨Z557,(R Z3916 u100 100),Z557,Z557⟩,Z1281,(R u57 Z2078 57),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z717 71),Z4005,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1465,(R Z2354 u45 45),Z3380⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3632,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z973 u52 52),Z4159,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1655 1),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z437,Z3829,Z437,Z437⟩,(R u7 Z1116 7),Z1905,(R u56 Z2814 56)⟩,⟨⟨Z592,Z3938,Z592,Z592⟩,(R Z1318 u122 122),(R (R Z2164 u105 105) u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u96 Z771 96),Z4027,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1500,(R u48 Z2389 48),Z3432⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3665,(R u7 Z293 7),(R u7 Z293 7)⟩,Z998,Z1724,(R (R Z2698 u100 100) u120 120)⟩,⟨⟨Z469,Z3864,Z469,Z469⟩,(R u71 Z1152 71),(R u70 Z1951 70),(R Z2853 u120 120)⟩,⟨⟨(R u6 Z638 6),Z3959,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1379 27),(R (R Z2217 u105 105) u123 123),(R Z3261 u125 125)⟩,⟨⟨(R u65 Z830 65),(R Z4051 u100 100),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1520 96),(R Z2432 u112 112),Z3479⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,Z4058,Z845,Z845⟩,Z1532,(R u48 Z2450 48)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3701,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1003,Z1746,(R Z2721 u61 61)⟩,⟨⟨(R u27 Z477 27),Z3875,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1163,(R u7 Z1967 7),(R u56 Z2862 56)⟩,⟨⟨(R u6 Z648 6),Z3968,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1390,(R (R Z2222 u105 105) u123 123),(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3545,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,(R Z4107 u100 100),Z898,Z898⟩,Z1576,(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3756,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1045,(R Z1794 u100 100),(R Z2751 u125 125)⟩,⟨⟨Z529,Z3901,Z529,Z529⟩,(R u57 (R u27 Z1231 27) 57),(R u56 Z2017 56),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z688 7),Z3988,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1431,(R Z2326 u125 125),Z3339⟩⟩,⟨⟨⟨Z141,Z3589,Z141,Z141⟩,⟨(R Z948 u91 91),Z4130,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u96 Z1635 96),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨(R u65 Z405 65),Z3792,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1089 70),Z1880,(R u114 Z2796 114)⟩,⟨⟨Z568,(R Z3921 u45 45),Z568,Z568⟩,(R Z1294 u58 58),Z2124,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4012,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1477 u125 125),Z2365,Z3388⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3644,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z979,Z4167,Z979,Z979⟩,(R u65 Z1676 65),Z2632⟩,⟨⟨Z448,Z3835,Z448,Z448⟩,(R u7 Z1126 7),(R u6 Z1920 6),Z2821⟩,⟨⟨Z612,Z3944,Z612,Z612⟩,(R u27 Z1334 27),Z2181,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4034,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1508 96),(R Z2408 u45 45),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3509,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z870 u50 50),(R Z4078 u100 100),(R Z870 u50 50),(R Z870 u50 50)⟩,(R u27 Z1547 27),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u71 Z308 71),Z3712,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1013,Z1752,(R Z2726 u61 61)⟩,⟨⟨(R u27 Z490 27),Z3879,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1184 u32 32),(R u7 Z1976 7),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u70 Z661 70),Z3974,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1413 96),Z2265,Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3563,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,(R Z4112 u100 100),Z905,Z905⟩,(R u96 Z1618 96),(R u121 Z2531 121)⟩,⟨⟨Z368,Z3760,Z368,Z368⟩,(R Z1055 u69 69),Z1800,(R u56 Z2756 56)⟩,⟨⟨Z541,Z3905,Z541,Z541⟩,(R u121 Z1251 121),(R u56 (R u48 Z2025 48) 56),Z3095⟩,⟨⟨(R u7 Z697 7),Z3994,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1453 u61 61),(R u48 Z2340 48),Z3353⟩⟩,⟨⟨⟨Z164,Z3598,Z164,Z164⟩,⟨Z952,(R Z4137 u45 45),Z952,Z952⟩,(R u96 Z1639 96),Z2594⟩,⟨⟨Z421,Z3810,Z421,Z421⟩,(R u70 Z1099 70),Z1886,(R u56 Z2807 56)⟩,⟨⟨Z575,Z3929,Z575,Z575⟩,Z1298,(R (R Z2141 u44 44) u58 58),Z3199⟩,⟨⟨Z735,Z4016,Z735,Z735⟩,Z1481,(R Z2377 u112 112),Z3412⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3653,(R u70 Z278 70),(R u70 Z278 70)⟩,Z984,(R Z1687 u105 105),(R Z2644 u123 123)⟩,⟨⟨Z454,Z3854,Z454,Z454⟩,Z1132,(R u6 Z1925 6),Z2843⟩,⟨⟨Z619,Z3948,Z619,Z619⟩,(R (R u27 Z1345 27) u59 59),(R (R Z2193 u44 44) u59 59),Z3245⟩,⟨⟨(R u1 Z808 1),(R Z4039 u45 45),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1512,Z2422,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3515,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u114 Z875 114),Z4084,(R u114 Z875 114),(R u114 Z875 114)⟩,(R u27 Z1553 27),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z312 71),Z3718,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1027 u5 5),Z1763,Z2736⟩,⟨⟨Z507,Z3883,Z507,Z507⟩,(R u96 Z1200 96),(R u71 Z1997 71),(R u57 Z2926 57)⟩,⟨⟨(R u70 Z670 70),Z3978,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,(R (R Z2274 u100 100) u112 112),Z3324⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3569,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z913 27),Z4118,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u96 Z1623 96),(R u114 Z2571 114)⟩,⟨⟨(R u1 Z377 1),Z3767,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1065 6),(R (R Z1823 u44 44) u52 52),(R u56 Z2767 56)⟩,⟨⟨(R Z553 u44 44),Z3911,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1263 u91 91),(R u57 Z2067 57),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u7 Z704 7),(R Z3998 u45 45),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1459,(R u48 Z2345 48),Z3375⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3613,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z959,Z4155,Z959,Z959⟩,(R u1 Z1649 1),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z431,Z3826,Z431,Z431⟩,Z1105,Z1895,(R u56 Z2811 56)⟩,⟨⟨Z579,Z3935,Z579,Z579⟩,Z1306,Z2156,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u48 Z752 48),Z4022,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1490,Z2382,Z3424⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3660,(R u7 Z286 7),(R u7 Z286 7)⟩,Z993,Z1704,(R u114 Z2677 114)⟩,⟨⟨Z463,Z3861,Z463,Z463⟩,(R u71 Z1146 71),(R u70 Z1941 70),Z2847⟩,⟨⟨(R Z628 u69 69),(R Z3956 u100 100),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,Z2203,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4046,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1517,(R Z2429 u112 112),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3522,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u114 Z884 114),Z4089,(R u114 Z884 114),(R u114 Z884 114)⟩,(R u96 Z1564 96),(R Z2511 u50 50)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3724,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1037,Z1783,Z2745⟩,⟨⟨(R Z525 u91 91),Z3896,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u57 Z1223 57),(R u71 Z2003 71),(R u121 Z2943 121)⟩,⟨⟨(R u70 Z677 70),Z3982,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1421,Z2311,Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3575,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,(R Z4123 u45 45),Z928,Z928⟩,(R u96 Z1629 96),(R u114 Z2580 114)⟩,⟨⟨Z391,Z3786,Z391,Z391⟩,(R u6 Z1074 6),Z1855,(R u114 Z2785 114)⟩,⟨⟨Z560,Z3917,Z560,Z560⟩,Z1286,(R u57 Z2080 57),Z3158⟩,⟨⟨(R u71 Z720 71),Z4006,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1466,Z2360,Z3382⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3633,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z975 u52 52),Z4160,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1656 1),(R Z2620 u59 59)⟩,⟨⟨Z440,Z3830,Z440,Z440⟩,(R u7 Z1118 7),(R u6 Z1912 6),(R u56 Z2815 56)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3940,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R Z1319 u122 122),(R (R Z2166 u105 105) u122 122),(R Z3210 u122 122)⟩,⟨⟨(R u96 Z777 96),Z4029,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1502 u32 32),(R u48 Z2390 48),Z3433⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3670,(R u7 Z294 7),(R u7 Z294 7)⟩,Z999,(R u114 Z1725 114),Z2700⟩,⟨⟨Z471,Z3866,Z471,Z471⟩,(R u71 Z1153 71),Z1952,(R Z2854 u120 120)⟩,⟨⟨(R u6 Z641 6),Z3960,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1383 27),(R Z2218 u105 105),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z832 65),Z4052,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1522 96),(R Z2433 u112 112),Z3483⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3500,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,Z4060,Z847,Z847⟩,Z1534,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨(R u71 Z301 71),Z3707,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1004,Z1748,(R Z2722 u61 61)⟩,⟨⟨(R u27 Z480 27),Z3876,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u56 Z1167 56),(R u7 Z1968 7),(R u56 Z2863 56)⟩,⟨⟨(R u6 Z650 6),Z3969,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1391,Z2252,(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3546,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z900 27),(R Z4108 u100 100),(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1586 u91 91),(R u121 Z2525 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3757,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1048,(R Z1795 u100 100),(R Z2752 u125 125)⟩,⟨⟨Z532,Z3902,Z532,Z532⟩,(R u57 (R u27 Z1232 27) 57),(R u56 (R u48 Z2019 48) 56),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z691 7),(R Z3991 u100 100),(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1450 u61 61),(R (R Z2327 u105 105) u125 125),Z3341⟩⟩,⟨⟨⟨Z161,Z3591,Z161,Z161⟩,⟨(R Z949 u91 91),Z4131,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u96 Z1636 96),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R u65 Z408 65),Z3803,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1091 70),Z1881,(R u114 Z2797 114)⟩,⟨⟨Z569,(R Z3922 u45 45),Z569,Z569⟩,(R Z1295 u58 58),Z2126,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u71 Z729 71),Z4013,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1478 u125 125),Z2372,Z3390⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3645,(R u70 Z275 70),(R u70 Z275 70)⟩,Z981,(R u65 Z1679 65),(R Z2641 u123 123)⟩,⟨⟨Z450,Z3837,Z450,Z450⟩,(R u7 Z1127 7),(R u6 Z1921 6),Z2823⟩,⟨⟨Z613,Z3945,Z613,Z613⟩,(R u27 Z1336 27),Z2185,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z802 1),(R Z4036 u100 100),(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1509 96),Z2419,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3510,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z871 u50 50),Z4079,(R Z871 u50 50),(R Z871 u50 50)⟩,Z1549,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨(R u71 Z309 71),Z3713,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1019,Z1754,Z2727⟩,⟨⟨(R u27 Z493 27),Z3880,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1190,(R u7 Z1977 7),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u70 Z664 70),Z3975,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1414 96),(R (R Z2270 u100 100) u112 112),Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3564,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z907 27),Z4113,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u96 Z1620 96),(R u121 Z2532 121)⟩,⟨⟨(R u1 Z370 1),Z3761,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1056 u69 69),(R (R Z1820 u44 44) u52 52),(R u56 Z2757 56)⟩,⟨⟨(R Z550 u44 44),Z3906,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u121 Z1252 121),(R u56 (R u48 Z2028 48) 56),Z3096⟩,⟨⟨(R u7 Z700 7),Z3995,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1454 u61 61),(R u48 Z2341 48),Z3357⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3602,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z954,(R Z4138 u45 45),Z954,Z954⟩,Z1640,Z2606⟩,⟨⟨Z424,Z3816,Z424,Z424⟩,(R u70 Z1100 70),Z1889,(R u56 Z2808 56)⟩,⟨⟨Z576,Z3930,Z576,Z576⟩,Z1300,(R Z2142 u58 58),Z3200⟩,⟨⟨Z739,Z4018,Z739,Z739⟩,Z1486,(R Z2378 u112 112),Z3413⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3654,(R u70 Z279 70),(R u70 Z279 70)⟩,Z986,Z1693,(R Z2645 u123 123)⟩,⟨⟨Z457,Z3858,Z457,Z457⟩,(R u71 Z1139 71),Z1926,Z2844⟩,⟨⟨Z622,Z3951,Z622,Z622⟩,(R (R u27 Z1346 27) u59 59),(R (R Z2194 u44 44) u59 59),Z3246⟩,⟨⟨(R u1 Z811 1),Z4042,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1513,Z2424,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 Z878 114),Z4085,(R u114 Z878 114),(R u114 Z878 114)⟩,(R Z1558 u32 32),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z313 71),Z3719,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1032,Z1768,Z2738⟩,⟨⟨Z513,Z3884,Z513,Z513⟩,(R Z1212 u120 120),(R u71 Z1999 71),(R u57 Z2927 57)⟩,⟨⟨(R u70 Z673 70),Z3979,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1418 96),(R (R Z2275 u100 100) u112 112),Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3570,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z916 27),Z4120,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u96 Z1626 96),(R u114 Z2573 114)⟩,⟨⟨(R u1 Z379 1),Z3773,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1067 6),(R (R Z1824 u44 44) u52 52),(R u56 Z2768 56)⟩,⟨⟨Z554,Z3912,Z554,Z554⟩,Z1269,(R u57 Z2072 57),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u7 Z706 7),Z4003,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1460,Z2346,Z3376⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3620,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z963,Z4156,Z963,Z963⟩,(R u1 Z1650 1),(R Z2617 u52 52)⟩,⟨⟨Z433,Z3827,Z433,Z433⟩,Z1110,(R Z1900 u69 69),(R u56 Z2812 56)⟩,⟨⟨Z580,Z3936,Z580,Z580⟩,Z1312,Z2158,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z760 u32 32),(R Z4023 u45 45),(R Z760 u32 32),(R Z760 u32 32)⟩,Z1491,(R u48 Z2387 48),Z3425⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3661,(R u7 Z287 7),(R u7 Z287 7)⟩,Z995,(R Z1716 u50 50),Z2682⟩,⟨⟨Z466,Z3862,Z466,Z466⟩,(R u71 Z1148 71),(R u70 Z1949 70),Z2849⟩,⟨⟨Z633,Z3957,Z633,Z633⟩,(R u27 Z1377 27),Z2205,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u65 Z826 65),Z4047,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1518 96),(R Z2430 u112 112),Z3475⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3524,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u114 Z886 114),(R Z4102 u100 100),(R u114 Z886 114),(R u114 Z886 114)⟩,(R u96 Z1569 96),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3746,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1039,Z1784,(R Z2747 u125 125)⟩,⟨⟨(R Z526 u91 91),Z3897,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u57 Z1225 57),(R u71 Z2004 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u70 Z679 70),Z3983,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1425 u91 91),Z2317,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3577,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z931,Z4126,Z931,Z931⟩,(R u96 Z1631 96),(R u114 Z2583 114)⟩,⟨⟨(R u65 Z396 65),Z3787,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1076 6),(R (R Z1874 u5 5) u45 45),(R u114 Z2786 114)⟩,⟨⟨Z562,Z3918,Z562,Z562⟩,(R Z1291 u58 58),(R Z2086 u45 45),Z3178⟩,⟨⟨(R u71 Z721 71),Z4009,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1468,Z2361,Z3384⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3635,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z976 u52 52),Z4161,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1661,Z2623⟩,⟨⟨Z442,Z3831,Z442,Z442⟩,(R u7 Z1120 7),(R u6 Z1914 6),Z2817⟩,⟨⟨Z607,Z3941,Z607,Z607⟩,(R Z1320 u122 122),(R (R Z2167 u105 105) u122 122),Z3211⟩,⟨⟨(R Z787 u112 112),Z4030,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1503 u32 32),(R u48 Z2392 48),Z3434⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3675,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1000,(R u114 Z1727 114),Z2707⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,(R u71 Z1155 71),Z1958,(R Z2855 u120 120)⟩,⟨⟨(R u6 Z642 6),(R Z3961 u45 45),(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1384 27),(R (R Z2219 u105 105) u123 123),Z3291⟩,⟨⟨(R u65 Z835 65),Z4053,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1523 96),(R u48 Z2437 48),Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
