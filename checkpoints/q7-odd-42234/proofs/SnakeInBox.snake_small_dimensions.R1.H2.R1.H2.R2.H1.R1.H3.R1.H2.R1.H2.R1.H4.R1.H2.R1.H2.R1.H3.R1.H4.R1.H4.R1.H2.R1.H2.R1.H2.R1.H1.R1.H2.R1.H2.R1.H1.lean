import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 111225898279995991999184976) (lf 548869) (lf 548869)) (node (lf 100617059377319) (lf 3375485) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956079) (lf 123709622509721)) (node (node (lf 1433735) (lf 140203773386943) (lf 1433735) (lf 1433735)) (node (lf 4094042157) (lf 12483354682) (lf 4094042157) (lf 4094042157)) (lf 5033746499) (lf 69825498701903)) (node (node (lf 84628054252200188107210772) (lf 3326217) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1466515) (lf 123155503644696) (lf 1466515) (lf 1466515)) (lf 8560262142083443769540) (lf 13134568226422339960868)) (node (node (lf 10805829783) (lf 3178821) (lf 10805829783) (lf 10805829783)) (node (lf 12953526441) (lf 131954818023496) (lf 12953526441) (lf 12953526441)) (lf 8781650092566125297862) (lf 131407411962027))) (node (node (node (lf 565253) (lf 8892402629997261095088) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582308) (lf 1089543) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200686117023) (lf 52233044189259)) (node (node (lf 1812127763) (lf 70927023611969) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 1917063) (lf 3288719403) (lf 3288719403)) (lf 918844288368394372) (lf 140202833862863)) (node (node (lf 50031738740763) (lf 3277079) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366442500260) (lf 126455112319016) (lf 103366442500260) (lf 103366442500260)) (lf 120410416439491) (lf 1071984270166999238)) (node (node (lf 53330676293661) (lf 3424599) (lf 53330676293661) (lf 53330676293661)) (node (lf 11584834534455803985946) (lf 15705260122) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8265082710607389065360) (lf 132507057873069))) (node (node (node (lf 79790579942186610048679940) (lf 136904835801273) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716705222793) (lf 13422362629) (lf 101716705222793) (lf 101716705222793)) (lf 35738356162593) (lf 122060489179290)) (node (node (lf 1253525) (lf 141304358969569) (lf 1253525) (lf 1253525)) (node (lf 16040452263) (lf 12483436602) (lf 16040452263) (lf 16040452263)) (lf 127008023060679) (lf 70925010329693)) (node (node (lf 981886983818403986) (lf 3375401) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015777091751) (lf 136351656640566) (lf 105015777091751) (lf 105015777091751)) (lf 14027432139) (lf 66528037642341)) (node (node (lf 2885984291) (lf 3490145) (lf 2885984291) (lf 2885984291)) (node (lf 1548349) (lf 16912449636) (lf 1548349) (lf 1548349)) (lf 52232775720983) (lf 69826572574767))) (node (node (node (lf 1286277) (lf 140754468831452) (lf 1286277) (lf 1286277)) (node (lf 129205167038635) (lf 16643981317) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744801) (lf 15101305037)) (node (node (lf 118208171548823) (lf 3162371) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751783085) (lf 1917073) (lf 106114751783085) (lf 106114751783085)) (lf 99135164195684672269221896) (lf 141302345474209)) (node (node (lf 14832378013) (lf 3178809) (lf 14832378013) (lf 14832378013)) (node (lf 66524279136281) (lf 117660629778496) (lf 66524279136281) (lf 66524279136281)) (lf 5302214727) (lf 136905372803273)) (node (node (lf 11342749859) (lf 3375473) (lf 11342749859) (lf 11342749859)) (node (lf 12953559213) (lf 139654889193596) (lf 12953559213) (lf 12953559213)) (lf 53332287348809) (lf 131407411994799)))) (node (node (node (node (lf 1597573) (lf 111225898279995991730552880) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 3473789) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705583) (lf 15101272265)) (node (node (lf 1695919) (lf 1153061708313116862) (lf 1695919) (lf 1695919)) (node (lf 11879686315) (lf 13422878792) (lf 11879686315) (lf 11879686315)) (lf 13624729795) (lf 69825364451407)) (node (node (lf 101715094462613) (lf 3260685) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550824099) (lf 131951596797976) (lf 12550824099) (lf 12550824099)) (lf 8560262142083443769480) (lf 1612349146718330918)) (node (node (lf 12819095707) (lf 3375433) (lf 12819095707) (lf 12819095707)) (node (lf 16711622825) (lf 119861129461846) (lf 16711622825) (lf 16711622825)) (lf 53331750395977) (lf 1071986469458690218))) (node (node (node (lf 1613957) (lf 1859763) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678565896) (lf 1089553) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551866543) (lf 1558297154291458122)) (node (node (lf 12013707411) (lf 70926889525345) (lf 12013707411) (lf 12013707411)) (node (lf 3154468903) (lf 16644104312) (lf 3154468903) (lf 3154468903)) (lf 47834058006599) (lf 122610245099679)) (node (node (lf 102815008792731) (lf 3490073) (lf 102815008792731) (lf 102815008792731)) (node (lf 103366442385556) (lf 138549740404776) (lf 103366442385556) (lf 103366442385556)) (lf 981897982156300482) (lf 1071983720075411622)) (node (node (lf 106113677910169) (lf 3359067) (lf 106113677910169) (lf 106113677910169)) (node (lf 105016045559963) (lf 139652607492186) (lf 105016045559963) (lf 105016045559963)) (lf 8855446076609772716176) (lf 139104396091565))) (node (node (node (lf 6198790635083801870468) (lf 136904768684216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034123428) (lf 14630469637) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 96716463925156082222497824) (lf 53332555816989)) (node (node (lf 47830433718291) (lf 141304224751857) (lf 47830433718291) (lf 47830433718291)) (node (lf 62125695688749) (lf 13422960712) (lf 62125695688749) (lf 62125695688749)) (lf 127008023109831) (lf 106390194929471084095537232)) (node (node (lf 4093878299) (lf 3522857) (lf 4093878299) (lf 4093878299)) (node (lf 105015642742935) (lf 109963645616186) (lf 105015642742935) (lf 105015642742935)) (lf 14027432133) (lf 66527500738601)) (node (node (lf 11476967587) (lf 3391845) (lf 11476967587) (lf 11476967587)) (node (lf 68723839311917) (lf 136354877866086) (lf 68723839311917) (lf 68723839311917)) (lf 1540282755513507862) (lf 13503584176538181550126))) (node (node (node (lf 1679517) (lf 1153060608667254972) (lf 1679517) (lf 1679517)) (node (lf 129205167022243) (lf 17046683653) (lf 129205167022243) (lf 129205167022243)) (lf 141300197728417) (lf 139103322218653)) (node (node (lf 118209782145171) (lf 3227907) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607919) (lf 16644186232) (lf 132504104607919) (lf 132504104607919)) (lf 114912455614661) (lf 9445746397716005191840)) (node (node (lf 8117414157133615939732) (lf 3506491) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279021593) (lf 126456722931776) (lf 66524279021593) (lf 66524279021593)) (lf 7449731143) (lf 1117024664621465800)) (node (node (lf 1368103) (lf 3506545) (lf 1368103) (lf 1368103)) (lf 139101174472861) (lf 48934106505241) (lf 140203773452463)))) (node (node (node (node (lf 1335443) (lf 132507192074449) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 3383707) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691405495) (lf 14564270233)) (node (node (lf 270353) (lf 70927023841393) (lf 270353) (lf 270353)) (node (lf 11879686309) (lf 14630838362) (lf 11879686309) (lf 11879686309)) (lf 1613893) (lf 105784551419033653416149022)) (node (node (lf 7969714099905612644488) (lf 3211535) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416606357) (lf 100066832859176) (lf 12416606357) (lf 12416606357)) (lf 1486237360290627659) (lf 131407277777123)) (node (node (lf 14966841503) (lf 3539273) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184537) (lf 15705227350) (lf 136902151184537) (lf 136902151184537)) (lf 101553310987325458780586000) (lf 1941613))) (node (node (node (lf 319495) (lf 1024101) (lf 319495) (lf 319495)) (node (lf 101716705222823) (lf 11274616837) (lf 101716705222823) (lf 101716705222823)) (lf 7084410014100092207262) (lf 122610379350219)) (node (node (lf 801725406134829203) (lf 70926621089857) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879702699) (lf 17046757502) (lf 11879702699) (lf 11879702699)) (lf 56630687948871) (lf 140202699579551)) (node (node (lf 120409073885339) (lf 3244315) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307581975) (lf 109963377180726) (lf 34638307581975) (lf 34638307581975)) (lf 5436448843) (lf 57731273498697)) (node (node (lf 123705863938201) (lf 3277149) (lf 123705863938201) (lf 123705863938201)) (node (lf 105015911276699) (lf 131956428636256) (lf 105015911276699) (lf 105015911276699)) (lf 14832672917) (lf 9298240007368015970476))) (node (node (node (lf 368657) (lf 8389501021) (lf 368657) (lf 368657)) (node (lf 8560118009301034107016) (lf 819205) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 96718788228421268019740704) (lf 15101305051)) (node (node (lf 47830836371475) (lf 141304224686273) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737416605737) (lf 14630920282) (lf 35737416605737) (lf 35737416605737)) (lf 8486466157489772093574) (lf 106390194929471083827036192)) (node (node (lf 4093878293) (lf 3211569) (lf 4093878293) (lf 4093878293)) (node (lf 855785096552431766) (lf 12483067962) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906480325) (lf 62129453998121)) (node (node (lf 15235080355) (lf 3424615) (lf 15235080355) (lf 15235080355)) (node (lf 106115557187757) (lf 16644915320) (lf 106115557187757) (lf 106115557187757)) (lf 122610110881991) (lf 132507192090799))) (node (node (node (lf 385041) (lf 1720445434923434046) (lf 385041) (lf 385041)) (node (lf 1053944578930204834) (lf 1187975) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9445602264933595545776) (lf 1826911)) (node (node (lf 7896026202252887867526) (lf 3350935) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132504104607913) (lf 17046839422) (lf 132504104607913) (lf 132504104607913)) (lf 128107132035271) (lf 15772475619)) (node (node (lf 4228128799) (lf 3350935) (lf 4228128799) (lf 4228128799)) (node (lf 12416639129) (lf 138551351017536) (lf 12416639129) (lf 12416639129)) (lf 14966989007) (lf 1117024664621220008)) (node (node (lf 56628003282983) (lf 3408249) (lf 56628003282983) (lf 56628003282983)) (lf 1564735) (lf 66526963769369) (lf 9372022478413690945710)))) (node (node (node (node (lf 1089541) (lf 141303419347177) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 3506559) (lf 26940786663461) (lf 26940786663461)) (lf 106115691372719) (lf 136904298930329)) (node (node (lf 1319057) (lf 70927023808609) (lf 1319057) (lf 1319057)) (node (lf 15906218149) (lf 1106020) (lf 15906218149) (lf 15906218149)) (lf 11953940561512599404548) (lf 123710025195679)) (node (node (lf 1269787) (lf 3326223) (lf 1269787) (lf 1269787)) (node (lf 12685090981) (lf 117659019165736) (lf 12685090981) (lf 12685090981)) (lf 129206509478091) (lf 131407277777063)) (node (node (lf 53328528793625) (lf 3178833) (lf 53328528793625) (lf 53328528793625)) (node (lf 34638710399003) (lf 139652339056726) (lf 34638710399003) (lf 34638710399003)) (lf 123709085573321) (lf 68727060930605))) (node (node (node (lf 1368199) (lf 13872528070709319761976) (lf 1368199) (lf 1368199)) (node (lf 128104447402121) (lf 12482723845) (lf 128104447402121) (lf 128104447402121)) (lf 9371810785588483047582) (lf 122060556427466)) (node (node (lf 10268876947) (lf 141304359002353) (lf 10268876947) (lf 10268876947)) (node (lf 11745452199) (lf 11275477032) (lf 11745452199) (lf 11745452199)) (lf 118210990497987) (lf 9371954918371161129118)) (node (node (lf 120409073868947) (lf 3211553) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437260579666835849238) (lf 12214632502) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6241787981) (lf 62129454243881)) (node (node (lf 8265006124671624773776) (lf 3375457) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 855787295844221082) (lf 15435874404) (lf 855787295844221082) (lf 855787295844221082)) (lf 14497120404) (lf 69826572574823))) (node (node (node (lf 9887797121271134814212) (lf 141304224653533) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082665643) (lf 1916933) (lf 102816082665643) (lf 102816082665643)) (lf 106115691389105) (lf 16980353243)) (node (node (lf 87421443301523) (lf 141303956119745) (lf 87421443301523) (lf 87421443301523)) (node (lf 91880723694654925561987088) (lf 1187940) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 57729796874311) (lf 123710025179345)) (node (node (lf 12684861595) (lf 3424567) (lf 12684861595) (lf 12684861595)) (node (lf 35737953558553) (lf 136351925076026) (lf 35737953558553) (lf 35737953558553)) (lf 5436465227) (lf 132506789404841)) (node (node (lf 1351717) (lf 3342701) (lf 1351717) (lf 1351717)) (node (lf 12685107357) (lf 138554572243056) (lf 12685107357) (lf 12685107357)) (lf 118761685827734) (lf 140203907735759))) (node (node (node (lf 1302673) (lf 1720444884026638398) (lf 1302673) (lf 1302673)) (node (lf 3020251173) (lf 11275395112) (lf 3020251173) (lf 3020251173)) (lf 9445602263833815416992) (lf 53332690034719)) (node (node (lf 31338296188951) (lf 3547567) (lf 31338296188951) (lf 31338296188951)) (node (lf 8855301943827497287824) (lf 105563317338136) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107132035269) (lf 15772442787)) (node (node (lf 4228112407) (lf 3473729) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184567) (lf 123158724870216) (lf 136902151184567) (lf 136902151184567)) (lf 16040714443) (lf 130307900334283)) (node (node (lf 56628540137507) (lf 3506553) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956091) (lf 16711885015) (lf 62129856913489))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 111225898279995991999184944) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338443943) (lf 3391869) (lf 127005338443943) (lf 127005338443943)) (lf 69823350956063) (lf 136903762043081)) (node (node (lf 1695879) (lf 140754603065566) (lf 1695879) (lf 1695879)) (node (lf 7315267629) (lf 12885426183) (lf 7315267629) (lf 7315267629)) (lf 13356277955) (lf 69825498701855)) (node (node (lf 84628054252196339615170568) (lf 3178765) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12550856883) (lf 10201366552) (lf 12550856883) (lf 12550856883)) (lf 7969930299079227113608) (lf 1892455)) (node (node (lf 12819112095) (lf 3342661) (lf 12819112095) (lf 12819112095)) (node (lf 12953526425) (lf 136352864600136) (lf 12953526425) (lf 12953526425)) (lf 1712209) (lf 131407411765419))) (node (node (node (lf 1122437) (lf 9445818464107209818288) (lf 1122437) (lf 1122437)) (node (lf 89464347790445215167578120) (lf 1106053) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 105015911309487) (lf 52233044189211)) (node (node (lf 1234000593027235859) (lf 70926889590897) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 3288719399) (lf 16107044871) (lf 3288719399) (lf 3288719399)) (lf 1630279) (lf 140202833862815)) (node (node (lf 50031738707987) (lf 3375385) (lf 50031738707987) (lf 50031738707987)) (node (lf 103366442500244) (lf 15704850472) (lf 103366442500244) (lf 103366442500244)) (lf 129206509461699) (lf 1071984270166999206)) (node (node (lf 53330676293657) (lf 3473751) (lf 53330676293657) (lf 53330676293657)) (node (lf 1414163272302936090) (lf 131956025983066) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 8855378520966094717072) (lf 139104127639757))) (node (node (node (lf 79791760533807327459983364) (lf 140754200363224) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521225897) (lf 13422862408) (lf 128105521225897) (lf 128105521225897)) (lf 35738222010417) (lf 1810525)) (node (node (lf 1286293) (lf 141304358969537) (lf 1286293) (lf 1286293)) (node (lf 16040583343) (lf 12885426193) (lf 16040583343) (lf 16040583343)) (lf 118211393151171) (lf 53332690051105)) (node (node (lf 981886983952621714) (lf 3424553) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015777091735) (lf 138550679928886) (lf 105015777091735) (lf 105015777091735)) (lf 13758980293) (lf 62129454227529)) (node (node (lf 2886000675) (lf 3514795) (lf 2886000675) (lf 2886000675)) (node (lf 35738222026797) (lf 17046683748) (lf 35738222026797) (lf 35738222026797)) (lf 52232641372183) (lf 69826438291535))) (node (node (node (lf 1417349) (lf 140754468831420) (lf 1417349) (lf 1417349)) (node (lf 102816082649251) (lf 16644087928) (lf 102816082649251) (lf 102816082649251)) (lf 106115557171361) (lf 16980386013)) (node (node (lf 118209782161559) (lf 3187075) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030849709) (lf 16107044881) (lf 132503030849709) (lf 132503030849709)) (lf 99135754527523827993837576) (lf 141302345441441)) (node (node (lf 12684861589) (lf 3359035) (lf 12684861589) (lf 12684861589)) (node (lf 35737953443865) (lf 119859653066816) (lf 35737953443865) (lf 35737953443865)) (lf 6375989323) (lf 136905372803241)) (node (node (lf 11611185315) (lf 3441009) (lf 11611185315) (lf 11611185315)) (lf 12953559197) (lf 66526963769431) (lf 140203773485263)))) (node (node (node (node (lf 1204359) (lf 111225898279994892218925104) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 3506557) (lf 127005875298467) (lf 127005875298467)) (lf 69823216705567) (lf 16711950553)) (node (node (lf 927837191354318982) (lf 140203706269886) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234469) (lf 14362001415) (lf 11611234469) (lf 11611234469)) (lf 15235342531) (lf 69825364451359)) (node (node (lf 119307280507029) (lf 3293453) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550824083) (lf 136349643374616) (lf 12550824083) (lf 12550824083)) (lf 8560262142083443753096) (lf 1612345848116068390)) (node (node (lf 14966579355) (lf 3424585) (lf 14966579355) (lf 14966579355)) (node (lf 16711622809) (lf 123159664394326) (lf 16711622809) (lf 16711622809)) (lf 62127843418185) (lf 1071986469458493610))) (node (node (node (lf 1105927) (lf 1851570) (lf 1105927) (lf 1105927)) (node (lf 97318121824421) (lf 1187973) (lf 97318121824421) (lf 97318121824421)) (lf 140200551866527) (lf 1558297154291458074)) (node (node (lf 10403111059) (lf 70926889525313) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 16912449543) (lf 4228243495) (lf 4228243495)) (lf 56630151028807) (lf 140202699612367)) (node (node (lf 120407194837147) (lf 3522841) (lf 120407194837147) (lf 120407194837147)) (node (lf 1499191) (lf 139649252048936) (lf 1499191) (lf 1499191)) (lf 1053955576194228418) (lf 1908841)) (node (node (lf 123705863954585) (lf 3391835) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916399648939) (lf 15033204832) (lf 103916399648939) (lf 103916399648939)) (lf 14832836805) (lf 1135039063399416012))) (node (node (node (lf 7379382255801213173892) (lf 1153058409375531192) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560081976655523119240) (lf 14630821978) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 96718788228421268288241712) (lf 68725987057741)) (node (node (lf 30238650343447) (lf 141304224751841) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737416622121) (lf 14362001425) (lf 35737416622121) (lf 35737416622121)) (lf 7896134315035445444742) (lf 106389051217826615441096736)) (node (node (lf 6241361947) (lf 3195179) (lf 6241361947) (lf 6241361947)) (node (lf 855785096552530086) (lf 117660227125306) (lf 855785096552530086) (lf 855785096552530086)) (lf 14832771277) (lf 57731139051561)) (node (node (lf 15235063971) (lf 3424613) (lf 15235063971) (lf 15235063971)) (node (lf 11658900734477227884572) (lf 138553901154406) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 1540279456911376406) (lf 132507192090855))) (node (node (node (lf 1679533) (lf 2089087) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 17046741118) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197695649) (lf 16980353229)) (node (node (lf 118209782210711) (lf 3252619) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751766697) (lf 16912449553) (lf 106114751766697) (lf 106114751766697)) (lf 119310502125765) (lf 9445746397716005126304)) (node (node (lf 1302559) (lf 3522875) (lf 1302559) (lf 1302559)) (node (lf 11511308765289750265880) (lf 15705047104) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 7449862223) (lf 1117024664621465768)) (node (node (lf 30239321546787) (lf 3539313) (lf 30239321546787) (lf 30239321546787)) (lf 16980091053) (lf 66526426882073) (lf 8855513644349823500462)))) (node (node (node (node (lf 1597587) (lf 132507192074417) (lf 1597587) (lf 1597587)) (node (lf 8486322024707362447494) (lf 3408255) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691405487) (lf 16711884953)) (node (node (lf 401425) (lf 70927023841377) (lf 401425) (lf 401425)) (node (lf 12685025453) (lf 15033171975) (lf 12685025453) (lf 12685025453)) (lf 55530236715075) (lf 123710025195735)) (node (node (lf 7969822186296669536392) (lf 3244303) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12685041829) (lf 102265856147496) (lf 12685041829) (lf 12685041829)) (lf 1486237360290619458) (lf 128108608643271)) (node (node (lf 8191210140627843104918) (lf 3162443) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614182553) (lf 131955757547606) (lf 136901614182553) (lf 136901614182553)) (lf 101553901283135817486237712) (lf 68727060930661))) (node (node (node (lf 581639) (lf 2039929) (lf 581639) (lf 581639)) (node (lf 128104984289447) (lf 11275378728) (lf 128104984289447) (lf 128104984289447)) (lf 9371810785588751548590) (lf 122610379350171)) (node (node (lf 1220629) (lf 70926620958785) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 10200743953) (lf 11879702695) (lf 11879702695)) (lf 98530627489893313900199942) (lf 9371954918371161194702)) (node (node (lf 102815008776339) (lf 3277083) (lf 102815008776339) (lf 102815008776339)) (node (lf 1396149973103861798) (lf 117659958689846) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 5167996997) (lf 57731273498665)) (node (node (lf 123708011454617) (lf 3342685) (lf 123708011454617) (lf 123708011454617)) (node (lf 105015911211163) (lf 136354475212896) (lf 105015911211163) (lf 105015911211163)) (lf 14765719748) (lf 1135037413930401964))) (node (node (node (lf 630801) (lf 8389500989) (lf 630801) (lf 630801)) (node (lf 1400875) (lf 1089636) (lf 1400875) (lf 1400875)) (lf 96718788228420168508112928) (lf 123709890977997)) (node (node (lf 47832446984211) (lf 141304224555201) (lf 47832446984211) (lf 47832446984211)) (node (lf 62125695672361) (lf 15033171985) (lf 62125695672361) (lf 62125695672361)) (lf 8486466157489704943750) (lf 106390194929469984315408416)) (node (node (lf 6241624093) (lf 3309873) (lf 6241624093) (lf 6241624093)) (node (lf 855784546461073558) (lf 126456320278586) (lf 855784546461073558) (lf 855784546461073558)) (lf 15906611405) (lf 66527500509225)) (node (node (lf 12013887651) (lf 3457383) (lf 12013887651) (lf 12013887651)) (node (lf 106115557187741) (lf 16913350780) (lf 106115557187741) (lf 106115557187741)) (lf 122609976533143) (lf 140203907735783))) (node (node (node (lf 647185) (lf 1720445434923302974) (lf 647185) (lf 647185)) (node (lf 1053944579064422562) (lf 10200743943) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933595545760) (lf 53332690034775)) (node (node (lf 7896026205551489900678) (lf 3449251) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7084346957107568115856) (lf 92369177608216) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107668906183) (lf 15504007363)) (node (node (lf 6375612447) (lf 3375425) (lf 6375612447) (lf 6375612447)) (node (lf 16711622839) (lf 139650862661696) (lf 16711622839) (lf 16711622839)) (lf 16040730831) (lf 131407546245347)) (node (node (lf 56628540153895) (lf 3424633) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244535) (lf 66526426767385) (lf 1974385)))) (node (node (node (node (lf 73733) (lf 141303419314385) (lf 73733) (lf 73733)) (node (lf 22542605918217) (lf 3539327) (lf 22542605918217) (lf 22542605918217)) (lf 106115691372703) (lf 136903761928345)) (node (node (lf 1450129) (lf 70927023808577) (lf 1450129) (lf 1450129)) (node (lf 15906349229) (lf 15435874311) (lf 15906349229) (lf 15906349229)) (lf 13490495683) (lf 123710025162959)) (node (node (lf 50029859676187) (lf 3424531) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685090965) (lf 119858042454056) (lf 12685090965) (lf 12685090965)) (lf 120410282221763) (lf 128108608413863)) (node (node (lf 53330676293663) (lf 3211601) (lf 53330676293663) (lf 53330676293663)) (node (lf 11584834534455803985946) (lf 123159932829786) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 123709085556937) (lf 13429788191944442740780))) (node (node (node (lf 1630343) (lf 141303956185305) (lf 1630343) (lf 1630343)) (node (lf 97318121808009) (lf 12483338298) (lf 97318121808009) (lf 97318121808009)) (lf 9371806279240076607646) (lf 122060556427418)) (node (node (lf 1220755) (lf 141304359002337) (lf 1220755) (lf 1220755)) (node (lf 12819226795) (lf 12214255633) (lf 12819226795) (lf 12819226795)) (lf 127007083520195) (lf 9371954918370892693662)) (node (node (lf 837756402579759250) (lf 3277089) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1396149973036613654) (lf 126456051843126) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 7315529805) (lf 66527500755017)) (node (node (lf 8265006124671624741008) (lf 3408225) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 855787295844155546) (lf 1917028) (lf 855787295844155546) (lf 855787295844155546)) (lf 14765555860) (lf 62129856897103))) (node (node (node (lf 1286289) (lf 141304224653501) (lf 1286289) (lf 1286289)) (node (lf 129204361732267) (lf 1917061) (lf 129204361732267) (lf 129204361732267)) (lf 106115691389089) (lf 14832853149)) (node (node (lf 100615582834835) (lf 9482770506746634698944) (lf 100615582834835) (lf 100615582834835)) (node (lf 91882494649641645491191824) (lf 15435874321) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 44535120453641) (lf 141302345490649)) (node (node (lf 14832345243) (lf 3473719) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023607) (lf 138550948364346) (lf 66524816023607) (lf 66524816023607)) (lf 5436465223) (lf 136904835915977)) (node (node (lf 55528357437477) (lf 3285391) (lf 55528357437477) (lf 55528357437477)) (node (lf 16980091067) (lf 139654083887216) (lf 16980091067) (lf 16980091067)) (lf 999917878962077846) (lf 140203907735727))) (node (node (node (lf 1433745) (lf 141304358887647) (lf 1433745) (lf 1433745)) (node (lf 4094009387) (lf 12214255623) (lf 4094009387) (lf 4094009387)) (lf 1597507) (lf 53332690001999)) (node (node (lf 48930482233367) (lf 3383707) (lf 48930482233367) (lf 48930482233367)) (node (lf 1499315) (lf 109961363914776) (lf 1499315) (lf 1499315)) (lf 128107668906181) (lf 1053968771877191842)) (node (node (lf 6375858207) (lf 3506497) (lf 6375858207) (lf 6375858207)) (node (lf 101717107875993) (lf 13422592072) (lf 101717107875993) (lf 101717107875993)) (lf 14966972615) (lf 130307900334251)) (node (node (lf 56628540203047) (lf 3539321) (lf 56628540203047) (lf 56628540203047)) (lf 35738356211759) (lf 14564384921) (lf 62129856716849))))) (node (node (node (node (node (lf 1204357) (lf 111225344864161882050265136) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 3416479) (lf 127005875314855) (lf 127005875314855)) (lf 34638576148511) (lf 119311441666201)) (node (node (lf 1433759) (lf 140754603065534) (lf 1433759) (lf 1433759)) (node (lf 7315234853) (lf 12886007872) (lf 7315234853) (lf 7315234853)) (lf 13624713411) (lf 69825364451415)) (node (node (lf 84628054252200188107210760) (lf 3195149) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12282388643) (lf 126454038577176) (lf 12282388643) (lf 12282388643)) (lf 8560226109437932765320) (lf 61029808136231)) (node (node (lf 14966595743) (lf 3227975) (lf 14966595743) (lf 14966595743)) (node (lf 16711688377) (lf 138551887888456) (lf 16711688377) (lf 16711688377)) (lf 53331750412361) (lf 129207851638955))) (node (node (node (lf 1220741) (lf 9445818464106941382832) (lf 1220741) (lf 1220741)) (node (lf 89464347826474012186542088) (lf 139269) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 105015911309471) (lf 51133398212635)) (node (node (lf 10134659219) (lf 70926889590881) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 16107233392) (lf 4228259887) (lf 4228259887)) (lf 47833655337027) (lf 122610245099727)) (node (node (lf 10404224882845128286226) (lf 3424537) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101167016476820) (lf 131952670539816) (lf 101167016476820) (lf 101167016476820)) (lf 129207314800843) (lf 1044962122311188646)) (node (node (lf 87045020344130017658339344) (lf 3490135) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1414164371814563866) (lf 136354072559706) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 8855446076609906966672) (lf 139104127639725))) (node (node (node (lf 79791760605864921497911300) (lf 140754200363192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521160329) (lf 14362001413) (lf 128105521160329) (lf 128105521160329)) (lf 35738221944865) (lf 53332555817037)) (node (node (lf 1237015) (lf 141304358904001) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 12886089792) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007486173379) (lf 53332689952801)) (node (node (lf 1286173) (lf 3457321) (lf 1286173) (lf 1286173)) (node (lf 101717107859607) (lf 139650191573046) (lf 101717107859607) (lf 101717107859607)) (lf 14832738507) (lf 62129454227497)) (node (node (lf 1306066984232058915) (lf 3539297) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 35738222026781) (lf 15705358438) (lf 35738222026781) (lf 35738222026781)) (lf 1540282755513507910) (lf 69826438291503))) (node (node (node (lf 1679493) (lf 140754468700348) (lf 1679493) (lf 1679493)) (node (lf 129204361715875) (lf 16912449541) (lf 129204361715875) (lf 129204361715875)) (lf 141300197728441) (lf 15101304989)) (node (node (lf 100615985488019) (lf 3195139) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751783081) (lf 16107315312) (lf 106114751783081) (lf 106114751783081)) (lf 99135754527527676485877768) (lf 9445746397716005191888)) (node (node (lf 14832345237) (lf 3391803) (lf 14832345237) (lf 14832345237)) (node (lf 66524816023593) (lf 123158187999296) (lf 66524816023593) (lf 66524816023593)) (lf 7449731147) (lf 132506789159081)) (node (node (lf 11611218085) (lf 3457393) (lf 11611218085) (lf 11611218085)) (lf 16980123837) (lf 53332287348761) (lf 140203773485231)))) (node (node (node (node (lf 1335431) (lf 141303419363565) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 3539325) (lf 127005875364007) (lf 127005875364007)) (lf 69823216672815) (lf 15101272217)) (node (node (lf 1187857) (lf 2105473) (lf 1187857) (lf 1187857)) (node (lf 12684992683) (lf 14362402902) (lf 12684992683) (lf 12684992683)) (lf 15235375299) (lf 69825364418639)) (node (node (lf 101715631349909) (lf 3326221) (lf 101715631349909) (lf 101715631349909)) (node (lf 12685090995) (lf 138548666662936) (lf 12685090995) (lf 12685090995)) (lf 1663051) (lf 13208364209916567142438)) (node (node (lf 12819095703) (lf 3457353) (lf 12819095703) (lf 12819095703)) (node (lf 106115288604825) (lf 14362116182) (lf 106115288604825) (lf 106115288604825)) (lf 62128917192781) (lf 1062978719843958954))) (node (node (node (lf 73735) (lf 1024121) (lf 73735) (lf 73735)) (node (lf 92919941079177) (lf 10200743941) (lf 92919941079177) (lf 92919941079177)) (lf 140200551833775) (lf 12765570287955624935450)) (node (node (lf 12013723795) (lf 70926889394241) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 16912539772) (lf 7449468967) (lf 7449468967)) (lf 56630687899719) (lf 140202699612319)) (node (node (lf 102814874558611) (lf 3162395) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638441930775) (lf 102266795671606) (lf 34638441930775) (lf 34638441930775)) (lf 1053962173398221003) (lf 62129454243941)) (node (node (lf 123708011454623) (lf 3440987) (lf 123708011454623) (lf 123708011454623)) (node (lf 103916399648923) (lf 126458870415456) (lf 103916399648923) (lf 103916399648923)) (lf 14832836757) (lf 1135039063399415980))) (node (node (node (lf 7379454313395251101828) (lf 1153058409375531192) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118005452542083208) (lf 15033171973) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 96718788228421268288241696) (lf 68725987057693)) (node (node (lf 47830836387863) (lf 141304224751809) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695688745) (lf 14362484822) (lf 62125695688745) (lf 62125695688745)) (lf 8486430125394151096454) (lf 106390194929471084095537184)) (node (node (lf 4093911069) (lf 3260715) (lf 4093911069) (lf 4093911069)) (node (lf 855785096552530070) (lf 119859250413626) (lf 855785096552530070) (lf 855785096552530070)) (lf 15906513101) (lf 66528037642313)) (node (node (lf 11476983971) (lf 3359079) (lf 11476983971) (lf 11476983971)) (node (lf 11658900736126696652828) (lf 139653412798566) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 12617996333166656798742) (lf 140203907735787))) (node (node (node (lf 918828892453732484) (lf 69826438225983) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053937981860438178) (lf 1187847) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197630113) (lf 16980353181)) (node (node (lf 6715326495144419672198) (lf 3285391) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030833321) (lf 16912621692) (lf 132503030833321) (lf 132503030833321)) (lf 128106595147973) (lf 9445746397715736690848)) (node (node (lf 2214846491) (lf 3277117) (lf 2214846491) (lf 2214846491)) (node (lf 12953526455) (lf 131954281152576) (lf 12953526455) (lf 12953526455)) (lf 14027448523) (lf 1080992019110232232)) (node (node (lf 56627600613411) (lf 3252619) (lf 56627600613411) (lf 56627600613411)) (lf 16980091037) (lf 66526963769417) (lf 9372026984762365821102)))) (node (node (node (node (lf 1597603) (lf 141303419363537) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 3441023) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691405471) (lf 136904298930377)) (node (node (lf 663569) (lf 70927023841345) (lf 663569) (lf 663569)) (node (lf 15906250925) (lf 15033491552) (lf 15906250925) (lf 15906250925)) (lf 55530505183301) (lf 123710025195727)) (node (node (lf 7969822190145161576584) (lf 3260687) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685041813) (lf 105564391079976) (lf 12685041813) (lf 12685041813)) (lf 113813212455107) (lf 128108608643239)) (node (node (lf 1318945) (lf 3195211) (lf 1318945) (lf 1318945)) (node (lf 9150449853405433495704) (lf 136353804124246) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 114912858317001) (lf 62129722662989))) (node (node (node (lf 1122439) (lf 8121032793) (lf 1122439) (lf 1122439)) (node (lf 101716168335497) (lf 12214255621) (lf 101716168335497) (lf 101716168335497)) (lf 9371810785588751548574) (lf 121510733373595)) (node (node (lf 1243008891927830532) (lf 70926084087873) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 12819243183) (lf 10201735192) (lf 12819243183) (lf 12819243183)) (lf 98531217821735768159698950) (lf 8265145767599913156766)) (node (node (lf 120407194820755) (lf 3440927) (lf 120407194820755) (lf 120407194820755)) (node (lf 1396149973103861782) (lf 119858981978166) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 6241755211) (lf 66528037642343)) (node (node (lf 7084274890716363292816) (lf 3318163) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 102816351084699) (lf 138553498501216) (lf 102816351084699) (lf 102816351084699)) (lf 120960776175764) (lf 1135039063399170220))) (node (node (node (lf 630789) (lf 68726792364093) (lf 630789) (lf 630789)) (node (lf 32438613270563) (lf 15435874309) (lf 32438613270563) (lf 32438613270563)) (lf 106115691421881) (lf 139103322218715)) (node (node (lf 47832447049751) (lf 141303956250849) (lf 47832447049751) (lf 47832447049751)) (node (lf 62126769446957) (lf 15033573472) (lf 62126769446957) (lf 62126769446957)) (lf 1646665) (lf 123710025212113)) (node (node (lf 10805813403) (lf 3359031) (lf 10805813403) (lf 10805813403)) (node (lf 1515577) (lf 15704997946) (lf 1515577) (lf 1515577)) (lf 8707854109071898132676) (lf 136905372803303)) (node (node (lf 15235113123) (lf 3506535) (lf 15235113123) (lf 15235113123)) (node (lf 139101174472891) (lf 17047568510) (lf 139101174472891) (lf 139101174472891)) (lf 122060287959238) (lf 132507192058063))) (node (node (node (lf 647199) (lf 14093889002892771967038) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 10201653272) (lf 1417261) (lf 1417261)) (lf 9445602264933595480224) (lf 53332690034767)) (node (node (lf 7896026205551422750854) (lf 3482023) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8855234388183685070992) (lf 100065759117336) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119310502125705) (lf 15504007331)) (node (node (lf 2080595991) (lf 3408193) (lf 2080595991) (lf 2080595991)) (node (lf 106115288719529) (lf 117661166649416) (lf 106115288719529) (lf 106115288719529)) (lf 13893198023) (lf 131407546245323)) (node (node (lf 30239724199971) (lf 3449251) (lf 30239724199971) (lf 30239724199971)) (lf 35738356244527) (lf 15101272279) (lf 70926084202605)))) (node (node (node (node (lf 172037) (lf 9445818464107210014928) (lf 172037) (lf 172037)) (node (lf 26940786663433) (lf 57349) (lf 26940786663433) (lf 26940786663433)) (lf 140200686117047) (lf 9150593986187843141784)) (node (node (lf 1712273) (lf 70927023743073) (lf 1712273) (lf 1712273)) (node (lf 8707709976289488486564) (lf 15436144742) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13758931139) (lf 140202833862871)) (node (node (lf 50031738724379) (lf 3227925) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416491669) (lf 123156577386536) (lf 12416491669) (lf 12416491669)) (lf 129206375243971) (lf 131407143526567)) (node (node (lf 35736342732825) (lf 3359063) (lf 35736342732825) (lf 35736342732825)) (node (lf 1414164371881812010) (lf 14630551642) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 132505178579145) (lf 139104396091627))) (node (node (node (lf 1122313) (lf 141303956185273) (lf 1122313) (lf 1122313)) (node (lf 128104984289445) (lf 12885426181) (lf 128104984289445) (lf 128104984289445)) (lf 1581121) (lf 999920078253801626)) (node (node (lf 10537345173) (lf 141304359002305) (lf 10537345173) (lf 10537345173)) (node (lf 16040452267) (lf 12215001142) (lf 16040452267) (lf 16040452267)) (lf 118211393167559) (lf 9371950412022486253726)) (node (node (lf 981871590655615122) (lf 3457315) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101717107957927) (lf 15704965174) (lf 101717107957927) (lf 101717107957927)) (lf 7315497029) (lf 66527500754985)) (node (node (lf 8265006124671490523280) (lf 3440993) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 846779546229620890) (lf 16107044964) (lf 846779546229620890) (lf 846779546229620890)) (lf 120960776175764) (lf 62129856897071))) (node (node (node (lf 1417361) (lf 141304224522429) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 16107044869) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744825) (lf 139103053766861)) (node (node (lf 118207768879251) (lf 9482770504547611443392) (lf 118207768879251) (lf 118207768879251)) (node (lf 91882494649641645356941328) (lf 15436226662) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 57729259986953) (lf 123710025179297)) (node (node (lf 10805813397) (lf 3506487) (lf 10805813397) (lf 10805813397)) (node (lf 31339772715033) (lf 139650460008506) (lf 31339772715033) (lf 31339772715033)) (lf 6376005711) (lf 136904835915945)) (node (node (lf 10773096719422698307588) (lf 3309935) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 139100906021037) (lf 138555109113976) (lf 139100906021037) (lf 139100906021037)) (lf 122060220711062) (lf 140203773485287))) (node (node (node (lf 1695889) (lf 141304358887615) (lf 1695889) (lf 1695889)) (node (lf 7315234859) (lf 12214919222) (lf 7315234859) (lf 7315234859)) (lf 4765294659) (lf 69825498701911)) (node (node (lf 48932092846103) (lf 3178761) (lf 48932092846103) (lf 48932092846103)) (node (lf 1532083) (lf 117657945423896) (lf 1532083) (lf 1532083)) (lf 128106595131529) (lf 7315693605)) (node (node (lf 86441664369572614550798358) (lf 3522881) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136901614297257) (lf 126457259802696) (lf 136901614297257) (lf 136901614297257)) (lf 16040714439) (lf 130307900137643)) (node (node (lf 100616656707747) (lf 3187075) (lf 100616656707747) (lf 100616656707747)) (lf 35738356211743) (lf 123709622509769) (lf 62129722499121))))) (node (node (node (node (node (lf 1335429) (lf 111225898279995991998988336) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 3441021) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705591) (lf 136903762043033)) (node (node (lf 1695903) (lf 140754602934462) (lf 1695903) (lf 1695903)) (node (lf 7315365933) (lf 13422362631) (lf 7315365933) (lf 7315365933)) (lf 15235326147) (lf 52232909938719)) (node (node (lf 84628054252200188107194376) (lf 3244301) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12282388627) (lf 15704719384) (lf 12282388627) (lf 12282388627)) (lf 8560262138234951729288) (lf 1612349146718330950)) (node (node (lf 10671579287) (lf 3342663) (lf 10671579287) (lf 10671579287)) (node (lf 12416524441) (lf 139651399532616) (lf 12416524441) (lf 12416524441)) (lf 62128917192783) (lf 1071986469458690250))) (node (node (node (lf 1351813) (lf 9445818463007429755056) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678582280) (lf 1187845) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551866551) (lf 52232909840411)) (node (node (lf 10403094675) (lf 70926889590849) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 16643981319) (lf 7449485359) (lf 7449485359)) (lf 56629748359235) (lf 140202699612375)) (node (node (lf 10404368998033204142098) (lf 3473689) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103366039732372) (lf 136350717116456) (lf 103366039732372) (lf 103366039732372)) (lf 129207314768067) (lf 1071984270166769830)) (node (node (lf 106113677910173) (lf 3539287) (lf 106113677910173) (lf 106113677910173)) (node (lf 105016045559979) (lf 138553095848026) (lf 105016045559979) (lf 105016045559979)) (lf 8855446076609906933904) (lf 139104396091597))) (node (node (node (lf 110512261243017) (lf 140754200232120) (lf 110512261243017) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 14362386518) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35737953509409) (lf 68725987057755)) (node (node (lf 30238247673875) (lf 141304358772929) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450033) (lf 13422362641) (lf 1450033) (lf 1450033)) (lf 127008023044291) (lf 53332555800657)) (node (node (lf 2214830107) (lf 3506473) (lf 2214830107) (lf 2214830107)) (node (lf 105015642841239) (lf 105565599039546) (lf 105015642841239) (lf 105015642841239)) (lf 15906480331) (lf 66527500738633)) (node (node (lf 11208532131) (lf 3375461) (lf 11208532131) (lf 11208532131)) (node (lf 68723839311931) (lf 131956831289446) (lf 68723839311931) (lf 68723839311931)) (lf 12617996333166656798742) (lf 13503521126143398363182))) (node (node (node (lf 1417373) (lf 139104060407996) (lf 1417373) (lf 1417373)) (node (lf 129205167055019) (lf 16912523388) (lf 129205167055019) (lf 129205167055019)) (lf 141300197728433) (lf 139103322218701)) (node (node (lf 118208171532435) (lf 3219847) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030849705) (lf 16643981329) (lf 132503030849705) (lf 132503030849705)) (lf 99135754527527676485861384) (lf 8302034753247350751392)) (node (node (lf 14832607389) (lf 3440955) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023577) (lf 12885721152) (lf 66524816023577) (lf 66524816023577)) (lf 6375989319) (lf 136904835670185)) (node (node (lf 774711505958748292) (lf 3482023) (lf 774711505958748292) (lf 774711505958748292)) (lf 139101174472877) (lf 66526426882121) (lf 140203773452495)))) (node (node (node (node (lf 1597575) (lf 141303419363561) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 3359103) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216672799) (lf 16711885001)) (node (node (lf 139273) (lf 70927023841401) (lf 139273) (lf 139273)) (node (lf 15906218155) (lf 14630469639) (lf 15906218155) (lf 15906218155)) (lf 1017924579749298371) (lf 69825364418591)) (node (node (lf 6789122479188201341064) (lf 3162383) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416606373) (lf 139648178307096) (lf 12416606373) (lf 12416606373)) (lf 1486230763086635074) (lf 1612349146650951718)) (node (node (lf 14966579351) (lf 3490121) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184553) (lf 126458199326806) (lf 136902151184553) (lf 136902151184553)) (lf 62128917192777) (lf 1071985919098699946))) (node (node (node (lf 188423) (lf 991333) (lf 188423) (lf 188423)) (node (lf 128104447402149) (lf 10201636888) (lf 128104447402149) (lf 128104447402149)) (lf 140200551833759) (lf 1558297154224209946)) (node (node (lf 12013756563) (lf 70926621089889) (lf 12013756563) (lf 12013756563)) (node (lf 7449600047) (lf 17046683655) (lf 7449600047) (lf 7449600047)) (lf 56630687883331) (lf 140202699579599)) (node (node (lf 120407060603027) (lf 3195163) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772698647) (lf 105565330604086) (lf 31339772698647) (lf 31339772698647)) (lf 1679437) (lf 66527500755045)) (node (node (lf 106113677893785) (lf 3178845) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399583387) (lf 15705309280) (lf 103916399583387) (lf 103916399583387)) (lf 14564237461) (lf 1080994218401956012))) (node (node (node (lf 237585) (lf 2072701) (lf 237585) (lf 237585)) (node (lf 8560118009301034123400) (lf 15033475168) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 96718788228421268288176160) (lf 12839492372788972978204)) (node (node (lf 47832447000599) (lf 141304224686305) (lf 47832447000599) (lf 47832447000599)) (node (lf 62126769446959) (lf 14630469649) (lf 62126769446959) (lf 62126769446959)) (lf 8486466154191170060422) (lf 106390194929471084095471648)) (node (node (lf 6241394717) (lf 3178801) (lf 6241394717) (lf 6241394717)) (node (lf 828762948696850582) (lf 123157785346106) (lf 828762948696850582) (lf 828762948696850582)) (lf 14832738501) (lf 66528037642281)) (node (node (lf 12013854883) (lf 3408231) (lf 12013854883) (lf 12013854883)) (node (lf 12953559227) (lf 16108044400) (lf 12953559227) (lf 12953559227)) (lf 1540282755446259734) (lf 132507192090831))) (node (node (node (lf 253969) (lf 1720445434923434078) (lf 253969) (lf 253969)) (node (lf 1053944579064430763) (lf 1105937) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7121298999747529801888) (lf 9298167940976811278492)) (node (node (lf 7895918115861830975622) (lf 3326211) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607917) (lf 17046683665) (lf 132504104607917) (lf 132504104607917)) (lf 110514274869385) (lf 9445746396616225063072)) (node (node (lf 2214846487) (lf 3309885) (lf 2214846487) (lf 2214846487)) (node (lf 12416639145) (lf 136352327729216) (lf 12416639145) (lf 12416639145)) (lf 14027448519) (lf 1117020816129196200)) (node (node (lf 30239724216359) (lf 3375481) (lf 30239724216359) (lf 30239724216359)) (lf 9298023808194401632412) (lf 53332287234073) (lf 9372026984762097385646)))) (node (node (node (node (lf 873787397950718084) (lf 141303419363505) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 3473791) (lf 1384489) (lf 1384489)) (lf 140200686117051) (lf 123709622395033)) (node (node (lf 1187977) (lf 70927023808625) (lf 1187977) (lf 1187977)) (node (lf 12684992677) (lf 819207) (lf 12684992677) (lf 12684992677)) (lf 11953832472922519257092) (lf 140202833862875)) (node (node (lf 7969822190145161560200) (lf 3293455) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12013838485) (lf 109962437656616) (lf 12013838485) (lf 12013838485)) (lf 120410416455883) (lf 131407277777095)) (node (node (lf 35736342749209) (lf 3342667) (lf 35736342749209) (lf 35736342749209)) (node (lf 1531963) (lf 138552827412566) (lf 1531963) (lf 1531963)) (lf 132505178595533) (lf 62129722662957))) (node (node (node (lf 1237127) (lf 8120901689) (lf 1237127) (lf 1237127)) (node (lf 128105521160359) (lf 12214902838) (lf 128105521160359) (lf 128105521160359)) (lf 9371810785588751483038) (lf 122610245001371)) (node (node (lf 10268876947) (lf 141304359002361) (lf 10268876947) (lf 10268876947)) (node (lf 16040468655) (lf 11274616849) (lf 16040468655) (lf 16040468655)) (lf 113812943986883) (lf 9371954918371161194654)) (node (node (lf 120409073901723) (lf 3522847) (lf 120409073901723) (lf 120409073901723)) (node (lf 1396146674501730326) (lf 123157516910646) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 7315497035) (lf 62129454243913)) (node (node (lf 8264866511433774596240) (lf 3342687) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 855787295844221098) (lf 139653010145376) (lf 855787295844221098) (lf 855787295844221098)) (lf 14765719700) (lf 1957999))) (node (node (node (lf 630829) (lf 14020102025498287898684) (lf 630829) (lf 630829)) (node (lf 1342097980676988962) (lf 15436128358) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 141300197744829) (lf 14832853197)) (node (node (lf 84022336846697872777953286) (lf 141303956250817) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62126769446953) (lf 819217) (lf 62126769446953) (lf 62126769446953)) (lf 40136939708425) (lf 141302345490653)) (node (node (lf 10537361557) (lf 3408183) (lf 10537361557) (lf 10537361557)) (node (lf 35737953558569) (lf 131953878499386) (lf 35737953558569) (lf 35737953558569)) (lf 1695823) (lf 132506789404873)) (node (node (lf 8338730055520019054755) (lf 3539303) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12685107373) (lf 136355548954736) (lf 12685107373) (lf 12685107373)) (lf 122060287959190) (lf 132507192058031))) (node (node (node (lf 9961593105864873607174) (lf 14093889002892771967038) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703019) (lf 11274616839) (lf 3288703019) (lf 3288703019)) (lf 9445602264933327044768) (lf 69825498701915)) (node (node (lf 1253401) (lf 3514795) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497320592) (lf 102264782405656) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128106595147913) (lf 15772442819)) (node (node (lf 4228112411) (lf 3440961) (lf 4228112411) (lf 4228112411)) (node (lf 106115288719513) (lf 119860189937736) (lf 106115288719513) (lf 106115288719513)) (lf 14966972619) (lf 131407546245291)) (node (node (lf 56628003266595) (lf 3473785) (lf 56628003266595) (lf 56628003266595)) (lf 35738356244511) (lf 14564384969) (lf 62129856946225)))) (node (node (node (node (lf 303109) (lf 9445818464107210014896) (lf 303109) (lf 303109)) (node (lf 57727112241161) (lf 1105925) (lf 57727112241161) (lf 57727112241161)) (lf 140200686117039) (lf 1794139)) (node (node (lf 1204243) (lf 70927023743041) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 1916935) (lf 1433647) (lf 1433647)) (lf 13758963909) (lf 123710025162911)) (node (node (lf 50029859659795) (lf 3162391) (lf 50029859659795) (lf 50029859659795)) (node (lf 12684927125) (lf 11275108392) (lf 12684927125) (lf 12684927125)) (lf 129207314784459) (lf 131407143297191)) (node (node (lf 53328528777241) (lf 3408215) (lf 53328528777241) (lf 53328528777241)) (node (lf 1414164371881811994) (lf 126458467762266) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 132506252353737) (lf 132507057873101))) (node (node (node (lf 40134926082057) (lf 141303956054201) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 12885991488) (lf 128104447385737) (lf 128104447385737)) (lf 35738356228129) (lf 120960977551514)) (node (node (lf 10537345173) (lf 141304358969585) (lf 10537345173) (lf 10537345173)) (node (lf 12819226791) (lf 12482723857) (lf 12819226791) (lf 12819226791)) (lf 127007486189767) (lf 1843297)) (node (node (lf 981886983952629915) (lf 3227941) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101717107957911) (lf 131953610063926) (lf 101717107957911) (lf 101717107957911)) (lf 7315628109) (lf 57731273269289)) (node (node (lf 1335331) (lf 3473761) (lf 1335331) (lf 1335331)) (node (lf 855786745484361882) (lf 16643981412) (lf 855786745484361882) (lf 855786745484361882)) (lf 1761367) (lf 69826572574799))) (node (node (node (lf 1679505) (lf 139104127525053) (lf 1679505) (lf 1679505)) (node (lf 129204227498147) (lf 16107217008) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744817) (lf 139103053766813)) (node (node (lf 100615985504407) (lf 9482761497348356702400) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318524526761) (lf 1916945) (lf 97318524526761) (lf 97318524526761)) (lf 99135754527527676485877828) (lf 141302345490641)) (node (node (lf 12684894365) (lf 3522871) (lf 12684894365) (lf 12684894365)) (node (lf 66524279136297) (lf 109964048269376) (lf 66524279136297) (lf 66524279136297)) (lf 7449747535) (lf 128108608430249)) (node (node (lf 95119098552483) (lf 3342703) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100906021021) (lf 139654620758136) (lf 139100906021021) (lf 139100906021021)) (lf 1777753) (lf 131407411994831))) (node (node (node (lf 1302663) (lf 141304358756543) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 12482723847) (lf 3288703013) (lf 3288703013)) (lf 5033730115) (lf 53332690001951)) (node (node (lf 48930482233353) (lf 3227913) (lf 48930482233353) (lf 48930482233353)) (node (lf 1466531) (lf 119856968712216) (lf 1466531) (lf 1466531)) (lf 128107668971721) (lf 59930162274341)) (node (node (lf 10805829787) (lf 3547567) (lf 10805829787) (lf 10805829787)) (node (lf 136901614297241) (lf 15705112648) (lf 136901614297241) (lf 136901614297241)) (lf 16040845519) (lf 131407411962059)) (node (node (lf 127004935774371) (lf 3219847) (lf 127004935774371) (lf 127004935774371)) (lf 69823350956087) (lf 136904298930391) (lf 62129454063665))))))
set_option maxRecDepth 524288 in
private def p2223197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x337439587670ec629545208a5d095a35de3dc87069aeb182c5264d738e5607a4102876714aa2904256870a9ae30d546b7c9c713122504010801f003631c467b81e9108a1cac6b78a31044631ec52a875b0eaa29045288a5d09ce1ff43804c7b8042006c3078c7a9adf1cac010801b19ba1d9c63d8a54995332a44384cf1947a23346784d6d8c16329a6b5c7b90e5a1c226b4c4ad0b8933e62088cf89acf08143914ce98042007c00d8c7106e607a4422872b19da08946748a409acb0c0c21383b89a4b19f443945c1819e28d406285df0bd617942f485c101fa29845268a4119ee357444688d911aa230451e8a5d14d221cc50788fb12e634942284d638d5e35863f388829abf13043904d5d87e2339a6adc86f1ab332844dc4d57857e022a6aac6d31aa723cc4de4d518bf233da6a7c7551085348e6918ce69a9b064462f455f8abe21ba676c01f00361cac3b38cec9a971a4c2eb4d298c0634a26a4c385108d34762ef8cb70bb229342608d1c939328144e44d478f5201b26a2cc17128131a663a84c114aa07cc5188c69071e21226a1c9c3125135064398a41190e286268ac5ef0be6293446c8a609a233454530888d1a2222fc4608a6514ba29342f78587148231d462f84a3098219c43538a5514921eec32386cf0e1e34fe63389b89a7b210c3b0875b1a62297452a87b910e134ee68a8a610bbe007c00d8cb71086293439585ef14821d843b38a5d146222d4675c22505ae251467584509a731d844214d37943e317c42186710bb215ec69888731a6b225444f88a114ca297452687610eaa198c26684830b6531e62f78c7899a32234668887314aa19c426085da9a67317c33888731a6328544798959066534be24f85b29a5b2554695ca1112e5341662f8847108619c467f8d049a27177c6894d2998d2210a68ec5ef1481344e4218c69148217bc6894c6998d23472693c8f313e5349616b8d18925b27f44964d238bbe21fc2eb4d2193e627d44bb4d1f92e619c467f4d1b8eaa1d8c68d8a549a0b25046824d1d94aa1d9c68dc1f3146134665188d178ece329a68ac5f11a2732dc5264d11917622dc52685f114c1343e0c884388ad721cc2b588709a1b1a9c31d4d0b87fe0cca684c69d110d341e17e83b8925f27fc4974d059a0a0e245184d058e56007c00d81f30452295416b875514b9308e44288870d62308a681c379119a211400c83e505f631c41908479038e08bc14881e699eb0de446c8cf49a0317142b4886e99ff23ec507887299fb0f941b6847299f70f6c1dc4cf986060d3267bc373108d33d6305884699e7232c678ca6519df20c45284ced844a28c2675c8f512f133a62718a31095a081452a4ce785f60dcc1a64ce591ea2512611cc2314b1338e35285250c81338624e85b299bf0e146694cdd8eba0e3c4224cdb8fa6221266cc66b10c1280e5028a0299af17e44244cd586f2287c17d8c7119820afc10881c70642115c669c5f9108d31266248a0e99a3223446a88710f722972667c8c31921333639587390e7e297452088bf0c06210a665c417181932fe2ff8cbe99930bec4154cc79132331633b8872998719c42eb4cc185f60db41a64cbf8d3a175a65ec6a90bb932ee178847899731edc3914cb78d3a17d42eb4cb5818a32ba659c6510c7532c61f3806c995f0bec1b7834e995b23344234cab8bf2329a654cca11311329e1c48848994b225c3dc883910e2328e4f78ca19422283a64fc9f3193b27d44f14c9b8d4e1772476c8ed024d32662558706992f0c1c1828016992b2334649c379108932461c2884492c723ec4b14c8f944e287c1bc8351083610640454c8d8bf2322e4668c8986f2211a643c4e3190b23dc4c74c838c1e210a640ca61105e294263fc9a113ea285263ec38511ae211263dca41095a138a63cca4118ef130463ac5f70bb131ce3e98824929b0f9423c48ed926623b44a6825698e30bec1b9834e98df1d5446a884298db22f4635c3e510c531a626086030bb1319e50889cc98cb153c0364c6382ce19bc2a285530f1931864608619108d311e2a28c4698bf17e42eb4c558afa315262ec7e90afa022a62dc2690f1d31660ff875d0e49315e3e5878e98ab0b0c0454c53917e220a628c6f5002d313e2a3828f00d931361108c4b939a31265088940988f151c4304c45875a18ea621c7d91172220a620c0d501a6301261fc95b187b279c4e94c3b88561ac44454c398772064431d4c37827218ea61ac0cf066930ce0f9833298631dec4154c2f8eee21ec4314c2d8de220aa615c65d00d930a61ef8c12984f0c241858016984b1e243c7829b0a8e01b2611c7e50fc6022a488c911120b0164473c8e71209308610182c491c323840014c1f8dee149c3c64c1d8006016447089fd1205306e1998c1993de305e5088954982b27343834c138f4a1e8c0364c118a4a303e3558638981b0bf41e783b897f320a45fc4c0b880e21c2604c4c10ba9301e290848e980b07e40fd8c03800601dc47289ff12213006488807697ff28444f74bfd890e12143c34bfb81c617625fcc2050e492fde42c85ba97eb02ec2dc4bf383c20c925f8c0c10b712fbe5978bed86ca2c425f5cbeb171617b45ba4beb8bc6179c5bc4be986aa0c825f3cbe7177e2f243968bd697cf2f9c5dc873517792f9e3978741178d2f965c685e317552f8e09d800500d9) (q (ReplayFast.packedGroup 6 0x218c1f38c2a9adf17e45cc4d5d97021d2c5924d479a8e2df43a58b209a8f1cc43998b169857197c6154d41883a221a69ec3e5064534ee25f87209a6f17ec2ec4d358eae1c8a699c3f3089934a60b085531a8d348e2d8850a9a3b079468dc2eb04a126364f3898c9a33101c6924d1587162112689c6f10e41344630988469a0b07a41a74d0391f626742e24cf38c262122678c7cd18a533be33e8ceb87fe21ca674c613191d334633e8d25199b31fc2e24cbb93ea2682647c38b108d321e508899c99030b5c1144c7b83d21c32520c7a907d6218a4a2c3ed07d6251250ec4ad0e0d157e05d8139016115762ae855e936f16c4193498f870232ea4a2c7a700d92466172846e91e3008400d874d1999170e17e83cf064100060008c8089c30cc422840fb936e03e603b88f11231000606284e1019e28d42e18355000203e407d8d73147a35c447d884701ee283c6ba8ce7083a29a420d83f105f6289c35f8d25112629941f28d03064605740db48f58b1e1b4207dc8f5111a339c63883f101f628f446c88c311ae29345348a5d0cfa349450788fb13721b442c7894481f70d8c518820514aa03ec1f8888d19de299446488b714ba29a464789458c1e290247ac35510921cac4468a1f0042006c6738c7105f60fc415f88f514620d8c51e88d91186235c22b8a4d14d229741908d25038e283c10888fb0eb6262466848f58e56008400d8d170eba29046438a548b8713840678a35018a00046758a1d128a28f41bc88450e56006c00e88f5020e065400f8cc118e235bc1f8841d03d223ec5348d03139a35e45328a31044a251c47b898f18f629543aa875b14ba290444885c2928b25140d18d74928b007400d810711eb249c47a8945131a33a2676c6730c55170e010801b1282251c47d88f7141e263c43985c309c533ae07d8a3519d6068c6784ceb911a007400d8107124623ec5078ceb147a230c5348d5d1a4933ae00d801d020e24944798977124623ec5078ce7111a0fc42268d2514d222dc2138a65078e28e266ac8290f11170609c864089c3291400080c509c203e42e085f919530d5442345c18bf21702647c0210036163c39b87b91952139a2e0c88d0b8228f446c88d7149a29742e08a3d06aa008400d8c5f0bb219c442484a30e56323c520858f09c61b446a9898a991f1d6c3b38a3106ba335451a45c1944e287c1ac8363146a28c46738c71040217642eb857b0322022a270ca450bf213842e08d49147917062708a45000203142e04a1d99ee28d22e0c01d0036317c2ec8671108e15ec64788f5124e041c0d18a4d196e29a42e083ff1439323e421872b0bb2128c010801b128a26342718a4119ee33b46948a348b83128c4218a1f1a6a1702512c48309991706421872b0042006c2e08d40943b0dcc51a45c190861d6c3b38cf714aa28c451a81f31a79138652285f90b82291400080c5143a28f446b8a5d118629a44668a6511b229344468a27143e008400d8c5f0bb219c4251857b144a29042c784e1131623cc4de86c90c86191c2d98a4909061aa4266808b19d628d41068c8e99d7287c00c84071472309c6168a58944b317c2ec857b094619c42608a2514a928764468a450002031400e801b143a29a446088b7149a29940d18107124a23cc4de8c5f0ce21a9c3668647149128762e083f1018a0ffc6738a3491d71f0c43745c1911a291400080c50b8228f446c88c311ae29345348a5d0bf223ac520858f0042006c62f85d90ce2128c2708cff131123ae62f8c750ce215ec4398a0f142a23ec479894112b228744758a348b8329142fc888d0002008400e801b0b8229a446088bf149a29740d18107124a249c47988f512ee263422882d71462329c68b872b19a32904666c58f09cd31e61b9884898d319c443945c1948a00040628c5f0ce2223400e801b10e6283c47d8923020e068c07dccf31499000607d85c10001312e1f288649847308c4fd400180023202611c225129323e44a44001948a03f42ef80c5000228f46118d488e1f1ee43874c238bbe223446c88c311ae34545268a6914ba290463c8c75097a317c52a84a30ce228963dc886f141e285447d88f31282274450e8a3518d21c34676873910920e3c5184a1d86f2323c42481e919d923ae63483328003000451a88eb1439250e4fa8942938f21cc65089c6943b177c67b48eb800228d452280fd018a35744758d2314d126160c882bf086d23ae63883730bbe212439581e9111a007c00d8d7f146208944a088fb141e330c4394001948a289c50f800111d60fc41ff8c2314d123ae07e80fb018a23ac5348d131a7523ae07e85df018a210c475889f14ba346c69b48eb81fa177c0628d050bbe34da000c0cb148a03f407d85df018a28940008a1d19a20cc41ff83fb14d2344468e88c1117e01dc52a8a4d14ba244c2f788eb148226142598d19003e006c66682d70446312c3854cd1911a177c6688a691a3a230445f8a55149a29742f78a411a32007c00d8ccd03e633aa668c88d0bbe007c00d8d7f146234cc52a8c79149a235452e82d708a225cc4bb88fb11e6283c4a18cd104521d445204d339afe28c444681f31a6535fe2ef8d17148229442f78a4d119620c45324d7d8f4e351a6bdc303077135ce1aa802100360d8c5188c71040a211452a872b0ece2904643cd73095a321c4ea4d79908a) (ReplayFast.packedGroup 6 0x2b940a3816d0aba1edc1578e1700ee1cac48a883913b610fc49d81a4894f0d1c5788677018a177c04e809b013201e45388643156a129c56680f30b9226744d28a11138626e450c84db15d2255444688a11afe2b141bc847708f20fc442f88790f6e208a4aac09b0132349436683f103462b144668e4e89b7026c04c88991a4a1b341f881a3158a0f941b6846e894f17e473243478bbe23ec32183470bee17ec2fc8ac9156a2ba46cc89550cea19e426d8883094e2b74494c7dd15c1136e4ee888d117222f441c8ae5158a27cc2c781a31aa9129e4ee8ab5018a221c44183f10f6e129c7348ac5034622cc41c89f713e627e44f389f51386274c4de89290e0e1b4c26d8104894f0314536808d00f229c45138abd01da027c19a895b13ce274c3848707094e30124aac9dd156a031404c807914e238fc5628e69117a2af46c98887110620ac1f887b718e60cd456e895b12aa279c50889d313721c2471281f315ca2ae41f2898e98e71c446394e3f834622cc3668e279aa620e26ccce3f1c4e2af47348ac498e727746398ae5115e38944de89f513e620e4628c3691b322ae24eec72b0e761d3456e8c7315c90d1e56686731cc639a45628acd018a177c03c8a710b92267450889b913de27747358887068e20ac6288ab501de00440098e6698a3177c308861301b62b245748c51116620e439d8adc9cd7177c44688b90d921b3457281a30b1e2ad43088ac89cd322f46a04e6783461b3444688b511062b943e987cd0df527764dc85df06aa27745628e67156a068c1b383630d9a2ba455c888d116a21143b18ae49ccf184c732ce2d15d1398e5668673018a177c03c8a7101e6184430985c915922ba44ce8a11137238946eecddd15c939864e189c09c8f01e453880c11c8d397e00981391b91397617e83b69bc703146f189b89cb72ad472cc099012e0e2c3098e329caf184c3058ab515aa39560d18de51ca739343664e519186026c04c841d1c9f0de423b4e4d990e26e247dc8fb1c79392e3e68ae091f723ec03e80790cb2198c35a4e4980f229c40848e47814a03b2722c8011c87283c720ca1113c138fe04c809706aa0d8455a85fb1c67030408b48fb91f638cc71ecaed10622b6271dc7b915c230b456e4e39908621241bc88da9c6f026404b80e31c6b0dfc08a4e3380fa01e432c86630d7138c63ae8ab893bb026c04c88bd13b93896457858f0bda1b2270ec3f1110923ee7128ae500b6017c34e86a70cde2b543218e2d15d222dc2fc884710860d543958ad90712323c1b98d4915722ad455e8ac5034622d416b88fb15ba38345648e1d0b1e17bc43186d30f2223de47b89c091f70b5c0f98e3111f625044b989e10442114437e83f11c5e200a718c955139a0ccc38483f11c5f1edc4424e2d905e2b62715c4c7091d38a605d83269c4f026404b835506b60d9c55e8ab501c617ec08a4e2580b6017c34e86a70cde377645c8ddc9c47038c69b4e2181820e5270fc1a31569387602f8a2b061a0c6c41585b9090e128270dcded10551e063c083be9c33181c6474d7b958235ec55e4e17813a026c41288591041385604e809b1192384e3aa882491e727444798a1510dd384603d805d002a1bdc3c7882b060609aa707c30504d5383604e80971c1713043ad86030a11382630188489c0f068c3664e058e561d9c701cab91c0307cc3844dff8b1e1b226feca1512b327d44ac4dfb942a37e64fa89d09bef1e743f84df58f0e2b826f9c6f10f0d37c63ce8ae091ef36f447b89e89bdf26944e1895c9bdb004400986fa9bbb37745704c5194e228ac3798c509aa7354c4f94deb85ae089a6f4c38b022d379e64389ee9bcb033c2e44de391f626742e44ddf80f60174442888310c621846ef83a704d6074c6f0c1d51055377e03e805f0f161e24318848d0a511156423845500f601e41ed8cf70861377604e809b0f9a1e744114ddb87120e1455c8ac5116a376616b88029baf026c04b837d1b2137564508cee9ba7196431c4dd186fa0d3a6e7c3891089366604d809706aa0d846cc4dcd84161ca26e5c1a311e937262958640998b0fe46624dc7917221824bec6fb105523e647c897c9b8b19f44374dc38b1e22a44054dc186e60bec1904dbf8b1e20026dec8b50b1e202a6ddc369107136e632185ba9b6f124c25284e29b6b19c431c4db3819e36c61f983349b5f026404b807914e20304192810f06020bec07a4dad8c8612442dd4dab83e61c2a60ccc19066936a63aa88c91089369e4aa8a11124536961ed8436993b32744924da38f6e1c82472c9ff11c9244648880769b43033c2e54d9f895a163c40089e1182b284460a4d9d83360ff42284c73813a026c45c8c729b371d7c3904903920601626ccc24f040a2af2471c75f06d22ae2470c8e311c1277620e84768f8f01dc3e38917136a277243ac89f07f221d24c9c9fd1325365e0e38345064933664688d9519621e9c66c4d9590ca218c3368d7c9b2702b40764d91840a093a658c3e91961363e10487249b1b1f5c10487229b170dd41a54d89977e1fcc3a18be709822e0a6c3cc470a5136164418887084231526c1c015098e1c8439287d7041d35766ae8d83162e1d145bd4d838ea21d0c58f4d81970e1d2c5e14d5d9aba2ef26bfcae5113a2bc26bcca430e96294a6bacd710f521e9c615806d1ae70fa44324d7190c2))) (q (q (ReplayFast.packedGroup 6 0x3a6e0c884369d332d541e38b6a9d2f15342d0445587ca115274ac3571d270fcc1994e918f3a2eea747c7631b9d3a361ab8e6783e6399c3834d578072355a745c7db1d1310a44424e87804a00a42dc4e858c0634e2741c5f90b6d3a062a588609cff10bc35888869cfb2aa40454e7b831a177273cc1590c7d243e4fe890e9cef12142954e75974a183c5bb4e73804a058c6be494594a62512738c025005216ea737c7d315c939b64458883082e237a735c42706a5399e61f83329cc722dc4414e4b917e210a724c2d7101538ee181882a939727d44e5492593ea24921a3c3470cb238f24aac955142d136e46684da9c6f230c4234e1f91ae353a70bc8d71a91383e3c28640931727d44c54e058bee3022701c959066937fe05d832292bf25fc4af4df78f0a0efa02dc07900b637d6057813a992f28ac5388c969bb7004c26380ed0bb935ee3ee8882868f2b641a38d23905e2ba2677c8b90fa6220a507cc3d134523ce651886e88ab0f6c21843479c7a198c56a834711f6190c4798a0f15e2220c7258ae508aa22d467744559106221c49487b71a461e4422a88629a472b7457288430e56211c6918d7b13ea278c6ed4d7b93a233dc7028abc9a472b943958ac90eda163c1c7839310022b1455a89e5034617bc4f389bf0da530c66cc8978941f38f43318ad515a219dc43588f3068e190c6188ae5184e353c56e8d23158a22844378a15141e27d450889d1137237dc6fa8abd1af6211a6fbc09d013601ec03e8e171bee209a6fac72b0ec6380a6bdc37f10862ad43b081a3159217bc3664d2391e6136c71e4c27813a026c6134c31986233be26d8ac498632274568867718620f0467b8abd07fe33ac5078a1112e6211c1aa844d0896068c16b8ab507262ae2618c7f315a219dc56c805d00be218c3c887af19de0fc41ff83f9157a2b041818c31076d33be44e809d012e33bc56e872d0f72270443984a3142e279c4f288011006163c16b8ac915721d9c2844cef913a211c42183550e561d6c3ae8ac915720b5c6de89e113ca28444f38a0f12f234946758451159a2af40d18e37156923ce71e866315aa2b641a38ad111f628ac02f888d10ba216445b88c9119a2bc45728ac50cee23cc5668c5f1c1e37d42ea84a313822b7470684c7094216e41b98e4893831cb46bb8dfb10e523ce4798e3d0cc62b5456888b715e219dc4668ac511922b9442e888d068e027404c80970c8627046778a151426283c4fa8a05142226844d589730c5604646bd8daf159237fc25185cf0b8a03142f28ab5022a044441e8d229bff223404e8099012e140c28485b10ece2ae416b8451107a045c70f4daf8bc237fa677cad10cee3494677886f07f22af456083031c75270633b89c091e738f43318ad515a222dc5788677119a2b144648ae510b22174446834711f6190c1aa8df5159a23cc6d78ac90bc2163c36489c19376270450289c3135628643158d25023235ea6d7c355013a026404b85030a1216c43b3811715720d8c55a48f395b2128c6d78add0e5a1ee44798d769b5f0d5402e8a2b14e201f4424875b0eba132c55c801506c6079c6d78ab49beb383c2ea88490e56128c568867700fa017c4398a1513ea27446bb8add098e1c5c38985291be9395e4188aec9aab027404d87911aaa2082716c7b70f0d38462f988389af70fc41ff83f91af5379e6f388389c1f0fc403c805b07fe0fe455e8ac106060ee409e80ab0bad37c625185c49b33279c4f24d7f8e6e2ffe2f084ad0b1e137a536c2fd105527ce7128e4d0b892776180882a887f0fe44384347868e10fc3058ae8929b1ee42568921999a21ba489c0cf06b237941ff855d9bde0cd226dc09b01320e144a6443f887e0d1a26cc91300ed10fe416866315d90d1e2ef8ad111f6026404b805b00be190c56a866f0b5a0d1c2ae810f0bf618443098355159a2b245748673087e2bc44ee84d9107222cc1c18ac489b327cc4fa89bd1c4a136c572443f8c262ba42fd8acd0ce6184456480f70bbe190c21f889909b22b943a68e271c49136644c86430bbe19cc26c8d2502f221bc15787b714da023470b872b107227c44f78a05142226ac4ce86290c5617142b080a100ee24545ff89db11a224845628ceb01ad136650a8a0f13ea28444d089f31372171441c84d90d912ffe44c85df013a026c5ff872b107227cc4fa8a1510de309e3db8df097ff027404d88250f6e2b644378747141e2ffc41c455d95aa177c47d8643156a38b4574860f0bf22b2456686730aba309c6bf88c90bbe027404d8add095a17144d289c3143236646f8cdf1104536664648af1013a026c04c807b00fa1edc3f8886f10f21e7445083f1104e2b1442084769aff38546aac7cb15c1309e578867300f601745158a7115ca35fc2c786c9137a26ec4e089f5140a270c4d089ab143237942e2862910de2af4256850d0f6e2b8456e86f11c2220ac3c78c271c1d15762fc8acd0c1e2b242ef88b711061edc7258ae50aba24a456e8c73895a274e2e289a312ab279c4e987068abb17e4566860f1592177c39587370ea2211456e8ab919ba0df45628abd116a395a26dc8b91c96220a253c4810a1d0d1e062834715e2129c21fc6770bbe29b4046864301ee17ec3088613159a2b2457488990b92267c4ce89a5140a28444e189ab137227bc50c862b1c4a1b343648d2510de) (ReplayFast.packedGroup 6 0x2c2c2f78b829e5f127c2814d338936140a554cd3315513cb60c780f49e571bcc3904f298e8a1d3c5df4f2785fe20ac0e583209e4b0c8c19482ff03cd013604b804c9e473c84588835915e53c861b1835715e93c7e3c98bba9e3b2eac2f88b029e372eac3238b9c9e332bfc0678b349a6734cc5c585eb16013c5e787866f0b653c3e2dc81650b652a4647d86571521360e074834c9aef0bd414a82890f1134ce2f185f115f932964f685e314092ac64b8864713d92ab6242849d15392a36008830115192aa65d98b950bca2c2a552c027004a0ca2550c03b00721ca254ec78714de1ed254cc35507160dcc5848b3f034634ca54ac72d16412a46318865b14de01b2546c0bb15130c941918a85852e079a540c5270a3e18c425085b294fb183c53cc75b109129d61f98357089529c6293848e94df1e1c147878e94cf068c1b1845294970fcc1ab81f3066634b42254a338de6360a517c7351949288e4498dc494231cb46bb401794be005a502ca47142127fe51f8a0493fb28dc4ff49f594ce27f24f6ca4f13e9279e53189ec93b729ac4f349c394b6276a4daca43138526ae51789b49353295c4d549a594a626a24caca33134925fe51d899492e3292c4bf408b9456022a4b5ca2b12e12596514896a806b008c01a402b944200aa00cc01912c9287e1588f0e809b008c026404980460122025c0230095010e04780428083023c0204045811e0112021c02d008501060168040808b00b4022408b9446022a007c00f01150036006808a8017002c0454017954a005a508ca8d002d2816542801693ff29f400b49fd955a005a4faca95002d27b6554801693cf2ac400b49db9542005a4e1ca89002d26d653a801693572a7400b49a99532005a4d2ca79002d2656540801692ff2a4400b497194e2005a4b5ca6f002d0206040801680ff01fc00b403b8076005a01cc039002d00d601a8016805700ac00b4965943e005a041c083002d00de01b801680b325c402c400392e2000a480c971120101de4da80769213276c48448ef93b623ba474c9ed11d124fe4f6893e923b27b448e48ff93da23fa4a5c9ff132924f64ff894a923f27f448f40a393ea028a49bca05135524d65028964925728444d4417d92fe05f248dc97f12d5245e4bf892a922b270c4d241c593ce24f40e2417d926e05f2486c93502f9028e48d80a280ef245c03b4909922a01da02cc90d00b1241e483805891df242402c400391de000a474c8e90005316e37c8c5a9b07003c6c14c41805e3102602c031180934a604c8d289d4b00ec7524e1b815e386a6edc00f1bb5361601d8d849aeb23446ba4d97860a365a6efc8b71bbd3b761c98edc9d6b0c1475a4cfb85fa33ea6c6c6f51b19363e37a8d8e91e317b44784c5d8076317216dc09305b5315e3788c5685bb024c16e41a58122069216cc09305b1077600f81dc81af00bc06b44b3806612ca25ac0330969125e01084968b2302542c84c598dea3162021c01b0085010600d8040816b007405a4593812a164a022c01b00893b7e4668ede9e2b0e142e14f0f81363c3a74bc09d1d2d289601d8a249baf1d746eb4d93806e364a2d3c09d0b4d134e01d84d2899700ec26544cf8076133a268c03b09a1133601d84cc809b00d402645a9813a16a22d0c09d0b41169604e85a48b4702742d142f581360bd2179c09b05e50be604d82f8836b02640da41bb813206ea024c035009106f604c81bc809700d402541b7813206da62ac03b18a903b601b80ec81df00dc07740f3806e03ca078c03701e1084e01c8212841f00e410740f5806e03d217bc09b05ed06e604c81b8842b00e410a421180720842250c0290941079e01381e69d8f02647634e778a8639da789c1e103ca09b2788c5eb1bc93c3e14482f69e1b0c0c75f4f0b8a4a1e32784c4c90e513c1e2bf857110493c1640f8573104d3c0e1f888709e03149437887df0f0d3bfe29285809dfb35643684efb808e045a77cc77d0c7d3bde0c583b89a53218c69488649deb1e7c3d0806c9de7304c4314ef184c20eda487c90f00ed3bbe147826c89331394273847d09313bb615782ad06653bae3418872921701644da890a9dd31a142e24ee7903e15344124ee59122163c7228dc49dc71b444f2c9e513ce26fa472c8e50005254633885dc91cf0b6402c88e712a1335666a83b69dc30a9415183329dbf0f544314edd8ece186c4264edb8ece211276cc5830946142276bc1cf039a0eda76acc7f1bc93b4e30d88489da30a2c1db41f983f21c22425c7670c06212a767c269076d3b3625c85d49d971a9c4454ec992460412762c4a31d893b1e0bf8155036d3b162c185029d871d8c42249a193ea26842e44e419002273672089cc93a328543dc872d13a13b063b388488f5b0efc1db815918491eae3d5806b0f593afe102834a93a327d44e887089d7b1d146ec4ebb880e0e7a75ccc0b10e23ade1fc8b2e9d6b082c1a94eb380d2019c3d74d4d8cb22194695c63b0c720a6c0ac8c4700d91576067855d1d5910d60c68d4c886710d40428432933b0d640d18de5089a34ac4ce4eb18d1e21ca757ce4518153ab606785e90b953aae4aa88709d5327444fa8a1510e13a9e081810103462c7401f8b789d4b132c2b7857d10413a8e15e826c9d4319b4335806c9d3f199c334806c9d3b19ec368855b0b89119623284570695)) (q (ReplayFast.packedGroup 6 0x42fe1dc828d077d42f61e38f90a177341c1de82bb1ddd42e616b874f10110ff641580a9061200ea155c33505560ff44875087913e21d47218ebc88c7198c43088650536421c036854d0dca1bbc23190b7830a06d2843c15f02c6421a85ac37318e20d2c052842501dd42ce21383b6892f14cc24b50b195aa003400589eca15f10bc0774fe38de23f8a856c3730695159e01989050acd42ae4e68802a1531abc3f3888aa14f061c07650a58de61bd44e145678ace05ec60042ab866a0aac19b50a3840a0df41264f6190523d82850c49f20a523ae006800f006d1a2634488eaa13f1f2c391509d8bb215ec512509b8be617a45ca5099812a023c2738ac6a12f1e745e850958d0a2e32849c2ef104542464678864a11f198c3288ba692431efc2548920a11b1d0458f508b91b23e1a844c105122e269a843c8cb0cc616f437786e90ae2152442184f90b4542162769083890612827eec6510b6d1a467ee8fea81f703ec3485081891215d4265507f9bf2287283eccbb1bc941ee4cc859087cf3e3c33483e6a0f336644005077812a024c4045075881241c63e08870a0db41c48365073804a00a433185bca0e3026404e88fb0ddd41be33185b687cf3e3c77983e71d3d41b604c809d0dd941ae3aa8848a03b0d8c80e44b58bde12d2834c58f0bde3f6c12b86d10c9a40ea833c2d31015419615382ad044d418e1b181a308a141860f68708a0bf121482ec5430941416e1fc9016a0b323fc483505791f2271282ad04309bd14f62c6853d1001129625285c4a0a717dc2d950518bf616da827c6590b6d41362a1863ea097163c58b49558f8612ac4aa88ea8f330b4c3cc8802a0931cac4245047812a3dd2822c5cd2087321c4c44a798c3629e271ac0e30c0e38d2604c6031811410649589b8a07f0fe4439503d8da23f2c81dc199122140e67a6863e927724ec31c5037860e20aa818c6492061053e2f0858f1b5e053c3685035860a40ce37c882aa0630474315502f8c5614d4317502d8de219644158639060e0c142938aa0a05700fc271493b831618fa484c1a5121224ea814c6d10a721b32813c0c50205409649a8974896b00fc27284b509cd3e7e019802d1f3e2a1a811c04109c9408661e870c9f571f047d5440b88161024600501f8b0a12a4272501d87f2406280dc5410b4140661e390178346113280ac161022d404e0ba80a1024d404600689949f9300344f342799cc21b3212bc64b1f9107060e0827904ad403e2c286d0a01b17e43098afc803b007400d80010205402e4148722a01302842e44d018d1a3402803c68d199a23aa7f2c65910c221947f28d2aa00b1d5c6af4d319a6221c26b9c1cd04d5330e4ab8a13066a21cc0628cc29ae335cc6098d70a0072dcc1f98b44a003181426085d89fff023c04982289ffb349c4b34ffb8de21e227fcc6031f393fde3dc8b689ae7197c6b94fe187223f827fac80310020b347ba4ff3947e304c5b54ff18df2097c3c44fef819e2bca7f6c00f001600e27f5c03f09cd3fa63ca858d10013f961f48cb1188e154431f8fe50b7534ae4328d2b10c13f9e2bb8e769cf3246c1cf4d4d8cb22194430829b1ce2353473c816300da311c31f8fe5814e3d3273cc29b0cb239c42db85bb0c1e1544250806d090a39e27f1c7cb0e41246e48d8a1a9fc3181c4234fdf975a1ee45d84fdd931a249a7edc58f0bde1b227ecc671018a317a7ebca3f158a2dac43188650cda304a25ac47d09693f562fc88429fa72b6c54d89109fa31d4c5bd4fcf8bf63f3607185d69f9719147e4c5890d913f1e16b844a9f8b038c1a64fc385ae299a7e0cbcf0b1e2dfa7dfce610d913ef67268dae9f7731fc4374fb991f2286a7dbc39110993ed620383349f67284c4374fb18afa132a7d7cb7f14862b247cc4fad85ae36f27d5c2cd10113ea6414834c94c7298c5748f9917a13e9e3aa88449f4b184c7d1c37f108d3e86062834c983b048c60e4f878c263e1a7cfc58f09c93e763ad88429f37025404886d09f333e3c336866b18263e5e65888629f2b186c4234f9397562e343398b9c95a32b44007800b001a25c27c8c2d714953e1e1c88846824b3e1c0924f8f90c221941f48c129f1b0c141084f8b8aa2153c4304f89834a23bc49d40038006261a7c3c92f18013e16600894b0a1d3e067c08f8317361a145c54f838cee19f45c44f81976e2e643398ba89eff096c3c54f7d8b72120c2ec4f7b8d5e1ac40074f798ae215ec2844f77962a1d145b647ad84d21eb27bac58d0b0e24427b9c0c307c60c8a7b8c0cf0b993dbe7b78b1106d22bd27b7c36106be2bca7b6c18b02793dae5db864717513da60c281b69ecf08243944f659dea1e1a7b1c0890aee3d863c78a6f04d53d7e3a48e3e9ebb01fc04186b49eb700ec01b85d89eb3063c07945a78ae2169a7abc5e91bc93d560d186ce9ea72ebc3238ba09e973adc7a54f5187f2101c5974eb790e63d2475b4f4f9e922cf27a6c18b02753d2e5a38ceb16593c7e78f8bce9e93101c4394f478b1e00fc2724dab96562f346d58b449e8b1acc2bf86b9010a063c3f787170bb13d0e2bf87ef1e83021435d4f3f804e00941924f3d8df21ade17f882a8d671adc04386b29e77020c03f86ba9e73203c40c87869e6f1bdc4154f35831e03ba799cdef066d3cc67988f330bda17cc5804f3396f217c457d4f319766) (ReplayFast.packedGroup 6 0x3a1c2ef91091f0a28fc51b90db149e18548668a42a1b700240028007146e008c0128027064a44241c589ab222619c486d4e039d0e380c899c60b149d380e51b91091d0e008c0128027064a438c5238009000a001c1c589ab019e20fc89c8e0312ee0c9c1e08f85147e068c22688ad13ea44cc677513987e2336a89bc8bf1a9d44d61ed832680c328dc7c28a3f07fe29ac4608060a26719c488951319192353a897c2d7225b163c404512b8bf616e2894c267077d416682c804081170b0c21c40619f0a28fc51b802300c20024003800507e20fcc443888512fe1a8435186970115449e1338429077d4496690844c8d1b1a3425485c4a247060407a51218eba21227b6c67b201d022e7b6808b057a0efa88fc1031b4e0cda88ec20f0e51446e2ba8728881f103c0658334a23319642dd51178cee21cc31583f102320ee24b6c8ef12d928ee51d84070cfa444a839c60b20e544564af8336a2271794870510d88b61ba2883c0d50b913e160048007000a441c4f38009000e00148868f84a223305c19b510f8bba17dc2664ead895a3ab2883c023004a009c883510d80460094013910b87ca0c9a884c02306aa3cfa883c3850649441631c8ab0a2071e344e14d85917a3612880c6731b5d0536228814d089543fe45d8882a1fb18142eb43ab875609aa87dcf8513cd24863468920a1f31a5c44350f78ce6435a87ac8d310c943be100841906a143b641789e69f0b20b44fa4e7193fa0fe4181897e9b6f190c73840238012001c002802313ce20bc5294d798322062c1dd4d778fb61f640454c7b91b235225f1c829154b1c8439287d7041d008e871802294bf03840dc4a5b8f3a270a52bc60714570e4c423402985ae0882011c02900452886375883b0dcd0cf616b8a748053182c74340238052009401185b880cb045c08981810371008e2ef833d004629ac5238a4f000a001c00490f513ea28ac73886430cb2183c3098971148626ac0328a21135212b46b4899f197624dc4de8a150c52143452d889d14be295c446884494af20a40048007000a1cac52b89d294b720a40048007000a36bc4378a5f14af1edc4e18a298f3a1e1a510ca2b145228840048007000a295c39587550eba294c00b8995113a163c6d78921007e26f44dd89b9131632ec49b8ca11fd636dc2e486291a4a21bc24a80cd055e3e1252bca2b105200240038005108a1c8444688c90f6e005c4378d591b5d019652380050012001c87a89f5004629ac4d5833d149e28ac03084cb099e021c04485750afa06dc03283031ec2296a032c82900c600240038065000a28dc48989ff119a33741f2884510c611e43aa8d770f5d0cf6523802314d6293c0028007001243d44fa8a2b1d0e184c2ef89ab05f60e1451b8913147d008e17e8a471ce20014003800921ea27d455288b717c622142bf8a570fba1fa43e9808b031e3a1c30784cb00460cf4422871906a10cf6414833d10821c92011c8b700c601940114a57800a001c00490f513ea22dc5f188850f6e291c7388aa5149e28ac4d490ed031e3a1c30785df0c26290c4d58d69134e257c63d8a3714ae033c1aa8389066e07cc4ca4c7b8bbe290c6b489a3187a12b46bc884506a21cac63d4d79948612b42ef8009000e00141be89951af2274a876ca47001200140038e7121ea27d455288b717c622142bf808b0fca296a5f1ca471ce20014003800921ea27d4552819117c6196435a4be3910220a40038f6314b52a9645b806300ca398c44382c317c62a943ee87e70fa6022c217802380461ebc4314aa5916e221c5528a3f1cc6293c51586430012001c00289a91d0e183c2ef8a431ad232ec4de90d714be1f3452d4be3916e221c73182c30856022c3f18a5a9457002400380050ce219f43398a6b12e222dc731888721da0b0c515842b076243dc0454a2b9cc622dc44382c31456018c030806521de10bc0458be321ef15e432050ef916e221c5528e63058643bc2188023010e062443187eb0eea1902552c417083a008c55250f59062294a877c8bf21dd43ce20b90f19186221a876c00900ca19c433e8a6b1106221c3ee87e70fd243b2877c00900ca314c67888870fb61f64876c52b0116062432050eb8f26005a552c385154943a60ca86cca1cf1f7c7b050e58aee18fa011c3e500c200240038005061a008c52b89aaa1c717e47434a57916e28ec51b8009000e0014552884707ca177c51f83f306b2295c33890e10bf22812870c0cf066a257448a8de4a1bf415c2264a57946e2a941f28a3f06b228ec1f983c1116e21144238009000e001473188870586295c2188a4f010e063486f8a050c06177438b84cca1bf068c1ac80cf066a25644bb844d116a297c86dccf114b5295e2ff8615148e290c067833512ba245475684ad14ae1f7452d46dd837a06d436e8183110d008e45b8847004a008c0028c6121b6181c796810f21bb06140dc50db9cc6221c1618431031a060c08750d9914219f47a550d7916a36ba86ac5f50b6d434e1c590d181820c8a3d9c06900ce1eca867c5cb141f283c38550cd83e6033c256873f007e3ab44d189a719ca245c4af8227020a110419c50cb87d60fb40364c6590c621841f583ed18c943261ee83df1d4201b42a88860a18f353432c886510c20f741ef855100d94316098863e8b3f167c28450c38906134a860c0cf161d)))) (q (q (q (ReplayFast.packedGroup 6 0xea550c005154134a60028d289d3f00147504d95800a3a7a6bec0051de935d60028d949a7f00146be4cd9800a3362658c0051961313e0028d74985700146154c29800a313a036c00500d930960028c24982700146094be3800a30a247dc4890d7e23ec03c807d098e1ad431f805b85fa016a4f6c16702b60eea39ac9a51eba1cd430790ec8e6b001401c803b1052440c39289a91eba177c4d28be3136a1cd4432888d2276279c68f86130c16232446688b7140a26ac4f6801713fe276c256858f034619f45088d3f0da11cd60028be30e6a3dd42dd896b02c644ca881cf5d17c61cd48a0860f10763dd443283150b753dd62a884a09ebb001439a896b22662f8c738c0c30b6d3116342886e97c7001439a896b10b2217c336914a8e6b001401b803b17c6005c62286430cc627b473889e7115e1cd489c915513f239847ae8a050bba31d43388e2513693d760028e7113ce2f8c00b8735188a198c4f688af227245544fc8e6113de321c65080830cd6169432c897112d63a8413a8643006e00ec01a802b12ca00642df86731eba35dc71286cd0d9226d40ca816f22a63e5c4d581a3033e37944ff8f7513fa0c0c734897f20ea276a7cbc611022139c6622866313da19ac5f1801712d63e5c4ff8d1f116a39c45024d1f800a347a738c005188a19b403f866312d619ac7cb81b913fe27b40418be30b4a19644b88643002e00dc01d80350ce6440c4da91530c1e14243b3899505ae04444d581a30bca0d8c36689c511f2114c83183c11ce2218c45b89da9f2f00144668f96a2070014622865912e2198c4f686730c862f8c00b8829007200ec4b585e10b1e36bc4de89bf197636646b489a90e4a1ca4395875d0f6e20244ca82d7138627fc4668f98988b00140408867075631144148083062a16ec881914f8a8614a21d5c28d075540e614982f68e6b0014414803900761cac39a914e988b001403f8867188a25ac18a85bb22ae432c1f685432071455e00283dd075a0f7c31f854300d934de163824a9a3f17e47ad4be3800a01fc01b803b010625ac66c915713fe27b48ac886110ce371c44688c90782276c4f38e7117c6311435d8d3713560d9c0d18d1f0899311631d8c4522b7056409d4be3800a25ac66c89ff13b639c489c89ed007200ec01a89710cee21cc50a8d2722aa1cac17d8313061a09345f189a50e5e26a2738c3ff1ce145664d2800512d63a841f58d95119243b28abc663119e21828aac839105a27d48a282fb13fe0d6c4fe5139800a44e28a9c5b10b5a140a8a8c28b04d544fe002913ea28b45144669140a29f1c944d4514d87ca0584432514b9de6270a8a2c3e5228a218a8a4c161036d451e0ad813ca28b421c4e151438de21f743945087a10e450689d89e6a27f1edc3dc8aa11351421e002896b18260fb484388b7227d44f619183270712079a843c005006e00e463889fd12d6304c1f6879d002e1e943c8807f010200d44ed913d087227fc17b889f210e4504191832102ca055c0f3886519f6093c465897f0e561d743b389ed135226d43dc858f1d5d45061f6838903ce030c1935087800a1e443ce80170f4a25ac609913d13fe276c1f689a50102020c17e914112fe0c441c489952286219474f8c2b13da25c46c386771ec21edc843514390b220fc2db5141800a1e743d28081087a0bdc4b58c1307da450442c80c3000a00e401a8f25049e20ec2db514187da44fe3368864a27b00141f6807f007200dc040913b13ce31c41c288cd10ca05840b2847306460bf421d513b905e269289cc5df1eb632921f3c00507cd44ce60989c2a22719f4364510991762182871c59b0aa90f9e46983e6a1c30dd41a850db819e0402851c7610c2a210a839c6151f393e163b1884c94a71f744424687830e03ba0edc7411071009626685dc80130334004402382420fdc0be40098d0e1722003c2d103b60882002c0050012001c0118a53004a0dcc8764f3f81d60d4a682c0c51a093a1e34285c89c07182c46088469b6f1a144394d778ce61722535c4ad219d296e46688448047008c79f4a4f8eba428a523c639148715fc3c34a3f8fc61aac445417382e205cc4394a3b856a0bda51bc88b101e221a462c1b50dd909e615f821080c7280c4ba4061918a10744424025804a294a013cc17186500960048007000a43b474385df22123e1451f8a37004600940048007000a009c192832707120e2c41f83c1132a26ac031801705ae28ec1f883ff00c229ac52781a3116a221c2298db70ce209e44bd4a3b8012001c0028e031f0a28fc0048007000a008c0128027064a0e244ca8063002e0b5c1c589ab064e0f048848a37019e0cd44ac89770892112c0d188ab149e41cc4fa4063801200140038023004a009c192838b13563a1c41f83270bbe44247c28a3f146e018c53583ff148627d41ed90e3148e28ec8708a4f0d0a25c432a8a5b10c1290e0048005000e380c5218e870cfa44ca521cf85147e225451b83ff001200140038023004a009c192838b13560c9c1e08e870bbe44246758a15143632ec47c844d0346293c2ff8de5148d018e7438023004a009c192883f1f0a28fc51b80630012001c0028a4307e20fcc4bf88851d16221c6bb87cd04da062c1df4a43801200140038a431c07438c5024a43801200140038e031352008c0128027064a0e2c4d58389132a) (ReplayFast.packedGroup 6 0x22fc04d41db80b62bc486381e911c62b240ed872b0e8639bc39141db83d2431c494872303b61d5469141db83b6348a3e4c9df0f91076e57281db13c638f456a88e312522b8469a88fb116a22a48f48ac49a6b016c57887911aaa377c57648fb80b62bc40f490c70e461d7455c8e3d15aa2b242c7872900fa392456288c319be220c26588fb1e6d076e71e8ad511c62b242c781e9218e016c57889290e52128c3918d35157a47c42f7898b1a4e13940ed803f1c622ba2494c05b12522bc269ac05b15e224a44718ac9105e2ba46eb8ab9007e1d2c02d8af11ca22b1471e8ad50bde07a486387290e46128c3aa8ae50b1e22d48f284e50ce2262c73189e315da1e4c7244c97883a362a471c1e91c1a2af48f68ae911c638f456a90c700b62bc469a8ae523da2ba445785f103b627bc4fd8c8711f23e3425d91f3192e03141a983f1083a2b140d1845105ae32bc55c4f8da18e016c7c68af09c1b431c02d8af103d234d45728e3d15aa47c48f791eb12ba257c48a89fb03b62ba4706875b159a1c942f291f283b717c445781daa3df016c57890c703d2033c8f751eb80b62bc48f891eaa3e7128c26085cb159947c61ac835d06c22b1455c915715d147ae0f491eaa3df2b342608f8ca3d70cd41f891eaa3db431c02d91ed15e147ae863805b15e247ac57491ed8eb624a439151eba18e016c5788d3515ca38f456a85f1115e076c4f78c8715c21f7444587290ce2128c2608f71159934d63e98d3480b7348c02d8ac5106247a626d8aec9fc332247f080eca3cf37ec43b51e58e9600fc1b181a305ae163c36889bd137e250c4c58d9904523fac37f8dbc9cb3396469151e38c2641aa8f0c76118f1477e141828708a514fe29f853b0da5403e340900ea3bb0dcc53e51db83ce0c828ecc67710dd475e17d90ac9aab1e4c57287551aa9309e0e381e680b7016c04cc2fb218e20aa02dcabd01322ae402d8e1515ba309c6914e5b8f2e240a70ac3570e6607cc38489d712be342a613ce5700b62af404c8ab906ae0ffc71e8ad5114239644388ab5142a286c0d1895911f230d42288acd05ae17e48988ae49343268450a405b9cae2af404c8ab907fe38f456a88a10f6e016c50d88f9105e2ba46138add1c2a2b9416b90631cb5309e3dc8ae51192309a02dcabd068e01e403d807d1c7a2b548ea8ad1114233ac338805aa3ab228433b8ceaa3a7122426640998132348a723c79d10c1026604c8ae51d1e232472b40999a462af471e8ad51cca2b242c78e47159a17848e98ab50c260e4c04c51d38cfa0ffc45091d1834633fc8e7c9b90da1391e1a3805f22d617e474184a10906391c2ec4e658c1e345a628c67d0bca30d46f78f7091c7238c6284e3d9cca38f28e6d07f1429472e60b8c34a3931a146b451c7802204ea8e2c03f1bd5470e0bc85c898cb0b3c6324f8d92521ca2709c34d1f1a0d4204dc09d01361f4c70951c1895a340c4c451bf818a339a8decc7108711a3e066868f0b9146ee1ba8ebe9a03321c6508d0082fb100c0be51b98ea2320601f83631901016e863863b00b620aa1e4c3c9089541b617e83269ccb41b44658e64a36f149c31c51b584d61e3a8d9c2d708a541b656c906d1a4546c603d80791bae1152836c60b20d946be3948721046e1dc28d6c3ff1869111e2238dbca357066436651a9891613328d3c48b09a5469645d88648fef1e443fb88670782112a863d0c71cc9468e09c83bca34320a41ba834ca33b02e430e50c991f23f0a863d0c7068e017c8ce8ae10df243228cfcc3d142e288a8cec60f232e16ea863c3470b66121c2db8ae10df2431a8cdc6b90bad466609c863ea32f121c2505195890e3dd2056c0ad1055026604c809700f2463a206c40d0f8221da8c9cc870d1946460f48724a31f045c08a80a501e946361f88872a31703042db5189882246240ab8c0ca3130db4191518787d2304a8c2c76323070df44224e5d87b639728c0c89710dd41765fe905ca2ff286c47c844aa04b0d3c13c834c94eb0fcc53a9025073945f6134878ca2ef0c94190816322ed45ee17e832122f30f5c1ec806ca2ef0a6c03649df81f2277a8bac309061627f2838c2a520e145ce3ae8ca6a2e30e241c58048a2df17a4639516d8d5204d431d516b8bf216ca8b4c55302ce01b2802c2fd21a105de2608c77200a1c9c79580dd0dea00e2092c62f0c5205dc0a58124a2cf219443083df1a7d459660983ed10c9458e1018722a2c322f46b1915d22aa1ac48afc421110d457645e91598fd2107c4425157918633728aacabd001a002c00789fca2a7063c076514b85fe0c0468f514190e215ac0b982a7180144e65b88b5b1d262d0a010c3010de20bfc55082fb05fa3d842a384890e421ca410787590f69007e010801f0e0144ce05d80c302794396872863aa2072ad4006800f001626aa876d0cb06660cd40f980cf1609292e16b88b51495432e6198b8ea1931bdc863c0bb12d5319616a8910800b0014632502d800a431a7f6c00521913f9600290ca91d700144754ef3800a3bca7ccc0051f310ff600283fc88c700142314d2b800a34aa6b8c0051ae13e3e0028fec9ecb00147f24f5d800a40b27adc0051f1d1eb600287ac810300140404f3b800a3cea77ac0051ec92a460028a9080ff001403f4037800a00da041c005010500e600280389d4300147ad403b800a)) (q (ReplayFast.packedGroup 6 0x16c6a64d7180b635c27b2c05b1ec93d6e02d8f5a8f5b016c3d64ef580b63bd2006c05b0019002e02d800a801f016c0074f7b80b63dea74fc05b1d3d365602d8d949afb016c6be494580b62512739c05b1ce535d602d8d749a7f016c69f4cd980b63362658c05b1961313e02d8c4e9857016c6154c5d80b63172614c05b1851012602d80488097016c0254c5580b63152036c05b00d9309602d8c249827016c6094be380b62f8a8a3c3bd076e06248a35269897e1c9a933cba71b6e2f82932c05b15aa002c007800d00761c9a931c79d0f15498602d865b0cae01b292fc6731ad14976060925b82c216da92cc3670bd620e292bc05b1fca218c92ac299064d3f2602d800f1f9139f602d86ab0d5a39f2929c8851ec60d4a3d8c05b1d3e1ec2928c5510aa616ea927cbdb07fe2db2926c5d31eb1492e59b81f317593aae3dc87371d55492637486ed0a96168a278c69d1a12220c161843122a2060c2ed84f10dd93a1646a8e84a2f3016c8bc5247852e49160b383eea4870a6c14c8328a48302f41c18f24a47f016c6098788a023016c00790109ecf016c1a787251ece1c8a91ec5790c82326c31c923b82b6433291cd239114622945d85239976622a45eb52379146229c5b652358bae48ce05280ec9def064477b523187fe101c5b88f1516b51616255858509c948be41487251e5648b6160820ea45741542e552298b6e16ec30484a0a44f016c330866500d9489645a82d720c62c341c5874508960f045758aab14ca07cc912900516b5489645a8d9d0896053419983c312b6366461e870b0e1215a43de90471802202c3ca8904a44721dc910cdfb0e11479e3dc91e71ad5487e32b863ea43b227c90dc3ff10ed486602d800b001e421a90bc78d0f0e0af4135497f80b60034005800f12fd48563c3878b0df2484e15d826aa423016c32e865f1fca3bca8b2c05b22ca2182907cb4711362d62906c05b119a35c2905c9d5122a178433e8d68a41307cc39f870a9f0b0e3c46b8f84a40f15d42448528a40b0054291826ca4071d74391520181d20d4a8ffc01301dd47f63f4888aa19b061c86651fb82ba06d28fcc191031218ea8fbc131077947d625e85d4a3e7356469251f18b16125426f51ef8fb2220a8f6c1910dd5039e073807e8483016c1208048a3d7101c19d40d981b201fa8f4c5a30dc9474e0cd9046a36307fc126492b8bfe17523e3cca1125621cc4378629055e15943e351ad819e433a8bec5450a5545460c68430a1df190431c815b027543665ab879316a14336055813aa18f016c4438f67110542e61ac83f31c6142d6398872d170142ce02d800b11d515b638387330e5a2c922a0c56d0a821692853c201069542963e68bd2a0b70df41df81cd0421407e0c78f62a03b10b47db50198d5e3f4e3f188829f6f1f944424f8f85861faa7c6c05b001a003c00589f49edb0ad41274f67831a31527b1c2c115a93d7e07585d695ab016c56a4e598bd2396277dc43d21b1395e1b28e569cdf0d648d64ddf8be2377a6c1c3071b051fde02d815700d91fd63fa87f6933b17944ce4e5986ae433272bc5f11ebd394618190b49c7f228480e4e3d9142416a718c8ad203124260488908955b121c5564e0d94aa3f4a6efc3671c7d24a645589289bbb17847b64dd7916242e26c5c5e1203d35ce2bf8f629aaf1bd47b34d558df245f269dc37521dd34d62fa906e892f11fc24b4d23860642ca686c2b91ae50eae2ba91d283a7074c1d54d058392454265cc0ab214d327e37890a495e3016c006800b001e26a2576c7dd16792ba602d800d0016003c4ff4ae59a762b82343c0ab0d0d2b8602d800b001e00345504add964e08145e44ad980b6355a56ac00d1f1d2b361ea886495930db420e834a958b101c1994ac189461c2a55ec925128604146828224957319dc32386c880b7016c56c4ab5993e20e2513c5e11ad1277e33e896d8b9a31fc692496b85f6038c1b8834e92530f1c19e48fb8182238e1c383249097073c1074567839e20aa26dc1e919710ff61b98844879744544eb434791ae3eda143c8c31f0d076e6cc8e48813b178c6bb409b8392079a04cc3db10cd025e4b683ca811b18442db407d81820c9a03dc1fd069501761c3861101823bea02dc05b1cb22ad202dc05b15e220c44178aed15d20d1c02f8ac500ba377203cc4171109017671e8ad5116a068c02d8af1068e22dc430886500fa0f043c8805d15ba1cb403d807907b62b0404c8abd08aa0fcc442844d0f6e25dc4bc89591b3230d475e8801159a2ae42c7838910962b2203ed0c707ca2b141ac8cc91579017e45e8c4a80bb348c03e8ac9068e016c57890c7013a025c03d805d00be1d6c04d860f1086142c28488b709361ed457087dd0f121c8c6b983fd0b6d01f60ed834700b62bc402e805f09aa238c47d8ae5105e2ba426d8ac5011a2ae43ae82870f6a2b84863807b00ba01f402f87dd0f121e1c3918721091207fc6b984cb12d614a409c8d0c850f20bc57481db11c623ec57284db158a023455c834700b62bc402e805f116e219443087af2362294a046ce3d15aa22d40d1858f0bde02345138363007e0b5c8f28227128e33944a18d43190a25e44f181071fd613945339063101620240a88495050e0abc2b344db9cae20bc26d8ae891f7016c578809b1a45238e02d8af10e8e1d0c5748ae50137) (ReplayFast.packedGroup 6 0x10a4215800ca75322449b24f1f9e3e2f4a9d3cbbb10622f4a9d2c87310e24dcc3dc9374a7473f9443353a185860aec3c4539fa5262bd29cec191031218f29cbc42f085a00329afd35f272e13ec043801121ca4e642db539b860a4e4406181e300d94e660ab813a97d72fac5c18b950bc22eca9cbc08726be005400884a100d204ec8725395905e2eea9c9c4fb0b6d159e2b38728a497492c58e52c9883a4b229c8d2b1271f0db4190538b89f64e1e27685d4a6bf4d7c1848015270e1d84250806b0a8615249bc938aa71b20c45dd538b8c7215fc87283a906123c543b1808905e6208c41e8320a70f4e1c2bb938aa70320b49c0538b9aaa4e129c4c38321a14e1e31c8525270b2eec9c1c82f17a14e064178bc0a6ff2f7c9b8c82f17854d7e184935f26a243941d4813107664dfc3b3849f00da078c9b8537f8eda4df61c49290a6f70e241905379839620aa9bbcbe1172e19f45da5359a6b22e329bacbad0cfa2e3a9b9cbdb172619f45d8537181120a7478a82f8a6df3ee4949536d895a2dfa9b5c0cf160d4da65e384ad17014d9e9b38bdb11262ec29b3c89111522eda9b2cbdb112a2db29b1cbd3105a2f429b0cb950cfa2eca9afd0e5075204c41d9830926be127c036830926a21dac0ef829d048645ea9afc7690ee21bd40ff81e103ad4d763808bbaa6b7219c43083d511b94d6633e8baaa6af22ac4548b64a6ab0ea443353538ed24d4637a882aa47348e45ec8bdd115e2ed29a7c3df00d944fe89f87b9193e26a29a6c82d1f194d2e7c69349906226929a3c2fd0f121e7c6be91f7a2f247da9a2c187015603d29a1c65b1d054c060069300a6830b9420c8476a26b0bf489a533fa1ca39dc31f533da1ca18fc73b85baa6771f3c3e890b2a56b01b495892b4a36307848d853398a9e4ac299bc6730bc6171299ac7dd11154cce41582ff060200ea998c82906492ad63a6836505ae2ad2997c30105fe4c3a996c5fb23154cae2fd9327018216dc2a78e9f1fca4ca60f28328a0b306840d19058a64f030489551d3a3a6114255ac8b1156930765298b3c956b17b455a8dbc823b047460e4fc791620d947e353259c0a31dc35886af216505de3ab8176a6471bd437989fca64322e495052cb860e0c1439a5201961a2f647a38bb49a131ac43578d09041a48044148305261e1ca2900c20d06a64b2c2e98d569a130c1c005820d2401180607186010bb63424441842f18a947d62fb91f4a63f349c708531d885a10bc007531b84020d4298cc5bb021616ca98ac6db26294c5e3af84bb17f14c5636b85b2a6271a8487f5311801e130c96352698fce49a2987c4c700754c3600789c2a5973cfc1a9920125964b5c98380369e7f10bc79f530383462eda97fd2ff26054c2e37a87290faa1f5c00653099cc21b42983c4c70e514c1620883b8a51b03a496b48a391462f6a848c861251a4242981c1910afe0b0c980c00b001e276a97fc57f03220b0c00652fd88362b6417d836d083242cc1a752fb8fc21f7c85952f98faa1f5c85952f796e622c45ed52f5904a207414a82f2927f24fc48352f38d6203ac38f85dca5e30bec1b78ebea5df131c264800b00754bb6007800b001a2812975c2fb25d30dbc95952e7a4ca2b8438985dca5cb2d844598b8aa5c70f1482345158a2a16042a4848ea5c323f40224d218be21d3c690929291d71f6c3ec88eaa5bf42cc2168f6311154b76127824d05220bda96dc7e311154b6617d836f214d4b5e37a86f3006d308e1b4803f184620e296ac29105e94b4e3788b90a5a3183491385b6a59f0834966c42d06954b2e3f387e921654b2646f8882a58f3dec2ee4d219a4220e2962c42711154b0e3e882e710414b066ad86cea57f154c46692bf08ea11c40b0839100da0a3c1dd83b71d8e05fc185865502794afe2a9829500da056c4f683b905620c2417a879d04d94af61c7847108e60bac0b0806ca5771e2c3c381d504d54ae62108884a56f3a2c44287d921654ad605e8322a56708141a752b187c60f8403652af9d0645ac0b1855100d94ab631d86390262147c03652ab9a2a323c30d876ca55317e42ea4ef187ba3bc28d2c66323494a9e3b3860f06fa2122952c36f05f645da951d2a315f20d6c57a52a386ce0d84597499d972a2c2c5d28bd716de2d645a08bb307e619cc45a899ca16f1bbc85b86e4a54335d4946929ca53f183c3b08e4aa53b218c430866b1fc909be146826ea53710b48fe5299870a380a94bc75b14b54a4e45a9292a44348844375295919a3e62949c2d720c54a460f08320a51f2194430928d8f4e3f92945c60b18f54a264188b8c9f631c8c7d88724a503233494052878fca2e42942c3f307390996132800ca507198c88452819f322e4293fc7e9110949f640d86e8a4f70ef40c4813c87a70f4c1e8806ca4f30f7c93bc3dd00d949d61ee8e9ea2cf22e48b34e2186423884193527388220d2a938c35703d6342a937ca13126a3aea936c13d00da06241ee926b84ba0eda8c3c7cf0fa2002a046c0b901191cf68c38b1f0e7a2ee28c3c72f0e922c8202dc05b230d45a602d9168a2e3016c8b8517780b645da8bdc05b22f5459e02d91669b0b016c6c243e780b60f9a002c05b000940b602d902c9fdb016c7f64fe580b63f92475c05b11d53bce02d8ef29f33016c7cc446380b6118a695c05b1a553fce02d8ff29a9b))) (q (q (ReplayFast.packedGroup 6 0x2f744598b709dff505c45148a78d561f8c77f48a5914a2dbc4568bb2914b22944538b64a8831a9c2ea501785fa405aa1fd3a104c21e243c685250fdd50f60c690b2a87715fc3f7543994462d2aa1bcd2d252550d64618d48a86720ac79e830100fd43ee009852721f550c6a1894331762227c5b25433913a22845b65431976e2f6c45a8b72a85f2f5c44e8bb2a85b226c44b8b6ca7830bfc1808ea0a6cb4d949e0542b82ca059c1935413810e504aa13c36f27c5508e5a580cf15ed506e1618882a7e737d4320445b88b6117437653b985f60c9a91bcbb317ae22d45b74d2186ce34828c7d18f246e2f5c4558b6ea31f2dc45ee88b117b141361b893e28eff228ca0d877f032218c49fe904d17fa15fc007504da836228c3bf863127fa06449308f0b0ca2508c2a7904d0d7610dc79d857f0f1634149f9504d8cb2064435593fe8eff508ca0d88a30a9e421482684fb09fa13e4328865b0b621964930849b0efe50b49dc9417231e021c042818d0312501c7f8807f060202c28c7c43324c210ec1618ff1284e0e447c38461231d4ee6a1792ff0ece1d6c9dc82c3280e10dc785852527ba0de413c8641219a0d3a9dcceff1fe24ee497e8436a7734e849fe8081277250aaa17d03528493c2e12f800d0df23c2aa16c6590ec24bfaa13d42d08754f8617d93e0a84b06340c4807f060e02c23bfc8a32836413424d92610cb216c427c84fd09f6508c2a790850efe108420f94250fc6502a3bfd2610cb2509ca0b8767285e0b0c21881890c823cf43bf89dd00fd50be930865b0ca23fc4441883d285e2a3403f542f837210c408b942da7424ff404080f3285720a431a80b0a85302c403f5427885e10b4a1287e3272e4ffaa12ceff1fe24ffa826c54f20be128432d864100264132a11d41b1146153c8429423032218c435293fd001e42cc63a84a0a847228c2a790850b561752a10d2b10645507e0f292b10651507646d8cf6a837228c32c93a6a83350645da88a116e1506644a889316c9505e32c92fea127235c8495415975e19f45c85413811210eaa08c00f2817002c7c69349801a4d22525cb5b176a2d0c5b88bcb17b2292c5945405801e4f9e00693aea7bb0c141838082a5ff4e04a0250fb8c8241760ad904d831204ea80bd179064d228e82e88a310ce0f741ef83a9209a01b2451d41123f24174a0593dd27ee405c451872b21f6126c9e350fba3f24fdc33883f120be4f9c31f87b70afe4bfc1d9800f0f1a26d487d86f115e221e450a8df9143a347c9765411a3f24174a0593dd27ee405c451887f11021aac5fe886126954f7682e901711460b0c15d93a127ba4f9c41481390a3e503e8bc83bca81747e482e9017114646dc61b863b0102269404183a910ce20c47c654078ec21d6c3f753e78f160ecc31f53dd85862ff404050fb801643ea82ed1f9280e417443388612812115c43f8436a0bb501c80b91f928124f74009800b21ca15fc9cc939320b94f76a0388a3202e47e4a05843b086e503c27d849b27ba020c79d8cf527cd503e82f863f027601a4033940da32e485aa05d4071146405c8fc8c11001e4ffe005934aa0bb41749ff84a0a81318e431d905f27324e4aa03c8a3202e0b0c9fe8bfd20ba020427d80bb0b6d50165df940390622f72a00cb3906c22c0a9ffc06b24294ff61618f7f24294fee99f813913854fe661b93e50c714fde005857723314fd65e287b9179d4fce9588e29860238a29c8c2fb272116a62d48580a7e3002c9f3488f911e2f845ee889717b1443622e910ca7df2d4c3dc8b56a1972ccc8658b18a7534ac41935365a6ca4ea44558b72a7db20b45e953eb889a2daa00ec01d14594fa60448430a02f228c8fc9017267e04e41d893e50c724fa4209841727da4fac9f78f3aa7db1a9498653e9a02e228c99f813927ca18e41d48867076247e49f493ed087202049f7c48710554fb62148c0f26194fa6211842727d24fae34a930ca7d34d8c41584871a3e3cea9f3d3811f914f9673b84850105405e8fc83f10e564e9c433933f10c20f049cc8159111a115c827813b219a177c27d883b015e417c31c867110fe1b6c21b843301120afc35d85fb069e0d545ea8873142a286c69388f910722dbc5d9901716154f8e17d8324898717d426153d7a7ae18f29f0c36d15114f7e46b8c88a7bb1a94007800b1d41130e2eb85d5216603a4261803aa7b702ec04053d989da4f429ebd3990b6d4f5641893d396a22d9c5e18b1f17562c0c9d8d3b1207d4f4624184caa6af4d5c5b688ad17614f3e1c38322a79b13e42a485a0a7973a8479d511d8eba44729e4c00b002d4f1e9a489f4a78b22645d853c385f634f29dfcbdb176e22bc5ef53af8016270a447c88f17be22445eb5399814e4e629d6cbd916e222d45da5367a6ce2f845ec889d17694d7e034806b07dd228e9af91f9001a4eb4451935f23f2003499f83a902620c2415a82bb05864efc9d753c197c22f6444f8b70a77f4d4400a93bd277e4df43b6849f00da078c14e53bf8ec2208c2a484a0a77b20f479353af91464cfc1d4886726c5228e9af91f9275e0032447c88f11454ece2e884caa75f4eb40428011276613ec9d753bb85ae2d9a9dcc41906864ede46d8846a76b20bc78e53b3810a005400884a100d204ec99f53b19f7238fa9d7c5b727324cfa9aec9c726b94eb637c93a0a757) (ReplayFast.packedGroup 6 0x2d745e68bdb16562dcc7c88b44a9eb51ec99f8e7729e7021c9cc54f1880e31461ae8c50a9df168c043857127ad53b65b58b3d178a3e4459154e996ba2f345ed8b2b16e642f45a254c9a992286a453c7650b8253b4453875b20be1284034854f29aa51ec41585b70e2253a2a76c765116e3532453c5c10eca53b427d9435114d53b682f84a128a201a42a7921f0d5a1aaca3d8f4d281e16dc70d87e529d320ec44248a78b821d944538761289622fc51b905f00d2487c44286ad0d561f6ca0748a7914e417c250876d00d2153c9af838929aa51ec19148a7a1f24eb427d8767114e2d6c5e08bb517962f645948b7129d216c4a6f8b431d2a53ae1f9835712b225dc91254e9a30e16dc79e80bb13e9229e3b389a9114e16c4a6f94e329cf20c45dc54e3a9c653964188bbca9c720c4a70cb1f16ce42f459c54df85f60dcc9f194dd9056072c54449a990622d42453c76709f213b427d91870b6e229c79e80bb280e2654040807f13fe26a400b8ce7217a4552a6cd4d916a9536e5b483f31675536659e94d787e62daa9d6d3572759535631f893b1be943e646090f8a3e72ecc5f58b9523e6444aa69cbb317062f7c5f58b9526c2349463f8d68a9a31ee421f54999d2a52644ad4e9583e63a52a20d4411d9615f426654cf81be42caa66cfb9087d4b2e965882aa99740fc7fb886ea99323e4a63cb5517a62ebc5b58b231c7e2c1aa30d461213617ac5ba54c596920fe45af54c38c1a462aa60cad521660d42a5fc0ab006d52f664289e8a007400c5ae54bb96a60fe45b454b5831e52d2a5cc3ff168d4d869b08bdea96f061c2ee54b5830e18f2a3fd4a710dd50e6a3f843f16b650e45a74a478a4a291a170c25b05c20a72521c52514853fde7fb8b6ca93f0bec1b783208d331a5434c949f0c751a5629286950c7152ce7b18350a96318ec31f86ab1ced41562c784ad20aa289aa57cbad143a2de2a56cb8f1bca2c121cdcb4f16ca2cdc1f9839a850720241418800a3672c645c991b316c1526661e9208a92b2d2c5998b6107e6432aa49cb311ad22ceaa44cf9b15a524fe5ac8b2717922f5c5b790bd1681077649f81dca7772db41f98b3e9e9f4eec58f4765a5fe19643b2893b010e39dc28f93a28ecb4bfc32c8f4f0eca219c43094090db63f74a3d851f1fc951ae9b8882f28a54d4e37c94068ecb4bfc32c876526a652243b45407814a00da9a9cf4f25fe19643b285c11e0252643b8940909f613b4a4994950d753d3e97f8659280e3d3ca3386db10c149be1ca8a889e9f4bfc32c94070eca3d3ca3587689e9f4bfc32c94070ce21d942e0935310ce461c99f88610782056427d8119111a23746fa877123762f5459e8b5524de3d3a9a9d2ff0cb2501c3b285c10d561a9c73b863f28f6219c827886102b213ec30e887b1bea503c250877126a620ac101806b04e20e1c162823d266152ae3c382bd0f1952a65a88c0b1671529ea5387b9167e3d245ab54a796a63d2459d54a58f16022413554a38fca3dfaa50c1df03ad527e04287ef28e951de31c85250b6e5024a3b949d810a1fbaa4dc13500fd52663af8f010de2417c25094510f0e487c03487e10316503aa4ad4952669525e7f8806ca92b1bc47808a530d5a21ec8a1878905722b82a49c6f11e02175463b86a921664bec3c4872904b63432a48c7e904061ca2a47c1e50641523634985d4a91720c459c546385ca11c2a1fc83117554ffe17f9350a30f501c99f94650b6d1dbe2bc8e768ecb1704a1f92ff0cb2371c3b793ff0eca01a42a194510c7e51ec49d886719b219c408c8f4d015637d472383c1230e518c446878b04a64dfc77f83a19ea23adc48d83a08edf50fc3b792ff0cb252264339487893e3f92a42cb4707fe2cb2a41c5d9014a3a82132c6f904ca1e22a3ac12b026a51d403654819c2a4552a3fcb7316c237145b2547d8bb220ac07486f9006d51ee31c94650c7d1dbe82f876f0f9637caa3ccd0d06a551de31d94090fee029ca3acff100fd51ce5cb8bcb1ad22e12a38c3f3168551be5c88baf289e3492a36c34d069600dc10390b2a87f4bfc32c9407287e51ae27d9466a8d33ee471e5467a67e413ca32c18b273150fe97f8659280e19c4a1f85c10e56417c250863f00d2219c66c81191e9a433443083c1014e02bc446904f0bbe518ca3287591c355196546835526fe3d2c50a8a131a4e24d441c8b591d762d02a31d4630ede0dbca13822f06a1518e415871506a521e66fd8878a8c32bf42f38afaa8bf513c439545d99425166a2c8872a8b72d6c2038b42a247045c54691230225516659e840716a9515e27d84f90dc9515631e86e702fe4f5a6a5c5f51a95514e5a883f916cd514682f84a10a9e18e2a27cb5507f22daaa1fd2ff0cb2371aa07c00b0275501e31c94091e17021c73b4eff96b220bc5a8497d87e62d9a451d3f510e2285c6cc8809179d1dfe1c283228b831dfc2e0848714d917064be88a30a9e3bfca25877f210a128432c926109f21d6c1308f0b287e20a437c85c10c6a503a2e0c78b0586501c2bf85c101053c2e214842b114e3c2aa26c00d1385511695494450bb125f6451854f1dfe1dfc25085b124c21d6c17e901703c625f2a25c7610941512621486ab001d511e130878ca7ff1d942504f0b9e164ffaa22c6a52165510e415830b06123a82a14c8290df250a2452c8a5176a)) (q (ReplayFast.packedGroup 6 0x4ec043808502fe4f343f8811121261a52521d01705fa0a2ca904813aa6e1d8482f833f0c820eb42a7908525521d8c02691972896194432c92610b62196c2d586430b821cac5fe8c1f2956511c79c87b70f9e204c146828b001e43340bf954d022250b467b832906aa290c9ea883126b25412521d42d176a2e5c5f0867d2a0111d65d788b516d50cfe19f888d2a6e0eb42a785c10b5616c432c8651148611d435386a9285a4d9ca2580131fc23df2521c88d0eb61d54250953b26cd11d61d686510cb2498432d85ab2a6e0cfc44686330a9e170452188471bd24eb4143838f1ed21db424d84ed283e0f4c14484749bd35494a254a43875a194432c9261067e2234a9b86310a9e1704a1693671e820bbc3b091972a364f3435d9093030a1fc423a89c7851a1e3219fca430d4e1a4c1d686330b8216ac930833f093613b485f8ed106164f2a19fc3ad0cb249842d885ab2a6e290c35486a70d2637a431986310ce2153c2e084910e56421425091972a5a1764009882b29563c7c796875d2a7a0cfc41e88db283e537c958832903b24d74418870117c2516c4e3535d97862d4459c840726b954bea728bd8a83f0f4c1dd433f908e0cfc1c580ec9e5b1db4796883d283e236a796d52f108d290e1d6865914860eb493086ad0d56170431986312a92229c00794a3274d290e1d686591e5a3d041d6854f210a37a4a9b85b124c2551c00a84872a961d74521952b29be4472521cf2d075a4984aa3849b2a6e552c3ae804d090e16c42d58de90ce2190c2e08bfd183e290c3db8261051a0a2435d818f030a0444aa6954faa9e2f6c5db8b9917862e1c5b98b2b161e17848f2554fa872286473093d5176a2e145cb8daf17b1553623a883d08dd552e79683ad24c2551c24d8de90e563d0caa59518aa8f0eb431985c12a8d552e1d6863117fa1e2c13084ecaa8f13b476890bf06163cea796c651075937a6a9b83ad0a9e17043b087632896013400985ab0cb616c432895471e5a1aa47be94df1c2e03b486e8de8aa8f22fca924f2d875a54dc2a787610ca2196493085b10cb616aca2580130ec6013431985c12a8e5524a6f8f2d1c2e43740888694aa930bf485f5547875a54dc2a787610ca2196493085b10b561d8c026919728961d5431886710c8617043958bfd183e290c79c87b710260984146828b0d76063c0c2811108ea537c19483552a0255165f0954390622f0aa80d439142a28644ac8df91cc25254a9f95012a8350fc5da553f96922c5c5be8b311d2a2d7aa80c5e1143a1b34a808b68aa7b0af415c8728aa771aac356927f001d4f1644b93c4aa7322bc5b65537a82e0eb2a98ce611b5d3b46184825d077d0eb67688013090a121c1d69530aa6b1db4673911caa67184c8c5527d8c1649f21d6c8670c7e24ec41583ad22b554c67688485090e291c9d3552f94560df4076552d8d5251162fc9444aa5715fc3f65529975622a45de536da6da274aa93cbbb1062538a158c3b7056211c2a92c6ab0d5a22143ed800ea85b50645f08bb7115a2dca93ed27d0dcd25f64be8b50a5ef4bdc5ef8bd7113e2dba97bd42d25ed226e44d8bdf16de22845d9489baa4a226c44c8b64aa4b2edc4598b72a4ef219c24e9276aa4752443b85521a2f20edaa8fcb4107fe2dbaa8ecb6719d62ce25f7cbef06b60d7c58a551b8ae215fc4114a479276291ca55800eaa332f145ea8b7f17222ebc9fa9517a4162872a8ac8bf1d15544e1da878caa2322fca87c7cd1109223e4478697247137de41486371bed3b3e1848ecea9bb0c24a6e550da7ea21baa85c6390c76150c098806caa1304dc1df550787ba219aa82cbcd16562e1c5cc8b4516e63964587524fa49e2cfaa81cb6907fe2ceaa80c1a3160949ae03683d124d5537613483be9da313b42e082fd29ba153c2d8926122f23b4480b54dd89da0bf404c94dd2a0213ec2d7884120be0c94415919903964f1aa80c5b709da02642e0950120be16dc05d80992a05540605d80c32a01540e9e380991aaa4e9aa80c2fd093e45e4036926b278d53fe17e83cf271153f659e83ff16d553a659e8ceb16d55376276809925fd52d60ec8700a94b163c256922a8ecb1e1ca5587ee89db1d94276865910c220ec4338fe50a8651ec82744ed8eca13b43ad905f094201a42a794d50eba3fc42d7884126a22a22a3bd4b501dd13b63b2947709d93d060448f40a8ef1d8482f944b00d2153ca6a876328ee235c1c288470b5e537419254778a9e01ac82f935f1fe216bc4208f248d2b2f54a0c94c928dd13b634a8765114e13b482f84a100d201ac2a78ff10bf218e431f893b1e863d3435d8011294a386a9c5c26b0f153fc6a3d85b689db3fc424f87650ece0e149588a8d09da16c4930832903c64f1a276c4fb0b6e13b4a7a4ff1914e1a543b293670ece13ec46d8cf72816538ca3b8ff12715538e5e58bc117b22ca45b88b4329071ee470a538ba6ce502c9c59477a6ce236c95593d4a7174dd4a7189a89fe319c49c544ed893e13ec2db80c300da02ec2768695114e51dc7f88f3d29053fc679d8f431fe1502ea748be08d2b1d9432886950eb6417ca0554fb841a0d2aa05c60b28f63f7234ac7650c163f7432886950ec21a6234ac7650c163f7432886950d33417ca3d46958eca182c7ee80bb0ca2127c45393a70d321a5479e8081281553e69b48b92a9ef) (ReplayFast.packedGroup 6 0x4b2444555cf8ca232cca2b84ff02fe573aaeec88705863df42798c55247a42caaedcb51078e2d9aaeccc25051a0fbaaebc183031a0452875c00b001a43ac4d255d587020784194542187025082ae9c41f08423e32ae8c2eb08dd5026a0495acab9f194465986090b6b4e642da55bfab7e2f22ae6c4ad29311ba621586e900fd572e0bf8155281d57260bf9398ab8f151432055c5801a4c32ae1c63b0b7606249cc55c186161fc2a9ac5251ea254d460855918a4a5642ad5c8b92b553d466be8f50ab7f3a545a052b78606109c95b9252ab77003400789a4946f1a9c51b95ba8fe318cc3f855bd8b762a2419281e324c156c65b38bab171a2ce4ad88b02ab6756cc5c855b7ab6e39cc97f4a37a70e13cca258a370fb650f26e4d40f001e3722addc6a7270e512c51b87db1efa0092adcc42d11093df6353818d03123df432055b7879256d645c92feab672dac5d78b07167a56c60d190da9efb13cc7be55af88521eb404055ad8c764e642dd55ab8f9a220a523c6f70a4e291a707c1391c1e468a95ac0672569568e1888f36a7270e1c08b823f06514e1e353888290372e2c5cb8b4b1c622d82276c0dd006d0f269bf92ff10361da41e484ed27262eea276c3c910361da497f8659177e562458195a917722ef43048fdd1e5a568c4699187017613b42a8849b16ce270c3d7938706ce09745c68e5d0bd60fc451743c9a5fe206c3b4882f07924e4c5e855a98cb2219443083db1fca15442a395a7a8f616ea9c9c65922ca23741f2886718261e949c943c9905e206c3b492ff0c123f7406183c917a1569650a89591cdd568e1e480672725197e609865f17c62192ad0c63b09e602ac8ad45738a8216942b98786ab3f09848d1559d8572073410a559b8272020aaccc5270101565e14b8293048d56563d28a1f05be48fc3c691f78af21fba77cc1311df247da1e4c65518260cfc433865522ca3f9442d859b0791564e2d28502a42348448b253878bfa1a4c9c38f2cab2329bcab6558fa4864982ac3d58901825524ac39260ab1b55ec93053398c0a4c9c99c849b27814ce6993958926724e228c0cca3230153465ec8b7129a22d6aac5c15d02be0c8a766cecd2781406e4188b969047208c80d878aab1318448c55587a48613b26aac79f1aa95616432881910cd560e15d83b8a67b09641db4e738cb235d472388611a7e39cc0ac933ca163003c85855819afa1f447bf557f87020794123481b90362f449ca881ba5fe1e7419f865910c2206cabec3c9274501ee182807aaaeb1e84aba557b87ae079417e8320aaf3020c29555778082139a6aac51f1aa947de17e91f700d955d61eb82ed04c2079414e499b9fca21922c9c99b0b251eb637c83090f591ba618586e8aae71f0c2588706aae33ee481f556f884a108c7e445939802164c0cd86ceaadb49849565393a4c24ad40619392aac70bf48bc9562aad702440498450a023002c808459d8b3a15529a7d5631de24d3aab4c9990b25558e1dc83b70262558aab3c0c5020151b61b682fb097a12e497e8d8328d929c637b8a70aacb07c43e28708aac709840365561806600c438543c98a3e1552168c2d107913cb63048f2c81370a2c04d50918caa233c848555f919e21a2aaec5f50b65556e07484b90075556697e834caaaf0d941b38af2aaab02ec2dd55539b3255465e78baf1f822002aa7cdfb1c01552e59f8b111f8e2cbaaa4c61117e1036e06d8036aa8f177c5f88aa8aa6f02f419444f38bba13cc2eb553582b61902811c8ff204554b603692b581864ad283cc58f20f1540e439886f249e1ee4a815525907227bc650952197aa547e9fa887087a30f4414783b6a60b0c0c9825505aa3e2f7aa80d2610c7552f635686ab01024c329fbd3f7186d1c6638c8c0ea8971aac8f75415970a12b45cb53d587ba30aa9e6c425084600328d1c30b23454d76a0a8cfe8ecb149c24787870afa1d9295ad2610b7545d631d86390262146c03646e982721fc461b44ff8dd613fc374509387064ad27e4c00b1f91179e006800f00164bb42f389b49fc30c0c8ba4f7d87561772012c00f216600927a8c5250f9e1e1a796c6510b6530c62d985bb018218723f8d0bf24c10b6e487894f05b51c6629080828b83148400743ad870a2a2219fc3ad0a9e13b4a9b875b0942004c842833f2552194432c85b10cb616ac3ae804d20be1d542e084910e5619043f890cd027605fc0888f2d266a221c4458f1f111a20f446187b70e320d44a978c31176a2ca45e08b85172e2c345b885e10b1e3af4a5e8fea986320c458f8b7b16a22eac5b38b390b1e24a46188e489e5b13b4a9b875b0eba01341d6854f0cb6417c19f86410fe243342d885ab0942004c09d817f022202140439197002a421495486510cb249843aa86430b823cb45fe8c1f0f6e0a34144954d26ce553c9bb883126b22f0a796c7550eba1d6c3f695349da3003c09b86409bd3513c5ea48a79ea2400a409d3f517a913b619f83ad0b82196c2d892612a6e13b44438a37111620f43f888a700261214320813b010e02143f58c1f051a0a2c194469583ca0c92276c33f075a1a5432c865b0fe213b40098485090e190409d80870eca4e9a3f8c3ad0a9e49842d885c114851a56a9b833f075a153c84292a92896004c3b08763009a417c328865924c216c432d85ab0b8219044098a43219a))))) (q (q (q (ReplayFast.packedGroup 6 0x556c2ea56278c0e2122782c8271e0a1682496c92d024d38c65b98bb7161e400c5a28b2b2c1238c2233c46704a15896b12873f0e6e2c92b12cb810e722c5ab11cb431d2a2ca2b10c8c31089587e30c8393109958763c88800ac37392416a9058ac3352ac682878cac2f142428590c30afa58569f4888aabfb2be41f98af4ab9738c4ac9cd2d1b670d646d9540ba6ca502aa93c181036954664568b6aa9df0e4c42454e196563ed458843c98e7e2c7a012c3c9004a353432c883b0b6e18ec2d98157067e304ca7a549d975a22d45b44fa38c363e8aa2acbab176e2c7459b948316c94ef64648e72804b0094a78523da9de51528dfc3f1237d43c600589a49d1b2f643dc8be09ccf2ef43dc8bc298a3021ca4e47658aa61ed2012cc510eca399c1e4876707123a3401293a6a15b01fc04180811b91417617f8f2710560744acb4a4b8b5a0ca2012c3c91e7a0e240128767256a1a5452593c69ccf0f243b2876718a21cac73387ab067e53b4b0395189ccf0f241c4876718a2399c746d05f28a20cfc31c849d0f6a16c49214e6787921d9cb038389256a292c91e8695aaaa0c0405d869524c1292e53895cb09a11d9685683c918a21db43078765004a399c3d5833f256a53b4aa485b30b7201243218657017650d452583c11d1a42ac9de888711064fa47c74e8dab96169428191a7091220ac320905d1bea579c4454a4ba75a3c7c5258857140e2564afe4e678e563cf4733833f093e126c3da829b053238a49e34e679e7a183ca7695490b6616e40248657017642ac87d8a711116128c3db90f1275a3a349e48b5b16522c345b88b4306ba0fcc73353c9906253845a84e8d96ae2c9459f8b6d27763a32855c03b0106564a3b2c3c918a242b43b293c9070a42aaa54d4a917854f26a938bd4a1570f24628876d0c1e1d943d5833f0b7202ec2d986572a920124a769367256a3c7c395884711b64ac479393c72b96169428184a309121904763905d2a9a0b1c5e7881321561c1a3b2cc510eda1d9419f849f09361ed414d82991c5248f679e93c68ecb31441e4876d0c1e55242dc80bb0b664984a768f3d278e1bdc79b90fb0a4e1d9418883150c820a544238ec708de236a856c2fb07920dcc628923d004a20ac9e487ab1bda0cfc95a96130df607440e58c71215a4f8c21780c101dd584e17d882b2b96123498e923b19cd4f2617d8f3d2b923cdc3b39451279220ec2dc80bb280e00e463853c9910e220c80e87e32c1948f617d8373247a1eac19f94ed2792183c95395490b6616e467b8a8d0cae236c9cd90252c2603bca3692a8ac270bec042841b042242b29e4d23d0f560cfca76872b27921db2a76c6510c1616ca9e4d5190bf245ac67b865724c2236c0f29390a47b0bec1b98f3d2b923cdc3b39451278e555405d926103ca4f8a7bec00d27913a6674c8b5489e703cc05840258792314427987671ae220ec443923d11063df480c82c3004913ce1e48c510eda180c27985d51d9a48ec25e84b9218e20ac461883d2c221be4a7693bcac23501c544560f85220a4c193560d885e3d8c8598c70ab77002cadd560b91863502ae6c1d901664f8a628cc5129e32ee49e9c831179544564eb835d019e4452628c3c9274e33c46289544a4fb20c45f04c51a74e0f2467887630ec24f4c5ad8b8524fa581c5da8b97095a53c4446942d165257247c38b4328b6314458654f1895a2ed459495c92b9a2d0a9e9d3a7079233c43b08763009a49f4b0394f1285a20c49ac93d32b92448ab04cd2d1d29448e060838b0c26448aa78c3c90ec24e9cb03927d0ec6235c4188b7b16a22c7c5d58b8d095a57247c38b3929e22c0ab03c5f91ae1573e30c8fa299a312b466855cd9a3237ec9044d719ae2175aae4c3731e7a0beca6f882b204a1bdca0355b7802603b293ec6511966182c93e95c90b6d35c62ea83ab2475194e32985170c7123b65ad8b8516522dc4ae68b428c7b275c4af95f687930f24476888d2c0e56dcad58d710c7a1da26b8d5ab2b9e2f5c5d988b51ae22dbaae7d5ab2c0a35c4a9c55b791da2234adb92392b9e1da2b03c8ed111a4d8c695c6591a55581645888b3176154e6a9c8b64a47b220c91e8886ac0722cc5b4523da47a3e3aa3ac6510c7148ee31c923b0c8123b64768bd125fe23b4a3a83c90fca1f8c7e48f3d0cb258068db949b0c7551d64768bd128ea4bfa4b1c963073d23b697f83c92b4223b2affcb57162637645a355fdabee2d52afdcbc72bf32db459f8e95164957de5e28b6b167a3a5459155f5972230d458355f1975e068c58355ef8cb256b2ad0c655117634aa60ccf8f110d23b6adb88ed1832579ca0b9408983356dc3b488ed25fe0f24395882f0cb25024ac48b51160657c4ad095ef1e3a4a8c5b38b8d167220e406783f3183157c645e8882ab4318ec27995f1219a5684af9ceb310cd4fa604393e8abe33df476555ef885e222aae5c0870026148409d8640a1ff056403648ed91da4bfa31ec65509fe43fc3f187e52b9618f43ba910891db1964a04863b236e04d4150cf3d00fd05b6225844d054205b44764d71917a35c2af6c51f0f0d57ae0f2949ea8eb196431d9409236e18e4095851f182651d2a76d35f0a553a6674c94ecabd315f42bc848f0105579e04380850fd557964638d40abc70a6c19355e1918e457a91ec57d2479577e2928a6ea593) (q (ReplayFast.packedGroup 6 0x4fe2b6ac5790aea1c822bec7230afa1c92b69c4cb00721c92b68c42b08524eacb288e6b001e56ec0058af11f1a404400b879311562732b67c38b18c1596e85390b32cb5587e46a87632c3d429e1be90a6a6774cec6be878aad9b5aec58656cb91961954b5f56c98e723762b63c59b216d351e0f987b91a610f266a383c916f559c65c68b7b17722ce4b388b1e87930f245dc56c585e60a2414983b6ad8730dc131825922ea0202b60c83116b5518e1c79462ad7f0f6c432565b86060df4b2d8ad906995af60258250ad7720c45814e59972e2f2c5c28b0d165239645a1567d810a021cb264419882e221a174c2e9083259f2b5cc06900ce1ed2b5bc2c10f1d296652c8a9f15be2442b5aca51152e2b5c48856b3807600dc2ee4ec3871e235c761568181c60dfcb408fc4ad630b9c100824ead5f2f84ac196ad9bfa3d2a718ce3116b9588e5a78b65166e3a5458e558396b6588c5b8524d85fa20ac819803b0272383c354924d001602c418d8827ab060ef240ec827103a0adc1795033861240cab55c1d904955a162ea85d707565a12b54c817049d50dea1b8e94ad4f142428385490b4957eeafd8b56ad4b2d9c59c8e95163d38565a38b1316a2385459656a38eda58aaa5cc3351f6a52e2a53d4a71d6e521443b56a18ece589e1c99626ad3f100c823569bad3631c2b4ecb49225e2c4ab4dcad919cd5a6656a92dcad2f0df47605625ac4a2f1c590875116f95a561ff8d30a2fb19048be863aad272864730968f96d62ebcaf88fc10da15a269fa9689142a37e4b475691975e2f3c5bf8b07200e2c8a853c3030846429ab47c56d17895a36433855524f15a2eaa98a16ad1353f48de56879b32256ab42ccb90c815a0e2ea83ab0c714f5615b824e8cbf197c9ea568195b20d3ab3fc03700720d3ab3ec47708e259ee0af81b6acf3026c1db4f139e26026a95ecbc31cce288a42fd2bd10bd59dea8a88bf289659949765675917e3a3ab39c42700f54d1e40989cca37b4fd443b4d5585fa1be413491bd268e1f3c0068137077a35548bc4e0f8272383cb398640ab3f50b443751bd8fa2099c9a351a396e6068c5874ef98136079c14b91a298570bf41ed8c2b2b3e3bc401c808100fe00dc8de4c2b985602643d18ef8ace7147c8bc5671895a4822b2acd2d067144b639b912c9fc3449c51f965515e139ae56a800f216645547f08e6aa047263481184d8acdf449c51f965515d159b685f826cacd70fec1678450acd321bc5f056678b1e599a90dc67d2435599e6328808895f12bc3834f47895a3d1a970d2e10209599635696638856221ab30c67f0da11ff615287fd180205c436840d181a223a20cfc19f0d99597650a89e3137a5974368565f83361b42b2ec87708822022b2dc3031ba15966019802f0062433a9eac86127aa218ab2bcf8d2b5f10acb2a50f1a1e25954add9127ab5e0c2c09c9126acab04dca6e9652a1e310a49d5842b001e43c2b29c0850d5a59343745651885210ac574564f8ece53bab26c5271da156be3f282672b5e1bdc293878ea0b70c0c1a6905b06a5592e439886f07e21edc3d64ed38ec23b4a9a4c00b001e4d22b24d01b1719591ea458b42ac8b0d5c685564393522d6ab20c83116cd58fe128824d056608526d3c1a306b236cc6d390da9db70e2476d563d96062ce4b1dcde51bde36cab1cc30701dd58de8598ad518e1578621695e091db23b45cb563583d2475a4e6c72d1d7a273470056338c36345a98dc37b2635586e09781689d2f1cdc50e481f904a3a5c40f5287a5da107c9434fb7883e3edab06c41f2bc322fc3ed8884936b002c007800d13694a1e9438884a8731d9c8c1522586ae48928c3c8b5230d4e9643593a4a76350649d852df81d64b7a8f2c01123c9401e2f7900688c7232c23152e78cb24b9a82cc09120b134864578d209a1310b46844c238ea6308a42fc85f1dbd49061f19240a8531cc450e53878dee50a2995c3872655204e3f98812a55f45a4957514d87b245326b1c7dd270e1bc45298d6311061ac4a1c4a41919e29046ca928ea8cf1f7446088830d2e1bc43508885032250e656c872915c20aec3c793a10a8e481a8c3c01b2c3541a645490689feb41dc7fa45fda30e16ca278c5fd09e13be677c806ca76321aca1c514181264502668c5e119a142ae01a90aaa4db224c9d851e5a4da0502803c8b523c9118e3058462896312c480342db81260b6a158c41305614b9ea339604a0b3006c82c4d098fd234222b3c6f50acd308e2f98c22a57f42cc973485f90be4afa92bc06b24ad49060339240a1770bf485d50eb801e43aaa9ac6ab2a695596161960ca9eb1cccab24a4380d6290a917c5b129e947c63a191f0a43300549174efb801a486255cc89315710e5e1cb8efaab03019cac055af8fca56baabfc6a32bc15236175957e90271c0c40954498bea523287dd0fb236d4df60c89448a6830bfc9be52af85364aba6e6c6f51b99497e1ba93408c031a7430047b18aa61ec28c4c5e124bd453617d918888c311848a648a7872e229ab02c6590b6554e6b029538a7870db49e15461906651829d9c57b276548160449204a29f12148a75169853645a20fbc905120630040fb88e0ac6302440498452ac5f01ec0fe842d25b958b633f819b0d9907de3de81f70e1158ae1c59626a95b52b459d56298a8e1ebaaadc6030bae) (ReplayFast.packedGroup 6 0x18e432b85a527d228fa7cac5212c8228dc46088bf0096457c44685211f2a3db67b6888b004a0e24aee80852bce4b7479e8214abbb222c01293d5147e15e43208e1b21dd4f56b4c8f6327a93db601283891eda02140c492dd2a02417410a4f6da7d210c456c8f6ca2bf2fc48af42df84b60b7c162558f817216e25f8c613231603041c5958f0c260e2c5f8833f1091457e51b86a70ce222dc460852122bd50ce256855ca2bf457c9edd64116e1457e8af8b5b176a2d0c5868b970bca58ea8afc9a9287e5aeca4590b912ee25646d992889f2b43e49e48f94a1f32c2459f8bb117262d5c7f0d59321713a665e98b6b1d3235c27cacb0516422e3c5a98b3b2b2624a26b8cb09167e2ec45ab95fb1a5a42e251bd15f1f2a28dc6a68d71203a0df442280250d561ab4a084a379f2a5cac76d8a3722be1484b32865f224e40cc9ed90f9110e221451f966f1fc24eb485886710d4e1edc0059103136a003c0d185ef25da005c39b858f20fe26f436853dba2be40cc893865f2cca3e54b958edb146e14849ed97292ad94f6e33886a70d561a5c9be96511cd62bc4005910325da26d485893ad002e17940d184ad0b1e3dc49c3ce4d0da145462f08da69ae335c46a68f95146e457c2908f3d1db60e246e788471c061cac01293ad0d561ab426895e3110a1edc3f28f8d15e2002c00792ed136a42c48758d9f002d3e568af95c922be3e5481991270cbe599451b852105fa3cdc955915121f2221451f966f1fc24eb43db8e6b1f1a002c80890f121d6273400b5151a24e59949c388830d2e4eb48a853878f6e1f8cb68515187e21a9c35596511cd6440c9768af1001642c48088f230346033c00b82d703e659542284f959f2a182c34b802510853e566a68521146e4eb46b8915f1e7a4f6c9c3915122e23e540244d719faa1a9c44185f92bba35c29edc887110a28fc35687e51f1a2ba4578800b2022003c4bf9155217a005a9c3d15f1e7a353451b852127d245443078843004a1ab4440843105764e1c2d985b7155a4f6a9c3d2610cae18c454885a50f1620a48d3850322d20a644db51518a424fa42688a3722be14843b688432bc6220c87d87e528a210c48a895c3286606242d69386abc73cf429086ad110210c415d95e32c1a59de82f972d0f15583653895550101578e9308631152216b43c588290532578a51bd67522be33c43568a37253e512c026960d2a2a4adcb3b8e6b136a2bc48089123222a440ab06d15f0f9a221467886ad289639ccb06842d282158368af8cf10d2e4a7c3e6888528961484b0682bb056a208c6be92b52e5b417c8ca878eae57184c5155729871255ea51bca371fa9583662988850d5a10c2aedc8312b8b2eac5818b3916a2369c5c6552d96d22be45b08b5f162a445459754b390ae20c4aed48ed91da2f2aa58d195067d4c368169604a2bf56a49d350f3a96216ea290c8c322be14848ac910d001e002c56a800d21e600ec8a1510d8d563582879c8c30a4245648af94048a43230c29086ab21e600946484521a21a14848af88c300163edc6f6510da2be230c88686ab21e64c32a31d72b0c1e3522886c8c3050e457cb0694b32b8a4434a31972ca96714844618f990df21bdc9e3510d8ca2182c34b90f9221a380a986c8830af243ba290c6b713ba1482720c7ab067d14868af8e410d56020c29090f321dd3906415960d22be0a1c46194b3261a3e647db800f15e23e3468f8017140a5ca456a8035132a0e3c71b96211c0643ac307872b216226d4454858f1c821edc44284171ec2523428f905f2a5939067208a1cae5345541439103001e347c5029729222a26d27a3c5e50e723d1aa59d15f1186582c20e83790d4e221479a94b2a61b457c143972f071e380c9869463871e230c20f946305ca221c23b815f1ed15cbeb0688c32e5b5ca4b95c76d19215ca63079434ac1b457c14388c328964a7cb068ec3001a4044859800f001626d4881803b288a2814b8b8af11c2644544fe4e13883a0de47095115895a4452b8bc7552e2d445690481f32229457e46186ad22bd458e3f09162ae4f132cb6c4ebf840a0df47b38ebeae4b232c421572396922d5c3a88b12ae435b5424496d8ae3f1f843c7571d807600e404096e90e4e1bc43f6571b86662cfab8cc2fd2cd95c5e3e99264ae2b2dc45948b85176a401c5865713802a003426587e91aad5c4656a803b2286270ab87c38b14f113d61c484f4aa131bd4184800d27561fa4a84570d8fd2020425d8f2aae17562c0dc5709885247f2b83cc9f2e09152e2a585a4ae0b5ba4b8196ef23fa003ab81c7e7098a1c82649c8d719255c06b488b6aadff021403f830b2cd936366c6800cadfb2dc41ff8b42adf715ec2bf8720acdb59b41df56f9856e0acc39146d98db21b7c42156f79cbe327ab7acaa10a4e2a7272fc1391cbe30dab79c39114f15bc62bc85751b99571e12e83bc9cbf571c72f56efadb22b6462a8722addb0afc39456eb81e206f40c956e9807200ec39256e78c7218ec09b96d9091200ea603c4c5180d5b964668cdcadc70c249a856e18de61bd4b5956df8e4a1c8416087ecadbb12ec90c55098e4608240e6950924c95b0eb618e5cadb730dc31c93f9007600d42a08504a43719f490d44f5909213d41274f0d86fa3c3290dcccd24355b663928f630e4131663ae84cb18b25b4ab6bc015236e))) (q (q (ReplayFast.packedGroup 6 0x210460787e900160e248784c0f9d124992374c2fd202e0f5c14583bc853f0a7c16f90f90a42417c82586130b5616bc49d86e90c721aac9e88c0f108a35347204c0f80964894b89883b2db220a454446e9853e417c16f90f9209616ac49d86130096380c29096e327f2303c91293d10dd1412e4238849116e3902374c2df2dc6417c29085ab233243c43f48429010254ec41d8f2a853f1ba416f90f91c0602942908bf1053e4e5c825875d224221142ef925b111a22dc78f8a0722a21edca208a0b0c8616ec05995db2c8151065b88bb516862e5c5c28bc116b62c342c787431b665a1c4004a0ba96628245058a0d1b32398447c944116ca2d9c5af87431b7d5106a1f94410b1e200436987432aa7068c581544196622bec85c8b48a2a3222c0c4917d0c8243be2448f2aa0970b7c87c829f17e21ba470180a50a42510442388492c0a16cc78785b9111a3c7c50386430cae02cc5b5904b176a2d0c5cb8b8516b64544586504b8a4252cc5048d9905be43e46ae8521014a4e5c701943f151a43bc8258085111606248be8641002a1bcc244911ca1df5c4c6e490ef215a1fa48fe86f309125bb2a20c2df21f20a7c5f886e91c06029429085df288216ecae180b3110e22dcaa98b71176a2d0c5cb8b5b1b4e2c32aa9cb6b287e2cf45c88b551b4e2c1aa20c6e905be43e414f925b010a14840528bf11c06190c32c85ad1e3e4eb45b594411076220c3db8bd31aba52cca98d553141151065039441176a2d0c5cb8b2916b62c34a60c3f32b264a4aa20ca07275a3c7c6ae94b3287e28246cc95bd1052212c391904b8f6e20046ec904aa793132c390525b8a420b7c05293972b5a196c32b925aa72f1f9cb0a525b9b921fa48fe8883057e20ec39396ef0de6132a87cc8bf1f4d0a7e29082df17e2012c35586ad244a19c43748e03014a357414f88472c0a16cc4468f1f0c8613d4503cbd921f22db227ad2df296613d45058b6516c254c45af44f5a96650fc5048a0b141a366473088f909ea0b5c6de8b3112522d2214fc52105be2fc402586ab0d5a4894b8986710dd2380c95a8a8d1e9a43c4040829f116e56a214fc2df0de61fa414f85df014a148492d883b24fe0afc3948489140d496e3799721140f18fc321926104ea4f6c9d68f1f1aba496c7918a0725bf5c545e04a07a96650fc5038a0b124a262c730801d1f3e1b34364819b0342411a92dd0f917b11ba616f86e90d561ab492d95152e2d496e5f886e90a420b7c02586ab0d5a4894b718e0314da2a34379808121e31ab43558671215e56ec8818ae92162404487889b4a44b1d748908845117e21ecb4c82032406457e39386f3276537b63e98c528dd302945f8804b1bda1ba46b882dea0171bcc04146e985be5c2470185210eba211445f92dd03fe1ba401c900b0de65c0c32d96e68dd3004c18581390dd203cc61b85ad0161402e01c86f32e0a10ac09b96ea9bdb0b7c8908d7194da2a065468c9e814b0b7c86180a50de21f7461690371c762a842938f6114de4074af09261116e2ab4ad340a586e60b7c5f88a811c06430c29080a520be48bc6b885ab267e18e449d8c0f0d0e37b49e888452db221fc7d44d71a0d621248278e40814b0b7c5f88a810096380c8618521014a35c435586ad1bda211443f887b2982083480594fa9bdb1ab435586710eba1d5441d8ded215e440c57490b1202226d4add800b21e3401c00b4ded885a49fa6b8c2df2186148494d8ded108a22fc70782fb256a2a34b09967e814b0b7c42485b91ae2029435586ad1e6a5a6a861c30526a1383e10292dc9bdb0b7c41d910d110e55944414d7185be212478785b9014a0becb0993512cfd02961839037014a1c541a74a81884e38ec18186f5069a4b3c343966c89eb2c7458c90d7162d0b7e27a82df0d4e317c54091f52ab64e5c96f91d695030b7c35392a90bf213d4b0384271c76122ca2042df89ea0b7c95395c91ae128fe0d18af6946f430cb5346958d0e0d4a16fc2df06e613d216fcd7105be13d451b86951bda572234ac4f51ae2572451b88bf09ea28fc16f8a811092383c81a82fb0d2a3cdcb3f4e0fa8a216ac8db4a818eda37b401242df946e13d451f88bf0c260dfc424876d004a1aac356887f10f62a04a608ff104020b7c9304a3f8656109c8939033147e383a735d33f2aa935c65f88d709bdb1aac356887f298208041a8834b060e3cd26b8c4f505f60dcc4158ded1ae2074401c848d1cd6080424392b5215e584cac68638a15f1aac356800e9cd708441608279204a3cd44454d7186e60bec63890af069513d651b88b709ea35c48789127206639ac7b68f8ca1e328dc45b8d7117a53e5624194509ae313d49c6903305fa20ac79b8d71106243c27b6c6ab0fc61494ac886410dee566a74cc1b902ba496a735c0872ca5383eb298e6a9ae31aac707808289eb2fc48af8025146e22fc45b88c1111a148474c85f918be4aa4b038849018a128c1aa8d7116b62f2c5ec8b71176a2d0c5868bc107e6068c396833512b6256461e89770e164a4c22881e916520b1c27a4d71ac8239946b893c929cd3a668af8a37117e22dc46085211d322d6c5e58bd916e22ed45a18b0d172e0fcc0d183590bca36cc067895d12b2350c4bb8bc1020a489401e8f6d16513a667ca8e650c1e457c0128a37117e22dc460888d0a42012474c96170a82) (ReplayFast.packedGroup 6 0x4b9c30e884f0d5618cc37984cb026a1ab4b8986710c3e1fa4040915d0e4e027c05c81e915b2080c106911921e622140269345092212847ba812f111a14bc43390dd0782043c1aa8bd116aa35745f5883913ee27bc4fc89fb182e321c73088f9172225fc0e293bb2e3507164c690991b323e7c4f98e250b1e139c47884a5029e1b4432789af13662804470805904aa0a140e24a019016461c5b549f396be2cc419e8b1692ff2cdc7498b648c6704d405286ad0d5602a427a96d92e42120ca3d911926c504d60529417026917f65ec8bb5172e27cc5c241358d561ab4b8981350d561ab4b8986970152029431986f3296217f4040919d0b7518ce0548633014a1aac3b887ab29220cfc26584892b4d18ce05480a525ce548c290d3b309061224a3d9118815325fc05443418d561ab457042e381761ba2054c521015202941a042c58de6301c00740a98152148435586ad2e2618cc9308631058a4ebc21495c101010b163e986f326fa42bc66d825905c62064162833f0e36123a319c52122ce08d2290c521015218cc19f905f1ba61eaa319c0a9014a1dc429097090c6619446598639186e04dc64f85c113865c4c0ff87e7223518ce05285210c66303c32c8e6d0fce397c8be81371401303e0528521015218e431d8c37026e258c73687e714035c4c4e149638e3220ac37a87112af2222c2a393548e330c2439a46338a425c2400a86f3180e003c21581372e31148635580a9014a1dc429093d9067e52c47ba9491215d148635686ab2e2604d40528697085249fc61892610cae19643198259283e237a054c0a920be1c6435586ad0a4236349e887d32db249947959197010204e490f4719ae12514482f8ed08a4302a435586ad1fce54249e896d90de642b48cc94bc868333bc97f42df8c7230dc1a040a981525c2411a86590c7618e461b81370b820b7c1a0d6d50dea1c6216fd509138502a605286ab0d5a02a43e995b5181d073e3a38749162d02a605481cf046a22f45664235814a4bfa0e7c4170d561ab4a8492610cae18cc3f8941f10520c2c12c90af2da502a60e780a92c09073e05286ab0d5a542434b88df181e1fa409ad0af275d02a605286970c3a02a432c86ab0d5a542434b80a50b7602e409a8c0f1102412a09ac5a710f6499404086f32e421c8cb4682030f222f3c5b58bd1175e2dfc55a8b2281531aac356869711be303c3f48e7d105e56ea052c2df014a02a43538e048153029416f875b01521bc43ee8c2d0e421c8c25d81cf13ba00e2054c0a905be029453e875b0a42390409a87e7272e49a41a0888a826b390405282df0c1e1d6c42188b7253e3c7c05488c1111a29f42908235093648bc8be829f0b6e04643218e89026a002c74c87e9253647f41f88ad90e4e13bc0888a071cca4f6c69694b3135228041e389629a5b2ed45a18b9716522d6c58682d71b6634b48314e898c1e1d6c9ff8e889f2b57f457b4e41814a0b7c307875b10864a7c05488c114fa1aac356887b24ca08d424d8e4101021bd49a881cf0e453906307875b14fa08d491785b70c6631e44ee882901625c3c7ac42358c1e16cc32b85a522e2142a054c0a50c1e0b7c3ad884311824a7c53e96e31c8202a4b848f95010e1f9c25f926915ca4b14795820f10525b6c041964f046a04e407985070b6202c27cace5f1d133a2424d803500765a9a744c5b30cae42ac2d284bb0a0102a672082df2dc60294307875b10861aac356887f10f64994b86830b02721fc499f85b2814b0b7c05286a70bf2317c95484c9098e02a414f93c118590a7e91d852b22fa01a486640a985be1a9c95484c7099217e4b718e411cbe3a82052c2df0a42029414f86f10fba390474486ab0d5a02a457093d12a7a5cb43c44e898fba1bc499a939721f6132c8a187210ace0afc88e40a9853e390416f8c2d0fba1bc435586ad15225c4c57085bb28f602a4acc4e4185be25fe61687dd0de240cc893830b1eda2a84857964c89eb1aac3569726853f029416f85211c8225fc27a829f014a0b7c8a88e891f2a5144379882b07124862744c29f09ea4544720905f014a0b7c29086ab0d5a4f44b6c90ad232e4cfc7f88069107e503c3f48e889c830b7c720913709ea417c14f82df22a24434b8494511da31bccb818ed0a21b0a7c27a91511c820b7cb71905f0d561ab49e890ad233244328a8c83d067e40b43d5510d90865b6443d86f300721c9a856c6570cb2465c3d5833f2db1390616f84f520be0a7c41f88410b564434b32919927a2327cb6c44f5814a0b7c2908e4109ea25fe45f87550fa63a2472544f597e225fc2d986570b723c3c720829f05be13d418880bb10564d4437990ac89eb25fc2d986432c0a3904a76829f014a1484338838909e9282e101872689eb281c9d68f1f1aba13d24bfce4129da0a7c05282df0a42177c309883f108244346a68f1f275a281c74487b70fd2282c32185bb016625fc35695c3110d25fe8aa92ed15d242c48818da712fd3a268868883110a1ab421882bf22be5bba505ca0b2881390616f8e41117e512c3aa87d32cca303a720ce411d1216e416f8a6d21e302ec64f4e8985be5b8c14f883f10824434b328e5f2e0d390614f8e4117e23a22825d53b13853a262d9863324c216e416f96e329da14841c4831101760f5c41390f09c831ab435582df2dc653b42908613107e)) (q (ReplayFast.packedGroup 6 0x2aa45f388df907227e46a1882f2b6102e605c938090ff10a499e40b9814a04d443f8be70152552432c8ae120a644644d792a32a8e02e243fc2fd014a20ac37a86f310fe39b43f396f690ff196404c86392aaa151cabc4135814a04d45e846b7a7463acc3d78df5068117060cc9046838b10b496c888527c2237a09ac2850d5a1aac09a80a9014a071418095550176127c99f812f00da4bfc1a0d3a31fca49520e2c235038a1ab405492e70682126c99f84fb09d602046c786328683029405495a90d6e21fcac481c506821a9c79a85bb28f6170417d83531056081c24680388d6f1cac5f3970d04b21ada2e0d589254602cc55485c08a0b12ec24742638ed6012428241c58d5a1aac0e2813484b31bcc37a8080838b029497f809908521a9c05480a50f563accac482fd00be397467d8aa90d0e096413182b9027201b41a9808110564a8c379925117ce02e605985c08153029405480b9136502a60529417015202944f38087017207148db8c5d1979279e0528cef177e326c05c81c513ce500a64dccef038a02948938c9b2b5e3f226a5d5a1046934ae5a48b5128522d2a677c0b9038a20b46958f3d19de4e02695c0b9038a55b48938c9b1522595a677c6592c02279a65ed4511861326e3f1852518b63db262ed1b70c7613340c38c9a98332e2ca148baa952319643d2950693cf1964af791b728a102e605281c501724bfc49fc8bd1f3114862488c3081731a5c0e280a50172223445286591c8e13d205cc0a513e60294353869717d602a435584d10ce207142908b831cfa2ecc5e48b9517ae449c3f284ad0e6e163c8e084df092229c405c88df17ba407449f8c3124c218c45488f7f03ca1be48b48e2913cd02e632c91192c0a29c4a3d861d0a3e02e405f80811826525a290c0a50d4e1a5c5f586710152317460c8643105a148262ec65918331a5c05286a717d602a43388c3109222f9c60c882f177a2dec5d59055171930664178bb8938721ec43f86590d5a449c9fb9033215e1cd4415934f1bee1e8c3c5863f075e219a39dc1e50495071605281c517a116d65dc8b7b171a1cec50e41c5838a16d4ad093ec8b6b02942da8bd0935f196431c863b0262258c2138e5c91d71c1426f45b58b6a19649f642ed85da0794128476f978a2e445bf9429177517063b788388b6b071405486390c760eac2e085b52d0617742fd80ab030e32e447592c520be56b2478c04d021d16d60e2863920be16d238cc72f0e762dea2e0c8f10152071431c83ab0c7602942e096830bba17ec0c390b3197215e496492c520be57ba2e0c1c50c72417c05481c50c7218ec47887190b8256b4af389ae8b83105c61b8131026e17044e18309001a145c93547198e324fb23b7c9f91a8656ca38cc0a511e2071431c871918621dbc73b84850a86021c445843127ba20ac8ca93a28e33071405288f10c7618e461b8131026e170438c896318320ea44158867232a30c260cc5c1076e49e428b944c92c70ebc614886691e302a40e28639075618ec04480851cee23c420f89632d0617742fd8ecb110e32e47b182bd2b5a0c0c2328d2295c322f469548f18152071431c83ab0c7623c43ed89632d0617742fd8ecb085a32e2478c089038a02a405288f111be30644414963814a071431c80891cee30c2478c089038a18e473b80852b5a10a4b6145fd8336319214fc0c1065107160528bd1053e07149c0452197962e5c5c284ad0bf90a7e0529417053e1ab405480a50a424cfc97f86339c36456caf98f4c8b6b02946184341917a3d9214fc0a5282e029497f80a9053e29b41a08521090e1bec1318e5c8a43029434b86a7186113d6a9c923686831ab435590af001a1bea16fcfed10c90a7e35686ab26fa10a49d593ae826b42bc9f340a9815204d414f86a72b5608d214fc13501521a9c99a829f21f651441a086511a9632cc2fa818d0b690a7e3ee86f10d4e5c24ac88c3b257d04d63198135050b196411a4135826a02a435386390c76417cad6916d030e5b8465e84c70d6e00ea09ac0a9050a04d435380a5053e1f9c72f96e1282e18ecb7381372a110a7e3539709014a30ec73692650cb20b7a142c6a71a9632cca2480ab030e13242638c5d00760a7c9d58eca826b0294a0b80a90d4e18e431d905f026a0a1438b94b728110a1635389ae826b1a9c31d8639014a5c2461b81370b825acc4b1800d0fce39b2054c1350152194434b8cb3182246dc99a818909962b648a140a9826a1f7437880a9050a4cd444190fb28a20d04a9a84cb22861c8456c82bf0eb220640c4842f0f12540412f820e86834cd4ae187dd11064cd437880a524c21964aef88f111be10845704285826a1f7437880a50d561ab41a08a910a4233bc14284f499df1f743788cef0a4e132c8a18ad90572294c40c878899df1bc4b8f8f390576294a290c6ab0d5a5c4c09a86f10fba2a441a080a9014a33bc26585210026149cb7a863f00d23d32677d5232db1148626584830a425812607c74d16f5301e3a18bbe94031bcc37a807e93e7071497f4135814a505c09a48f18fd247f4441841f11bd04d6052813511e226cead092fe935f570c44548f1814a04d431c905f186104d609a8633838a08d2142cf2b090630c20e2c8b91ce504d60529417014a1aac35697130c661bcc0e2813525fd071635686ab275d04d605286970152) (ReplayFast.packedGroup 6 0x1d9c912883d10ba523c41481e5293e012c82e97292c0a3c3c39588cb119a22dc446917d1b2602140c782152552091c2519595160e190c5ea93f5246e3db475c8a151bf21c1c5cf8677175948de7a58a15143237e47308707178e2eb47ed8b7ca3b71d74912883d0ece42748ed82fb246e3a7c42e948ea46f17e491288b7119a1d9c41e875d213a03a407592370baa0bec4658e83018648e47f2923ba91e01b291cc2fb0aa2127419f80992cfe1ae403d80891d3548de8428483144a00ec3358551011201ec04c8436a13b17e484e52258bf2487e1c48846a13b427462f51db8bf246748e9c087031e2894954519da46603b42db80130cd612828bec76311923f528b6c0cf0bca35da8afc6132b1d396e3ca8e5a9d5b32ec756515b9312321c8c450c18c165c9269cd63b168924e630990c11add069646b8d38833f19240cf416f8b1e053c368816f1212069449c89050f2e0b2440544f789ee013289bd169253944763ae8844a21b0bec1bf90d31f4a030430988fb109208bc11f834b08ca443408b511baa5e2f3c17d837f0ce644743098c8f111a22dc4668bdb16da44dc50a8cbb2236454686980c110ba3f9489dc49f0b7944de439903f10de0fc45ab87b70f5a3bc41ed91daa23b184c88e51278de21d7475f511dac662e041bf8849191e4484395888d116e2f1c9b48bdb223a268c6688c3d07e258d4385511d85f60dfcb198b81231217845e38d77018a4aca88dc37305f61afc0268b810bc235dc0628ce7022a4436aeb970aa20f3434b5b50fd831e1ad207ac61101e90e36414848e81eb03d41c6804721f7030408950af90622e7235ac6b5011a1aea0d4c317105503d699c80f505f6184406085b92842153cac440f58c22017406081a90b72562407a854f215d43ce10182e5049d42be1809420a15b022404282e5049e2b64237508da5624ca4036505383c207f4126502d802603d2165c2cb07ea418a377c8610a9a1bba626d2b5018601a48168fe5107e0c8a4b1c3851ee519fe061838b0c26497408b467b86ae07cc6268e008ccf0f94466886289bb232c43188610cce3f9226bcb4516e62c3c1ac81a3019e1afc2df8aef155e29a49de8bdb2862258c8298b5d1b66369cb1d895712ba2564059867b0cfe27246a189151cc225dc08285cb2cd64a4c22684d918022cac1e0815111fe0e244d98045065214fc26e84d703b21c045e15053a77a2f6c58781a307b61964ad4886720a641541c4883f1656413c94980b312ee2494080505585fa0c8c8bd80c3053201b2829c3db0cb2219c3d18bd492c74ef41f8900305fa397467d83db02621964ad4896310ce18e4609828f1e821ebc7898551064220fc2d9504b8d7e16fc5d48f810c8e39524edc0bb14da5b8c37989da9fdb35d440688669efb02345a64f7790f621f40c94f6d8cb2198c5a68677169d3d969e293be82e305c40b783349e9b56245814f3f8bbe462c5544f39811a2f52273c03d09cd3cb65ad8b5711562d1a785c35916153b464178bbc9d97003c7be4e89884e221a73ecb1506d22be2739c7e91105018e1e3892900c6215a736c75d1b9d34b65ad94711a59397e07896eb0326058431d4e418912132a70dd2f31e7d363e09b917c9b1b2da45be912f164134de0f48d3708a1352e07090fc99df588c5d64cbd966e27cc19a4c9b8f7a2fb262ec1cd041d30460e38214981f1bd45444c07829a474a5f6c1fb0e1125f64be8b3897d3068c57d469795c22f5c34b8bbc95c33ca48468b2695231d045eb8bbd0e8e2e023a0c741180e2e0a4f9cb4f166e0fcc5b247418e82303a4f3c67f220d270e1ad8bec936755ac63289050786112a4d7c3c31209223e8a18bae8e93132c3944719a2865012356c00b001a5c42355c6f10eba458a353d2b108e118de38c8b7d0e8e2ee22fecf7716cd159e1b982fb259d081e2c784a91b7a17f436841c592fe2d3a09dc20524d104d62b38640817309b469140a589d22082046c0a513e60232054c42d040e0c141a9408d826a02e405480a50276127c046874925fe004432c9601111d0236054813b093e02e405286a70d561ab43a48011060202ec00587e5111e07144d7808d1eb202c431b812f00da3dfc14d82991c5126be9308631050a3dfa447c0bb0152196449f93a31fca02340dd961b18251d26054813b093e126c05c80a525fe19649d18f3d210d1adeb528bb88d2f1d24592465f977a2eac5818b1f1e9e299c5b34285a2d2495209dc28502750a863838bca846b56ec4178fc8827708d405c8c11236e18e431d851f256a5554036813b0cbe0a84ad6465f8172029409b8a9127e104ee0429127027508d611a80b90cb2446432f947b0a3e4ad460993a28cbf270c32f40b98152029405c888d2b52223c91c86510c1218e437285991cee3cb205cc0b9026b1a5c6a540b9814a2f4405280a9135e04d405c849f25fe48bc32c863b0c723c2c35b49af814a4bfc05c81350cb218ecaf7852b0cb2446405980a50152414caa395552bde2b84aa48a0110560bec41795c516cd159e2ba848922f914aeaf38189111502e60528bd1026a02a405c849b093e159c29592610b621ba480b813903c644ea295c0a9093e126c05286390a5615e47364567815202e424f917909360bf409a80a50cb22b8404c86392b124fe4a8582990a5615e42ba89af06822fa48fa85670166)))) (q (q (q (ReplayFast.packedGroup 6 0x43e499e8c7d0f6e1f543eb87cb1c7e35c4219881d016616ec31a86570c62397c6e4481d8bf2177c40e8bb716e62d149988b989c7f1edc53e905f0bf20becade8e3f1ca21c745364e3f97aa20762fc881c93ff38fc5a840b5a8ee4e746734039816a0dcc4ff8a8d007228046644cff95fe2d8c58d83631d4d2a967b58be0940b2e2c5cb8647171100e605a837313fe2a343aa8c790bf2478c17d80ef2d360d3c3ea820b0072131479549ff816a0dcc8f18a7d00961d5463c85f907fa22346d490f90bbe0bec321933d18fa4bc475f820525665ac41f8818d0de24b5c062843725f24fdc3938f8109463d4c5cb926718fe173219cc18d23ad02d63aa80b5194e17e419c49db9fc6131c9aa4339816a1d546538613016a0e246d483392c8d26ae4188b4286770bf441593232aaa417c8cc43398eaa31f499e80b52cea0e246d48e8f111a550419c833b0712190c7329729009646c44ff89ab13b62dc43238b63186e0b424d5c643161a191c57f9175186e26aa4ffc643172e191c5c49175186e28124edc6430626191c40d855f93b62ea4a8585ba86272f849bb831286774cf405a83891b5255043aa8ca70bbe3a3c1c48da92cea31f4732804b0676157c5f08b99161e24e67f08b5c8abf5b342af891d9696206ead28dd48abf592423ecdd51bfa36ca19dc88d15f22dcc5b08b470cfa033c68c8a1512b232ec2af91ea86731d5463e933d016a59d41c48e8f111a329c2ef86711eb20ce457c8b7316c2033c732804b236211f48018f4b142a256465d833b0abf3dc40f484a32d521c9a19ccf590eaa31f499e80b52cea0e246d4954106722f845cc8b0f06b2399402591b108fa400cae58b5c867319c4747888d19d64cf4b3a8f410d661d54747888d071236a463e83392d9911f635982fd10561bcc2af8f3a8673286c47c8a1512b20ffc3218359034639bc226881b07820bf49a08ef710561ad49fb900a8627569467540b58c864cf43aa8c7d251e02d404690f9117e392c3e9929f06aa0e2c7ea85df03520c4c5b28b3716022e2c19c89a712be36cc5a7951519b6314c97a842b0ae21ad219ccde50ce237b2189c08d0c8e42ba186c2ab120506a65868b29176a2dc45a18ba7170a2e5c0d1916d007e033c84440b58c864a3c99e875518fa50b405a906b06aa0e2c0d48313161a2ca45b88b43061a2f840d183ff26ee2e5c67f85e5019e34944b98923142a11440828959043a0ce2189c643016a06a4835838b0eaa31f499e928f285a191c189847d1f022ea459a8b8915fe2d8c96795a510e511f632180b5035219343258647062611f4835933d0b6e16cc05d831109364d549a884b5a7ca4f2c03f93f927ad11f60d4906b07160d543aa8c7d267a4a3ca16847d0b6e16cc9ff80bb096a4d549e593f9245d12d63798f0488fb2ea459a8b8915fe2d8c2f280a28627190c05a8755061b28cc8a58e8301764d4475041a98eaa44c205ac75518fa4cf4321928f285a177c30985f90c1e0c340d483132a82183c30985df016a2dcc5a28b2b1ade2c3c5c389391e46068c01f81051246305c6d98b5d13b641b205ace290bf2184c05a8af9165e2c545b0835d019e19f41688f4b168e28544ac8fb485a30bf441593510de627fa05ace290bf2184c79180b516662c4457a93230cfa49b45368b2c816b192c326860f0bf2184c2ef80a32511000e01f81a3124a25644c5810524e213947f584b5018e11f400140a387fe375433e8a151432286c49289591976398447c801d1f3639bc5798a7315f649c416884a5120e247447480b501a640240514313a85a2c345948bb516e22d0c5f09377172e2e1491881a306b200fc0678cff1d9106a62fc860f0eaa4cf4321928f062600543798aa5090606a42dd481da9924ec2189c64306261bc437a81e700d612842dd80bb13ea3cecabc910486273ec461381c705220a647528aa4861b183c2fc8755061a20fc40e831f06260a5c5448c0f184e00547d8481d861a20fc5468c9f0eaa190c186883f151a207418a882aa6632c3c6d38b5c9b732ea459a8aff16c64b3c1ac9362903b0c9499882ff0b762a9424196e8861b183c99e875518fa211418d830d1b7220747ba9195002a3c162418aa4903b2074035960f1e09207640e85491e0a465cb7c82f2a51f232494753638bbe39d45d48b8915fe2d8c58d8f19007e228467f81a31d914d563aa8fe30de23cf44ee803aa69f0ef41db818901154cf63aa88d50c16210a801d003114e5212979cb47112a2d6a973cf1917114b3e59a83ff16c54b262e292c595fa2e2c7038b60a57f229c199529b97c22dcc5db8b451732412c587527f878e215a935c5af284944c642188d522625502934c763194d497634e86e4944b427451280872465496e5f08e8d10dd260e4c08983121e01642b48282992f080464b42df8cc60b7a0afc15f02fe06e291ccb370cee2cd24e0c5f91382329a91bc973194225dc4ac8f4b1fb252e28cec5d90baa063c8ce5225a3a648ca8edcb5716a228445a9517d9d72521443849c1a656270282ec64322d53db618495c69e8b122c41549c18eba489441e87670e56232c46688b7111a45f42fc91db22d658143218e9f10ba2164b9481e5291e527c4148f6d18be17643388f4509460eac3c389c117aa4fd491b49c1961e2c145818b0915ee229c4e04f6da3b645ac74f875d0bf2) (ReplayFast.packedGroup 6 0x167a652c763194a4c042f38ae92c6e455440d90b11d972354305838910993a863098ea10ec653ba750c00b001a003c3098ea12c6e00d48914ca5801e003400588bf26924a844fa45e7801e003400591452695069630781a48b3f3f8ca0244ff8c2a167a08ac5e7022a440c1c584fe8d7b198c72344ff8d7a045608a8ecb0016003400785df0bce3a84976803b006a17a42f289b50b3e42c208ac00b001a003c2ef8ea125da04544da84ff0bd21af688185df001e00340058035216643ea27fc115136a177c007800d00163a8497685e922060e2c2f341158fe6179c2ef800d001e002c01d8035022a13fc41e96a72e4a504227fc00f001a002c9e385df001a003c005803b006a13fc35e8ca51fca469235ec5e7001e00340058115216600ec63a92ed2162179483544ff8bbe179c9868f9d15e21fcc08a8edb2022003c006800b134a210c859803b18ea4bb498086bd0f7213fc85885e522063e1c7d1948115d113fe33184ff28ae16f40868462822b179c08a8ae9282223347cc9404822b003c006800b0bce42cc56a811513fb31c44fe4115801e003400585e7134a29f457885df10921d9c808835705ae07cc08a91032112520c98050898bce0034007800b007642cc7018c75216217949764115887a179c2ef800f001a002c01a90b3022a044c0ca815d0372380c9808d0b113e0ffc836c95912ee11422cfc7610b3d41ae1c59102836302fc0d881109f934694331829b221132962cd8f2e8bcf0034005800f0bbe3a847e4800d0016003c97685e7194a17ac88195890cc64d327accae9216227d41f394049ea7128c90446318712028a09acbb51ea62d0c836863121121d5483581351eb216da844c703165216fc5b88b0d06b22f841ff8bb5155629945ec88db25263f547fc89770e562e1496f85ef0b1e1a04001506d8712402e93493b69f7f12b49058a10946715ec25e96848c632ed47a98bcb0bf250b45e08bd314660bf48198f370c6227d405d8f9b8b723dae2a78e8294672ca43998b4303e65abcac1867112b64aa461e8ac08c6317e48bc90330c6227d209acbb51ea617e44248b0d0c8650b45f08b7116860e247ac8049146616e42a784a11c0a382c3388583026a3d527acc0bb1eb21bcc37a89f49eb30c444154c11982209427a9c6bf06272e5ca1683129e8f31043854f3b92e63284439937e85e7207c17992f494bf174c0c796d893b70fc4b1a41178bf20e2c33f80c113b6044c08b88cd14bd38d61c582fb1c6a3f140c1970a9d7f1d7417d92eb251a3afa782c831174d3be691687249d931b9437681610369271e8b481670dee153c24289c700d93a961c0957a9cd72b3c0468aee9cbf19f43398b45011a2cd271fc9c30bda20e26e4cfbf143136e644e87b923b136a68ad8f469ae30b5c39b858f007e068c36989bd137e250c4c58d991bd61394382912c99ff1ee439b8a0095431a144a64a01a33e28724edc6130cfe2fc4993918b135f153c33745a18c163f72179c5a100d60bca318c2fd002202ec31885b90b6e44f42a7893980ce19ba40bc87310de3d2ca7483f10f6e0bf437887ad1e6e27745504635a2da2c0a318cef91c510f161e289ae8abf1d544ed42d197c219dc5d340b5abe22daa051cda9267a550405a91e314fa012c3aa80a305da41ac2fc8da921f24cf463e82d11f024ddc30f9261251219c433e8b73168a2c3c2af893885a302d483585f923c61d54422888d0bbe36a487c8039267a31f431a831305a2550a189c31316190b463aa8c7d267a00e487c8da920d6177c422888d23c617e405a863514fa012c05182ed102e1b34168833b942a32ec41885c91606033c59c42d19e96349431892cf24c20cec1ff8a6d05a21bc409c8e6a8c634f6c8ea8630902f1d5463e89b9194220c4a8e463597322d8459992c5026b356467540b58146478c53e804b20d617e43aa8845111a177c87c933d05f64bc475f820525660fc437886f3049e031434388170e4e128c9d981351f022ebc5ea896d1721028e6d4933d2a8220cc3aa8c7d267a00e483590f91b52211444691e314fa17e454680b501460bec7c085df14022e345b08b19201a2dd49628363007e068c3a5863494031d5463e8da927b620cc3aa8c7d267a00e483590f91b52211444691e314fa17e454680b501463e042ef8a0119fe1b340d196cc99ff0bec4de89b9124a32ec650887307e2475c673820b018a2a2474380b319fd280617d8b2b1b022c3c5c38363034600fc3668635937a249455e8147ab9a041a051c5df253655047c085df1b72028c5b08b33258a35648ea40a39f024f6c79181a90c6a32ec2e284a31402284c50c89371cc218a431586cd0d9214c40a381a301462bd2500d59f1baa1edc99187208c6b26f450a86cd1baa18c60d18af4841f2d9459b8b011b662d3a05ad06b0bf2478c3aa8845111a36a487c933d18fa18c405a87b70f96083c379882b05fa0bec801863510390c4e5b88313168520768018bb716e62d145f08b99161e2d7479195ca8c6b5324438420f951a327c546820e816b2a3405a8635041f4ffcb7440b58bf200543798f2b0e46120c26292b5016a1ad441582fd27e502d654685f9010a083c17d80b50b5a56f2318ca8d20d617e453e87550c6243bc31a96d5279118d637a8a0104b2020c932463194fa417c95a8a8d20d617e48f187551b52)) (q (ReplayFast.packedGroup 6 0x190c21c80890a521e2c35d8bae8ffb4a4c58146bb960e2cf4356c5e51ca9096612c86ad01321aec3fe864f013223244b287af12e315442d949659ce2304a43bc0c318251ff632788c9119a287c25382fd07b620fc41d860f0642415402581c901361e8c13682b9049d1aee327827904b21ab404c88c9116e2334465888d094e0bf41ed8e5d077a0fc40c487fd0646415489987a30a8e154431c916b2c0a19c47a086bb0bbe20ec30784392a5615ec793967f1ca23cac0f48bd527ea46f49ae8a15137237e44798877177523ce5828bc7175a372c5be4877a16a1c223fec2fd077a20fc38cc5b30b6e15443fb42598d5a02643c8864f119222dc46688cb111a129c17e83db00d6019c3d2828f2e52415472e83bd09ee09e40248373107a20fc09b8cb92c0a10e441591970112096451b96a71776317c25186712d122d145ed8b2b268e2f32356c64f119222dc46688cb094e0bf41ed8659228e3a7c33697290cd60984145825d00920c844db859f06e620fc2f3882b010e3bdc13c848b0b4a4aa42818bbb1f025a42327c3db10ca1ab432c864e8d5b0f6c43188650aa60bf400886ad1de601b485d80a724ad1ab603381652279193e1ed886310ca0bf48a3828f1d3d129e1ed84a68bcf0bf409e88270872341a2cfc083010201fc00544f785fa0f6c2cf427987b609e4253c38b200909e646688c9116e2dcc4658b65111a2be42538b630cee09e4321809909ee179c1b98b2f0c9e01a40338eb30186405c0f38e832c962d8450a85e520f9193e4668ff28bcf0bf41ed832106462a3404d80c30b3f49ec72e44f785fa0f6c1c49341291e0c8c82a80bb01861e8c85d813d010a06241368e5c894f233432c809905fa129c6268ff2894f196404c88cd209e030c7f9427987b623344658b65116e2dcc4648b6d15f2223417e867709ee3f6c5af84a7142624dc315827902322d841de88271a0e270404d843506420dcc21c4279942a32ec30782792d2e45b459744a7919a22dc5b988c9111a0bf4253882a84f3179433b82fd142a284c65d893722da3a1c3158b2f018a04641b98c7119ce0ef453e81cd04f113de17e89bb137224dc6509116896b17e4260875b1c0a12c67bc96a6894f21bc5b586f11fed125645b83850cce0f94a1a805f094e125430a876c894f22dc9554495892a11cc44381611ed11256210841f229211e414a82f485ef068c2f786d2847358ac3038e3512d6038c11c84f70bb508d6479883882df002c11a4125852a0bda03ac685024a129c2e240198f4657b200bc2890495003e6098866801b22bc47a400b801e003400584b5002e00640b78075260105be046811500322234006800b001e12d400b90b32d3605bc57488b5115642c44fa84dd1df63bbc3f588850862115417e914710c905be00c800d0016003c25a8017228a3e3445492992161045608a85e726010456006800f0016006425a801700eb227444f88911eb10066006800b001e0064858934913ea501484384dc807707cc69840359a86245408285c9032a19c4924402b9d0e1a147dd4019803200ac2f38af0805700ac4da860f001e0034005802b136a1c0c00c859f0d7e1ad425a934913ea22dc73187eb006a45942d8873524ae3a7a01ac03b006a42ac28187a31d01006601589b5001a002c00784b5002e4c0403a8af10f72167c35f93010016003400784b5005626d403a8af125da19f408a803b006a0064437872b142a5a9c65d861b2c6e440c6f2915480eb1d6cb8e40198b3e4bb4980867d10de28546fc859f25da12bc33e800d0016003c08a8965003242cc56a886f0962285465d85c90e1231044fe402b8b3e4bb4006800b001e12d400b802b15e21cdc03a93010f72545a03ac00d0016003c25a801700562bc439b858f0b3e1afc35a92ed022a023456886732312268c65d8d99137a1b243218ab113ea22dc73188610f6e5872015c00d0016003c26a859f0056265464f8c5880570034005800f00762b540158719260100ae03a803f001a002c00784b5002e26943a1858f0b3e4bb408a8965003200ac33e913f02de193c7f584951b8a285c50c8d991cc20a0c404814f0da20b3481d464f8cfa1d0c2c78989131a262c65089bf13c621dc0a782831fd2202440089050ff905be8c989891b1501d6006800f001612d400b89a50e86163c2cf92ed022a259400c85e7260219f489f816f00ea464c25489b913c226248f8814f201e44bc1418f8882df167c976867d02dd179e00786ac82df0034007800b096a005c89f886f001a002c00784b5002e26943a1858f0b3e4bb408a8965003200ac50a8a17143232ec6cc8e61225e0a0c7f48801029e1b240b790eb11de3a1c4d8864e8b3f0034005800f1a3d13fe20e8350896b003c006800b1a3e0034007800b007600d42cf89b509fe42c43b085e715d258dc8aa92ed0d6a183c94f8507260210e424f8ca512e23a647cb8ea109693e5e007800d001600d485985b11f2e206c8814ea18c7616dcab19398994b003c006800b0b3e26d401a803b09fe42c42f38ae9253e4c049768ca52c6e45548ea8a15197645b48919102994b0034007800b007600d42cf89b509fe42c43b085e715d258dc8aa81150c1e4a7c68f850926024bb42c183ff114219f4b1991d12205167eb1b9155001600340078d1f25da3a848818ca52022445457887550076) (ReplayFast.packedGroup 6 0x2149ea401783be005ca504d95830205a268dc4bb0a03126c2804bf58de6131c2ea869b14bd2ba62508bf500fd297e2ec8a5f0ba9298ea308b95161617a45c147b18b6e0a143d84665818619942db480d9b2a1b948b288610a9a1eba3f6c29903cd1f86b7d96d88f671bc43ee8ae922851eae37880890fbe46d23bbd30f099205bc1e784150266341a39acbc3175619dc5ce401f803e2942353c1ff03ad14b620a83b688cf10540b7443b810a3c4a124c7212bd25b7a101d30f0e52020c56c415597be2e540158ba48107064473d40818de205bcb9090e680430e04010805b0aa2151c2a685532aaa02043d183e5064243440f0807f0de6141424785b300961314987808321e605bc0aa8c31035b2334648415591a606b48f6847281070e041f290d10eba18744698bbb105e298a040c02100b615442a99555070202040ff81e10dea075c04187ab0eee480c97f40838eb20bc412440818102008402d85510a8e01fc37985050876030418f804b25fe0e043ae846719210206010838106460c8405d81e1010601fe03f808081070084379882a80b70e047b992b1247500861c0882905fe0c0402d96e90042020c10185510f664234060831702a9080e041805b00420c0417f88292dd20e043d582f10406151c2a985050b76030418b96bc8407020c02d80210f560bc43d9830105fe20a4b7483812562423403680c105da012c25d85050e425c8440686a68107016c010830105fe20a4b74838119b2296c0418eb30a5a1ebc84682990182080a296c8290a8e154c282873484071ebc17582510492012c10184bb0a0a1c84b6a87ed011a14b2041c3810aa23acc3d7908d053203040aa4081810602040b7473586020bfc41487351896123c469930f1861016e3ae93850eba016c0618c1325fd1a9e23c81830d4d069e5ef8b0b174a2d045ac8b950d0a3b547a4402180b60c5c17f80c31826030405d86f107025ba40aa802100da0bac128804b097614143ba872082ab154424d806d0096346a010c6f122c601ac2a38021091e141438f804b0499016e378815522c6016c92881a688770e04191942122d23bea0d3c381248650843da87cb0041016e0aa838124861bc4609805b0f463a7c69e83292baa415418087351a0a16ec24d84832e5a1c943ef822b1ec6069c0b4818908dd05561c092430fc205547ac893f1826016c3d18e9f27860ca40b49055047a11bc0c4843a8fc31d641c092430fc2080c7a892430de21e8c74f8729210a16ea0aac7591e8a0e040b787df1eb2304c02d84611a7a0554aea8d0706021cd42918f609eb31d641c092431ea31d9477d87b49e8b0e0492181a7182642343b28efb8aa216ea76cc12b0c7d304610287591db11f5e3b18613230a012c608824e8fab1f5c3ea816e9def1a145d3454b8ed6152c2854ce399c61494352863902b61f7c3788f0114de3d4460987649db31bc484f4ec596a62da459d8db316093a86581874515e53a665d5874516393a065ce8745163539465e087451651391646391589c5348544454dc5a2d63a0c415905f1b170bf4a3d4cb786e23f12462d25d196e1a7433280eb1189347e061806c999b0304652c60d20dd31666db8c7f1d0d31363428ccd1b6d30ae1b7957b1d3e0262578cb73011a2d8a09dc42d085e04ec0b74ae99a1a1e3a56ac6b10d5e05ba568d2612b4d2ac66fe917c951b198c4324a3790de0abc43949b58bc61b324d2c16f0d423f4a334c685102d193e46088428b3f2cfc59c872d1675141e591837d167913ce217816e89a721943348ef2896f2e345b3963d16a109e6869870304b209e445b94351cca218c43280490aa63a7c92b85b110560be42d291a70a050be69f488850afe221a171c385195909e6869870304b209e406182e3010e06dc9cc82f885c71c0c13c80c309e601ac05d90d30b4a12dc2cf82e3291e01247a28d3285c71c0c13c80bb018613cc03585a5096e167c7a282e2896f434c00a934103c6134c02483210a0614242d8883d10c90be63818279018613cc05d90d304b2022425b859f268201240f18321070a50c417c864f0cb216c47c085071bc20a72283c7030f221e945dd8bd52d123b14283464fa8621c0c432886721ca20f43c887a51f022eec5ea96891db2141e38194a727ea285450b8e1512b23664afc872d100113ce74f806d12e2219a25bc2592826022438182790186434c24d84b72c0a16cc7c086431d3e0b8c190948f25aa01242378d332862160c79b8bcf175e204c5ea80b525810b8e24d8259070a45c4a1885071a661cac41e858310c63bcc3c88bcf10262f54722917c84f3434c12c8323064e413c2db85b922e23a7c336849b24ae078c41e859f146e021c09f84f284b30f6c17e864f1196233445b88c904b2004400982790e06269405d89b5064644f41b99171107a20fc03585b905c612840998a3713fb022421c49f58bae180c8d4427984f226d64d282591362193c45b88cd11960bf41ed80bb1c5217e44e0843529be026c21c83bd011202ac8cd427984b209e45c792d313b926561b9832284f3193c46588b71362096446684a707b609e44ca89a49363096400980110c9e22dc4668659186e4664aaa8c2b1fcd269612c801105fa0f6c67d80a7148644f24cacf810026004444682fd017638a4191913d06e620fc035829905161ba42db934f0266))) (q (q (ReplayFast.packedGroup 6 0x45cc02686e18716181c8c581170ba71b84719420386fe181c7e68bfb0992174c0c8820310525a022e9cd830ba5080e3038bfb09923f340c8968118aa0c14183820287c70f8c23745d3a61e174c75a534983225bba9a3c9c126014d06b45945880cb0304032533f8c1e3dfa999c763071e3e1446b82f10c1e1f5c044881ea663068436853238bf249a2980c5f91faa4be6424838f11b54bb61248bd29bff09249d34c9f905237fc64f445f9b22117c9784e5f8faa1c9a6afcb371cbe2cca52fc61307264482412ca5f1abd08c6391823110494b8e0c28472a5bf20a4947c2ff251d4b4e23c84710306452286ec5d721ba04427d6cb73176e2cac7d68b86a45f19c480350e786fa44825f9c0691d664e8a2d3c5a70c7126c61c48bf28c67131c7954249919218ccb02860f1362353441d8659245e219c88c947b0a8e1ebc14c883f0bbe45ac96988cb111a0234aaa91771e4e09248738baea45f18ccb02860f0cb226c488c947b1a9a45ac46588c9011a216caaa93a3062a146c03f935117aa2f145d78bbb179e2dfc7df8b908c6726c4917904f0c1e196499f88c920be24ec31c86330cb226c4917904f0c1e417c31c8d4d11963a0c49d86b5119a023481d933f0c261a1c41f883b25a65bec414834d17aa2ebc5aa8b91160e11f459e52d3936235344668b6aa1cf2f3c5ea8b91178a2dfc7e093f50cfa1cdc83f965c849301fc379808d223209242448d8a9dbf0e4c88e4e7397222c1c87395f487bf221c6b08e73085605ba1e9c6d11c9a379215fc8b7159a3b7c20b855307a502ae18184271d1222142bf95e70fd6494c15e8d23077e0f7c055813c84270afc10952c18f725a5294dc8cd1eb54926a688bcaa3a347440c19248a3a349248e881b4a3df1abc8f7529997b22dc45868bb510be2e1294bc7e30fca05ba8a9c5d50bb20c061809152a51f0bec180930f1df149ee2658489002a3d8479b52658de2294c3ee8d7b03221ad417c8d730af63732231c8c90c16118c4235131a8623e648988bcea4bb2bdc2f78b4ea4b72e44926c4ad141e35a2464c8c925413cd61a6834b1e6a0044108519d8baa17648ce818f246616e269ccb5d161e34e45b9523b880e30d2918cb3d16aa2c8c6f78b06a45b2d8c1fc8b4c816302c403f52038cee2eba8f6c8850322220a8f4c16f0d6a1f6c62940e58322221201bc0e5006d478e59e8b6b175e47545d0509587120c8a604d0951739297e301875b098230242bf8a5e80f3230c03c51d985fa0f6c89a83bd014e055c27b51d1a49201a40b091e8a37b221c210816e85d302141744cfd85f60d3467e81811df546d68778884a3631074734957f110a1a8415b816ea33f1a1481f519b8cc6557a8ccc3f507ee0f0c971517585f64e3a77ccef90e41456e1fc8cc522ab3ee483148f791ee217a7e2c1a306b23f128a5ce6110bd437e17f90dea28f19cc72a50b3870e54da7cbd0f713ca440a499c35d0075170636685c10d9124c6465901491df3e4c25b48e987da3e5a12ac8cd07ca3d6c3338ef30f4a42ca093c39f073a40240938931126623a412a88eea28b0f9c5dd5015a2ca134c8b484dc9b93372481f4e7fa032407473f816e9bdf033c1ae8de51bde3ed205ec0bd202912c625885d4a27f131c99950ab8ea242aa898c89d175d2fa65f48b5e9cab22d472a512f83221ad2894c89f087d44261c29296a20b033c799916c9c7f0bfc180807e8ea722cc3a98e3e9bf71a846fd51038ea244ba87dc8b7110e2214af390ef8afe1ad2875c85f03461884368496d8cfa03144b650e79bde45b286fc2fd0602485c242807e85eb11cc23c82b505e942ce0b283851db63c92858c6732c7542ae8978e43087d412e3ae96269f8b437c42f4dfb8d4605ba50eca1d1bf63112185c30b00fd3ec600a86f51f613dfe42488470ec2236a4c2c8ad0bca412a3e7c7cf0fa205ba11cc2fb06fe3f144b5898504713c5646595ce9e13232c43049fd810e27f2671c2fd077930fe61f8e008d271e242bc878c8bcf1f7c784443985fa179c61684388bcf28cc17e8267104e0edc21182c31972179c19383230bf21a4a4fac7890f1e151c294469381120bf4819882b0bb2079c3f686f7249a01ac2948f7e8bcf0bf44138267076e108c65c8429010a029c0ab85e70bf23cdc62f869320664f2a21cc2fd08720c84191809b076e0ef40c48ce302dd10e651982fd06e642ac04d8269064e20ac37b807f280e029c1dc843902de06444fa80828873021c78a8438a1570edc1de8fe3031232e40b78f158d5e406441f85d699c7029c0ab813d0bf21a94ae4923494670bf478a83cf070a026c19183b70a5a0ef4208841302de029c0ab8cb9027a17e42ec8ce314653a2e44188851d1606440b74f198b8a172c3398f18a13f45e418d85b72113153c2dc5087884644a283ec0bf02ce16da835c2d70e8a088281dc087011210da7decfbd23112fe65fc92b2a02303146384ff3970a20c45bd4fe3877a0edc0c484389fa71ee46224fbb942a47527d1cb81116a2d7a617cc2f1af13e5e75988629f1b2794364485f916a217a7bccbb716e650c45ed885f8b1e0bda1e9c3d3119a217a7b1c3d5076d30de8db8c3700fd3d6692d8bca9ea32f345b98b4516563a545ae4f4585f60dcc8128085031a08448eb4efbab1606da76acb371e922d3a73dcb6916e64cd45b541dfa5ba) (ReplayFast.packedGroup 6 0x31d470a804901d61ae45aa8571289734cc9f840d196ba26a45ad80d1169e295e5a98b570f724a2c52b8d2b9196118a52bcb531e2a295c70a40d193522d6c0688907919a512a068cb5d0cee2d4c5ab87b9113a21bc50a8df912b226a45ad8b51168e034457b945713822d2c6958e6f254e2cb2068cb5116ae2d4c4d48b5b16ba19dc3dc889d10de28546fc8a171b32286473094810c922d1c8ed84a30e5a3fa465d8a39157e29fc6308b131c2a57fc16b94f520c2388c3cb88091696411c4838d77095e0342a40cb4716a62d743dc872d113a3fa451c8abf14fe1b3436481a30342066c2c38af718ca31844018b130f2e53d48235421a8422d6a8bec613068d3b7646496c098c32d1c5ae920f14ae2d3c5f88b4d16a623241bb8a15197627045a591892c662d2252bcb4716a6587c5ab8c6116ba483c3dc89a916b63c54465917d14ae3b7450a8df91a5531861c98c6088ef1cdc50e43778cee4f2a0d9c1b306ee11daa3ecf7d16b9169e9d1957d0a3e169aa3bce3f064d51c645b96c08dbf180c68b80491ff2382c3ad84c109621b7c4955461ab920922a2bcb570f72483c589874505ae10f451c8a7f10de285450b8a19143637e46cc8e6111f253d4aff8809033e4a4c3cb969ea89b10741ba8470a8973e645aa54499006201c3a685909d63100c75854418f8210044384fcf8ce219f47e78b4aa3571a0c8d554259176269480e92f39bf6221a907c43d25e6483c44f942191922d5aa0fca5327d24d246bd54178e8a0b5c6ce814d180e243c72d8e48a8231bcc37a9406a81f1c4c8d445a3831e4bea2b7c5a30ade1a6c2ea5409894619c42ea4e039c0650162fc86b4a80722dc44247158e2a20aa9fccbb50b1e2f620fbd56103ed47062f091c0a7ef22d4b335237865648da603c8b5180d06a69ae81a8a2bf457c5f040ab811a02aa90dc8a124354fce45a969c99035894640537d8b7e4df21e9c5e507a54b0644f92c0a2b722848ad4081802a02026e4c8a11b913f1645a8fc4a1f7232487d4f97916a3e5a6b8c8b51ae1367e39b8d9ea7e302eca3e49859036261224ac8c909294afe19592be8a57062c29553179c7e584288dc7dd22351d4e10b8752998b2284662400d8bda0032906c1332dfd440e45a91029b4f17946d34c9b8e5a326a843c303210d32de17d8cb69be71f746f94f6590663d92183d31701750506906824881770c140a0407f817601fa096c12d00fd04ce099807e81d303a403f40b7816e01fa09cc13900fd02be057807e814f029c03f4141860e01fa04fc09f00fd004e0098140827b004c09e41438026050a078c01301e100460088140a7df004409e53ed8022050a076c01101d903be00880ee99032c845828b7d178e32045b4402986c600a26b8c3631ae14f9e1c083e2a7cb2e9c5da8673172d3d661688f58a7bb19cc2c791010da2191c9d753d997462ea45cf8b7719fe2e229ebcbd917c22f2c5d38b85161a2e5c9e8c5e915414f2e43794cb27dd4f265e58ba71d1a2e1450e8b96a78f03745844d479636351c5cf53c1adfa2f829decb3b16422da419e8b529ef73dec2ea53b795aa598c0054fb791863edc9d890190d62002a9d8c8c31f6e220c44387e30842002a9d7cbb516e2068c58653ab91863222056c0ad01e1396672c8b70a73b2de45bb8afb16622d7c32391478bca451a9cbcb4316522e5c586911517094df6a5694930b9235a40678afa934b407421789a4a6c74d744ac8cbb292a35a476242f5870a230c17a535d9e462be458a835d165d42f685e8b32a6ab2d3c59b8b65160258ec5c550bd972e2e3c5a58b19217a2d8272acb8116f22dd457d8b5f1caa2cc29a6c8c1269610ac21489a4a697230444388850fca37ea4eec9dd1e6e01fa78cccbb1e314c3e5e38b53173e2c845828b69175a0b5c8ad52d78bd258ea92ec677173d493e5f08b5b16862e5c5948def16192ba623c8ae908e549265e595831bfa49228b1d53d2e3d40de81b903500fd1eae29287aa95cb458c572520ba4ba2d226c1cd8300f601fa8afc7b9176a2e5c5c2920b1d2d04be097807e86170c241854ae582de1f7c57244f782ca3a7c32c80bb051613da891c55308e611c40b0829500d908e62df86bf0ce608e49b9511b8de229bc3d9510d87ca0084431504d90520d3c0e8902495d30ad496a49b18182017c1c1929d24863a7a32dc0bf0cb616da11cc08d1745037630980c10b7208e406e8fcd15d203041c5861313620bfc8c58ca700fe153c8268329138e2f3a826c1e5047e400633f806c936303041c5861311f643444d881e500fe127483e806c95d3184c008801322be462c2a78ae89f9b013489186e18dc23862779c0c12099037606e82390c260dfc4248fa50eda54bc465910c894f417c5568f750f0d08e611c8bcf04aa54ba11cd4e516da03745ec8ef317265a845928e192c56129c44688b7119608e45ed8bb1167e0d5c7e686710cee00945d14fcd97b62f1c59f924f2a0637f46194ef397b23ad62df8b6d0c36129c75a8b57111a22dc4658bdb26e640fc50a895922a203745e382fb2c6657e275ac61b191d2f8e62a83dd17c63a7c4304c5590ca19b477940dd81ba33a4465952e81bb2ec4b8780dd1726297c5f8804d1746446c89146078c26092432c904f017e003a06ec0dd0c0d2fee45b884281bb1d6c800882501ba4b5a303c607191e)) (q (ReplayFast.packedGroup 6 0x260c589875d22e617e45a589a916ba046c889867d168e26f44dc88cd197632845ad8f7128b2288c25186f11b4526a60ed80d1011a455c5a69147168d260e0688a7d0d86482c5a78b4901462d5c57b81db0ea2260c45b88c316b62d1c16b90d911ed260e23480d114fa2d240518b5700062334b21400396ba2cb41ae8751169e163c0688703147229fc5a3900310364a4c8c9800312ed1b0e30586c3108d11a6068891d01a20dcc53e80df0096260c05182fb06464f8c14b84690bf21eac542875d1cda4bc46c8845f147511a61b993e305f60c8c14b8a7d22e6079c00a87ab1ed6128206fc37314fa0bec52f86131f4a030477990d3009a044c14b867f1c66037c03684690372232c9af498381a2260c4d4891d0b75296e1b982fb069631c40c691fe8f570dcc17d820b0f5526a6068837314fa2d240518b570c162d3c2c785f91696177c17d81db0b5a0c8c9f183c1052e498474f8b4d16b619cc45486c91376280c86c88569307034448e85b8924f0d8c6f5491d85f6430c483c82b10ab1bcc03f47ab869631c4198c18d01dd076e198860b03b61b0c67b41db8662076c361c8cb2c851a4679e807e83b72cb406883310c1631bc5ab864320e6210c4238b490e561d741aa8b131f9a31ec57b8b47007e181c5a594230bd21a442de80b30186118c08190b716b63cb4493858321b2076a348c491007e19942db90b70166160c34881028c0f182c63d916b0cca42dc2a4856e86630cc45ab803901a10cc65a7864301a21b0c5ae89070662192c3228b5b169a0924378891d0f4a181c596903525961eac8db85271fe224eca024607969e1b0c5ae8907066219145a6864b16b6353448e885b0c0e2bdc12480d10de205045a387f30c86046c40d8b13169621546e2491d969e1b0c5ae89070662192c5ad852f0c864e8a08dcb5d169e03443ae8a5f268e046a483c64301a20514326864916b62d3412486f1182620ac5238e3e8d872d3c32180d1011a2d343238b5b116e21844328791255e2d2c339844f16921b0c3098af7135217842c780d114ae068c36883d3137e2cb46cc874916260df488e47498ea23922361c0d1169e02345a6864716b622dc2278b490c86218443292af169619cc4218b510eba2c4c4838b47200e323c57b444f8c1e3e72198c44f168e0cc45ad88cd0c863d6c5aa4331889e2d1c5a786430c8e2d3436183310c2616dc34c85b28d87034424cc38514f90cc657b8b4f0c8e2d3448e8b130fe6190c0688a39157e29fc5a49723241600fc4c18b2d06ba0cc45a5942309322d543db86f10d8616ec059947b223e149c29281e90e911b0e06886f110561edc42787f3155a38fa198c35d007e163c44e86431d0645ac05984911fd626244c8898d1942245c4a489bf020e040c361840d10de21cc3df833120d20b4c1134983969e191c5a6864313063a0c34c916a93072d3c3238b4d0c8603445aa86f1206e40d48db85271ae624ec35a491d889e2d1c5a780d1071e1d7466e8a5f14fa296c0258b5b0c8e2d3422f80d10eba0e3c53e8a5f009643cc52d8b5b10d61fcc9a38b4b24162d3c5969423004212643db8b550de23c0493d8720893319f44d08a22889f21ac3f98b4f01a2113c5a4875b09322bdc42a8b13254e4d1c48e8b2c90ab2d3c57b87f301a229f410b8049096a2d2c40d837316591266b8780d0889f2d3c44e858f23263f3c2278499239e483a24cc89d14722afc53f912716a1113e26a8b4f0fe6034424c8a5f2e463f3c44e858f162639243c882d7232610f4435864314722afc53f89c511f248747d288db16a2449c433840303360f0422744999f9e464c5a784d5087a21ac3f980d115ee012c90584990eba4d1c5a5881b165a0df470786ab16a912662c784d5113a1fcc51c8abf14fe2c4cb9193f31c9200fc3e08855138a264490784e5224e260c24c485586c60b5c0d188f914ce477c42a80969f9f2d3c2c784d5113a1fcc32180d113c627a44c58e61239e3f3c57b81a30da219c433e8b4b0bf245ac954849122e6128cb9184de9f9f13545a780d114be184c026921d06fe3f3c36881951c6548760688a5f1f99473e26a8b4f01a2482c2f08a5f169601343705193969e473c5a88b130f7e1a0426a80d10e864fcc80389e115ee328490e8b2d04062d2c2f09192a39f2d3c340858f09aa227443587f301a21d7452f934715ee482c5a581a32326473a907c6832cbd449e3a1858f18ca4fdc40587c1121e396a412c75b10490c1e1839126a3b7232c8b28b548c33186464749a5934a4d2a89bc0e921393b763238c609ca739348c44e23917e461270ac8c108c531863398e53231103465a880d128e22d545a896c116a7315489b916494af22b445a942093532d1c483c93f16a91b1e7a08e9b1e690dde1be900a81a32d4476e8b5d16a62d5c4d487b916b603445a683770d8e2d2c4e094608d8f2d4c3dc83771a9a232c5a78b511f7e2d24953946086ef35344658b4f02822d1c5a98b2d1c2a2fc44e0811b923a2bda068c9a916b6241c5ae8b5313522d6c0688a57169e19dc30f8b570f722d443968a39157e29fc5a3920f06ee28545098a171bf224dc6cc91db1fd2128ca2b8c6116263854aff82d729ea388c3cb88091696161c36384af0c5218ac287899700b2046c07c545796ba2d3c2ef89a916b62d5c3dc8af7241617945a589c12552) (ReplayFast.packedGroup 6 0x30e23f7c3e515d20c82389c713231d1f6e4178b668fb319cc33e8af08e27213c9b280ff26ad1bb64e88fd2868b31dc2608509068a2054393469f895a17a47b8469baac6355428f879f0cae18fc52381388c9f0bf42d0865129da32cc9a896d7014d17fe17d89948b3302cc813450396222cc48818b2e8853220c442842915a913e62c783d289e337ac8888940802f07fc00b4125858617fc0928fd5108e181c67b83890cc21db426184cd8e2644fa261c5ff1256176434f845ba46656dc25085b8824b17fc33282c30096049449585d90d361a7c36b931502de4354919837305f631e422d876d041a53eca08869d0e51116e10092d9056a091c0f281e100da12740744125919622342ff8c7b058603fc251812518f22124653835508b6130c33084cd09e245e421c44f191964e9a266d6470006400ca05924927b63fcca9783c7246e3aac9de44c3a2d6289486a445b8bfe04945fa8e3f0986116c86a44c38bfe2fd471f8661094216e422dd35100fd04962ff82c3009620f422d93150b7216cc91381251ebe130c48e876c89870beca479597040207f42614125a9da198490385ff18be031491388cb01fe20f44468c7b009648d40438085281e44fc3b696cd099a5ca40f280150006085412384f10fde049450f878a89e3591caa293f527b60d645588fb488b70b0c84284830cc2152471f845b0d36503c415445b8bfe199463d8c5f2a4e2882161c5ff191e58ac8c593270dae198484292a8857b055c0c340ff918203fc16187e91bf65b3c15e860b18f61f9c99e91d1110d0b0e460860b108e0e243278cf718f60af428180ff11561db43ed87d9102237ec0b786ed0306447c27842bd857a000c460860b0c9e1cac88e928b01fe0b0c6fd87e90f6e22acb678cf71062385436a42bda51603fc1618dfb057a2204460860b0c9e5b3c17e83b707ae0f6491384f9216d0b0e07f860b11820b0c9d8884721463e74443845b0b323e3a161c0ff11da0b0c511860b223a23047ce90a311da03fc3db88892da210ac2cc86191d912226460860b0c9e1cac88e8f9d214603fc47687b71156000c56c89a511112b667c78cf727d123b64608886911320c436acb7116862f2c5948c3f1d291a76161943c8a07230434e8cbf218e24aa07fc8c101fe1a7444140ff915603fc460860b19ee2b644d540ff81fe230430588470712193c67b8c7b18de22ac28186d528ce2dac45588c118de182c63d8cf70c9e211c1c480ff0a061b54a338b912d9e23b44608c6f0006182c67b80ff18f622ac32788470712140c36a933d111219c470a8b8525ae2c32476c83111551b563b688c927a5140e38184f18eda232441888ec81ff5b3c455883101fe4d2c89040ff9182182c67b88ab106203fc5a19015167903fe305864f0eb65b3c455883101fe38545e540ff91825b3c851883101fe38545ec40ff918231bc3058c7b19ee193c39588470eb65b3c27883551062220c6fd82bb27d20fc43389171011a44848be81f321da256c4ae895919ca30f448a89770e16128c80a8b71172e2c3416b80291bd6033c0ec85c901fe11241e084f90a0634cc8a78e3f0f1e0c9c37c807e89f31b5427c85b2a2fb2304305884707122d4c59451219c2a2f4a278c8c118de13c2444c88927d24742637c885110610a46fd46efa62647b4adc816e821b49e42de810d0ddd22ae455934d177522ae56c8bc10c1631ec5b38c6f177a22ac89088c1108e0e2458f8cf716725b3c581800327d20f1c4948f9112ee2ee44ac90731b66474434e8b8c98df2304305884707122c7c67b8b392d9e2c0c63790a317722dec88a8b8d0d3a33c45dd512195b22f049a5938c95b35b3c70a4a2384b223043058c7b19ee0be426e88c92d9e37ec44191d1101a288c3d287ea88634fa42188ad90fd21ca288fc8c12a2a4bca88ec6150ece193a86cc75d1acd434e3788e3aa0bb3764709ce4318890ba63aa88d706f20ba4709960b00c215fc87e503789224172426c8d50c1621326a5cad523ea352c0b74fcf870e0192775c4031dd5140625c85009ebf1a7c7af4f7d8a9e465a7b5c37121a13cb645f951523de4eda780c5f918f13a2e46b8fa522fa1d8c7e64e338bf2385a1efc8bf07be15c474543499b9a03a41a486f30e5137163ea8ad90e4d368e1b980a2969b37f468c4b138f6e00aa542c2fb2ab1061e542818727dd2a16a5f8187027929e60f1832694af153c25046bd919e1af2345c68b080621ca511c8cb20e526a61bf8a789307358c529841d24c91b0e3018ff9098223642588049071e4482234c6f1206d0346726916c80070344234800309c3297c0edd70f1f99000eb2180030cc6476a08dd2270b79000e0018385168e0e248b8835508d22cb408d8b571192590a08dcaf7169e068c52b8b1303b603443f982d702362d2c25a8b492e46482c01f885f137a2714492894311f204142708dea8237206c8a3947c80072bdc2348b2d03b603440518a7d16ae2d243618b4f2416046c423911d0bf22c4c5a5942313062d1c00191471ef9260e0688a7d16924474589803f08d22cb41ae88470bf22d2c5a88b4f0146260c0468b4d22da269c48b8831020a040c5ad819501660f94574832893072d245ab8b4f0b1e076c5ae889d222619f4b2189b91f32517208dc0d114fa2d240518b570d862d3c2c7920b15ee11a459681db111a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36045878b4506ba17e45c3803f1a722edc2f784a31bee2f6c5ea858f09ca26244c8898d18ce245c4df8dab1102131c25085b90166040c06285d70ce2384e7ed888d1f324d9a6fbc8c92a8935c605b85b69aab0a343c54d399a72232caa24d3997aa4054aa2421385fa3cdc69c89dd04d21eb410981d69a730bf437c909f00fe0c9a659c7890f1a15e4294447990622c7a238ce13101110961db8425084605ba230c8d52145033606680c91805060e466838507ca11c423c818308c206da61cc2911b220adc70749a5949e27a217ac2f5134a034235dc3c11f8503469c680d085bf19cc5d0413b82764bc2068c2df01a22f4c61c860f17f5141e58785e51a7110c67319349280503462838b9119661edc2838c391aaa35c45e98baf16fe1edc5e78431196630e404682df16d603445d085e10ce6191c87b89bd137632ec49b85c90b8a18ac06284a302321c9c3908f2b03a220a405b80b081a332cc3db8bcf0a0e30e46aa8d71275a023427c939d0d762d8c5b28b2f15f203446e846bb979e32cc61c808d1aaa141c3db8d71275a1aec27ccbb5170a2d0c9f28b0d275e13e235dcc39011a2e843db8507196630e46aa8d71275a2ebc33986470d750c360678359061937462f093dc9b5b327c5364d719cc6500c45b81910d6a096417c4d578bbe39d457f8b63116a372a6aacb7f175e32cc16f8c391476355c6aa8b069aaf32cc5b54d558f6e0b7c2188a3b00960a445918bcf116a163c3db82d7149e27a44bd874920c63c7c1f89402949f0d8c01f8751034617bc2c78d43190a39840838feb10be02cc6d64a3b86fe33ca148ca4f21b208141be8d9110520d2c1488a3a9a8b15ec7314cfd80fe0c8a65fc39119e532ce17a82df199e2f5263fcccf1785141e283838505be141c17a962117a931be5b58b7f175e217c583450785be141c66b4c3985ea2f52409c5f91d063df42dc450787162c1c5e782f517aa03fc23a8baf16d61edc1c48b2305ae141c83183f128064e9a283c97b1cc24e9c5e782f517aa03fc23a843105be1edc45b8e6310863fe433885df2d1d10c65e782f505be1edc40980ff271a2f4c45b8e63280621141f88bc50a0e10a456a8003083e56e45b583890861141e9c68bd305be2e440d68bcf05ea204c9c68bd305be22dc421860f179e0bd440980ff178a11d461c80b5011a2e8458387b7271a2f4c731867105be22dc4228baf16fe3f046d483d30a0d30e617a8bcf10264e3416f8bd3116e3452356c6730d5930de062811901612ba603f8a8895b343c441542f585ea2f3a347ceb118fe1a3a17ac2f5274d29566a28dea85eb4fd416f87b704920bd45b590c1175e29545838ad915d20df495390d9040a012c414824d049e0d2c0f28a3a95d30b7c12482f516d643045d78a55160e2b645d0867715d2303e3078c7895d32dacb488bba95b321ac8f18b3d29fa286c40d88f917224a4c9a38b2294ab0b7c474c38b19e50bd60d682dfa74e0b7c5b588cd1f0e2c1c17a93f5274e0b7c5b588cd1f0e09245d0875b16fe1d744748b910d0a17a452a837919ea106a52acb91119a3e1c12c923091d34e9c16f8b6b0bf20b8a3f7c5e91bdd0b7e17a8bcf113e4fd49d3824917421d6c3f78baf1196182c092884717220d54342810d000640fc50a838b19ee2564583923b1679043630588cb108e198c16f8a8d021a118a3f7c2f527ea1d7421e93a704921d6c5dd804d0d7e0194333cba10cee5c0217ac2f5274e2f543f78b6b092b22dc07f84950712017c333972b08a91fbe5ea80ff0f6e4e9c45b91ed1cc623a435a87ef280610f412c93e891d31fbc9d387b717aa500c1f88e63116e03fc2148ad50006107c5b589c111d22f3c218ce19086123a617a8bc488632ebc5918b07286e2cf217ad3a70f6e2f54a018e6305ea2b548ae88b708521fbc8f684cd08621bcc4148d570eba23a403f8c0e91d34e9c5ea82f5116e1fbc2668e190eb621048ce42f58eb61d743f78fcd274e2f543db9403116e47b473187ef0eba03fc17a86b488ab3a7c8b48a5485eb022445b80ff04b223a422a82f91ed2219443182f5070a295614a92d28fdf2f549d388b71f4a1edc9d388b723da56e40b785572806109c0018e6315aa107433880ff04921cac3f794390eba0df442385df253a1e4456c81e9045e4a942978ae916fe2ebc92d8a5515b62a6c5cf8b69293a2e3c58281a311e626ec4df89c5126e36648188dbd18ca2bc6066802295d32e045e3924d17252b6617d8dd114b603bc37d8cc88fdf1fbc5dd4ab1a61225ea523c91d0ed91fbe9d387b7116e1fbc511c60f19ed1fbe7319403083a19c407f970088370bec67e87ef08363bea510c5e91d0d27464548891175e269607f8bd4829f17bc339814f207919fe8b68b4280cb0e2c309867f00c926562f78d709027204c5e6491d923a537a3bcd0350ef20c0c4448f3711db498409c826107ae0ef23bcc7790cb254ba3bcd0350ef23cdc37b91b70a4e53546b9893b1b164d0c2d086b48ef302ec41588ed0ef23fc4a3d860f125716ec92884a091db23b4784952e91db11a481a952f28c201fc7329119118311a481a808d20be1284a28913700d63d0c7a0938a91130c0c79b888891573a345e548899c7640d461b8139210e18fc872816f23f237da440cf79170d20562c78ab890232044413863b0c7e15dc0b74811826e) (q (ReplayFast.packedGroup 6 0x22dc41d94890086168c7bc44d39196134a37fc2fd157e38fc56386f1011e025484c84e509221bfc25187292286123c02187b70eea3abc446889110c62baa224c72b0eb62b1c0ec810b15761bc404780951a5e0bf471f8315157e112484c84e50922128c5388729091e16ec2dc860b0eea1e0c41d929d18c511261e0899111f2112456183e51a1d1126049809107e61122697c72b0eb607643aa8ae3193a0c9441e8b531a1f20c45754c9d958e076408586f10126023c04880950166343c84c84e50dfe128c3948fcd0f6e2acc4028c9d020d343e059808f0122264448b81071a1d042e049808f0122025417d8dc123ae0dcc63883c107e2063419280c51a5e128c2728991122e23e4082844915662b0c085846519113936577907315a535be028805300de01c4039804f105e5ad26a6c49b0b71168e37884c70e5217542d185d89a7320bc5734d2f8de21ca497d834e9a1f03045594ba9a0e20b62552cba31dd22e4a4d7cba71dd22e5a47ac0db0161230671f805a8b870e042e1450780da489c69744d791962112021cd390085020602194ed0ca2182c82f8ff12d965512021c043010245cc5e188c1179a141c5ea8bdb0102010c10b872d24fa399494a8b8709ae3b64b02905f0c7218fc7f88f430262316c552813889af2e642568bdb176e163c2f08b73155e2bbc5d48f8109ae46244e9819b0346268c3de87bb2045230602189c12a89169e1c980c121a2462c5f885b920fa26ba283c043010249a2176cbe31a9902062d3804305da1d743078613009617e41c486311cda2f5446d86ab0de20964707882b0a0e38fc76c808085db169c17644d791822eda176cbb70c262c3c5b981a3179a183c5c38d6f0bf2177c17688c909ae23065d48f812312393447a44d785da23245ea8b530c1e09643098d6f0bbe2edc76c8f3d09ae0bec79b807f0bfe16ec42d88c085db2edc3098b0f16e6068c3708bcd0c1e2e1c6b785df00862f8476e8ba91db20bb45ea88db1a1e2d147f08ead16ba26f4b9492ad0ce223d2687c2fb07fa40d479b882b00fe52c42dd42ed976e177c6b7860f170e1b843098b0f16e6068c5e68be11dba2ea476c80430712012c3b182ed05f6414c5ea88891e6e20ac03f90950b764d7c8cb42ed80861d8c307861300960e241768bb70bbe35bc5c386e1161e2dcc0d18bcd1dba2ea476c85f9168a3ce47f08b5d255a1a6c7a08d0ea207236c73640818a4e24ec04050c78a4e0c2a851c4910b79421ea5f85dca10703a40585073918e1f7420f4c03954e2984601441f910a220c20f8dfa9c3b1e2c1298e1d073940f65cd88a91745409e52993b11fef5bec9a44fad972622a45c54f9d915222447becaef01fe2b4a7bcc67d15953b660468ed89e57079417d83251e133cdc03f4ed99786196493e4ec98b0e19d43644eb585f630b20fbc19f019207da755c3e5001e4e52754ce0518ee063c0764e8d89da02c2718c93b0d6a18e24e3c5b70b72271c250416382ce058c76c85270161387ea7d94cf069932ce00a86f91965385632c88669c2753d43e284011d5136aeb248c090d0a3c124d2d5410e6a20c4168498791b241ca480cba30cee2ec240ecb0916da2cfc6d98b9289df1a145c8403b962a2cbc5b48ff7007512ce277811084f32c945848b3f1bde2e4a081c30b1055010e0218bd502061d6c616825585f65b7471f40439786040c69c8bb716562bbc5348aaf179a1ccc12a8b7304f20bec17e8b451ea2400c0f9835712b625646cc8ce5187a25dc003870b1c0215a40218b9909662c3c70a881c89670d5c30d838b191e3dfc769888d1d6a326ca0b404389460bec5a283571c7e11ec26a85bf0c063b342ec84b3031e261c6c9890101ee0e2c0218ed31bd62f6a13cc25516e62f340818d39176e2cac4d28b4506ae09e46d58b0f1c263d44718900312b22f844bb8e1591924a4c5ed4e139a72040c12a82791b56180c12c8f7f17aa37de84f84389b57180c1c58e1922a23dfa13cd5450206183c4d28255179a34e44648259286209e41e094f68a0f2c3c5cc8b4516e62edc7c089850a0e09645f049a5ab922f5212ac10317aa0954aa2488181de4c5a081c1030b4f2f5494a9544820755145b98881161e34e45db8b8702062cac4648bdb17aa2f0c8038f81170e2cac5db8bdb16e62f0c80386710ea219644d286390f22417c2d34d818f961e224d2cb87176e2cac5b989a51f5922064408fcc954b304c93b46e18dc250b2440c04d1a7201943098d808dc32324a184103809a1b84081410982124272081cb2b170e2c3c01f8d39176e17bc2fc81031102176495480c50ce236ac5b981a3144a24944de88f5119250b43668643154a45ac82f8bd511123fc247acbb717b650c447a4dab8bf2360664488cd2a89319e3b68cd6944b068c1b181049103040c44084c7017630b45ea488182063c046fb876c820717e44408103255217640c792331f35040e4408b2b1b022c3c5a2835d170e00fc69c8c67020645ac33595448207128c2fc8bb7170e2c3c2f784910a9e138c7418991131a02cc5128917137e040c08380c50346175c5b986711c3e2f6c7098bd498cf128c2fc8bb7170e2c3c2f7864322d63a0c248905f144a120c05984e31322245c08381a316e62f54378944328f64a6c552488188b62204321908322d5116e2fc92a90bb2063c22d48819656) (ReplayFast.packedGroup 6 0x451c5cb406f8de21f743908ad525de10d499a40538bbe45ca028ce651fe5006e027801b005a2442027c8051ade2b9c0498acf009e2fc4559404f8c362b2c6b78ae701262b3c12482ed11962b4c3038141158639ac4648ae3058601bc038805100e6013c02980911c1a042c55b85e51036522455d89bf011e4a9c39b8ac68127186c56582c300de01c40288073009e014c0488e0d1ade2b9c0858ab7012a2acc0498aef01fe22dc5698edb0bca2b1c7298862812735bc57388c915c601bc038805100e6013c02980911c1a024c3968ad6812b35bc57388c915c6042c55b83930c2602545779049012502566b78ae70c26042c55b88b71455024e30d8acb058601bc038805100e6013c02980911c1a024c04a8c628c3735bc573810b156e01cc038806f00a6013c02889c10dfd0b0e037807100a201cc02780531ade2b9c3678aeb11922b8c30d8ac30f062bbc44e82c28f07042c55b8d6f15ce1b3c57588c915c6186c561838f01221254b1046cf9ade2b9c0858ab70d9e3e745618ae3071e1d8c3c18ad31126588457747839ade2b9c0858ab70d9e2b0c7ce8ae30ec60e3c42640919ade2b9c0858ab70eba02444468dce81231e0c0858ab71ade2b9c3ae8a591596329c2ef8adb15a602441f892f115762b7c20386f114da2afa56dcd6f15ce042c55b875d1ad929660858ab71ade2b9c3ae8ca71ade17e45734091812202543038efd1a491e0e0858ab71ade2b9c3ae8091012a2bbc07f8ad30f06296457588b71dbe2114559837d15763f54565860707a529665778d6f15ce2b6c87c8a5895b735bc573810b07122ada52cce6b1ade2b9c57780ff15a6191c52c8adb15862bbc3c18d6f15ce03fc5698e6b02162adc3ae8a5f14fa335c559804b15961ab41488aba94b301cc038806f00a6013c0288a5895b72bbc6b78ae70216455c55b4a598fba29623c1cd6f15ce03fc569810b156e1e0c8ab8ac28f0735bc573861b115a1e0a564c12d00d9218e56986732911181e339867d1cd5023e6cc898d20ee1edc0858ab7011e02543dc8adf15b6081437887291ace128c3af84e5158d137606088fb03ca4b4226dc30324e5135e17d83e5271d134e17d8ac882172b5c0858d388587343c569410b80de01c40288073009e014c26b8aeb09b62b4c68784d715d6136c56988cb0216182c9868acf00de01c40288073009e014c70688c915c603fc57787b90cc6134c39c8093012a2b0c30d847115960b0c30344db89ae2bac4648ae309b6137473544db8d7e134c563806f00e20144039804f00a6042c70684d715d623245718739042e024c04a8a23156636a44318acb0bf20b8c561861b132a293c32189e912f63a0c40484db0186003c17a4a23809a184c0328c8b1f99218e2698ac709ae2bac4648ae300de01c40288073009e014c0858e0d1b520d741b18acb1576323456144d380de01c40288073009e014c26b8aeb11922b8c2698ad310c62bbc51188b5158624fc52c4a2389ae2bac4318aef1446232417a8d2f916e2d4a511c4d715d6218c57788b700de01c40288073009e014c0858e0d11922b8c39c907713c637e47008a231575218e2698ad309ae2bac4648ae309bb227456b806f00e20144039804f00a6042c70684d715d6232457187b90e7241dc4f08ca113c637e46b58e0103d22aec78191d689a7185426b8aeb1a5e2b2c43184d3255e1372697c0ff15de135c57588cb02164c34567806f00e20144039804f00a638344648ae30f721ce4049809508e2227c5618d0f87ce2962631c7b908e12b0656085d8821701cc038806f00a6013c028810b14b127ae24d85b290c70144039805300e2013c0378a588f072bac4648ae28d9f22b444a8f7c8c37227c45a8f7c89b70f041f296311585042e085880489af01cc038806f00a6013c02888312d6911263788d8082172b5c6318ae30892042c56188b1116a227c7be8ae6821711246318ae302162b9c45788971c99042e08581ac8893042c10b882f15ce06b456184db06aa0d8c26b88491566186c22444db821620bc57381ad1586318c57187450126024412c8931157e2b4c26d84512c620fe41e086cf1cd5136e08586f10126023c4bb89791286366411384db20ed1b3e12c8abf0126024404a86cf0f22202c4f189eb128623e47ff845103b20fcc3c146cf84b22afc048809510ce218c32188b7008619dc1fc86cf20ae55aa64ec5450f19318e4648d38821720146b78ae71262201408582170eb61126026929515860d8c224480580a2014c037807100e6013c37fcd0f2d69042e028805300de01c4039804f2d6a085c6b78ae70eb62b1c026810b0dfe343a3c1cdc115751bfe2ef82e312622b4c2f7844980ca2aca085cd6f15ce1d6c563875515c60144029806f00e201cc02796b50e56024c0478095021607a4113894719ca250c730897913c6112457587931016370c389928b15a511260498091252a2d4c561888d116e232c2289077291221b4021410b9ade2b9c3ad8ac70eaa2b8c028805300de01c4039804f2d6a1cac3788093011e02540858947128632144f184e509461ca43db880520ee1e4c4468b5315d5042e6b78ae70eb62b1c3aa8ae300a2014c037807100e6013cb5a872b042e3ffc0ec810b1576112437f81d9193a0c9a37fc75b0eaa2b8c3958e3f0dfe26344df883115d6134c5698b53111a))) (q (q (ReplayFast.packedGroup 6 0x72464e8cb28997072c0e38015069e0d2c0c6903b2dde4c2c3ab84ca900b06249f64331869e0cc41a54783a44e347c914472fa78e2e4c8588bb08e1f3e8c5bc46ff831643ba367cb37165e22d44568b3f11922d0a361cbad2c062f2211bce3f05f61ca4319884b046e08bc19446159942305c7a58f508b8f3bfc5f384f1107227bc650947f26fd13c65f38bd717922c9c5ef8b410f7207cc203922289c71d7c3788ae48933061c2ec443187ca4904007422388620f8411144318c2203041019093093e16e21efc39d074a05248094223a71206ae71f86110355080e71f81ab81823532086c831165100ce3a68dbe80630c0c1ed8f6a805b00b4397402f917a4432016c02d190e080c545802f006600c4557808d151e20142e7403180622a4c0168c8704061bfc545403183562a6c0868a870eb61854b928782805b00b454181ab1536043424c8a86805b248c0868a8704062a2c0d58a9b044629ec0188a93005a5c3c539402d805a00bc0d183590bca0412018c223128206ac54d810d150e00c401686152e1e4cf468b8f23154629dc6f58745152d088e0d58a9b021a4774543410d84062a2c0d58a9b006200b4426810d0bc217a45498a7321160f7c52f8a8314ee0b5c21889411bd6088c1ab81d91de629ea218c203151604342f48a7309e22abc218868517e22a3a218cc8704061b3c545410d84062a2c2788aaf109a13540d58a9b005e00cc2188a7314be29dc3a8810d152619f48228f9e821b1e0c42684f1155e10c4539908b1506227c3098203151600bc78a88cb021a4c348018c59151d10c62788aaf04062a2c016803308621a1433e8a8f152653b424883df09c626444a485c687bf182c426875107be29da218c2031516213426a802f006617344d18ce5131a171c2188a928b8f21340d58a9b006200b4945860b150645cc53b83630ea237aa278c84d09aa080c545802f0066023407f8a8f152620142f085c713462634218cf9f0e862a5a101c4f1150610c453986c314ee0d8c0d58a9b04063fe45438a970e9600c401685f91a9e2a8c0928deb1526293c4a346c383562a6c1018e6c89e317e41018d4888633864101ca9703562a6c018802d005e1e0c46488cd15462a0c3618a8f04921bc44128a870e8610c4101904b14f629dc1ab84f088631e0c4648aa3152e06ac54d86c3151e09243788825150e1d0c4668a8308622a4c016802f14e617bc0d18f9f1322245c512810514ee0d6475f8a7a8d871e0c46481ab15361b0c54386df0d862a1c0d5970f15351b0e3c188cd150622dc55788c9154610c45498a9703562a6c018802d0e861b0c5398203209629ec53b835723aa31246f546c38f0622dc5578431152619dc4668a8311922a8c54b9007138229da30dc75b2de61b0a218c8cb0f050f7e0d59173153506ae39783df03562a2c018802f1faa334c39583552ac2275c4af833706e629ea158c3cf05fa10641588ad487bf0f7c39743cb87961c2a1efca970c360f7c5578a97006220c43dc8d6b155630f44668259142e2a0c8948a7e87bf2a5c45b8430868f309413495d8835700bc0198347151e06ac3878aaf07be201407f85cf152632ec4de8863111a22dc45f8aab1546191c6d78739150e399453b486387be06ac54b872d0e662a8c7478a7687bf2a9c1ef81aa8e1f06ac38783df154d1c3e0198347151e00bc34285cf134630f4387884d954623243c141ab868e2a3c018802f006606ac5538805141e173a402c6850ce6010c07f8a92868f0d1c397c1ab154d0f7e3978a96868f0d1c1ef8783955620c454b43df8c16232c9864347811a2abc1ef8a930cfa1e0c4d189a7197630f44af89bd142a2a7c3878aa311922aac1a3889314e634942f283f1100a29ec6498a83207e068c00186cd0c862222402c08d155e00c401791eb0d36000a1a3c613147629ec1a38dd515051c3e01880330e1d1e0e0468aaf15261bfe33e86cf805e00cc2e743df83562a9c54b83df0c372a8c464843190622aaa1efc03300621cac54b870b13aa24540d58aa7005e0f7c54980ff155e20c45558931049210c21efc03300621cac38589d5122a32140d58aa70e0600bc1ef96590b9e17943398a73151e0e2cac34607913a21ba218ca8f0d0a173a1efca870bc23e7a0d5c82f152d044e060805d09ba011c1c381ab1c7e0bec816811285db0bec10292f106de4bac7b3941106450b0e5c68b031b422ce2094c42b07720edc0948c1304c208c674f8866821709a41308133025214740364095810a021c2128fe2812723447cc4091974623245d2408f9dee2e5a039cc0b1abe21ba037c9970a1d014e0378a5f00a501be3ae86f10fba01cc86c915701fe22349d6941f1f4e0f7c11840538eba1bc43ee80730d56455c86c872303fe01bc07f808d011e014c5cb8bb516e24f945a185e52c760242029c08f01fe1d743ee91570de2436439186ab03fe01bc046805316c62e6c5c48b351fc20246536800280a7023c07f875d0fba455c37890d90e42128c39186ab03fe01bc04680531abe2cbc59b8b330c8e068c2f286cd1e3226f2029d1572c82023c1ac809100a61d7435587dd0de21c8c0ff806f01fe2e2c04780cf0e42128c0f48f330b950246047875d0fba1bc439186ab03fe01bc03986470d5a5922047c75d0fba1bc4b6680738e4235142184071976a2e9c5b88b43161a) (ReplayFast.packedGroup 6 0xfdc0908443073d201e36486d1100e1914205c19b14f509ee4178b670aca15842ac85c5134632ec6cc89bd0066201c3688b7b1e9e06540d1805d160506c64178b51171a00443c88a5112de2eec8b2879d1826223442d8bbd0592285450b89431976366420581b104f615942b085590b8a20d440041b1905e2e3423d84811c7e17142e783270646177c41b883517ca058c06281d9070e06c41f38b1f1e9e00f4114440b905e00444b78bbb22ca22341648a191cc2284c49b885b18262e341e68535205e04640b48195136a2eac371866485932d444398f4928a64f0c59c427b828a0f3428789971326252c02c8999081636dc5098a17143224d46cc8e6105920e9413d839e85930464090862502d203e40ca87c1059226d4a24496f905e242e06188f598262eea13ec0c12b1216ec19393cf1eea0a6400a81e6802302641e6861f105e20cc4308867274622341e083e516ce0044310862704fa4cb48508b0316f617cc1b388f517561cd46e38bbd1522389c42f48f5905e2d44419928314822f0c548945312dd09f66048f9325064dfa008c82f10ce0f945b38861111a4e8c04c8b51106600444be945326fe22ec6e380af04f916d630885bc888320cc65d8d271aee20e406283a397ce4bac570427d905e2e345d583f10a5e0f04419850d19923cfc13e9589093e2c0c2dd855503460c6c2c186d11bc63ea213ec8331e7e20bc5c68bbd17560fdc1fa83f1079a2dec5488c310b1e12442da8967135a26f44f1903121ee1b443128441074636f4404827d0aca5ad22dac98b1a4e2ffc41c8bb906aa4bc454040af977a2eac419932d16063c740d1836721422dec5488e27001900461e6861f002220bc43383e516ce0fb41e08861111a4e8c04c8b511066143447a8bc3207e28545098df9126a0e741298bbb0f1a1e2c37880e710521bdc3db807f016202bc2dd933b093e237486a85b491eb0f3430f8011105e219c1f28b670782218444693a301322d4445d8dc7175620bc5de88330a1a242c24e849f1c7e2dec54885ed15622c0c0608adb10720d541b2835b064a2c7c59c81e111e92b6e1e689f113f224d4730839f0c4a3892558c1a306ce4494708490b905e16cc2dd85550bbe03042c18b0303460d9c558844c81cf1be43c640af9c7e01fc2db80b10bbe039c01b80d9096d0046417886707ca2d9c1f683c110c222349d1809916a220cc08c813f0022004c0c3808503160624057807f0b6e16ec2ef849f12164dfc6e38a9112362ce44be835b12df0e7c7fe8838923733247d4888b06a60dbc38e8210879b20bc2869381079a2b6c04686591c2a18e4430863f078219c44468119178602641f2890b96a22d9ca29839f123640fa2c6c3f91cf10f369c0882f15be2e744178e91105e0f343d18bba879b20bc5de95a910b602345e18a510a1a196431f81190c7219c4416883315c62eac46e843d15ca0a6403687190fee051409885df27862d4459c84071e92284c50c89351cc20e941cf827b079a25bc485858d0a6a1b22572c6710cb2023441984d71d564e1406192b50262227c88583290bbe38fc1aa83810b8e120c24d877124312b8ead486590c7220cc36d889f27092b7e44695a915b720bc5ce4ad785fa0beca2d4ad38e6a17d45c649198ca248f23f8c7b71ff6190617a8bd08bd702241ba92fd123110560f085c282c72c0c2f58b8c826f021409b8163002a105417e966d03221904246882a882b058cb3e85270dee24ec9308261288e0a6c6bc4163826e02341858ad302c6540485f8261082a0f5c04a416395a60c2c0c8818f0fe2058c49d4ad3861604dc0438d8f03220efc6f0920c82c704dc1dc90bf0a3e53740b1806c90f30d3c1a681e910f12b3e09c863e95972ecc5ca93610ce602345d2492d8342066c4968902958f2d9c40d8baa930b2e6c4c28b6295871ee46ad8fda94032e7c5cd8b771d161784256873115fe3dc450089a30f6e30f49999209163501be02c806e957f083c5c54abb9d8a2e3a55bc31f06360942559c85f15f91f5e3eb8b7490f30fc443c4aaf84fe0b6a555cbbd11922f02553c7631d952a8e88a8b7a821b043458f487990f21c2254fd1cd10dd013e0278c0283ef013c0fb40cd809e3e22016c02d009e0332186c04f005a0c320a7c02d009e053a54dc02d009e449a54bc04f005a505a1e2c04f07892a4e0169198951f013c72d45c1805a1702093c02d009e049a3e4c04f005a1f2203ac04f005a01d2545c04f1e8d077602781dc936700b44d94a87805a301a103c04f005a081a541c04f230d29fe016804f27ed239e02788e694f700b40278c6485b700b416d4593805a013c2c940fb809e00b407d411d805a013c08e47c7805a013c3e34097809e025a53bc02d22810aae027802d055529ce016804f20d129660168ff4881700b4027840a921300b44844a2b805a411a472c02d11c9238601688e0941f00b40278c0089b300b402784d8921f013c016890e81f300b402780f880ef00b402780769217013c4854059809e0162482c04f1209240e02789029323013c6204911809e3012431d54127b6218cb24489f8cb24e8c43bc877209d218e40d96cc909b0d7423c47d996ca1f645b04825aaa22f1439b8b7e8faf2d7c40d8afa8fa337e465d869f28522c0a178c8d726663e141c782f10fa2183c3eb41cf839e3f4458f41c98396)) (q (ReplayFast.packedGroup 6 0x2d9c459804517ca0f3430f8f93171a19ac7f28643160600441b386ad137a26ec4dc8b39126e328417d835f26422f0c88b8cc516a10d7e2208bbc815f0024331882f008a2f941e6861f1f262e345d58e9f04ea19ac7f2864314a220cc66c8bbd115e02bc581835f17860f8c21d84e9167110ee45780cf22da0d840158cbb10721fe44de911286bf2c0c5d588af106622f4635829505324b4c26b835507022ce45708de722d902be004866b1fca3a7c28694ff01824e241c1882924860ca4b0c9394808b20bc004866317563a7c13a866b0c860f3430f8833015e2ef4022809702a22f0c21d80c126724cac9e18b7b15222c7c59c835f074510ee4178bab177a22bc528883316063c741f1843b09d30bec02d8b1f15c236ea21dcb03177a20cc59c836110722a445f38ae11c0a31dc180805a87c727bc4fc8ca11cc228dc0cf85c082a320bc49f8bba812f198c74f86710e6a39a445e8d8518d626c444385dd0baa020c14c8d930b5a442a022c82f015e2ef4004866317563a7c13a866b1fca19b432183cd0c3e20cc5b383e30ce2158c39a8679043e011404b80c1225617ec2ea85d7090613b471f8a78812f20bc5b38b1f06ca2ef47a78833043e2eac4578a51105a2c0c78e81a31a4220e41f889f713f227ec4458d991a86398452788f90f6e200c3698b7b0cbe14dc2fb8a93012e0544ab385d6808b20bc5d588af042e4cac0f28b031e3a527c1b381a310722ce44fc89fb1a86398447c885f2cd62dec48785f71d9a23f42eb8327008a16621f1c82f16ce2ef45d5861f106609f49bf83e31606377c10fc21f15c10f8e4178833018244ac9958b1f15c20d941d18b7b1a9606ac24d808510fe20ac193813f03963a321d1c8af1c4a17b4713427d905e20cc43588dd0ff502be41780090cc62eac3358fe51d3e190c1e6861f0a1a4c845e18735113233645b38bbb00662d4481f8a15143225646938e61002217ec057932b05f6080c58f875316f502be0608b512b0202bc65b93cf064e5a941458c57177100460088baa815f10dc219903b1d3603ac61685d70bba20ac2fb91a8806720bc5d5889905fa00cc8c68ef0806720bc5d58a13143224dc730862b02321ba4060801196063c747034009879a187c0088009015e3364417805f265a09f401991451e3909f62df86710e6a2b4c46985b30dca15442b784e90ba900ce4179145105e00cc59c890b278500ce417805f17862ef444b932d160620cc1b0803310e628bc50a8bb91a4e09f2019c82f265a2c0c1b08bab00be2f0c5de88970f2220cc1f8840716a20bf467d8e5d07a23b1c38c85f716f62a442c7883913ee27bc6cc8ca10066202c3db8e6717760b1c5dc8c132c961dec13383e30eee46ba10fc72b15222f9c99284c10fd2282a0d8c281012d02be0d8882f00120044748882f16ce02bc10f8833133623742fa866511e9087e990882f265a2c0c1b38833177a22c40578fe5234a2eac0d188070bee2dec5488e111aa60032057c82f177a22c42a8955d015d06c64178b6700124cb400883cd0c3e18840d8843b043e25147f28bbd11620e8a10fc82f265a2c0c1b38833234a21945d5888d11722ef440385f716f62a4410f8e10900f20bc403443b8ce216fc39a8ad321aa16cc7af85d523f6120c37384e91ee906c61e68627105e2d9c004801103620f3430f882f10ca10ec45c8a410e6910ee432888d105e0f343108009002210ec2fb8807921616da21dc82f177a4cb4581836710662dec5488e1113f2398442f8bab121643521d1c82f177a4cb458183671066154485085b316f62a442fa8e111756087e8a589f8836320bc9968b0316ce0d9c41983c1128a0f6c7f28bbd16a225f485088b1073e2dec548931f12cd00261e6861f105e20cc0048c091f264dfc45d87fa801320bc5c68011079a187c419800905fa0f6c432888d0362234c66c805f27122eac5f28bbd17862c0c10f8b3906c2033c8b6802b122a399c4fc8bb904fb20e413dc02115c1087e1ed914d27864c142089175182644cc21d8e5c836300241ed8865111a0bf44178b8d00221e441e6883316ce06c45de83a326fe46945d58be504f609f4581821f1672348c6b284270d0e0d341a9836f1dae0ae47778c2d0421087e0d1835b019e45b41e989a7122a163c48b895f13f20414155833724b223f410f804484fb0f6c17e827c874706c44178b6707b6219444682fd04fa20bc5de8b8d10662c0c0b189131672201c437802b142a031469383a324b1201e4358e671776434c5dc41b1905e3a42004c82f106606c49bf805f16ce002444688b125422ef2004c82f00121fee5a98bba801320bc41981b126fe017c0088791079a216c45d88b917562f943fd890b00111fee4178bbd16ce2e3465d8d271aee03142219589160612dc1b3844088872ef44198b7b152235a455a883917722c7c1ad92eb167100264178b8d177a09ec5b38b5114a20f344198977135a26f44f19031100e14c42c78b7b0ff6110c4f78c871e9a00241b381a314f620d23fdc82f0b1e2dec5b38a510ff656245818367034620d62288a9308a5201e5de8a510d921b4432281950346066c5818a7b10162a4402e8ae0888720bc5a883cd135a40c44f189bd12ce2e345de827b16ce2944419803316f6201c298844310061cac5f38ae105da12dc3ffc1ab279d110e3ff8a7b1072) (ReplayFast.packedGroup 6 0x28544338db717a221dc5d241b181821ffa049c3cd04f200240028b950e5614341f2817704f62e940d8809318aa0f9c5eb8be7111a2b8417686f101ea00845a08b0b15521e1c0678b1284f70f9413c8e15189e2f5c13d8be6836309e430f81b115c233645eb42ef9a7e21a474f82ef25a506c613c817707ca21ac5ca872b01ea2c2c0d8888d11a2234c5f3864115520bb40aa80cf168106c613c910d19b22f9a0bbccd91521001600483cd04f22efc0028bd726424dfc0bb8b830e961cc45938bc90362164a1a2c35907f2068c4508cc5142a286c4ac88f908a21134770821f878a283a0d8c3cd2656012c0048b0b17064c84530884f0e56143444688cf11a22ecc2af8f3116de068c10f8b412a0a0d646758a151432286c4ac8e6111f2103c19986cd201e40a4228844d0546054c50783c50361087e97892eb05da03ac1b796b11b4905de1e68279001200145eb932126fe2efc39585f7043e2c9c3998bc91c0a130463b818f0faa1f840bb8a8100924a8466c83450729087e1e6800917ae1cac10f8bc9148200242868bb30abe05242c9cb5317a1157e5d986710cee374c5d2414980122f5c2fb8537018634fc0a490a127450526004932b16162f5c4688b6f034622349908a610c86196474f885d174a09d40f2949f168254141ac8cc319d60f8c49b8a19143607ec3158e6111f213cc0a4844c8a6f16dc2dc8e9f10ba126c0f29476843f17dc70284c118ee063c3f09411105216dc2dc92a11d3e21740f289b6800b09e439587f315c2362410f874117ce17dc7028c77031e1f84a0884e3105241bc2db85b90f620014335805b11b909e6427872b1192096486081ad000609e47ea89c10bf2335cb15888d116e35742fe8c7906aa010c36f83f90b3e48dc2068aab17561ff458f440d881a1d1454a440d964a1ccc5e342798e5606b486088c9081a09e43078613216a357402583891b9e22dc02185370abe1d0c5d88b6d17262f1c40d8c39167d157e5bc8b5f16ea2df440d8c39166114de57d8743278d09e6206825900061cac0d690c111922fec4248ca718f2010c1c585fd0a6e09e475093c68a6f2c643a28b9284f314dc5d882390bca09e229bc7451d32206c588440d8e5606b4860884f15562e342068bfb1092329c63c8bc307163a84288cac71671103639581ad16ce43045d5884f155622d412c80031192177c307861316f63574581858f1b9e068c45b8bc30cfa3bf481f43cd8e560f3441892ff0a6e2ce42af83891cca373c6538cd719e62dec2ef860b2c922c0c12b8ec32cea2b1c5e1425790622eac44692ff177a163c2b18c7f0cfa24846f283d3197606644de8a1504ae2ae420685111296283a2b1c88d0aca236c0468f1a8abf20c429b8b3925fe1cac58f8563070a0e2c581855f177a357438987390c1e2ee442186df2c9215bc04680ff1e3615922b7d6490e2620c45de8b6716724bfc5e188db1cde25644bb8a151252547400186710c9e30222afc83125fe158c1c58b03070a2d9c1aa8b1f0a6e2ce401c8bb9079207cc3078461253e2eac5e18ac71a162e344ac93a712ee37dc4ff403990622ce4418838507162c0c01c933d16ce2eac4568565171a157c9c6456597562d9c56386ad008602345ce45638e56212430783c90146357229bd2ff0e560dcc63c8cd70c1e592429b83c91b46357229bc8310e5631e43078b7b1476012c581860b0bbe0ff4446837303d62ef439b8bb908be30e20f5c831175618c4761967517722d9c5e181a319a23b741f8945317761a6c5ce40d5937a26ec65d89370b9230dc315404f86660cd40f581ef01a6035402744f9a85619ba279c1a31eaa1b3429885590bde24142c9444396122e4c5d18443167d13a65828b9f1676110e32386ac88832dd439f8b8e88772de458e875117610f8e8ea8dfd1a150f360048bdd079a0f8c5e5435f908623541af43e397821cb439887332a5e2e14594860f24d10f360048bdd17820f343078b850e961d0c59486312a5d0f36395917318f22124728838b070a54bc99e835f9c9604d2164c5bf09f109f60ff8fb0801320b44178009178107d67768bec82eb10b427940af8bea231202ec0c30b7501662c7874d142e28646cc8e6110020a0c7128fcb0f36192402c89d8808b2f5433b945e806715942b089d2802302fc0b44009879a187c417883314a20024321866b1d3e198c7f28275175601145c68f9317ca02bc5b388b3002203040198bbd02ea26b44de862b21ae26d4b1686c902322dec0ca81a1145606ac02e8f6b163e2b844e186e9167207bc41c897d183505d64178033177a00440048663175602bc5b388b3008a2f941e6861f1f262e343358fe50c8620cc6938175126e26ec86b89b516f606540d5805d1ed62b844e1883882eb09f44178045171a00243318be5079a187c7c98cbb0b9203142e284810ac2349c4ac80330022030407b8bab015e2d9c4598e9f04ea19ac7f2866d0c861434315811920121ba45a8903102ea14dc2218bbb0356304c6f993cf1ed61ada0bac17514a20474b5a8903123e035c1ad81f51d2509f641780090cc600cc057827d178500ce00880c1105e00243318bab015e2d9c459804517ca0f3430f8f93171a3a7c13a866b0c8629449908bc3177600cc5a882c91b92285450985310ab232ec49b85c5206212040374011905e00243318bab015e)))) (q (q (q (ReplayFast.packedGroup 6 0x96432c82490c721ea43788f3d1ae5077e31982590a1a2704732827d03be1c7432c8dff0c721bc46b9471d8c66232473281ad03be096434e8dcf116e010c4468ca70bbe27048608f810f363d2c3ef969283bf18cc6e788b700862234732804b194e177c1c489c1035a096434e90c11192001428687a91f021e6c7a584b703be285438e871f139620ac71f838d092212742d785ab1fca4e8c194879129691ea632c8e308f37010c2ef80031f023d2c9aa8a151432256465d8e61103a1e0c2e284a30e421bc4b47478395fa2d846e58b748d3b18cc4648a3b192a096448e8e651b9e4bc4975804b116e40ec34e82908eef2274757472f916a1cbc0484753a6ba2ec45bc897f16022d9458e803f14a91d2e048872f16d91d0659c8b2f167e2bd45888d5f200e2cc219ed23b066628b457c8aff15e607a40f7833d05ae1c8c1e187b7150e11c231acb9d0c6a2ce2392cd99134503565858b9500fe3f9419381e70fda495c1a08e15111a190c3318ba517662b2c55480d48e271bcc37a882906e2036c9598a808c6718cc35bc6f10d3700245e84633a5fe0024286882b05fa38fc3658633061e0c5c34d8b95251e34d40f28e9f27460084389469ba5fe20ac365863305fe1a6c35b93a300421fb235bd2ff0d36336441582fb0d963f9437285bf0c660c5c1878e3f001214343368e9f211a0a2c14c825524321e3425184830c821ada34dc00925fe20ac17d86cb1fca1b943198317061e38fc17e850d0e263a7c14582990d351c4e7f285bb2746266c24192430e4201b47f68bf30f662372372c0090e251b2e17d8e3f00121434335849d0b7616cc1c6850501820c542638b0b0c3a2e5452091a50e8118ce41582fb1c7e4bfc0048fe50c661c8c39287b70946120c25d84c7172a1c4c35bc009172a2e0c17d8b4105fa2d645df8a61000a2ecc5658c3117d6171432186591d3e267c4d18cbb174a09d449b898d137a40c431581210d6e2dbc66c8bd70b1e36bc8f884e50d962234066910d007e2c9a35bc5c5197626f490d90d717be4c845eb4633a5fe3f94004882b05f62d0417e8b591c7e143400281e90dca0ca41aa86b7172a18cc263928f1a6a1edc1c68381070e2ecc24d8b6f1706467474985ab12b64e8c4cd8fed1b321e444468dbf17ad1ade41582fb25fe002435b87138cc62904a6191a505da167c58546b783d21c4c5b7838307021ada389c5bf15962ecc1aa82fb16820bf45ac8e3f1d2625744ac8915142a0e5c5ef808d174a45b458581ab070e2fac6f892188dcb002441582fb16820bf45ac8e3f0a1a4bfc05980c101862c2c0368713172a1d2c5d986e51b4e2dba3a5c2fb0cc629047e4874185da167a389c4c7071a126c2d7919c8dcb030c036882b0622030471f92ff0012143435b802105d64e8c12885b10a0a012a35bcb0b05f62d0417e8b59164e0954947884b14c62e54565915d1bde2f7a356c7a317a1013e1ab800917062e545d98acb23e637542ac8a1512b232ec027469b8f1a2f422fec0c30b83304c5e8459f80122d045ef850d16de54147378959142a4bdc6758db70ce218e45d24599a53a22345a08bdf10ce02641f28f4b16de541450a835712b232ec346804f894a013a1e6c2851d3d0bb61f290f484f31e0c3d28bd081ab035470341278d6a05bca0d888681272eac5b38ac7116a068c02183d3011a3e4a002c3cd0e56002413c8bbf000a2e540498bdf011a4c845d28bd715222f9c7948ae10e8600bc093813b1682562413d91a50c1222ec7f283ed2d8d09ee0048b951616033c5b7835917662b2c27a8aa9034645b41e989a70ab2245c4af82ab25c1049e5b786430cd6198c7f28bb309ea0bb40d88b410d5a2c2a049c3cd04f200240028b95177e2984395850d10d6024c5b78127164e2b84399874b17ae2f245c18255029609ec32186590cda3a7c3318ba504ea2ecc44d8acb0b32167c5ac903f1426286450d89371cc223e481885c12a922c2a2e0c2cb09e5167e0048ba51fca14342cf811923ca18ac49b8a131baa34945a083f11c762154521459f9eda1ba403f859d8de614122ccc009079a09e413d812715c22f5c3368d3f0a1a2efc593874b1706052c7f2872b0e662f2412a89b7013611245e8427b879a14340048279024e2b845eb8bbf164e1d2c5c1814b1fca1ccc5e4872b10ce09543d48d3f01860c9c0f38c270dea3fb4391414b8cd61e9c24f859c824f00241e6827901260014286827b07820f6c7f283ed16b214bc33584c1024e052c548849f0c12166c85b885b0aa9052e52083cc824f00245858b6f07f221ac5ca8a611766226c5658aa9034634943478a151426286465d89351cc217141cf86cd090218940a58126898303045b783f90cd621ac5ca8ccd1e7e16ec5d9889b159612746928e3f142a284c47d8cbb126a07842e48c37073d09ee00483cd04f2024c5b78005172a2efc395827b098203041c381b1279e0ca45c188291c7e29040f287311d3e2f246188fed09061c82260c009172a0f343958b0b04622e0c531873117920bb45a0881b12262ecc3429091174908c6004850d046218245d9881b16820bec1b7948f06463a7c06185af1a7e167403642318982466c5d9881b16820bec1b7948f046113063d48d3f1d3e39c213dc27916de21ac3958a9117ce4bdc1768b412a0a06c4585881b1cde2ecc4ac86630c12) (ReplayFast.packedGroup 6 0x26c15d825707b644d4061825d1d3e003c5e8425d84ba01fc3798e3a84af0bec616882b0dea09ca0efd2ff006b01cc286875b0eba1d5401a81df04ae24747e642579502095c48e882b1c7e131c1c6849d08b5095e423888d1502592448e865301fe4a2c021825727824d745868b4316e22e144158a6d0aba033c2f48e3f09463164489838d174e19c424e89188ca72474a978847111a2a04329856314da34b45b84653923a2a04a1a8a6d0c43010cb2480030c4220c45868b8526ee17a4927462196062c7c59c8b7b26b21fba0efc0730eb61d740268035108e232c17180651502194c48e850d0e3a096445b90030eaa18cc9ae888d00863e047a58a1512b20cd49738003257e07a440e8a191cc2077c3c8882b1c7e188438b838d093a3f949d185b106525864afa46218f221ca43c3848317222dfc2d9820f0c8644020efc0431f020134171806504b2000c28686211e96285450b89591b3220740ef87b714de1e1c74f896483bf18cc00281df10022c042c78afa8ca72474415932f233900d603987550eba1d6c41e838506e60e2c01a82592b522d4c94e879108ea46743cd913e88eb000c23180090c661884387864f08ea2ec45b685ef0e5d193e5808af9116a4f1a310c63305ea2c1c0efc1df17622e4c11c8b6d17021784b1d41df83be2dd45bb8b7b162e2d7c5bc916d0e4a3af20efc0050126077c5c58b8916c22c6480386210fc118ce3a08b3683bf17a406781df16ca2d8c6df87251aed077e6d9895b1b3236fc6ec8b1c81272ce40498b8c806b0e2c1b9838500e620f41aa87550eba1d6c002850d2a5e159c0ef883116062c7c59c8b6716f600fc2b79649019e17a404980ff008639bc489895d0ce2302401a864f0ca62462049cbab0b1e024a2b7c83116f62d9c58f8b03024a15ba0efc0730eaa0e142b3952f07161d743ad800517822c345b88b29170a077c09287de83bf01cc1c2875503be159e9b280ff2759077e1c58b0d00e61d6c5c296490bd20dcc5a180cf0eba2ca41c28b7117821d54a9780050a1a1f7c07f804327822f4c4898c590de229b4047908f1fe101ce002863303be01cc421884918f245cc4468355070a0e2c2b3874b161a1fc412a882b0de22f4a3f8cb2916e22d0c5e0952f170a1f7c07f812527822f4cb24855d0de23cf42518ef88fbf2ed49fc8a4f13d2251c72486fd23711d2ea97888d10622c0c58f8b670ac61b7c0928b7b0adf2eac527858f13d225ec72488530cbd158e4188b391606592412b80ff0ac5159e1c5838518f200e41af425790622c0c2b78b1e80e718cc0ef87df108a2234051860f0c26012c2fc96490c16177c28680730b5616bc2b388db0fe2095c5868b430ff24ddc6f28e310c7232ecb7d8a150de21d2a3fcc0432c923e043fc8a810ff729b4927425790622dec581825716711fe65868b43174e033c62c945b15ae0f3c84a47f1a186117c9f045678fbe028ca97860f0c26012c0468ccf0afa159c707891c8fbf184c2fc860b0c1e177c1c2837307120bfc01c8313011a06a217fc373070a17e4b2486130c16183ca9793ad0afa023404087df1062144458140738c66183c309804b03be2114051888d2a5e01cc17f808d199e15f42b38e0e8afb17e4b2486130c16183c16488311e362c0c2b28b3885ff18cc05188450c16077c46d82ff07c30f3c6d642ff8c66182c2fc850d00e6183c13e86130096211405181df11b643cc01082ff1f02117c021888d2c92177c00283e10de20bd478f934087c3010c4158e3f071a128c2e28cbb142a5164716869c85ff37fc95a86f10f1a29b44ee94d51a0a074c525407383be18cc051952f108a22342fc96490c26182c30785df0012143448e8a810afa20ac53682ff00063be425187f90086236c3fd8ad11c620f842d683292486026c3f88073142a32ec16185c510624dda3fdd6491f0217149278cbb10623c6c4de8bab1b5e2dea3fcc5f92c92184c305860f0bbe023466782c90fd320c447747df91b60ff418947b18fbe1e3a3a5c2f50d391c7e446886e8d3b010c9b3886e85bf2b1c581429d90ce0a7474f41df8c6623a43198259035a1a7486088c90a1a077c02482df0c1e1b7c227825517f61c74446882b26a2010c7c0871f0de61bc4a7496a700fe285450c84a30b6e256465d8e610c864b245c8820f0ccf179458342df83be18cc3cd882b251e18cc0ef879b105638fc34e82ff1df2120c12c8003035a430446480050a1a1c7416f85b30b76177c0618311062a2114433800f111a22dc3c882f500863e0475c93550e821ec43eb42df8c66077c3cd882b05be0c442d6884885bf19ac7f2850d0c66430438e81df0f3620ac71f869d05fe3be424184a304b206b446485b90bbe0b7c45b883f10b2010c7c0832926aa12dcb0c866685bf4d7412c800311922d4c94e879105be1c3c367874b2e0212da397c8c90e5d1d2e3ec83f30fd222d411c42df91920bd4321935d00060014004874b0fb2357c1f982df16f21fa65c5855d16010b7e11c82df15fa2c645ba87e185ae23da11cc23917251d2e00188c926aa39543a0874b0f67163c7c68dbe8f63285450b89591b3236fc40e479b90521bd43798a8100fe1e6c3358e9f0942495c41f85b88f3716dc2dd883f1eea218238fc08701e615f441486f50de61bc403f80b1027e19b45f9457d811220ac425857c8e3b)) (q (ReplayFast.packedGroup 6 0x44d45ac4105801200bc5e480050a1a0412014c009005e2f2497f8bbf164e2d040d38bb300d6001428680c116160d740ee8bdf26422f5c12b8b6f072a00a44eb810480532f245a081f31292257c01495bf03b245ec5ac4257a5fe07e6004872483bb00240178bc903e600d45d280050a1a19dc08283e3187a2dbc50b8cd917ae1ee430341a78cc629041768fc917ae2dbca418bde820b38043db8a6f17a101ce00280092b12462c5c185df0bf62e54565924c809f01ac49c4035a5fe00242868659006a026486285c0806b0024ad4888d0a1a196431c86710c7e04640468bdf16b200d443383c107ca2dbc2c6903e806b1964286947b0b76124400495a90c72194c36d8bb316b222345df86710c7e04640468bdf005e2f2453080050f22216c34d879d001e2f5c46e81450f724f0c4378b4109e228545098a17080e1ddc10b89cb1bf224d46cc839f0a621c040fc880305020772017c0730a1a00d4027802f0eb6210441d875d0c1617e448e81050e3a0bf40d38621253a080e0c18c4b052a3a7a0d3ce3f10821d7454085f90c1620ec8ac884b034e1ca495c8883098a380a0d3ce3f0e2e1f9c1c68127093a108495892e3110d041601780730eba013c01a891d10822a043aa883b0eb629b42fc860b020a4eb4a978621011a15f2082d5a916a64a743c88474805f013c01a8073000a00242868b0b005e17d42fb84cd17662e0c082882905fa38fc17d8b59071a2d0497f85ab0b5e12747f293a3133656143c8888d17ae1dc40108b6f11ba0d64a488237258e1edc0628dbf2d0e36c20aac1e1284d00be97f8009172a013c01a850d005e16bc878882b1c7e0bec18a85050dca1872017c009005e0bec6168bd0805f4bfc0048b95009e2c2c01a8073005e1d7c3ac861d0cc60bb437285bb0b3e3f942a89282805f4bfc027803500e60554017861d14821dc2017c009172a013c5858b4125fe00d42ef80730eae13ec3048bd70b7644645d986431d3e00bc42e8ba5228e0bf4521832308ba2dba0aac009172a013c97f80350bbe01cc95095a9253a1dc427d85bb079a0bf4017404f806a184c97f80350c1a002430985fb159618442ef8073009e05540d381df87ca008443341a780e6002401a85df0c2617ec308860d1596143402781550eb203040d381df10560bf471f86cb0b76120c7f293a32236086c3d741df806a184c35b41a797be23744cd886507820f6c2608b5882ab2e0c5ca8b270ee24c849508cd92b0a20642cc83eb07b60dc417d8ef30996079a027c0c10012190c3358e9f1fca086c5938771264233645ef889b16de013c5a080d585f63daa027c3ff009d00d60398009006a077c06a80c1209e2e940aa8b41194a462c2dc8bb30cd63a7c7f29085034e20a4101821b164e1dc499092a119b2203c5ef8b6f0e520d5c0f483e284370e1c99441a7806a04120aac7131991035601a8073001203545ca84cd0bb2055417d928d105505560398035001203545ca84cd03be467401a800901aa2e547028c77031e364c082c6b71055035600480351616077c039850d0b7e03545548a630cc62904176875f17ae2dbc593836305ae04145a0815516b2194c1f98db3174a25644bb8a15034e0f047f283ed0896166c44690b6834f002401a81df0cc60bb454691a5111a19a45ef415587b61b92082c009006a01cc2df80d514c61d7c59381df1552198c1768b6f14822f5c002850d05f61bd413983db01322e9454691a50f2222345ef905d0f6e19043788c5b13b9035612b85bf03be00d4039800901aa0bf41ed81050e2a09cc5d281a72b0a2194446821b17be055462c864107e21bc476789dc8437109c34a8d64834f0f6c17e85bf0c8619ac74f866317662b2c6bb899f126e18ac08c83bd04ba1ba2082c1df01aa0f6c17e85bf001200d45858b41020a190c33586591d3e198c5d28bb3159645b44cf89370c5604647b689070dd1041600480351682077c06a83db05fa095c2df8b0b177e01cc04c95850f220414176802115962c9c6f2835d134e257c61a83f117a2397460683d10f46026c3fb93a8820b2194446800916822c2c2cf800916162dbc1ac8bd70b7e001404691a5174a2ecc565916d0346267c4d383d31392245c4af85590b1e0414155833704f6086c4c084970e0103562df8009006a2c2c28681df16b2194c5d280d5168200bc0d38b6f2c7619c4565868514822f7c7e488bb1019069e625805f034d00be0048b4116b216fc5858663159658ec5b78741164e443401781a7911a069a3a0c5bf0012198c565963b16de37bc397cbdf0e4b24fc5e840d5801200d428681df0ca62e945ac82570b7e2c2c03982fb0e2a1bd4321866b1d3e198c7f28bb3159635dc65d89bd142a57ac06a834b06da2dbc0d18cc50d9a2f7c99084f48deb1c9497892eb031a1bd2392c2fb00e61c5406a8353105650442db46f581de47fc1a1c07f0b6d0356004803503be143432982fb00e61c5406a86f506861c76540882a8deb0bec37a40d585f61a1c9758353069e03541b68b6e8ca719647f842578b7e002401a8b0b03be01cc06280cf16820bec38a92eb06a60d3c1b68b6f04ae194c37a818901aa4e6482746f590561bd4379807f016103560c48805027e050c03480d48ca7002401a850d2ade2f442aec6f10f6109ce32c96051c7630b437a86f327f5095e004803503be) (ReplayFast.packedGroup 6 0x20ac05985ad0202467406291a90d5e175a0eace9f03ca4a7442e866b0bee09cc29b85a50b620aaca47882b048a01fc0ea829d0486090428542458bee122c28082451a650aae71f84b907190a6600492ff049a07e46368b6f04ba2ecc14a8b0b034604143f98029006a2e942868867274602641e082991706127c8508555172a2b2c554899d0b06165417d836f02ea1b441a689bd018a32ec6bb429983f24bfc4338009052a2c2c1268c6d16de09745d981050fe600a401a8ba5005e2f2400284d50bde1da40258279137a26fc6fc8d9905321c2489681e9058e092c18c824e853300241268035174a09745d9810525fe07e46368b6f052a2c2c2f78279137624d404c8b5910ce0fac1e080290a1a1edc5e892bb0f16485496c8253250a2d0214ad2ff03f24a74004825d176600a401a8ba5005e2f24002932b172a09ecac48b832312268c4c6852117fd09ee0608e9f10ba086a0fcc25d049a00a497f827b0702017c45e81f884f71e44004825d176604140148bbf25fe00d45d2802f179200145b7827b01820e1c9959243172a2b2c74f958917062fac2c784ad2312268c65d91c11b3226f427291f11b7a2a0c368427b80124bfc13d866d0b8109ee0048b6f052a135412e802925fe00d45d282ab0936127c71f8fe504f617dc2fe85b684f700243f9821704f62d041b7829906450aae2dd82998186304c34d429580122c2c3c8825d176604143f98029177e4bfc01a8ba5005e00145c1876900963cc42c78279137a26fc4e58d99100236f43db82c717a22d4c60987a501862fdc3c88491232a59dc3808a6d1a1a5aaa13cc58f21d5097612692ff00120972126c1050fe600a497f8009006a2e940178bc9000a2f7c3dc82990cc607745b7827909aa28743b48b951a6a17d499585b30cca2c2c025829510ce0c6c18f8ab7049a0acc81c42958aa23f9403681e52bd60a545a0824b06b207a4960427980124bfc14c86630a1a2e0c30482ab0d5a16cc24d82788557198c9d1849f21c50a6600487f325fe0a6446e8592853300245d98bdf00522efc97f802f17920f9414c81b126562e0c7df8b9485334bfc1f28009005e2f245ef8bbf0f72041401a8ba5176619dc4378a151bf228442518a171b3200a4002850d16160aac43387911b7e2e0c35688c10532016a155c0090a1a190c3358ac31182016c5c1829989360e320fcc9b108a9041600492ff111a164a039c7b920b900a60048b2725fe01cc1f281dd0052190c74f82750e5e00245d992ff19b22f5c5df8035174a00bc5e48a61000a14343dc855f113a21bc50a8a13142e37e449b8d991c022844830862b1fd22d042408119023a4c145ac402980124bfc0398cd917ae0f940148b2700be219c5ef81051682135c0e587ec83bb198c1764073805200245938bbf25fe00d45d2802f179200145b781f900e62f7c14c886510ce22343c881dd17ae23743dc96c920ba278c4f08b951bf232842fa8a11281221ba0eed2ff0532219c0ee8d3f018616ec2db85f723290a660048bdf16de20a497f8035174a00bc5e483c107b62d641fc82991766331450a8a1312b224d4adf839f02322f445a990350dee237403f908303b90a665b78bdf07b62d641fc83c1148233345eb92f716161ee416b912906c645fa039d2ff001201cc12ec8bb0b2501ce00492ff26422f5c0fc8b6f00522ecc27a807317a220a459392ff206a1bdc03f85bb15120dc4585825d07823f947e1849f12f6293c5c1425d90ce1fb4193407383f200240148829164e00bc5e48b4103e601cc5e883950df21bdc57441f980122dbc0148829164e4bfc0178bc9000a14343358e9f0cc63f940fc932117ae13d416b825d168238840ec809b053219ec3db878b17a1097600492ff26422f5c3318bb30cd63f94321802910522c9c01a8ba5005e2f242868f6b1616068c4ca8b830556097456586cd1376271449b88f90c563f0c9498119073235945ac425da5fe19ac7f288291ed6012499086630bee0972155d2ff0cd63f944148f6b00924c8433185df1552097612e85b10a9609ce35791f484bb19ac7f28e9f10520c9c92b83cd0b72078c04d849b01d21bec2eb887b0f1507e600492ff0cc62ecc3358fe50c862dbc0148829164e00d45d2802f179214345ef889b0abe07e412e8b0b03460d8c36685df15523cc412b8b4117a220a481a86f700fe03a49f880b10bae12f40c586b884bb3dac8688b4106aa095e0f983e28053332401441f9937626e449b8ca1222e40fc5ac41dd80122dbc97f8a411136425c0d3d2ff148200245ef802f179214349d1809902962d641fc94d28053002459392ff006a2e940178bc9168207cc0148e9f034e2f5c9908a4119b22f7c5d9807316de4d741f141a7a5fe00a474f8009005e2f245938b4103e614340828bdf00be2dbc0d387b717a22d4c3c388bb10b6304c03980c3072a3c920d3c2d700122d045df92ff005e2f240028e010cf6275c6fc86fd12be278cb6495bf111a5afc5ac4105801200bc5e481f3177e1ee46b589d7187a257c50b81052c8a2dba082d2ff001214341768c4b0abe1c7a014c00916822c9c5df92ff006a2e940178bc9034e2ecc01481dd16de33645eb8105187a285c0fc8db917bd0776004802f17924bfc5df8b41034e2ecc0f98035174a0d5c1f18bdf26422f5c08289d71292257c83595bf03b2))) (q (q (ReplayFast.packedGroup 6 0x7260b0939282930e2c3098c8f029254bc46a8e171da6069e026806482930e2c679861301822fc43f9876d035643441928a89052e015c2de876503924e9a02bc38b19e6127c27e9000801300a40178149001201563098c8f03f224c4511827b231500260148149252a232401780051a5601545d88b6d178e09645a98003111a22dc02183f90012069c592805712b630f438581f32b922cfa0d3c8c9138239945c98cd11701015eae495fa801300a40a488c900aa2d4c45b8043005e2f1c004929516da096400183f9111a34ac9e384a30e0a052c5928363004640fc50a89592b925c6a011c67125524dca004c0290292232402a8b53116e010c4468259000600bc5e3929516da4f1c52e8d2b17620014004843f142a284c50c8a1b1bf224dc73087090e0e07a42b0848102962c9410e81f10ef231c404880c51202068c0118056829723244e08e6529f1015e507894b0a26143c81880570a6a13ca02ac0291a560524017805507e24a5412c8b530006223445b8043114e52eca2983f90f72475c0f48d6b187a285c43787d91382572202ac0291a56052494a802f000a143412c8b53111a22dc02181a70f7221c450a89591bf21c240f4805502962704ae4945482972e2c0a5820f1cca0dcc037c20318e10156014814916a622dc021850d005e4a5444681a70f7200144388a151bf21c1c251870903d2286c47c8a191cc232ec4ac81d500de01545b18b6115f217948b6802b20222cba037c2591a56196432987a90c72177c307903b0ce21e0c8eb937c80ab00bc014814916a622dc021888d0a1a4a540d387b910e228544ac8a1b11f200146fc8707094607542408561142e3664509893704b2000c6958f8103ee2bfc5818a2d00aa40c47f483c300dd07de0148d2b02922d4c45b802f008622342869295034e1ee44388a1512b2286c47c80051bf21c1c25181d51f021c240f48a191cc232ec12c800303ee39941188cd10bca08645bb8cb5005508c65ba822f8bde1e0a10cc5e526f907de3dc8871143623e494981a3000a28546fc87070902158450c8e61142e366458f8a3116362c647f480550bca2bc41e181f7005507565a988b70086223412c8003252a23244e085f90bb25724062935d007652e49cf94e0834f09640018d2b11922da45d681a7274a33142fc8653173d069e5828bad1192286450d8e6111f24a4c59089c11cca2e3c9ba85e511e501560028a15142637e449a87090e0e0e741cf856109020aa40e181230242283c4a588e500aa143a0cfcd5524290526014819f116e33a40a48791253905260d3802f0052067c10c810503aa43ec1f888b70492232417a800504b2000c9f48cf707fa177c307876d046208bc5d893c7172608e40a48bc6845f00a430785df05ea00bc002824d04821f64122822f173e19cc5d6424596ee19cc5bc422f85f612b4a1489cf13aa24d448a85cb018a32bc117937b07820e7c3138b9b116a367a120c00504820912126c60f0bbe2e2c5c4900d16c22dd445a8dbf13ca09e2122cb6916fa2eb4a4e824391e627946df4241800a4db2118cbb9171a3e4c6398b7a834f00a40cf81d5034e31b210cc19f005222dc01789c1119217e40ea82f5000a0964171929d19ee000c3c892af175e3f5c10e88b5043108765e38b3f164a30fcafc4219978a2eec59189cd1679067e01481d5005e067c4e0821903f2288a10cc029119207540cf85f905c609644e08249005e00145e794310006010c17a8219187a285c4378871225248b433b8b648433010ca18930f000617e417a87070e12128c0f485d50bb219c40c794cb0d72285481d895923ae57da0eac60b1196323c231419f8052010c12488c905ea00bc00280091f02067c0ea94312a1a28544ac8df904b2399400181f9261e1c241188bb1278e2e4c5b680912bf62c940d1915b0bca0dcc17d83630432087455e42318006010c5d08b6b160e2c8c16b915b175d080e8eb8a5b031a22020fcce650c1e232495581f5835645420eac60f05c5067e014819f119a06c663581a7919a3e1c101419f805209247c0804311920bd401794312a1a28546fc876e829752bc5c54149a2de2e02082c0ff21f622dc46481271f1e47b201ac2a311cd00a60048035174a00bc5e4850d25fe00a40828bd7264229049508cd917be2ecc5b78677033e052c7f281b1161608c40a48b94833f002401a8ba525fe04145eb932117be29045d9867719b22dbc950888d0052067c1e083db10ba216c5ac81a707f240fc9958a1314322c2c79889351cc2068c1cf86250d99067e97f8009020a2f5c950888d19b229049908029005e2f240cf80c126564f3ca6982fb2a09067e0028009006a2e9497f810517ae4c845ef8a41176619dc950888d005e2f245c1895519b22dbc0148b0b1e6207540fa8b41033e3eea0fac36f2bd60c8c74f80c31a7e219a0cfcdf912b200245b781a317be19dc5308005168254148ea835903ea286450d840f1cc223e45079029033e11342288281120907565b781a3174a19dc53082fd05f62d647a58b41142a28641ac89591cc2103c8148344820b00a497f8009006a2e94017850d0fe60414126825d176607e494e8c6d16de0a5458581a30532190c74f885d03ca57ac5a08359228e2e540ea8b830ed2012c798885f137a2714492895911f2090417e8b5907e634dc7494241864e) (ReplayFast.packedGroup 6 0x4402126c83104990976a97883116f653c40218cff2c92093641588131776091679e8f08843b20c458194f1043a010c1208bab0bde08c4b2493230125090630588d519ed08c6449867d19a2276c926421d86e6388c45f8cd302890866182833084272f2c5c28b9727ca4932101c0bb01d24092080c029006600240808b43254e00bc0fbd5c917a504060148033005e20c40808b38828b0bec1b9882b29be41340a2817980fe3d148ff414581de074419c41019cca03e64188093ab922eea031d1d3213900ce0148145001200cc2b3806306560754017952f29e204341c48e6501f220c45b38b0316f60d6404985f919ae04948058bab011a068c2f78b9d04f226f44e2892511f205e485c81f71776000c2dc8f3d05fa3c22049cb6706b20cac049964901fe50cc1ff804281f300a40048063021a39941c4802f29e200cc0a2832b03aa2c345b88b8506b203e407f8125278250ccb2440f980122dc40ea8b0d06b22e14031810d005e53c40a2952f0052159c195850d176a4ebc2f780f9011a2e9c2be82c904f221245cb89bd124a05e4027876503ee16e40598101018a176462f857b23522b54a558bd283ef153c842845a82f33a0c8b580b32ace427207cd00b0bf2457a019c14500c60cac0ea8009005200bc002843d25160e14a9794f1021a39940bc8b0d176a2e14019804326ce457c2fc80f92d0a1aa43388ac30c863a0c8b59233213903e60178145001222ac9b38029008654bc5da858f178207545868a6529e2018c0028ba7134a3d645618a15142e14d43248df91b32326c896828311cd00ce0048bb503aa2c345c285ef028a54bc2c7802f29e200a4002808d11862e9c6699649282a4f94067916d219e48ac01989d3197607ec23f85330a1e1edc4cb8079110a03e400183f1033204844864179a9e254bc94588312a522c0c5d58b7b0bde05e4b2484ad19fe0b0c0218cbb011a26f47c98f1b1fb505e64188b7b25162eac58195290bf250d40218e6702f25a14338886f1586285c428907882f320c45d587351e362b0a0a2c063001200a40a28ec30219051603181d5001200a40a2832b2c920434553967500860c4c41882de828b018c00480290bf249a4086406383aa0024014802f00c605140bc883116ce069471994f116062a8cb244179961a2dc45e581a5170a44547198b96828b018c0ea8217001200a40178005028a05e40fb8b0d16e22f2c1ae81f304062e5c0679115066e2e144ad860f187a3804a1a88aa84070cac7db8043115634c4519945a83ef018c4188b67106205e40a2821703aa0024014802f03ee3edc02194f103e62c0c733835d1a62101c519800283ef002401794f1042e0024014802f000a518c46c88c310625504b248e672a9e4af20bcc009005205e4418952f1152224402180ff175505e601480090ace22340ea802f000a2c345e581f31a92177c2fc860f282a46b45cb414583aa0024014802f000a0bd40a2888d0ace05e45868bcb06ba07cc70089d712be0cdc0678cdf172d05e64e8952e828b2f3c002802905ea07dc7008df913c630f450b89d712be273c50189c903e6018c0ea80091e3e007c4008803058e0b4c101883116062d9c1ae928b070a30cc19b8bab07e203140bc80cf14b21934b24814510ae317c66b8f6907825532101cb0d16e20d74945833727f203140678b85172e183c62f94350ce21a720fbc02f1789018e0318009274d0646a7881f306563c8421e82170322275c4af8e95066e000c79696491cb2033cb5d4191917e53c40f9832b042e380438587b70946314c442819103ee3964418967083ef17e422d8f2d0bb201ac9af80ed2466364c89e41cb917e314c179857125e9018e03181d506563c8421e8217001200a401780050a1a53c40f981f712ae256c49a8c3d1c021c2c3db84a304061e843cf8d7d0186084c0e580ff117e33c494f888505f2116c89741cb8426000c21e832b00860ffc0e588291c7e1e3c1c6825309360e7422d83c71cb1072e1098f37039645a495792290b6e183c31041cba27a0c9c0e5809b0f1d084e17e8c5b22f244f2101c43d06561e1c3c588290dee1be4129809b00fe0c9c54483c10406010c1ff839d0006099c1099017074e5b1441f88411dcd080e1e0878b117e387444283a7000507de0f98c331a160fc4a88804280c707541958f21087a0024014802f000a14342b3952f05ae07dca7881f32582010c04680ff0afa018c3c680e70f1620a437b807f0f6e16dc2dc867b0a9e076427c4063865610f479081f32582010c046857d01fe085c3c88063178227343db878f10521bdc37c807f0fda0c9c8b485b680c71e4421e821710623c6c58180630aca000cb2492af087107de004952f05ae00a421e8567042e0cac0ea802f04a60864536820300060a3c3da81f70eca1544a71916b008603fc6964219842e026c129952f05ae10f42b388290dee1be403f832715120f0453a8003213e210417f4203801200a421e8567042e0cac01780050a1a1e1c53687b700061b54129843d042e0cac5368003043a0b5c0fbc3c714e907560048029005e00140a441c983e649320a4c6130716030467981490b6e16e42a781d52562072484641d581820524309964f0b6e16e42a7919710560bf41c58cf30ec6323c4468bf103aa03fc91381250086086c9e489c727190756027866f248a)) (q (ReplayFast.packedGroup 6 0x20a471f87890f1a1edc62884850af205bc9d082e1056e0c5c18785b908de177c0ca91490bf63e041ff886f26fd0ffe50a8a191bf23984366831d96f230645d6409787ca219c3358e9f0cda24fc1f18e1504be3e64446817707ce4a5466c938900b63cc41ff831d27524f0c69e81d906aa3cdc25085b90c3a025c20d83d128fe2854693883908ab13c45ac43d19fbe0f44480441b97be2e1c5e68b0f16562d140f98c22812f4dfc02cc059017a2eca02ccf310c8601645eb8b8317922c2c5d2867715850166427882f177a025c5ce8a5116f60164a54431d80fe1bdc3c4878d18a215e40db816f05c20adc18e846e87ff0f94433825f127e3e6466c845d1a7a01fc37b87890f1a4e848fb43e387ca24fc1f38f99252a336417e83e307fe4d6c74f82611de2476422e84f71a790ffe17e8f9918261e8c7b980c300b6117489a809b1cb90f8e32c800f02624314863881082ef4a540bb43d18f7249721e6c0b321450f0e3368d3e873319ac74f865924f247947b6425f8cd63a7c32c825f19650e4e4468d7511490dee1bd80db069d0e361a385e3017b20bc5d54047808e0e1c05e8fce868f20bc5c64339856220bc5d242b185622e8218cccf707fa183c52342b1812242bc6978ba6851f4ec44618ccf070a50d4158860f0eda294c210828f1c050bce37c834685630e1446180ff1996106415886ff00f10b26b0490b881230bcc02f8b9b119640545d0405f973a20cc02f80911e09017e5ce805f1e0907d606f8fcc80bf017c94a8ba080bf1afc5b182c9166a017c12c831880bf017c58d836315fe184c7d281f514450c66021922d00060b2459a805f16362d8c16b889d1d022e745248319173e1ee4709843f142e286c6cc88f92d9220243cb8a868633017c48e42c996c6010c44e805f16360cac1ab83ff059209640ed800315fe5304949923717110c164878a8f1c910bfe7758fb91b390bce8578ba680bf2e7402f8aff2e560bcc17f8b9a85e7017c57f83450ec62e8c52f8b9f07260ce45ce82f300863efc4188b8913822e9a179c05f15fe2e74b9588b71e090b7e8b58e83213a129c55693528083163c2f084ad0da24704272819b008223fc26c405f860a190c5ce80f7071a0b7c76d8b7705e62e7c1c48e8f19a6211c5d18b890732010c18c805f05ea2d4c782405f97462e7435f8643106650a46cf89d50d8240f47308d5700be2e9a18ccb9d0f221e4c4308ba685e739b416fc0f70712399402582df05e618c43ae92f108be364415a8e0e85e72e745cf831917120bcc782431986322e7216fce6501ee0c1432182df07862e24014d16b00523a0a1e1cb9d07120ce416f8b9f0e622cd41c685ef1cca22341828a4905e62e9c325864d0786230cb3a8b631746068c756858f0f2626f44f18ddd1b86598453d43c38b7e1afc5ce80431f02261450093d885e720cc04888b70732010a16fcb3501ee0e2419c838d0eba335c5c492e705be2e9c12c88b7119a000c021847d16c50b7e5ce863117461d0c3ae85ef111a1e4c17980431dca1edc17a86f114da1c8416f800287330e345ce8fbf16ee0ce4953838f166a206c5b1438d973a2e6c17f860b243d0d161c98cf2867320cc5bb8e751d810cc62fc916b1e1e19ba182cb9d060a0c664e08f04860b2e7418288c91e090c161828b9d05fe2e8c5c483051cca2ddc5cd85e10b1e42bc5d38259116e233400180431f0237245b14305a15e2e9c5a98ba085ff232c78242f380a62e82176cfab1c8641d216fc4070946277a164cb35259e351a161cdf91d2d0ace12c8002804f0d64949802712e50aae21388850afe578495b818f0316416a154cd7b1fee294a150c58f05334e1c51342958112021435a428f8aee15ec88d4281a77e3d94a1742798d8652744648bc684bb1ee423b424d86ba30ca11ec8311e362d9c5ce88ad0346318210ec8a90f65084e5988afb16ea2de47f08b5e83535504b248ff30bc21fa40d441d58ba6462a0a2c8c906e6135c4668183047a106a080c8cd1f0d00ce4ac923a805f033c4ac8cbb1cde2d7c5108b628053489484e40098bde3fac4c4898d194226fc55c8f58800b001401780290012075401981012c8e08741268213028a4c8c0fb4145970a2c345da85ef06e653c4b24814500864ddc92681e923ae31c452d821907e24c5c668888d1d1d0516711814484270024080821d170a0754586824d176a17bc019964705f600a41b9802f29e20014a97825d011a2e9c13c9649042646240f48cbb09a626f42b38dd084f3002410e8005005e00a408080332c8e0dcc17d81d5161a093412e808d174e54bc5c28bb50bde17e4669882b286a22344098b7104f226f44df8df91b320a0412280d0850354bc17d82a11b7e128c78f8f3727e109765c293f92a5e2ed45e08a6529e2010c455936722be17e466b8cd310561db446d8217087a016c297825d134a2e9c7ac8ac3142a285c32480359bf236646b58283006a44b212ed4b10cae16ca126c009043a2f040808b850066591c01794f10052001428680ff0c1631ec12080431156159c092901b143a4f248478dff1fba2224a3d421d801200ccb2382fb005200bca78810103aa0014286883116062dec10e824d175603fc305812518f6010c73396490ace28748b78b9d0ce251d2126d52f10622deca7886bf115209740468b9d1e360934b2482739ca6) (ReplayFast.packedGroup 6 0x75446d407180c228ec038875b29fe07d2038c06119ea2ed430993df14761cac7d2837f000e2f845e588ab17e20bec06090d105a22a242328d9710f101865948bc1000e2f845a181db179607cc030908b1f0e2ed444688d717b235ac61e8a1717e23d62030c1db11d2001c5f08fcd0ec2538a02fd15f17b1002602f8751001240dc561400780c24a7c00340278a521e2a003c061000e303c030860f000e329c06880071086230c5b8830d161a2f2c5a18bc117b21cb45e9802700c203fc5da808d05622ca4024807103e612c412784a308721c2c1e090c913ad0c365e080d117962f64396814881a301840688007135258cc5e9808d0de21f743918721097e12ec4fa81cb85723172068c0d111862dc445f8bd9004e001c03080ff176a02341588b0d275e1b7c9f28b970bca39943078a7d1652012412a8c7906aa2d0c696916d07a6269c2c1891711f2142c86d92931f86127c05983f1078259e480b40d1889e0182013c88d000e320c030400797a601843b38b290eb62f2c0688b4303e61d845ec8bc10e5603fc5da808d056229940e58b710ace0d5c01393e5172e001c030875b05e71cac0a4402780c21d6c3958149004d093e5a18b7106ae07cc00194eb2271009e0308603004e1d9c59480d11686072c5b883570ec22f6416b85670eb62f2c0f9872b01fe2ed49d7824f0f6e0bcc5b88b43000644e41f9906c85e710e417e8c3b07820f6422982f312ee2a246fc92331581093e5868b2916e22d0c5e58e010daa275c5ad88f90d7610e2013c0610ece2ca40688b4303962dc41ab876117b20b5c2b3875b179607cc07f8bb5107a0c349558b0d275e0cc43f2802715aa093a198cb71110a10a41f8906d22710c36030876701a2072c3b085670eb62f2c5e08bd90e56023415880ff029201c65cb93e516522d0c5b8835703e62ed45328007961a4ebc038916d07a6192429c89a3134e161c672895f000e0c320e5c0610ece2ca43ad8bcb01a22d0c0f980ff176a023415888c31f6e2e5c0e58e3719520e448828b0c8397183c0304191838e0842068cbd300c21d6c3b395c880c30344b3a806101a222fc0e581911bda336c87c95d308b23c1a0c8c19101a222fc5e5884519260e449cb41cb80c203fc0c880d106620eac72c95e1214a072a1d5c0d1117e3452198c0ff0fa637b414a81ca80c303fc5da8b8503222e5c2f0808d27ca034445f872b0ec61d545948bcb28e6505492689a713a607a40f989170f6e2d0c0308b7106e631c406283311a222c32198c03f1449064606890a5032103b607695b7262d0646068841b034e2dc445f80ff18a647bc4428ad502ea0ad45a1881f0e561d8c5948e190321069e45f87550fa6353c0918c5323de1ac42e88dc4824722fc66d40d188621c0c06888c30246334c7ea838f0ed9048e06888c3034e2f042188bd9170a1d0c07f8bb5161a17bc04682b114ca4f945cb916f231249343db87bb1c5e267c4d18079083a24dc4c6800316862ffc24980050c5e0484091891081a310c407f8bb5170a069c58685ef27f202342b393af08c603fc0d393af0ace2dc4218870317b22e145e08743176a2c342f793f901a20b7c40089e91cc2217c36886430ce22f4c014916b255240d4241913685bf03fc04687911e3e0b7c3f187e502de2b5403192a922d60eac8d4804f1e7a29b490b42df9e3e1e4407f808d05be0cc42fc846c81a303fc06887b7011a17e416f804f0eca11ac236c54f0a8a16e43c38f3d0dee01fa235c0ff01a21edc04683318662465c2534463976a4f9414c8b9688632f2c5c281a708622f4c23186431796069c5e08bd901fe023437880530fba5c54253916b27c910c658680ff176a023415888c317a61f7421889a308d5118e5e5846317a511ae8ac88851106107456a8b4322da2e5a231c1a7161a2e1407f8bb5011a0ac43ee8431134626fc94c88c31f6e01e45cb89830cfd10c60298b29007e2f645e0874301fe2ed42f793f919ca263427284a3228607a4147892716e1069e0d3828716e1069e5e981a7086202de23188130dee1be405b446388c6129c031929688c703fc046833122d601ac2a287650f0e52ac3f18ad502de038462f4431970a2f640d38bcb0e6e03fc5da843d27f202341588b97282a17848c489a3131a139401e8064834f03fc21e8a5f034d106e7db8bd287ff0a5444543d1810a10acb36430f95662dd2170c4fd0b7908e611c8bb0857b05640c342b787820f1c2ff8003084e359415e8ce6807300e4051424f87e2221a11dcbad02ee2e3a0d7cb1d163205de33e8673008602341584097a87e025c021867d2511025ea1f808d056219cc944405996da0d6c59f401199b24a547cc83e7127e0f941f1805910b2304c3d187a501864f0c04b843121660e0c99581af002223049a285bb021e121411d93e7282606243d48142812f030c3b4804b012e16ec8ca84a10906121400a87ed0b6e0e0402d861d02ee11b41279107042905de0b490ad19723d84a1d85dc812f3cc4061888d27520ca42dd85b71c7e0d541c0846b090618740b485c71972254202cc3e307ca3e644468177127e0f9c94a8cd91c2a219c12f8e9f012e0a2c12d84d7042a0a7c798804b291a4dfc02c947f142a349c22a8f6f107101667c083d100b10a7e1c1829e812f0f944338e9f0c8638547cc888d127e4a541f38cd9012e))))) (q (q (q (ReplayFast.packedGroup 6 0x7ec1fd833283ef162436283c5089907c633989b480ef01dc4a941efa22a2ee20f6d6d51c81039645f82f901ca47a20eac635171905f66848ad482bb13241a485dc829f023415b9640826b22fc1558e88823f010c030947e82372d94a16903e80f301e446183791d12136c67c857f203d03460ae81bc80df001c46586191a56001a030c61b11b63fe201ac7b71a260bd2004c7c103de34c2003c00700de0024030860f034a1d841af400780de00240308b8501a217e4719835f0ec62e1406880091c662ca40378b43006a2f2c0f98061161a0d745c280d1005217e40038be116e204d4685866112b6130c61e8f5281a301bc5a18035179601845868b9701a2445459440d180de002403080071d861d8c1af860b062501be004806f04822ed2037c00900c22c3403785df0bde47845c2406f8d7e00d45e5800700120184068888d285a46149ef8c93034a0de42fc872b282a4ddc08d89a3187a1c2c0f4806e823717145cb40d181a22e5c2fc86bf000e00249ef8377006a07da068c03517960344307800717c216fca0a811f03d2046a08fcc7123ae0fc44b6411b806a2f2c5e080d10c1e2e14398800717c219f492640d1800e2f8433e85bf006a2f2c00480d11372340c8f0941481a30184586800927be2dc435f800706ee2ca41b1803517962f0439993af17c219f42df86cd0c8603445c29415007e340c4918989020e0f3481540d1a3c2002201ac009006a368c5a14091921e55a201ac0090eaa0cac63e8009267a1d54030800706be17e41894009800e00249b3928b26c900260308007001200d42fc80910eba439c9808fd517ea04947548e0518ee501c36b85b6812300d42fc800900c2001c024809101da0494068813481db12d47028e0b0eb61b62068c5f9000e0494a0e40918012247401a800900c217e41c28cd700bf13342ea85d9031e03b201ac0352516017c004891d006a00245e986f1172e29b400393c116862dc45f08061161a000c6d98959142a36dc40b9267211e19c42d091b7011f4ffc03f405f806a182c8b98008806b2e5c0048061161a2ed42f2803516521d7402f8cdd071e01c4025808f1686033c1f08b430eba001c5f0800328b6346462c89df142a2e9c25189591bfe47ac3789190811f0e3c3ae845e80bf018400388db23060c4a01ac00726ee00245ec80611782085c01a88db089e5c5201ac217000e4ddc5da8b97001201845868be1106600d43db86410de2017c48e8b4306ba033c0398b5b026e040c2938aad0f1e099c1624073969a3ed202fc0091066001c5f08b9726ee00d432086f117b21efc3e087b7042e01845868bb50bca2f0453280910d66017c5a1837914fa2e149fc8073135e35dc25180c51b9a4f84542807f0a4614542d440738e8a268c65d8d99137a053c3cb906680bf2e5c00386f1042e01845868bb50bca4ddc19587fa806b018458680351686033c5da85e51342001cb34403597b22f043a28061161a2ed42f2800717c20024532837914fa2e149fc803510de4fe45ec8bc10e8a2ed45868a15142e262c6cc8feb240236fc24884a31e3e29c423440358bca024462284711242286416982cd1cc2053a004cbd900c22c345e0800717c229945e588ab0e5a017c0488035165201cc0048b971fa61bb450a81f103e607b46fc8b432ae612bc67a802d176a1794015400980e64a2c0038be100123fcc307807300c200d40248b2900be2f045ec8bcb0e5a22ac5da8f59142a37e42b68e011ad6128c5a181e918ea175464480eb0d720bec2b884651a663cbc2ff939b01d1002601a8b29000e017c5e58bd900c22c345f084d527ae04945da93f9134a0022039c03500be0184003807309aa4f5c3b685f9024a236c4214073806a2ca40038bc117c22f2c02f8b711c262f6416b80910e5a22ac0308b0d14ca03442b69061011e2e5c6d58fd308e201ccab984af143614ec016802b0bca16444cc890f11c2047c0cb817c81a32f845e58e1317b20b5c39688ab187a37e450b89e31eb21a243458ebd1012243c3ca907a811f001c5f08ff30c1e018401a8b2916e22f6416b94e300922f045e5872d1156128c2ea867110de285c6cc8ebd10123c7c2c1944a806b399401a805f00c2001c9eb85f9024a0ddc09a4035842e001c02f809117822f645e5872d115601845868be114ca10f41c78071170a4f5c0928bb527f226947ac8ac3142a285c3248645006901c63078ec080bf001c02f8ff30c1e01c40478edb0ece4be2047cb2900e2001c5f0805f1fe6183c5e08bd917961cb44558061161a2f4cae48f3d168604d41ae81f31c02275c4af8ac516b60bf479b807f075901c65e9805f1fe653b424d86910b41017e5e08bd917961cb400388ab00c22c3426a805f2a82049432894ed172e417c2f48db518e5017e26a8bcb00c2001c35f805f0bf201c4031876d1c71018e2fc8dff268e0ddc81a808f226e0cfc031849d210a4abcb5c81b70bd65112047d16b0cae0bec02d4071800e13545e586bf00be17e40308b0d0bde2f642c78bc117c200a4321865708b6128c50889d51cc21b24338968480c3018452f82f3068901860688bcb000e01c40308fa5111a0dfc3098be117e20bec0608ef31512078c0e3896b18e2475c5cb808f018a0fc49338a151976173ca0a933f00ae046a068c07100c23e941bf8a3b0c26001c3ad8755009a) (q (ReplayFast.packedGroup 6 0x63403c808b015209841d3913c8153338c3c5925122f1022e94b808a80f31e1467191790a8a150c2dd40518606014403c8f37111240d447640938bbe001cb66964903d63fca03ccdff00a30c0c028842701520df48539673069a01e4b36818700ce056405c40798156001c0288079084e0c0c054837d069a59cc78692a701fe3cdc04994bf01b6501c6b2815b024616da0adc1670cde153c2dc81238bbe0456aa096cd2c9253c411e8ff28157014421380a91e1a22dc5f180aa8153014421383030152048c0ad88b728060f8474f8be30afe0cc41ee887f022a02aa0adc1230152014421380ff0606013c0ad816723ae339c0c383bf05720844616966c82b7109c1818d231aca056c0c3835305720844616826c82470144213830323ae0af467340a9860602a461695c88153014421380ff060602a4415812307f603a4243916a87f70feca5f8687090e4c621fdc3bf217e59b475183fe824701442138ce681530144091842706060fec206835301523b5c82d81590a564fba206c051084e0c0c8eb82bd839a0af476b43fb86064d42028c05104b2001a166c6131ae106de00388c9081a2aac5dc8739163d01461668050830306040db409386063cdc81980e880a3024c028884f061a010ca0c83fb134a4f6caa088db0c8e3e94b5d81a3084259242f286cd137a26e465d8ca11d0e46fc9d2442180a2213c1fd88db1aa10fee1fd938c883f24dc20dc6470833001431444178bc217bc57e43fb80a2213c1b9933f07f638ea208d17920a90fee1818f370126014437c86912b92204c84a86b3099e45e41fd80372cb61f3c28c85970b010fee1818ce7075202c209ac043061a2ebc33b8647109e236c7d294192a1a28647308c6f179d024e028884f1b460b3446d8e6d1239014609a8cf51062213c021830d06062d9c44a809304822ef45dc8043254e014426e812516064f44b244135a1a64e32091c427024604d21f0c8b71d110ef637b877b025a0ef2055c8c9116e02aa1ecc00316b10f4e0218bde87a307a48a143cd87f229dc222890504ee0e721e1c3f313e227bc4fd8935182e23e46d8839d073e11342258277014224b2114c74f04510eb606093ce87570b5c45985f1034634847e183c11526202c36987910c86219a1c9cbe310b20e4a1ccc867072733541308e9e8723457456a437f917a45746b091bc86ef1bc410285e725fa46ec87080bb01d64bec983435f87aa22f420b8419110a30bc87742d985060b621a4c3cf05fa0c9c191838103cd0d1637c86f70f0a15dc2ba908719c50ce633683988663062c1e84293883a22f427f818f05250c4e379931d098a1ca2186c33917390be64f5834285e7321c25284ad182a17343dd8a8a857b0af41df40c79f6a103c06389108217099c130810b02de14649028ac885a7104c23342cd88220b32168c8c71c8a55fc20f87e702dd0b36660914d030e3032162c36d05f64bf42378efb03022a1215fcce10685011e07a8611008e562215bcbcd011a2e7a159ce3f13b90aa64178b3883b7076c59c42a18de20aa20edc127105e2d02093d647024e2d1445b8b531679041617c8104824f522c5a188c9167e01bc59b886b024e48e444e82d104b20b32093d48b1686196412481270c1e581424f889e824f522c5a188c9167e01bc09381db00520afa093cb39058a2cc41508b1105e62cfc15b8b2f0566049c0ed8af50bf210d40928b372916293c8038b4312f62cf4338919d25261bc499a84c72886400a162c2f303b61b7c15942b7858a0ace16982a103b60adc3f982b3061a522c5a188b7089e18ca186c2b3024e10844618c1c859b2cbc5a282a11622076c57a8b2d20064dbc75b42b3a9162d0c5a282b70566357c59b82a11622076c57a8259057e4424597900326de3d2a15fc7f30542076c1668632856f0bcc59f42b3856e2cfc464875516860acc59e42b7966e22745a28127056e223457692b8824f0bcc59f830d111a0adc1988b4300de0c4c59b889d168a049c15f8d610aee15ec88d8b3c866322444548b4501fe2cda189c30d056e0bcc59f8b4300de458459b889d16890c3618682d1a9160b42158cd8b05610b161c285f905890c3616982f3167e0a845888b2f05ae076c0248af5166e522c5a1830d0eb603b43078bfb16662d1412c8b2d200645541cb430d85e62cfc1508b1116722cdc59781db15ea2cc431990070bf219c42eb8b3d1b2630b2179c8c900722d0a159c6f1166e22343678893204e2d12150c2a1061a0acc7328b3085670a8473682a105e60b4c6af81db15ea2cdc59985e50626163ca458b432dca2cbc0d186d11372328445b8b45072e0aca179c2a105e62d140298b3c86270b4c150888d19ba1b3a179c2a105e60c363188b3e85e721ac16982a10eba1fcc9a342a185422cdc169d48b00dd0b461668b428543591c0ed8af513822ccc2f286bf1abe232459f8b3b059a2cbc15b81a31cca0a8459842cd919a3e6459e42c5995a591a0edc2c503b63f340fc9646858b2ce46748613231609ec4d542b7965e1b3c03780ff112a2d12158c5270de246dc2dd8d730906458c0b74293a36a35020cfc88d114a13d444d8393033e391c5e8419f833e543c5e8419f9d3e0a3414983c30cda0ac404682b727d22f443e6819f247e12346c342b782ea546c62142b1a4ea459a155c88d2541093eaab8e7c83f7) (ReplayFast.packedGroup 6 0xc037884f01fe010c305802f22e64f6c7328ff3061a00cc2f493c7106209745dc403387f236dc50a8cbb109e3fcc8e494e6805f01bcb20819900ae00cc6ae81250016000c037884f01fe010c1fc8225047a0c34017837305f6037c3d58a8900fe296c0f492891b6e28540868ff32d9a250c8e2402f847a0c34005800301fe01bc0218057033208941fc8033024a213c09392891b6e28540fa802f2d9908f600580330c16089e7ee86510d3253b202bc06f2c8200cc037884f021a002c037860b06aa21243b6884f06ae0d8c09380df2d9900ce305806f109e002c01993db08f20d5c1b181272d9a0bec7798f6b0182491c14b80570b7900ce037884f01fe010c0198a7d27b6002c001952f044b0f1c1fc847910620b5c5dc844b1cce5332019c03303335394037403381fe002c1b981270716000c037884f008606649448831021a00cc5b341998016000c1b9812700de213c07f8043246e4f6c4948478806720c44948b03006625da084c8d519a62a9c742933d00de213c19581090cc23f3426184a329e2213c0058003106204347f9949916cd032e19580cb1f9a4d72065c6e100860cac7e688c9001648dc19580290c865b343f9800b0006101c0658b6516be2c542f7873f03e6093401f8d3112b625743e287c319ca3984112822723562aba065c8c9000e002c00190b92a8102ae19580ff0196066405b8b1901560bc407240ab8656066405b80ab252a5922055c32b033202dc0658b1901565cac45b964881572e4c07f8b8b16c22dd4046832b15fa17bc05581659a5e001a055c8b5012e02aa05bc0ff011a002c7db80e5047a270405b8029009e029c3b281650cde151479e86910dee485a05bc9c1016d06660658b9116fe17e40cc8e37071e2c8a0ccc19913822c8a084c5f90b6e45ac08480288333066407f808d061a159c5b58baf000e191c00382f50016000c78f927f04ce283439b88f904b1099e005800324fe28245068d9911f236fc12cd0b9278d06662fc8e4b0ec62c8a082c00b116e0412065c0cb0ce2066413388c3172207cc2fc8c5f25523f5465480c509461cac19b825912b60bd481042678332032c33881f3042e0cac0058003172217e462f92a9018a128c12c82f52c4a18f4386425983e6085c45f8ca907920f2a0ccc0cb0ce2085c07f832b0016000c9d88cf1047a08e45c58b61012e22d47c88259000d032e10b80ff0656002c00181990196039411e8b8b16c22e4c45a8f91217a09661e088b718a908f62fc80e50eda2fec66b80b7014e568c34840e581fe002c67888bf0f9a039480c88850bf22b5415d82b52cee208c7878d7c819706640f982170016000c046830d01fe0cac21e929511860a1c7db800715fa2dd45028b8b08820d7401f80cb047a1fcc3e692b9110a4a1c1f885572196256c6728c3d044e089413f82db20ca1c2211ecb8b1f5a2e4c7ed841f137506660cc80071722232410b88b70eda3f520ccc19901fe2eba0cccb91033208f4583828716d508f60058003011a0c3474a841f12ad06662fc800b00060b24a1a8b6a81970664065840502420cdc4ac890c842303fc0378895008507ae2748b8e82cf1f5c5bc415b919220c40034159942624dc20c41378cee107c7d9400b84b2002c9c6800682072d848b68af881b32bcc8b68b18817f025c7ab8b8a81570c3420f8647088626ec02840a78bf202a42dc84a10906116a028c6c90d9a163c5f4402790520ef2005c0ab0016009c81980bf026e029c09992970f9e03640288a43244d01460218051024e0964521834910c6236c67440d9801640cc05f813702664a5c02180a70156014409382cd0b7616dc305860f094201ac12c834910c502fe005802702b102e62db85b9093a19ba055c00b004e014481980ab017202fc0968102817f17e4787806700d21bdc24d84850906116ca5585d90baa196c05f92d11ef603842bf86b8817302ac819800b004e02e403680a901b2056609b810386161e04081413785fa3cda06cc0a71e6e1bdc28e95128173009c2fc80ab07ae09841db83bb10520c2ca238c1f09121262055c00b0ee629b2005c2fd0015022e2a9897080f316cc78b85530a8a1e1a005c0270f5a3cdc005834304b2183c30585f90bbe009c3d68f3700160b3405c882b0de201e40458007181a0452005c02701720ee43d6882b0de23cdc03c808b04ce09840b38e9f244e01b4003854f0156002c09b80b1015216e406c85df0c1e04540138c0c826f009c3d68f088157009c3d6807904c202e41dc816700da3cdc02880870d2202ac05840b980f2009c3d68f3704c2029c1d7913c8117099c13081372ada49840b7857721ca2b3c1da8f3680f3009c3d6807905fa3cdc05383be80f3061c03c85530a8a1e2a03cc027030e27b40138a4300d9009e028807907620ecc0c48f37206604e4053812d02b2022c0c3815b0172304c33589fd004d056e03c83b320660ec479b80a700a206240ac808b030e04b409c815b13fa03fc337851924a21e2a0c3c5b70b76183cb3b415b82b2014403c83b307623cdc8198139014e04b40c4808b0752056c3c5925124aa01b20adc529229e15142dd415980f20ec48198f37014e0ea43bf40f38a1a18a205cc8b717c502ae05480f30c26422416640a98bf23e6a03cc2fd1e6e01e41e786910efd01e617e8f3700a240cc53686910162))) (q (q (ReplayFast.packedGroup 6 0x2a6a0a6c30d0236049c00c800b0006346450a8cbb22da286c47c8959006a1bc406f8e650eb64d74750833c80a7046c01a800b01be16fc0178007029a014c2b18224829b046c00580df0b7e00bc46d8e6d089e06a208dc0350de2002c06f85bf05f61eac4ee4035801600d406fc0df09c100d600c8667006a031408d92eb1239046e01a936b024d03b611e80a2806b0c3400c8177005e35dc65d89bd006a39b43188e65111a5a3a01ac91d061a00646bb89a712be002c001812726ba36c45b54019805e002c0018b65033203dc01a8b1d029a07d45d880ed17160dcc093820f12b225dc4948007003222dc120811a803305341b98127005e07d45d8800b00062d9401a8b1d033203dc0768b8b041e25644bb8929000e28544f980430dc23d24605946f274a3e043db86f12422006441f889e81db07d4076888d0ace00bc0b040ed8016000c0a68373024e00bc01a8b1d16ca07d45d8883304ba0f4c0768bad175e3e441e3816484bb05341b98127005e00d458e8b6503ea2ec40cc836301da2eb492592c081db05341b9802f001607d40cc80f7006a012400180ed0876099a0fac02f03e908f6464800706e600e20d3d29f034e01ba0a6c02f029a07d45d8414d805e2eac11e804304ba2e2c005800316ca0fe43708199006a2c741b18a4d0fe60b5c74c826d288215ac75893a5141e243c13f897713c605344d98a8f1c92162c53e8b7884ff0974017823d0dc2010c005800316ca0fe45c5826d10e6025c0038f81175e1fcc9d28671087e1edc0cc80f712b23d74107426d806a00bc74c8b65163a002c001823d00860b5c12e8b8b07f21b840cc836301ee285450d894312b223e4107844b078217fc6e081d9044207a46388a5b0432501a12ec00b000600bc5b2823d00860fe43708199006a2c741b18a4d175609745d687331c2609b45d88fdf05ae44a450a8a17143637e46cc88f914225b244048451029a2a3c2ad8197121d09b601788c900de180c7bf425d805e002c0018035033203dc05186df08760974133c75303d22ebc2fc80a70b461a4212ec035123908f6017823d19a622dca1f8006847b06640178b65006a2c741b180f700162e2c11e90f914fa2ec421d8b79007e09740f48deb1282305c48e820e84bb08f487c802f176206645c5826704ba128c4474267818a033c0938351069e05d405d87e7062509760178b8b033229f45bc85e916ca00d458e836301ee002c2e589a3134e339448b895f23723a9cae6820e847b00bc11e954082f30bec5448179204908f601a88c9116e0c6408d4035805e08f401a4259805e27042fc900a847b2704aa04035805e00d40fac8c92a8100d60178035287e001c45b816196a62eba01ac0350016000c021802f16ca0fe437093a5142a37e47ef8161254e0c720b0c035005e2e2c0cc80f7001627cc1078959142a058402186e1274905860cc80f7001600bc5c5820f12ba2454093803502c2046c0034161817e39945bc411b916e2d4c0824035805e00d40298bae806b00bc5c5819901ee002c0018043006a001c04b811b142a25641078da3220500d60178b8b0086002c0018b6507f21b843ae819901ee00d4124946f061a28544ac820f06fa439c2ef8c59189a03142518bf8806b23240178b8b0086002c0018b6507f21b843ae819901ee1bc40fa830709c610cc10780ad12b228546db843f207e0c343db80350ce21c8c25d81ff2936064c31d8161037907d635586f1119200bc5c580430dc21d740cc80f716ca002c001804b04fa08f41078959142a10fc0fa882a847b1d741be8e0e83eb1bc4464800b0f6e00d40f68f60833300bc580823d14be00bc12c81f5160208f4b1988c916ca002c0018bad0332010c37083f91fbe4e9450a8df90639096611e89c103e909061128bae847b07d40178b01044f288cb8781f8844b358c93241f583ea001a108ca3b0c2600bc005806501823bcc02685ff248e0b820fac02f287d06660178b01116e5cac45b88c90e064aaa0a9d0071771051e1b9806f18cd04963dc90aa821b0b5c005800310664a4c53383f107f20f041e391d707a6370400381910582500a07fc06f009a00bc005800316d22eb45908bc7293a2df42c782d701fe049471a810d160a26f44f183632526068c2f782f714ce0b2c3a483f707f2477c29f88f302a60adc33a8e0c824b25dc086c943124a03fc5be8b21005e2eb45b4806f009a38d41b98b0519020d8c0d185ef007e051a07fcb7d005e01bc5e3949d16422eb45b496250016000c41994db01fe0f4c3b68bb9021a25e46cc88311b1a58ac00387b7160a48bc731410d85ae418cb158b0481ff2c845b4812706ae002c00194db00de2f1c16b802f293a2eb407f90632d462c1207fc00b246d03e691b94c680df2324a7888c900de03e400340cb90622d9c5d58b1f16061cd4936406f80de334c45f802f0196049a037c5bf005e0dcc09380ab019500be00580ff00de213c017888d0422159c99e8aa708c2182c5b48b1516be211c1aa838b06e6049c8018c332a5a256c0148c3d0cc2482425184c2821312b4626402f8016000c03780ff0086182c017933d11aa2a9c421884706aa09041c581272006042402b8959142a3adc33880251062302202bc00b0006049c8768fb51fde5252017c02f00ae01bc4278e65024a592202bc02f0c16002c73282270016) (ReplayFast.packedGroup 6 0x32ec55d80d922da3a5457c40a5805e025c37080ac806f00cc3078e65006a0024017800b000601e401d80371192069c00380430dc2013c79b8f3d06861a4493085b90f42583c0528a1512b2029ca7840a58ec2002c0018f4b1d7219c43db80a52551029e41896a480f300cc73280092b9100de01a80330c1e00ec01b404f8196001a01dce3f1d9a12e41808c74806f00cc3078f3d05f239940178f370d2216e454480370076013c142808d067e053201dc00b248a44f201bc00b024e00d40198e6526ba01243078009003200bc5a98659111a22dc41e830d0086400c2588677261e00ec25193cb04ae28545928b1f1bf22842019c035001200cc464803713823cf43b695c9014e335cad1807e806f002c0198b53116e010c44688c9006a002400c802f016e0bec79b811527962864730803716d22df45c785e111e500de00c8009006601e401a88c916a6223445b80b70016010c1c482fb1e6e04549e58a151976046c50c8e6100961ee40728afb298a2dd45bd85e523ce42d443c805103d2190c10c91d706863cac03f80372076484c41d93d5030d046e5a988b7008623249e3814b17261de42f28aa4822b19c47c194510d224462072c7b92796285450c82c31cc2039205bc00b0006010c0048019005e049c80187d7274a285450b8a19143625646cc8e6111f2207455d87b90e6e02dc3e880e5845e2bf205bc019005e002c00181770d021a0c3ec9359148a2bf47f4816080f3002c001803316a622dc021888d119200d40048019005e5724093935d200602b43eb803b035e08e4092823a8067002401780330dc2159cb3a80e4806702dc03c8035001200cc08a811b01cb5724072411b822a001c00c808d061a191c01780970012002c0018153023633dc0938213140e3ef4055415380322da45908b7d178e054c582411b8bbe0064323810d16c22dd48068b93132a2c62086c0190c8e00bc04b800902362e0457d8b5f162e395402890570219046e00c86471f7a3b745b681a3278d0456003808d005e00241c48123108d00ce003802f016e025c03c800b000600d40048019008604541c4900b1d1e218c9ed96490bbe4f2c7f98127006628641868e610ef233fc47940b780f200246698fd5071201bc3b64079800e00d4004802f111a01e446d80b702360964037411b800e223403c802f11b600d408a80b70126402a08ac007005e025c00480352b9202b6021800b20064d7405640579bfa015a05bc04300160024017835507120dcc0379003012e02b6b56805680f32234003803500120064017800b0006023418688bf00f20e241b980b70426281c85e80971ba217849b189bc80f322fc0048079022a17e40564115801621243b681e503c203442dc85b720be153c3b2940c81a30c5c78440ad811a00d400485df000e00bc08a4079800e023401a8009005e01e42ef85f9022901e645f808d006a0024017800b0236034406181651b820c8405b88291c7e02b40098167155a01e20b3cf77252d0596061808d00164d7c18a83ef1e6e45dc1468cb300fd00d6017800b071600d40328cf30c26030468888b700aa013411f811b86524d7c4e340558182184c1c58cf3005e019400581ab09fa434419292470b7900e60d0840a806b002401a8055007103b6b95827b2a6500e61c5802f0c26402a01ac02f006a089c1084035871600d401c8ed31f9900e6004802f11b64aaa01ac0550013002c06f8039001217e44e088c90dbe4ffc48e80a7233a131c03f4009807220cc00483d3005e22dc0058225006a2e42004c03501da2c645b08019007223245c9802f0016000c43583f900120bec0b28afd02364a4c7c08973194221d461682f482cb002c06f4009801600d401c80ed1632002406f8afc80132d8400c88c9172622d40058003024e0d5c1fc800905ae0bfc435929322b625dc4ba8973061a250c4ac89351942092495f8fb5181615ac37881e90f6e283c391892f127a1d6c1ef8b75038246e20b0c359034622d4b35821f1c7903b601c8e6d116e010c8b985df0eba232401a80190016037c732827d01da19c47c18dff0cb21bc44ee91b71c7d03b6025875d16c200645c988b50016000c3c189b919423d2443a81270f6e0a4201cc035000e4a24076803902ca1cac3ae804d005e058471a816682c305943ae872b007203b4017816111b638640b3c567000e15bca9740cb8086002c001802f0195058607681650eba01340178065000e023418681650eba1cac01c856701da059c0b0856f16d9059e0b2875d0bf21cac01c80070e96211a0b2cf01195658ac01c814d011a0c3466b816116d61bc49478c2c82c34d7400380190c8e049c2b3800b00060f1c002816121722bcc4948a9882c3002c001897712ea256449b8db11fb218a20a6c02f11b63f5201cc0071b4600e2076d70f0eb603b436f823d1c1103b6b8780071cca29f422780ed06e6158a08dceb5049100d60768035011a010c01786e10016037c00c81770b7e000c6ff86f11d6a4ffc41581271d6e38fc50a8a1912b2398440e80530c8619646d788db089e059a029c52712760ac201ac0ed006a00bc0058053111a089437040538236049c01a830d0016037c00c81770b7e000c0298b53116e010c8018d19142a284c50b8a1912b232ec49b8d991cc220740ea916d20622be4516814d0fae17847e5868d13ce)) (q (ReplayFast.packedGroup 6 0xba4093803302b62c0c0f78b1e8067002400c84d51d1638cc9458c7d11ae3a3c1748127070a028c0194061817e2c0202bc39106fd01561bf8006809f001c94a8bc4804700241bc834d0302393a00cc0090032013c0d2860f00aa010c02b80611cca4a2c171933926ce012401180710126475c673807901d651b49548bcf0ef20192049c2fb1cca002499c80490c1e352497e845723ea12f42b8877f18ea3cbc699939b280d01e600487b9070a335c39591d719ce07a4075946d255219c491040718012183c17181a500c253c2032c6b9011215c40c88f2f2721008e00481a500c2183c171800729ce010c0058003024e101c00481a50c1e0b8c94593392d9a001c9b38e65004611e43dc89328047010c0058003024e101c00481a5070a335c395860f05c64a2c99c96cd26ce399459281f3049a256c4ac8c3d142a1c2c08f84a30045018600489871ff223340304057ac924a0400440558c1e50d400440198012006402a928b16f101563078009070a00244238cad11b2550200cc5bf00121afc00c8379009e06943078a7d191632249d5888d0086015c186806500aa0372032c5bf0d7e015c18680090c1e322c1bc807114fa4eac644888d05f6010c00381a52d7605e42f280150432071c0e881cd1b82115c1a680c501de00ac0438c5113ea0bd202bc0090c1e0de4005807114fa322417d884917e200940bc82951e6a08640e384571b81015600381370f7253c2027c0091fe623347d74019801200640808ff3001232fc39581012de6052200cc1270d7e16fc004800b000620cc02a80190c1e015c0a09295119a32b4227835500ca0fc4203804e80cb0c3409385bf1ce5015e3078009034a049ca1a80070d7e002c001804326ce5b34067884d00e5006609380550016000c0bb800910662c5c00c8afb019e0d7402b830d1aee37bc4d383d312be230c61a833707e207cc5be8a5316fd015e004800b000602340a08081000e224c03940558016000c0bb86bf00123b0c1c7807100322bec0678055061a02340a0808126ce101c4d0887280ab0024761838f00e22e0400580031aee32ec50a80550086227468c405580120e3c03891572c422dec4188495000d013e87d83d2806702ac5c7402f803202dc57e40198bc202b2004c019001200bc0fc8054805f00641c5802f00ca33cc30980c117e2013411f80ed0b4e0ca471f907d017100660198009003200bc0058003009e015c1c4807901260bd46ff830d04b2270466b80070ace0b7c3958b6b0c8e54c493f409380f24c8c02b407980ae013c0178079014a23240499268814b01e40198009014e002c02180cb28be28647308a151976013c00c802f05ea2dac6ff830d01b22df457d8b7b16ea42d42f280a481b3105c5c891c911e5032e00c802f012e4bb47c140a780f2013c0198019005e02341868b6b014e001c04b8647083e26ec58381a30d9a179405bc5ef16e9029e01980572cea0bd4004802f009e2dac03c8389003222dc6e788470e56177c94e8791172205dc0528b7d04862f1a052c17726d901e602b804f0066002400c802f111a3a3c6e782f50ace1c3c327872b16d609e445a8b93047245ba037c08d0619015e02780330012006402b800700f201bc052808d016e546405381eb16d1029e01780190012013c02b800700f201bc05b8127014a02341868647012e029c05540b78012013c03c806f00ae001c052808d117e00bc0918cf6814b015c003802f0012013c03c806f012e00cc00580430dc25324a2f407980ae001c0198019005e002c00182f50ace01e402188db016e02942fc8cd319ee0d5409390031a622dac91b81f321722bca052c02f00ae01e446d80090016001c019804f014a0dcc17d813507fa1b1c01240b7806600245e24079809e0024017807901fe08ec0a9407980ae001c00c808d061a191c004804f0ace01e405b8b6d278e2e040d185ef18c2051c5c940b780ae001c00c8647009e002401980b7028e2dac5ba8b19132a2bf205bc057000e00643238567009e16fc0bb810d1f7a02b62f28afa80f3001c00c808d061a191c2b3802f0016000c09380ab0b7e05dc1098fbd140d015e02780330012015c0938079020a16fc05580fe80f3002c02b812726ba00cc124830d009e002446482f5003200bc02186e120062f3c33b8d3116d64c3c056861503e600a44dc8af3162e190c42f4057806609244648009005e002c03c888d116e010c987803304920c3403c88b7111a013c00488c92c4a015a03cc04f001223243b683fc809f00240198bc500f2013c186407980660024017800b011a092402186e11cca4cfc1aa8373024e03e405b404f80660064017804f1cca183c67b8c79111a1cac3b08057116e001c78f8647029e215c50688f91062197a02bc03305ea0dcc30f8009003200bc00580430cee4f2c50a8df90e121c1c0f484a318e2475c81d818d0d724aa40778178809f39940198b230c3e015c464929f009d015e093800900660bd403c80571c021ce4a97407980660024005863d0005015e42788c905ea06dc7004037aaa62d9a01acd5910e500ce03c8009006600d47328037016e00d40198e6526ba00dc004802f001623245a9888d116e010c8018057274902de00c802f0016001c04b80a5011a0c3494f86470ace281c85e80a7814e26b420c40a7824e0064005800312b2) (ReplayFast.packedGroup 6 0x2b7206fc003213503760018f3081b3000c55440cb80060e5205fc003164d02e60018bb2816f000c53040ad80062dba055c00311b902a60018b40814b000c5eb40a380062e0a04bc0030c39024e0018b94811b000c585408180062f2203cc0030ed101c60018bbe80cb000c3b8406380061daa030c00317cd017e37891a880ab000c554804717d5013e03f804e80a72eac01b86d2809f0d0c52b85b8808712f430285d4806707b4390402f8b6e16ec2fb8f7480531434316402580064bfa011c00325462d047858b6e803337ecaf2400b80062f42004c0030fb62dba003ce3b0606001c0588139026605bc211834d06a6083415c84250012443c2eb40098d7217d484f4007860607449e68352800720cc00480330046010c00183d322ae0a3a001c04f024e00240219295000e002c01180df00520094019928b0032000c435840726ce21cc50a8cbb00c200bc0278127006600240219295251621ac9b380250016000c20388731432398450a8cbb000e014c18680190c8e45b46d793c6805f013c09380330012010c94a928b10d64d9c012800b0006101c4398a191cc2001c029830d0046037c014801909aa2e2c5c9802f1029013e02780438046010c73680430016008c06f80290032135402a802f00660bd4029830d004a357402f80071e3e191c10e8bce80bf002494581b08087015401982f500a60c34004888d119a230c003813700850156004928b175d014e004928b00a62ebc046801909aa020401480092516014c5c5800b0046037c58085e9006605040039367004a013c19d8ed480a700cc0048141251602349b3801909aa0204005802301be012c0148385000601549e38b9300be013c029812724c2033c039835d164a1d7468e405f80aa00cc5e7405580aa013c6ff405580aa00642c7800b0046037c01484d5005e00cc0048141251602349b38081004a000c0938f491432398436486431776014e00580230de220ac9ff80531c7d015600c858f001205040038033251602349b384d50102002c01180030e861e4c02a86f1009e20ac9ff81271c7e3abc02985270f6e195c54e405580120504003879300321d0c04684d5010200a401982f51dca2e42027ceb500470024011804f0046539a014c0090bf20b8c003802329ce00242fc838519ae002c06f9173123a017a012c009070a002c338802900aa17e466b92a9286a010c33b830d099a009202ac6710046002494580970476015403140298ce2008c004928b070a20cc5d6806507a6230c1bf8cd300510196435806300124a2c2fc82e32a81018e004928b012e01e47c04029812e001a011c033003213543818023042e1db400c80230e7e1c0c019800925160e146678c91035a335c021888d000e025c03180291fbe2a7a014c01900c6002494581ad000e0e1466b8097199e1c0c42485df1922223402180230e7e00cc0058029142a08c4a3f40298032018c004928b035a001c1c28cd7012e00a4011873f042e1c0c0198cbb20fe1a7c17a95c9024d018e004928b035a001c1c28cd7012e333c42485df192222340218023003200a401f873f0066002c0018b93148a2e2c3dc858f10de0bb450a8a171432262c6cc8e610b0a1e64539402980e200a402180650e0600240a088cd0146018c1864071806600a402193c700124a2c0328b01113a1ee40038071026e0c32032c023042e1c0c019801909aa00243b68cbe804700249458385003213540118065201a352417188492c925b3406081170152013411f92b1053d01c65f896cc80cb008c014804300664f1c004928b00320194186814117e2001c67f8b0080cb1c0c01180290126010c01993c700124a2c00c8063111a23344a685e12a81018e014804300664f1c004928b00323e1c6a48b010bbe22745504029803200cc9e3870300124a2c1c2808d061a230c143943500e2334c580900d000e025c45486471f79008e07b870300124a2c1c2801909aa019401488c3199e02ac66981271632134c17d841d0466258c011402980ca03dc381803300120e1400c84d50086028cb248cd70eda0024381806501ee010c051964900664a2c9b380070126006426a95410052018c1868647014900a607b87030066006426a80290c860296561952e814700cc004928b070a00640058003252a23340d68183014a334c39582c7024e2e4c5c584070b1e2274451409380124a2c1c28093028223346698f80812719c4004928b070a002c003809719ae00944d2406581ee002494583850032002c00185bf0bd212b4049804300ca0fc4203812705f6475c1a681e9018a172c65d8a15014a001c04b803300124a2c9b38043003225345d880a3014f1cc492640a580124a2c0a281ac814700cc95e8006812700642f48009251616fc3818071000e025c6b4899f011a0c3449b841b00124a2c381954100e3002424a8cce80cb00642f485bf006600249458071176201949e8894d061a025c03cc141000d0196435803300124a2c032407190d600cc004928b00323344032c88d22624d9a019c009070a028c46494f1001238cc46496490066002470b85df18fa1cac94588c9000e38cc04b83850146006426a8e8b11ae3a3c032812702f208640f4924c80cb00640048e332516232426a8e8b11ae3a3c005832b0c4100ce00483850146006426a8e8b11ae3a3c63e8e332516)))) (q (q (q (ReplayFast.packedGroup 6 0x137477980c101aa16f4544809b1fca417c2a880e701fd015617d8c5907e20fe41ec83db1a0e0c8c190815709ee011e007800a804716fc05683550422008c06180c1011a0d8c05f804700aa08ec005800f03a23f9202ac0c304220f6cabd81f510ca09940368547093a4c5410f40478182084404b810d20be08ec112957b0e320262011c2110b7e000c17d8355064601ac2db85bb07b63f9482f8551044a087c430818b0db643bc14a92bb0015000e1aa8023018208c49958047199a09a402a821b1d3e16ec82f811f04ce02b4054809307b2000c1f9805907a609e462c9345044901661338003004608c499580470146024c66680b9015a047c060821b1d3e16ec248805504fa4c842e48059024e268c65d8d99131a26f46bf82810101047e155811e8007008c11880c104363a7c2dd82851fca127471f80c506aa0c940f080b102320f049958ccd00aa09f41348047015202e404980a307b2000c196827907a601bc9908059024e0e7c13f8968850b031401182312656011c060821b1d3e16ec82f8ccd00aa09f41aa826921a221944338e3f111a1544241827904ce01b41e980710152024c0519321065e3acc053911b0101086e1f5821a8503028c2c7806f22021b4432184470b761e44005905f1be509fe2c78c851cc244043688643032a16ec087849109cd099e133800884fb051c3ec835b1abd09e64358355004609a41188ccd2656030400482670152051c6758a13126a0f64136821b1d3e219443380ab0f3a002a136c3c11fca3aec33581190b76127471f832503c202c2134c3db200907ae995804701821f2c5a986f1145209ec0f5426786b60aa2118c23117de02b212cc211199a5624055810d253a15444cd420987ca0964433419d8f7632620bdc17b238504be0ce8a7a811f16dc2dd86db0a86087a045d3c5198e08440c4808b19620f541f4887310e23494338821f043a150c0e890cd0b764fd40478b9081174f1404588728257126c2ce408b998e084443386710cfa087c10e812b025e2e44108821d043e06249e28eb320be30a42d985bb0bf6022c72e90cd011e547a097c211001e055c0f5412b8422219c10e821f278a099c00787a503de07543ba812b02ae04bc38c816f0b7600bc27584fb274a08243934267a78a547c7028b90831308449e2886b015631a443088650536087c10e8c4721fd022e10883f1278a21ac04588730ce2087c10e8189273207ae82f85ba8117084407582d308262b3422e81eb012e022c20841eb842207b410f81eb082100d632182110cee00d47ed42659c7e4a4403f426390521be437b8cfc84bb089410f818b1be9096601080bf06ba4ffc04687ed053d054e2c782d9225901de341868110da2024141907100ee054a12bc1d1043d04c60988224849b1bcc71541f583ea0262124c6d10c460e7a119c62920821b320aec15d0465090e20383d8823b028c05c80b7012603b42528fcb0239090667188271e2508fe0428f13005907b60fc81ed02dd08f60c5813e811f1774263808e8477087ca32822484733f9c73b94f3043908de2a193a284070f6c17e807c82430e741d283c50242283a044c42d25b2021404482fb00de1f94132882b0dee03a41018353057239743c5822f00d2151409f8867063602c20bacad505f601bc73f8f37206a1a4407480b1123617740c48175084e21f42ba813f00ce38a20bed395001505760ba87e702fa05720ebc26f03ad08ce0be90a9111647f470d816e840f191411b41138bda22cc3a6883913f23984006819b0226190c2c7933100de3f2c4fd88f913de321c4fb8d9910d64cdc254820714fe1f2415787f48037163c2f688b11bae200440482cf003612ac119867909b223fc11c8039034614f4abb42398da614fc11bc64914f5006e2c788b110120b3c1418dd70bda139426f853d20b2003436986790cea192400d42338b1e1b447e580388463270c0548357017d073645a81cc82a72ea416e40af8c0202ba04ac0d902a500ee2fb803a80d701ac1a04047812a011a009c61f002504f630f813c8287187c0a1422f8c3e14a209fc61f027d089e30f86b2844b18fc186421f8c720c3210ec63b0619084ea4d830c825f04bc186412b82560c32098c1310619084632c830c841f146c186420d8cba0c320fcc6a9061907d632a830c83df149418641ed8d4a0c320f5c51706190756293830c83a3147c18641cd86ae2a5a0e3c7f3104907064148236836f178414c41b19da202920b1c163096d054e0a992c4835f047c32f403b835600ea0d6c8b3156106a6aa580a8834f05d492941a58c12141a0cfc0bb06f5044e3a683a2812b185c089402d8a5a0252000c0010059066603586e880871abc021413b8ebe04ea0c8c6f3260d061e1818424830745a489141819052437a0bcc8bb236105de1c0908c821709a4085416382c601c202cc0590149059633590a082c30c2419c415b91761bba0a9d2e50125053e78e8070829b038c98d414b818600ba001c003033d05260018696828f000c56541458006157a0a0c0030e4904e6001926e826f000c22a413580063cfa099c00325ed049e0018a90824b000c531412380063cea08fc00309e9046e0018262822f000cadf411580065412086c0031861041600182808203000c9bf40ff80064e0a07cc0031c4103b60018bea81d7000c9ad40e58006) (ReplayFast.packedGroup 6 0x7840654033811a002c5a98029117604541e986630152028c01980c3001e0f6c7f2807d0126037c0678c590107074411d407d8bea3cf415f4033814622ec1e986631a6a024c06f80cf18b241bc2dd86db20be087a014c029014a002c5a98071015202b405b8003017202ac03780830182027c3218e9f0cd6217442c827b04ea02fc0a482d7006606ac308807d185a16e40ec828b0102126c33d81f30f6e1ef43dd82210f1633944a1822f12f2278c2bb92db07e20732019c0bf00de0294051806501ca024c1398f9701021edc37880331be5039699385fb20be128424194a31ef5027e06080b9014a2d4c8288093013e3f941f5885b00da028c2dd818101c903fe6f987dd0065039603785bb185a12440409189208635fa04fd58910ce1e4400780670182414404981470172029405480b70146049c076858f013e039471f85bb08f6124482f8483223602046cf84ad249a1eec4c8922a81cb03041d6807d03ce0054495409f81460304828809305fa01ac1d68081039202fa041c02900162d4c055806f0172029405480ad0006023404f86431d3e217442c91470126020c01d882b01ce098c0f280ca810702a4037808d014a451c04980e507b20fcc0d180a30096217c4e288f92526114405f82c703ca0a7412d8ad501ce38fc07e93351bb6131c04140fd80f2567412540e79e6e1a4419340e585fa04a443f826114da4a5c0b783450f15027e014800b16a602ac05480ad000602641ec809f01ca17dc79e82f881cb023404980d9028e58ea06dc14b00763cda04fc06f07b202a41f980b9011a068c05280a301ba163c04f83c1089a3f144ba897b126a3984124409f8152003c43380c30f2216ec24891951eea417c241911b0b6e020404b882b013e19c42ee80d3997236546c9409f814a02e4051858f01ba049c368809f137a25644c588eb066502661ed82fd0132003c3d184110186032c80b81e1004e20aa014c00b16a602a405680030d7a4c843ce80b907a6045406d80c101a6190c1088e9f0cda217413d91d50cee09d405f8a15142628644ac8cbb126a24dc730927100520f6408b86f10f9648fc3c3825305160e9407c80e50eae0952072d05f264e0472014c2fd04c206649a781190052498a069c0c1017202a404c93a310ce41441ec806d0782024c0a3839700e628545098a191436034c4ac8cbb126a398447c83331d760e74226844b0386068413b811d02d9036e990811507a6002c35e80b90f3a02a40568003011a036c321821123aa19dc0ac40e38f3a097c5a9885d1d3e0bf4aba80f909ee04e206dc0a901324e8c43383d9078238f44ba8973126a32841cf91d50232074411240d785fa2b6489a406ba65a030499082fd04060eb40358c2700ca3ec40f3409f81720294051812701ba163c7718dbe80b30d348ff95e7031e222a011c7cf24c5000e011800300b2011a02ac66b012e055415f4031812e16da001c0310cd6015400182fb06aa3bcc06080d5013e07842dd849d01b602c40af810f045a067a04fc02300120d944178b1e80db127c2da4055999a008c02a805986ce1f6a02ac023008f20bc58140318046000c17d83551fca03541918321018601b40f2824e8047008c4468b530015008e00182fb06aa015406280471de6035414b8023184e0d3a011c0470182000c06a8ef3052e3a7c828809307da3f9401880f700aa031417d832b042e56240f0836b0b76258424e891f013e02c406b816b027e008a023c0ad00060bec1aa808d06c602fc0ab80471fca01b40618322808f0d5400180ad011a0d8c05f81571d3e0bec072832301c616ec2db83db0aa20f64023806f2506016404b40e5800602b40468363017e0d5402a80c505f60d3c0fe80fe808f02b41b180bf07a60fe40728093008e039a072c3d30146000c0568055018a0d8c05f92eb010203f4084802280ab02b4001805501ca02fc1b1808d1de6030406a8611052e3f9474f913a82b7219462383db047503961aa800300aa055c74f82fb01c6030c036816505f6055c74f80e32b12055407f40e38646521c2dd405580060bec05180552642049c05280e3017e055c74f882b01ca030499584dd0e2616ec04980b901da020424894a481cb000c02a80e3017e4c8403780ad05f60d5402580e502ba016403c962f01fd039600180e3017e4c8409380a3012604940ad81e914d603920adc3550006055402582fb1056055c74f9321069e0d2c966818d25ba47fc03c87110686056c04b415583fa0862071c0ad00060bec10b8363011a3bcc06a829726f2079a02ac0ad00060bec1aa80550126011c41580e7017e2a04826836301c60232073c21100060bec1aa932b009607d41ed8fe501ce16ec0aa905f093a03a410f834f040207b2073c2fb063e08ec073820f00fd07d600182fb10560d54191826510ca219c06184871a7e16cc2fa80aa808f000c05682fb06aa016406180c1011a012c1b180bf02ae3a7c02383db18563c9c190800f04ca42ec11f813c82af0facaf54047815a000c02c80c3008e02b40018059018202341b180bf05f60d5418f80e701ff01fc79b800a81cf07f403d834f048e063415a843680b30bec1aa93e306460a5c1ed8fe507da3a7c82885b70b76023424e8363017e05546c180e924d604fc058405587a601c4056800305f60d542df802300aa177c07681250cc6)) (q (ReplayFast.packedGroup 6 0x6c17d80891e6e025c027401b80a2000c018866301ba001400b9321024e20e44fc8d43003a39844f78c1713ee30f44c68ce51b3219b40de804b02fa3a7c3d2825f16a60844321810700ce20a471f8013018e034c06b807901c202140b586b1042a03cc39d80cb2bf60ca40ec828b19021e243db953f0a063b242c780531936243c00d8e01129e054a079c9ef182e21ac16382890f121edc43e8167018a076c19a8f9501e62d7c6d88b4881e727dc6cc80f316da44b473d40f393f239844f78c171b62217c5ab40e19052364c94b931104b648fa06bce3f10521f74263923f04b60702069c1c5197a07a40628167247e064450f828b01fa33ba063c09701e216e40b38bfc80a300140018031002e4c84093866301ba20e44fc8e6113de305c4fb8c3d1b32012c0be8e9f0f4a097c32185ad00fe1bdc66480d700a220ac068919d0622128c24484c70f0e01e43db963f036254fc677858f1b1a15b4029401780623a7c0be8b530cd619b41088663000a000c05580170182035410d81cf009a00b406393270bf6128408680e121b9031e80180ed1072021e4f78ca102120402016c2fd1de209840cc802d13fa04f41178022802f05f45a980310cc602ac74f87a504be19b41088017018e034c17d832713ba3cdc14580e9016203cc02fc23d027e1774043805e81e70bec0168187068a008a069c03102fa005c06386630cda03745a980ab1d3e084432180050006041c03390031c7e0434042816b017a034c01489ef13f227ec6508c171a86398447c8cc7003a2e1c5b98bc3161e2d145e68b5d0e8e377c17b81fb0cea07dc50740d39c7e1f2c26381c0818f3a7c3d2825f0cd6198c04b85b9009e465c82f8143288e58649dc401782fa00c474f87a504be01fc37b8cc9006205f40798e9f0f4a097c03f847b0b5a198c06e8b530156084432180050006038c00b9003005227bc4fc8ca1182e350c730801d018e034c66391a30d99031e8018bb716022cdc5a781c5175a15ac06340f39d3e19b45a9866301561e9412f807f021a021c37b85b101ba1fcc1088643000a000c07c803f02860bec616802909a227c4247893701e5050e3318211044e3a7c3368b53015604340de80e301e210cc0098192821b1bdc3e78ef5247e148c12d816e81f303745db8b7916ca2e2c5808bab0e8e4964342868f13de321c8e487c680a3001400180312642049c33180dd107227e473089ef182e012c108864301ae045c55f80510ce60c3c3ec40d7a64219b474f821105fa058443f84f700fe035c07c8079042a092c1448ce31cba10ac09e4045808a2eba033c32703c6019a083c66b1d3e05840344017809643c48ce84c71c7e01fc0f180f90eb2005a069c67726e1027e0938101107227bc650920329d1019e033832680d72edc01b8b6480d30bf480b806783ca04e201fc6730cee2e62018c0b700ce01a401f80310dee3322034c067234a4cb408680b710ce1e7409380050006019c8d2932d01da20e44f78c8700de01a405e882f16f62e348c48bb880d3219c7ba848320be01ac88d4031a34a01bc00780c3007e026401885bb0dee120c41580d3258e02140dd814302d1019e05b88670f3a003c061806916a602ac03382fb064e0c8c1b781070fd9019e05b886716a61e740558ccd001e030c69a806700d20014001809f0b6e16ec91486e30db6465482f8169043e29b40938125107227bc6508143010a09acb3b87b7105e52a20a5c82f2ce1048e4f78ca1175e513c04540ad96aa048c50a8d270159048e81f8b6a823b20e44f78ca117aa2e44a278db6822f20745ab411593de32845ea8109998e36dc5c540b7a72a0012056c839105e2c0c2f98b7a806f03745d78033a006331c33b8a1514262864091892512b224dc730801d105e10645818b7b167200dc5a88645201e3a4c207844d08a20f141518a0e805318dc41c4005800602b401482fb00162d4c00283c107b63f9442e885b0066127c053cf370d2216ea036c3f928d23492020c0c100d900ce03880b7014600cc0379321284a029409380b90b1e0224049814701da3ad40408273095a462405381b70c92274c4d18cbb055a068c0cd87bb1b3226f4182804081130bec616808880672d4c1e980330d7a0174a618093014a028c0468eb501024f440e8823b011d017617d82451a6900ce1ec83d307f202e4019809301463ad46688080806702e41e982fb265a3cdc34885bb011a417c71e81452ae100160058033000a198c3048665001d001601480d5011a002c5a982fb015a02e40d1805d00de04243218859185a02240a38004811302240ba410985f6219c00787a501860c9c191836f1e7a079a02ec02901aa023405680b9034600cc0058b5307a602ac3ce886704be190c108866d0cee001c002c0d9000a08ca003c2fb0bee3cdc34893f101d212f400380b1047a175a019c02900160bec0568003006601743318867001e1e943d180c3064e0c8c1b781e7020f0054914405d814a028c06a808d05f602b405c8f37007e190c74f95eb185a02fc4ca8080807f219c0078f7500b900ce05180d5011a1af4990879d017203741e988670346190c1088e9f0cee57ac36680bf137a26e401f89251942041c662887301660f641f88a42805300a4666800b0052198c019860905f2027c06fc3eb07da069204fc0151c7e003c06183270646) (ReplayFast.packedGroup 6 0x5c0188037003e2dcc6db8b60803f112c00f844c806f20e44f78ca10ad60402018cafd1b6e2c3a00fc197025d005e5ed8db7172500567f2866b07b6005c00a823b041e01fc9ff95208027001c7f283db000a004c037801f0062059401b80bc8063001c7f28031003e004c99083db078200140018043024e14bc0ed803d0012037441c89f91a8600744fd88f913de305c4fb8c3d131a112c2268fc7059e0b5405e81a30336068401c905915f628ac0ce84e506662c1425183d0807b2ec45c08b6d035a2c22018c01f00264c840038fe507b60014001803102ca00f2021c82f12f900f60378baf006f20bc5c6867302c500c61e094d9006100ce9dd8b5680632dac06e8127107200b64fd88f9016a113200fc0132642001c7f2866b07da0f6c002800311764a0c5a9854d01be2d5485b81db024e177c2fa883913de305ca6b95f48027001c7f28005003e00f400f800707b6001400180130202037400480330179004e00f80dd00262d4c05580071fca1e8c1ed90030cd60fb41e080050006074411d825d043e08942dd85b70ce2062c08c8549012e1f3c01191c703da3bd4129813925861bc4395802913e227ec49a88f90736013c00483a1147e113200fc00707da0fac0d280070026005435e8fe50cd614bc1f683db000a000c093807d2006049441c89f113de27e449a8ca1182e350c08b801d003e36dc517802d0de22e3a00fcb73161e007c5a2402d90e215ac6db87b70f822d845a58c2504a6048200acfe50cd60f6c0e8823b002d004e0038fe5000a004c01e8013000e0f6c80183c1000a000c00a806b005a010c01b8008805b037441c804713de32846638b87035a2dca00ac003000a001c1ed8fe50cd6004c0189003005a1e9c219852f07da0fac1e0804927fe09c400a85bb046e025424e825d043e084c09c81ed0faa0b9c61040498c6e037401489f91a8600744fd88f913de32844f8893520062ebc024804f970e2dcc0d68b0e80932dac5aa844b089a06841e64043970e1d1c5e1401b803616da016c02d007b0594018402d82020374093809f1072328c0c44013800e037c5208012803f2d746d98b988027001c1ed90031fca19ac1e080050006049c009801f0bea16cc2a48bd5015a547c3388a1b0dce23e40ca93ea803f049c09295248027001c0098d35002b0c5456c4013800e3f94335812707b6400c1e080050006049441c89ef13f6305c47c8013002e006c11d815b063e0c5487880150db6083c0d4821d00fe0ccc9cc81e9010a075a00bc66b0b76023c7c540159fca19ac1ed831f003608ec0ad86db041e087403f9399002a02141374013824a049c08e4007800a000c00b80b716a6001c06080d50c2206ac19383ad03b2026c00f806f2642469400986431d3e19b4335885903c616e4616849b005a010c6a5822f294500b60a4806f071a20e44f889ef126e305c643802d19de525404e80c501620464676402d82920e3441c89f719ca04a467181b9268a0444417803d177a2c7c7a78228803f001c00b81ab075a02dc06083270136184406a8b53000a000c06980130cc6084474f866d0cd6216405581e30b7200b424d84490e7a007c27680b1047a04fc2ed817f0965007e1c6883913de328460b81091ea1004e00b9589000f02dc5a98017003e198c74f866b10b2004c17d95eb185a01240039321011220ac03180e705160144027811b0b561422027d1a70aea013a028c5a50a82013e3f1878a800f000c002801f0cc602dc00982fb185a3a7caf5805313f239844f78ca113e224dc5a9885904be19b41088643002e001c02780510d0a031c31487b70a1a1e2c14580e6802702dc00f8b5310b2097c331866d037a19ac74f82110c86005c0028003013201a403388291c7e00ec23d801302860364078932102ce076c91f878704a60a2c12d852309120ca40b780cb02d6366c030883913e227bc4fc8935182e321c6a18e61157e045c55d801d02063b240598e9307e636c448880a1074902ce57b916d1695026605b801f16a6216412f86630cda19ac00b8005000602cc2d6807f0dee0264990857301b6038401d882a81c3018406c88de81b71bdc3ee84bb1a3648fc394875f0395026605b801f16a608443318643000a02ac0719003105e2eac5e18079198d007e05b80050006219c00787910f3a030c07091a501320bec19383231e6e0dbc01781490136036441c8d2313e227dc4fc89fb1392366473088f9003e20bc5818b6717562ef458f83ab16a1026607091a5016e003c06188670f3a005c00280030132036c09a85bb03b6126c71f8c2d00c220bc41c8b03171a25f48e589ee81c302dc00780c310ce1e745a980170156182483740d7ade21572069c3f11cba400a063cc4510de19dc5c54095844a3f9c10e4079942624dc41784190cee2eaa029c73d276a20e2028cbb716e62f0c5878b2b007e395a027cb8b007e0252018c82f02022c0c2888b8c802b005471f90f10d4d006e11d82390b65005e00280030062190c33182111d3e19ac0be87a5002e4c84093801b0182035410d80e500ca03b441c89ef13f2305c730804f10520bf402880ff2a7e57ec880949480a3071467781e90fba1c8a027c0311d3e006c00b817d185a00140019321024e198c3d2866b01ca03b441c89f7187a030410d80d50295006e00b817d00623a7c3d2825f0cc6))) (q (q (ReplayFast.packedGroup 6 0x3c0618f3d0566126c2dd401d80060f941c082630036003408280c702121edc436947f0ebe00840ef87870cda19ac2a08177118216b468d401b8006059401d805a800b0034082800307aa0e041f18ea50b86105417e8d3d1d3e0014120823f00fe3dcc0ef813d00c24fd410f882f0ce22ce458183610469005e00183d507321eb41c9800f004e005c7b183b9021604ac0964017861612ec6cd401580060054008804b024e003408283e507020f8c0ef864304223a7c336866b05d652340f2817704a216b438d919d002e27bc4fc8ca11cc2031c08483f110da57448748ed4802b049c00681051da2005400bc82f280220e200ac127042e00340828003087a27dc4f78d9919420054a2c8baf01163f0403b401593ee366400181051d4a3a7c07581df0f224fd40e34013912e13bca2c400d80060f9c9ca40098ce2083412b4007a2861f740ff80650e410016b1480ea8007000c4468b53000a4c840058b6b11622f3a002c003023e29040994003800600140038fe507d60fb433580130182010499680092642333400682fb1de60dc400a80c5068e049c076883913de321c037809d017900561a6834f085e309c0dc822d021d00360028003000e3f943358013008200249908127265a3334076883913f239844f78c87182e27dc6cc89f1126e01bc07b852f07b6005451e8b4716c22d7c5b68b650fb22cbc99b858f206200340b884a9121203347768282802b001400180071fca19ac009804100124c84093932d199a03b441c89f7187a27bc1ed801713e600cc00a8b3307e62d2a00acc8700de19cc00a83f3146a2cc48c48112802f00140038fe50cd6004c99683470006001c1e080051fca19ac009804100124c84093932d199a03b441c89fb11f21134225939513de321c60b806f0a5e02f40d0819b266e005c16782d5105e5ad42548b7a802f128cb8d83d126d10056037867314722d5c5968b4905e6044a004c009000e3f94335800500264cb402080c107d60f6c1e08003002a03b400b82fb06e2007c4f789fb1942321c47c801d16a602ac00d802907e2008c01f834d018a0274016402981da04242268b8717322edc0ca91891aee2f340628c1111e100760018005000e3f94335801300824cb400a80ed002e007c4f78c8719420dc417d83db003a04541f88023007e00a4016cb99207e2d2a014cfa11aed008e5db83f9169d007e17d80290e2620aa00ec013002e0dc47798015000e3f94335932d008203041f683db04b216ec3d38237012a087c0af90cd052a3a6c0878351045a013200bc0071fca19ac0098041000a4cb400a80ed07d60f6c0019003002e2d4c055801b010e00a441c81eb039d006e3d1866b03a2087c112829503161f3c95d4017800e0f6c8018fe50cd6004c0208005265a005407680c10006005c5ea8109142a284c65d8d27126a20e40e7882f070e2eac5c68b3916a235dc062826c802f001c7f2866b00260104002932d002a03b4060852f07da0f6c1e0800304b2006c2dd87a7046e025424e854904ba087c0c58671276643bc00b802910721cac0e788211cbe08ac471401793de32845d78f4b14d22d141e18b5c802b3334009c0071fca0014009801500de005c0b280232729005e004800700260bec7f2866b003e127c05380070026005400b80b5000600140038fe5002a01bc9908013002e007c01880d9107200b45d789f91a8600741f889fb11f239844f78c8709aa0bec29783c108a600dc8d9882b06de04ec03d80590df500de152817b0ce607c474e86d1040e0242018c14902760182016c00707823f9433580150026005c00f849f05f6000c053802c803f001c0098015002e03649908fe5078200140018127107227ec47c801f105e06ba00fc36f00a9005e17d8fe50cd60fb445d92830aa2153405790b70dba1bac35086a3034e47fc07794070b7500560048015000e3f9400b816507b60f040028003105e04045818bab171a01b45a84017800e004c00f80170046000c00a80dd000a00dc4f78ca107b60112011c2fb07da0f6c81a8f370d2220ac074805f0161005e009801f002e0bec0038fe507d60f6c0118b6b000e0f6c7f283eb00260bec00b801f0046000c002801501ba00dc2df852f078237a4018402390561e9c33581d10df23cdc10f80e903f207b401193fd28f100de17d882b005220e49ff86f3039e03a4974403193e227bc4fc89fb126a32846a188f9003a112c226803126062c3a018c87310e215ac0b982a701f6068c0d083cd15ed007e00a80dd0026001c7f2866b0a5e0f6c1e080050006025c15f81bf003600e44f78ca1190e007c5af8b7315f22d945a38b610fb20424204809d1a021294000401f93de321c65089f1126e037401b8031007a031c1fc801f0ad23ba45a5403d96ba2e1c5cc8bb707ea19cc99b809d094a12a40004039805220e4105872b1f6100de4f789fb194223e401881092606113200dc66b0036020c2db4017802a037400383db000a000c0808127015620e45a98122802b001c1f683eb034a290400383db000a005ca35801480632bf457b919f161d007e201840107f2283c5a5894b1d0e032403a4017800e3f94335812700260fb41ed8005000617d402e85b31ebe15240da8bd50dce19c40564015800e3f94093852f078200140018125107227bc4fc89fb1942350c47c801d002a) (ReplayFast.packedGroup 5 0x24a000c00307ca02e400380bf0b7e19f44378a15197637e4a7a9061095e55cc9c4802d01b202340008e86800f001c66c8002800f00140078003002a001c1e988bd004e10740bc80310031001e002800b000a029400380810f720054030800f000600447cc83e7111a051c0068013004202ec4378a151bf21c240f4801b0f46016a00dc013004202ec10880031f321194433400d801e001400183e7028e3e644468007014a020400a837501263f4c509893708320f9417d8f730019005600280150015005e0028141000500560028003002a24fc1e94015800a001c0088081014a000c3dc80f5001e000c1f38f99111a02a404980d9011a033c0158211003d00460088002800f00140058eb5000a002c00a8005015200cc001800707a6041407a80b9001e024c00180d9011a033c00b82110026082403983d8802f003c049802b18b21edc1f88407002e0f6200ac005001600540198007020a00141e980a3015202e40468005014a000c0ef83e3048600d2007c00f000623441f28d29131d003e002800b0006003c014801b0021003e995800306ee003a019c00311a64432002c00302a20012018d57f192e34ec0d99638804f000c73488bd083a22142bf80270062579c3f590ef029a0b9492f967b289900c600188bd06ea107473488850afe39fc80e92971eb643f40c28183069a468423981d30f1a1514658402780060dd47348057040a0a4a003c00306fe015c8ae82d1117a1f7415086f106be47b43af816f0af6001c6b94005800a0402011c36d05f6008c013400f80060f941c08c9f1e7a077c41582b30cd619b426381770b5a454a006c643001d00167689395000a000c26b83e5001a0414018882f029e2c0c0198149163e009c014836917724d6441c87b9230100ce002800327860f94af580c31d3e003a011c02325fa387a018c00307ca0354002402d80060f940618211001d00a600184d7278600440b2939b01a1009e1b682fb00464bf416294fb25a9008e378809b0d26035c3f640218422126c0ea823b0b7500164178bbb000a000c00ec22300060e0c1f2938901820a7c1318011002a38fc792809b00ca48643d2878d25be420200ac0031f32004413d81de800b4e547688015000a3dbc0a4800d020a20bc5d58b39029e2d4441c840713de28bc6508bb91e92331c9ac86f1105638fc96f81d5098e019412684fb22a500569ca83e30005004e108800307aa219c007813103aa07bc3be830b05a63d8a002c00d276a4e540028211003e0052002c005002a003400d801d179e004c4178a1526b22ce45818b8d19763c4200ec00d003a007c3218078803f000c1f2838104c6)) (q (ReplayFast.packedGroup 2 0x1e005800302fa336400283d3020a0f8c1ec800101523d2450a8959000e04dc20380bf06ba30d47da8093018a31dc616806525bd002e0018cd9002d000600082fb00060db400183e511a24e247b982ee8003005c002800b000a0f4c17d80070006135c9e183e5020a01c40a480a5004602043dc80010052) (ReplayFast.packedGroup 1 0x12800303ba000c000800b02fa336400280b907a600340468007028e19dc0048145005a08449d181d5005d00360018cd90039)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223197 : (runProg 6 (evenMask 217) (s2223197,get4 s2223197 0) p2223197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  intro h53 h58 h90 h105 h106 h114 h123 h125
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2880,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z929,Z3873,Z929,Z929⟩,Z1543,Z2256⟩,⟨⟨(R u71 Z309 71),Z3257,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1071 6),Z3952,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1653 1),Z2390⟩,⟨⟨Z550,Z3359,Z550,Z550⟩,⟨(R u121 (R u90 Z1252 90) 121),Z4024,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,Z1846,(R Z2564 u49 49)⟩,⟨⟨(R u71 Z717 71),Z3632,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u90 Z1412 90),Z4109,(R u90 Z1412 90),(R u90 Z1412 90)⟩,Z2005,Z2739⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2908,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z973,Z3897,Z973,Z973⟩,Z1570,Z2278⟩,⟨⟨(R u1 Z379 1),Z3274,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1113 7),(R Z3970 u53 53),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1742 u114 114),Z2416⟩,⟨⟨Z596,Z3427,Z596,Z596⟩,⟨(R (R u90 Z1317 90) u122 122),Z4042,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,Z1889,(R Z2641 u123 123)⟩,⟨⟨Z755,Z3719,Z755,Z755⟩,⟨(R Z1452 u61 61),(R Z4135 u53 53),(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2059,Z2783⟩⟩,⟨⟨⟨Z162,Z3098,Z162,Z162⟩,⟨Z994,Z3915,Z994,Z994⟩,Z1595,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z3296,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,⟨(R u71 Z1155 71),Z3988,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1780,Z2438⟩,⟨⟨(R Z631 u69 69),Z3508,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1353,Z4074,Z1353,Z1353⟩,(R u70 Z1935 70),Z2658⟩,⟨⟨(R u1 Z798 1),Z3762,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1481,(R Z4151 u114 114),Z1481,Z1481⟩,Z2177,Z2815⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3205 u122 122) u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1039,Z3933,Z1039,Z1039⟩,Z1623,(R u106 Z2366 106)⟩,⟨⟨Z507,Z3317,Z507,Z507⟩,⟨Z1191,(R Z4006 u53 53),Z1191,Z1191⟩,Z1821,Z2477⟩,⟨⟨(R u70 Z674 70),Z3581,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1385,Z4092,Z1385,Z1385⟩,(R u7 Z1971 7),Z2690⟩,⟨⟨(R u90 Z873 90),Z3826,(R u90 Z873 90),(R u90 Z873 90)⟩,⟨(R u90 Z1518 90),Z4167,(R u90 Z1518 90),(R u90 Z1518 90)⟩,Z2228,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z937,Z3877,Z937,Z937⟩,Z1549,(R u106 Z2260 106)⟩,⟨⟨(R u71 Z313 71),(R Z3262 u123 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1086 70),Z3956,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1679 65),Z2396⟩,⟨⟨Z556,Z3376,Z556,Z556⟩,⟨(R u121 Z1260 121),Z4028,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1850,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u71 Z726 71),Z3652,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u90 Z1416 90),Z4123,(R u90 Z1416 90),(R u90 Z1416 90)⟩,Z2022,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z2943 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z977,Z3901,Z977,Z977⟩,Z1575,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨(R u65 Z402 65),Z3278,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1122 7),Z3974,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1751,Z2421⟩,⟨⟨Z609,Z3437,Z609,Z609⟩,⟨(R (R u90 Z1321 90) u122 122),Z4046,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R Z1900 u69 69),(R Z2646 u123 123)⟩,⟨⟨Z771,Z3733,Z771,Z771⟩,⟨Z1457,Z4139,Z1457,Z1457⟩,Z2063,Z2794⟩⟩,⟨⟨⟨Z188,(R (R Z3102 u122 122) u123 123),Z188,Z188⟩,⟨Z999,Z3921,Z999,Z999⟩,Z1608,Z2333⟩,⟨⟨Z478,Z3301,Z478,Z478⟩,⟨Z1167,Z3992,Z1167,Z1167⟩,Z1789,Z2456⟩,⟨⟨(R u6 Z641 6),Z3515,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1365,Z4078,Z1365,Z1365⟩,(R u70 Z1944 70),Z2662⟩,⟨⟨(R u65 Z824 65),Z3776,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1496,Z4155,Z1496,Z1496⟩,(R (R Z2193 u41 41) u59 59),(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3210 u122 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1048,Z3937,Z1048,Z1048⟩,Z1629,Z2371⟩,⟨⟨Z516,Z3321,Z516,Z516⟩,⟨Z1198,Z4010,Z1198,Z1198⟩,Z1826,Z2484⟩,⟨⟨Z682,Z3595,Z682,Z682⟩,⟨Z1395,Z4096,Z1395,Z1395⟩,(R u7 Z1977 7),(R Z2694 u114 114)⟩,⟨⟨Z898,Z3831,Z898,Z898⟩,Z1523,Z2232,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2891,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z947,Z3881,Z947,Z947⟩,Z1561,(R u106 Z2264 106)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3266,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1095 70),Z3962,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1693,Z2404⟩,⟨⟨Z575,Z3384,Z575,Z575⟩,⟨(R u90 Z1298 90),Z4033,(R u90 Z1298 90),(R u90 Z1298 90)⟩,(R (R Z1876 u5 5) u53 53),Z2621⟩,⟨⟨(R u71 Z732 71),Z3660,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1420,(R Z4127 u53 53),Z1420,Z1420⟩,Z2033,Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u58 (R u57 Z2951 57) 58),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,Z3905,Z982,Z982⟩,Z1581,Z2304⟩,⟨⟨(R Z417 u105 105),Z3282,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1139 71),Z3978,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1763,Z2427⟩,⟨⟨Z616,Z3445,Z616,Z616⟩,⟨Z1339,Z4065,Z1339,Z1339⟩,(R u6 Z1909 6),Z2650⟩,⟨⟨Z778,Z3746,Z778,Z778⟩,⟨Z1466,Z4143,Z1466,Z1466⟩,(R u106 Z2161 106),Z2803⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u58 Z3175 58),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1003,(R Z3925 u114 114),Z1003,Z1003⟩,Z1612,(R u106 Z2356 106)⟩,⟨⟨Z487,Z3305,Z487,Z487⟩,⟨Z1174,Z3998,Z1174,Z1174⟩,Z1797,Z2460⟩,⟨⟨(R u6 Z650 6),Z3546,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1373 u123 123),(R Z4083 u114 114),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1950 70),Z2666⟩,⟨⟨(R u65 Z834 65),Z3787,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1509,(R Z4159 u53 53),Z1509,Z1509⟩,Z2201,Z2836⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3233 u59 59) u61 61),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1055 u69 69),Z3942,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1635,Z2382⟩,⟨⟨Z524,Z3328,Z524,Z524⟩,⟨Z1207,Z4014,Z1207,Z1207⟩,Z1831,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z694 7),Z3613,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u90 Z1404 90),Z4100,(R u90 Z1404 90),(R u90 Z1404 90)⟩,(R u71 Z1993 71),(R Z2699 u114 114)⟩,⟨⟨Z905,Z3859,Z905,Z905⟩,Z1534,Z2242,Z2858⟩⟩⟩,⟨⟨⟨⟨Z35,Z2896,Z35,Z35⟩,⟨Z952,Z3885,Z952,Z952⟩,Z1565,Z2268⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3270,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1102 70),(R Z3966 u114 114),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1718 u42 42),Z2412⟩,⟨⟨Z580,Z3390,Z580,Z580⟩,⟨(R u90 Z1306 90),Z4038,(R u90 Z1306 90),(R u90 Z1306 90)⟩,Z1881,Z2627⟩,⟨⟨Z746,Z3689,Z746,Z746⟩,⟨Z1431,Z4131,Z1431,Z1431⟩,Z2042,Z2768⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3077 u59 59),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z987,Z3911,Z987,Z987⟩,Z1585,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u106 Z451 106),Z3292,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u71 Z1148 71),Z3982,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1774,Z2432⟩,⟨⟨Z625,Z3470,Z625,Z625⟩,⟨(R Z1347 u59 59),(R Z4070 u114 114),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1920 6),Z2654⟩,⟨⟨Z789,Z3758,Z789,Z789⟩,⟨(R Z1477 u125 125),(R Z4147 u114 114),(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2811⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3198,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1032,(R Z3929 u53 53),Z1032,Z1032⟩,Z1618,(R u106 Z2361 106)⟩,⟨⟨Z501,Z3309,Z501,Z501⟩,⟨Z1184,(R Z4002 u114 114),Z1184,Z1184⟩,Z1805,Z2466⟩,⟨⟨(R u70 Z667 70),Z3575,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1381,Z4087,Z1381,Z1381⟩,(R u7 Z1962 7),Z2680⟩,⟨⟨Z845,Z3817,Z845,Z845⟩,⟨(R u90 Z1513 90),Z4163,(R u90 Z1513 90),(R u90 Z1513 90)⟩,(R (R Z2220 u105 105) u123 123),Z2840⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3237 u59 59) u61 61),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1063 6),Z3946,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1639,Z2386⟩,⟨⟨Z533,Z3339,Z533,Z533⟩,⟨Z1214,Z4019,Z1214,Z1214⟩,Z1837,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z703 7),Z3617,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1408,Z4105,Z1408,Z1408⟩,(R u71 Z2000 71),Z2732⟩,⟨⟨Z913,Z3863,Z913,Z913⟩,Z1538,(R u106 Z2252 106),Z2865⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2881,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z931,Z3874,Z931,Z931⟩,Z1544,Z2257⟩,⟨⟨(R u71 Z310 71),(R (R Z3258 u123 123) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1073 6),Z3953,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1670 65),Z2392⟩,⟨⟨Z551,Z3372,Z551,Z551⟩,⟨(R u121 Z1255 121),(R Z4025 u114 114),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1847,Z2594⟩,⟨⟨(R u71 Z720 71),Z3641,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u90 Z1413 90),Z4110,(R u90 Z1413 90),(R u90 Z1413 90)⟩,Z2011,Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2909,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z974,Z3898,Z974,Z974⟩,Z1571,Z2280⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3275,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u7 Z1116 7),Z3971,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1746,Z2418⟩,⟨⟨Z599,Z3432,Z599,Z599⟩,⟨(R (R u90 Z1318 90) u122 122),(R Z4043 u53 53),(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,Z1890,(R Z2642 u123 123)⟩,⟨⟨Z758,Z3721,Z758,Z758⟩,⟨(R (R Z1453 u25 25) u61 61),Z4136,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2060,Z2787⟩⟩,⟨⟨⟨Z163,(R (R Z3099 u122 122) u123 123),Z163,Z163⟩,⟨Z995,Z3916,Z995,Z995⟩,Z1598,Z2329⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z3297,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,⟨(R u71 Z1156 71),Z3989,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1783,Z2439⟩,⟨⟨(R Z632 u69 69),Z3510,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1354,Z4075,Z1354,Z1354⟩,(R u70 Z1938 70),Z2659⟩,⟨⟨(R u1 Z804 1),Z3763,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1483,(R Z4152 u114 114),Z1483,Z1483⟩,Z2188,Z2823⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3206 u122 122) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1041,Z3934,Z1041,Z1041⟩,Z1625,(R u106 Z2367 106)⟩,⟨⟨Z510,Z3318,Z510,Z510⟩,⟨Z1193,Z4007,Z1193,Z1193⟩,Z1823,Z2480⟩,⟨⟨(R u70 Z676 70),Z3589,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1392,Z4093,Z1392,Z1392⟩,(R u7 Z1973 7),Z2691⟩,⟨⟨(R u90 Z876 90),Z3828,(R u90 Z876 90),(R u90 Z876 90)⟩,(R u90 Z1519 90),Z2229,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z939,Z3878,Z939,Z939⟩,Z1550,(R u106 Z2261 106)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1089 70),Z3959,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1682 65),Z2398⟩,⟨⟨Z557,Z3378,Z557,Z557⟩,⟨(R u121 Z1261 121),Z4029,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1851,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u71 Z727 71),Z3654,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u90 Z1417 90),Z4124,(R u90 Z1417 90),(R u90 Z1417 90)⟩,Z2023,(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z88,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z88,Z88⟩,⟨Z978,Z3902,Z978,Z978⟩,Z1576,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u65 Z405 65),Z3279,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1127 7),Z3975,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1752,Z2422⟩,⟨⟨Z610,Z3439,Z610,Z610⟩,⟨Z1322,Z4047,Z1322,Z1322⟩,(R Z1901 u69 69),Z2647⟩,⟨⟨Z772,Z3735,Z772,Z772⟩,⟨Z1459,(R Z4140 u114 114),Z1459,Z1459⟩,(R u106 Z2154 106),(R Z2800 u114 114)⟩⟩,⟨⟨⟨Z189,(R Z3103 u123 123),Z189,Z189⟩,⟨Z1000,Z3922,Z1000,Z1000⟩,Z1609,Z2343⟩,⟨⟨Z480,Z3302,Z480,Z480⟩,⟨Z1168,Z3995,Z1168,Z1168⟩,Z1794,Z2457⟩,⟨⟨(R u6 Z642 6),Z3519,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1370 u123 123),Z4080,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1946 70),Z2663⟩,⟨⟨(R u65 Z828 65),Z3778,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R Z1506 u26 26),Z4156,(R Z1506 u26 26),(R Z1506 u26 26)⟩,(R (R Z2194 u41 41) u59 59),Z2833⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3211,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),Z3938,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1632,(R u106 Z2372 106)⟩,⟨⟨Z519,Z3322,Z519,Z519⟩,⟨Z1200,Z4011,Z1200,Z1200⟩,Z1827,Z2485⟩,⟨⟨Z686,Z3596,Z686,Z686⟩,⟨(R Z1399 u26 26),(R Z4097 u53 53),(R Z1399 u26 26),(R Z1399 u26 26)⟩,(R u7 Z1978 7),(R Z2695 u114 114)⟩,⟨⟨Z900,Z3832,Z900,Z900⟩,(R u90 Z1525 90),Z2233,Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2892,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z949,Z3882,Z949,Z949⟩,Z1562,(R u106 Z2265 106)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3267,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1097 70),Z3963,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1696,Z2409⟩,⟨⟨Z577,Z3385,Z577,Z577⟩,⟨(R u90 Z1300 90),Z4034,(R u90 Z1300 90),(R u90 Z1300 90)⟩,(R (R Z1878 u5 5) u53 53),Z2623⟩,⟨⟨Z735,Z3661,Z735,Z735⟩,⟨Z1421,Z4128,Z1421,Z1421⟩,Z2034,Z2764⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3052,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z984,Z3906,Z984,Z984⟩,Z1582,Z2306⟩,⟨⟨Z421,Z3283,Z421,Z421⟩,⟨(R u71 Z1142 71),Z3979,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1768,Z2429⟩,⟨⟨Z618,Z3446,Z618,Z618⟩,⟨(R (R Z1344 u25 25) u59 59),Z4067,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u6 Z1912 6),Z2651⟩,⟨⟨Z784,Z3749,Z784,Z784⟩,⟨Z1468,Z4144,Z1468,Z1468⟩,(R (R u106 (R Z2164 u105 105) 106) u122 122),(R Z2804 u114 114)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u58 Z3176 58),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1004,(R Z3926 u114 114),Z1004,Z1004⟩,Z1613,Z2357⟩,⟨⟨Z490,Z3306,Z490,Z490⟩,⟨Z1176,Z3999,Z1176,Z1176⟩,Z1798,Z2461⟩,⟨⟨(R u6 Z653 6),Z3550,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1374 u123 123),Z4084,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1951 70),Z2667⟩,⟨⟨(R u65 Z835 65),Z3789,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1510,(R Z4160 u53 53),Z1510,Z1510⟩,Z2214,Z2837⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3234 u59 59) u61 61),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1056 u69 69),Z3943,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1636,Z2383⟩,⟨⟨Z525,Z3333,Z525,Z525⟩,⟨Z1210,Z4015,Z1210,Z1210⟩,Z1833,(R u121 Z2528 121)⟩,⟨⟨(R u7 Z695 7),Z3614,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u90 Z1405 90),Z4101,(R u90 Z1405 90),(R u90 Z1405 90)⟩,(R u71 Z1994 71),Z2727⟩,⟨⟨Z907,Z3860,Z907,Z907⟩,Z1535,Z2243,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2902,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z954,Z3886,Z954,Z954⟩,Z1566,Z2269⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3271,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1103 70),Z3967,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u106 Z1721 106),Z2413⟩,⟨⟨Z584,Z3405,Z584,Z584⟩,⟨(R u90 Z1307 90),Z4039,(R u90 Z1307 90),(R u90 Z1307 90)⟩,Z1883,Z2630⟩,⟨⟨Z749,Z3690,Z749,Z749⟩,⟨(R Z1449 u25 25),Z4132,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2048,(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3095,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z989,Z3912,Z989,Z989⟩,Z1586,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u106 (R u90 Z457 90) 106),Z3293,(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,⟨(R u71 Z1150 71),Z3985,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1775,Z2433⟩,⟨⟨(R Z627 u69 69),Z3472,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1348 u25 25) u59 59),Z4071,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u6 Z1921 6),Z2655⟩,⟨⟨Z790,Z3759,Z790,Z790⟩,⟨(R Z1478 u125 125),(R (R Z4148 u53 53) u114 114),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2812⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3199,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1034,(R Z3930 u53 53),Z1034,Z1034⟩,Z1619,(R u106 Z2362 106)⟩,⟨⟨Z503,Z3314,Z503,Z503⟩,⟨Z1187,Z4003,Z1187,Z1187⟩,Z1806,Z2467⟩,⟨⟨(R u70 Z668 70),Z3577,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1382,Z4088,Z1382,Z1382⟩,(R u7 Z1965 7),Z2681⟩,⟨⟨Z858,Z3823,Z858,Z858⟩,⟨(R u90 Z1514 90),Z4164,(R u90 Z1514 90),(R u90 Z1514 90)⟩,(R Z2221 u123 123),Z2841⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3245,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1065 6),Z3949,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1640,Z2387⟩,⟨⟨Z534,Z3341,Z534,Z534⟩,⟨(R u121 (R u90 Z1246 90) 121),Z4020,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,Z1839,(R Z2537 u114 114)⟩,⟨⟨(R u7 Z706 7),Z3618,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1409,(R Z4106 u114 114),Z1409,Z1409⟩,(R u71 Z2002 71),Z2733⟩,⟨⟨Z916,Z3864,Z916,Z916⟩,Z1539,(R u106 Z2253 106),Z2869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,Z3875,Z933,Z933⟩,Z1546,Z2258⟩,⟨⟨(R u71 Z311 71),(R (R Z3259 u123 123) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1076 6),Z3954,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1673 65),Z2394⟩,⟨⟨Z552,Z3373,Z552,Z552⟩,⟨(R u121 Z1257 121),Z4026,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1848,Z2613⟩,⟨⟨(R u71 Z721 71),Z3645,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u90 Z1414 90),Z4111,(R u90 Z1414 90),(R u90 Z1414 90)⟩,Z2016,Z2745⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2910,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z975,Z3899,Z975,Z975⟩,Z1572,Z2285⟩,⟨⟨(R u65 Z396 65),Z3276,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1118 7),Z3972,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1748,Z2419⟩,⟨⟨(R Z601 u5 5),Z3434,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R u90 Z1319 90) u122 122),Z4044,(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,Z1892,(R Z2644 u123 123)⟩,⟨⟨Z760,Z3722,Z760,Z760⟩,⟨(R (R Z1454 u25 25) u61 61),Z4137,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2061,Z2788⟩⟩,⟨⟨⟨Z164,(R (R Z3100 u122 122) u123 123),Z164,Z164⟩,⟨Z997,Z3919,Z997,Z997⟩,Z1601,Z2331⟩,⟨⟨Z474,Z3299,Z474,Z474⟩,⟨Z1158,Z3990,Z1158,Z1158⟩,Z1784,Z2444⟩,⟨⟨Z633,Z3512,Z633,Z633⟩,⟨Z1356,Z4076,Z1356,Z1356⟩,(R u70 Z1940 70),Z2660⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3764,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1484,(R Z4153 u53 53),Z1484,Z1484⟩,(R (R Z2191 u41 41) u59 59),Z2824⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3207 u122 122) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1043,Z3935,Z1043,Z1043⟩,Z1626,(R u106 Z2368 106)⟩,⟨⟨Z512,Z3319,Z512,Z512⟩,⟨Z1194,Z4008,Z1194,Z1194⟩,Z1824,Z2482⟩,⟨⟨(R u70 Z677 70),Z3591,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1393,Z4094,Z1393,Z1393⟩,(R u7 Z1974 7),Z2692⟩,⟨⟨(R u90 Z882 90),Z3829,(R u90 Z882 90),(R u90 Z882 90)⟩,(R u90 Z1520 90),Z2230,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2887,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,Z3879,Z942,Z942⟩,Z1552,(R u106 Z2262 106)⟩,⟨⟨Z315,Z3264,Z315,Z315⟩,⟨(R u70 Z1091 70),Z3960,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1685 65),Z2399⟩,⟨⟨Z565,Z3380,Z565,Z565⟩,⟨(R u90 Z1296 90),Z4030,(R u90 Z1296 90),(R u90 Z1296 90)⟩,Z1852,(R Z2619 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3656,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1418,(R Z4125 u114 114),Z1418,Z1418⟩,Z2025,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u58 (R u57 Z2947 57) 58),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,Z3903,Z980,Z980⟩,Z1578,(R Z2300 u61 61)⟩,⟨⟨(R u65 Z408 65),Z3280,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1129 7),Z3976,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1754,Z2424⟩,⟨⟨Z612,Z3441,Z612,Z612⟩,⟨Z1328,Z4063,Z1328,Z1328⟩,(R Z1902 u69 69),Z2648⟩,⟨⟨Z775,Z3737,Z775,Z775⟩,⟨Z1460,Z4141,Z1460,Z1460⟩,(R u106 Z2156 106),(R Z2801 u114 114)⟩⟩,⟨⟨⟨Z190,(R Z3104 u122 122),Z190,Z190⟩,⟨Z1001,Z3923,Z1001,Z1001⟩,Z1610,Z2345⟩,⟨⟨Z481,Z3303,Z481,Z481⟩,⟨Z1170,Z3996,Z1170,Z1170⟩,Z1795,Z2458⟩,⟨⟨(R u6 Z647 6),Z3522,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1371 u123 123),Z4081,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1947 70),Z2664⟩,⟨⟨(R u65 Z830 65),Z3784,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1507 u26 26),Z4157,(R Z1507 u26 26),(R Z1507 u26 26)⟩,(R Z2195 u59 59),Z2834⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3231,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1053 u69 69),Z3940,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1633,(R u106 Z2374 106)⟩,⟨⟨Z521,Z3324,Z521,Z521⟩,⟨Z1202,Z4012,Z1202,Z1202⟩,Z1828,Z2486⟩,⟨⟨(R u7 Z688 7),Z3602,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u90 Z1402 90),Z4098,(R u90 Z1402 90),(R u90 Z1402 90)⟩,(R u71 Z1988 71),(R Z2696 u114 114)⟩,⟨⟨Z902,Z3854,Z902,Z902⟩,(R u90 Z1526 90),Z2240,Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2893,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z950,Z3883,Z950,Z950⟩,Z1563,Z2266⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3268,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1099 70),Z3964,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1705,Z2410⟩,⟨⟨Z578,Z3386,Z578,Z578⟩,⟨(R u90 Z1301 90),Z4035,(R u90 Z1301 90),(R u90 Z1301 90)⟩,Z1879,Z2624⟩,⟨⟨Z739,Z3663,Z739,Z739⟩,⟨Z1426,Z4129,Z1426,Z1426⟩,Z2038,Z2765⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u58 Z3066 58),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z985,Z3909,Z985,Z985⟩,Z1583,Z2311⟩,⟨⟨(R (R Z447 u26 26) u42 42),Z3284,(R (R Z447 u26 26) u42 42),(R (R Z447 u26 26) u42 42)⟩,⟨(R u71 Z1144 71),Z3980,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1772,Z2430⟩,⟨⟨Z619,Z3463,Z619,Z619⟩,⟨(R (R Z1345 u25 25) u59 59),Z4068,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u6 Z1914 6),Z2652⟩,⟨⟨Z786,Z3756,Z786,Z786⟩,⟨Z1471,Z4145,Z1471,Z1471⟩,(R u106 (R Z2165 u105 105) 106),(R Z2805 u114 114)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3178,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1009,Z3927,Z1009,Z1009⟩,Z1614,Z2358⟩,⟨⟨Z493,Z3307,Z493,Z493⟩,⟨Z1178,Z4000,Z1178,Z1178⟩,Z1799,Z2463⟩,⟨⟨(R u70 Z661 70),Z3572,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1375,(R Z4085 u53 53),Z1375,Z1375⟩,Z1952,Z2678⟩,⟨⟨(R u65 Z837 65),Z3791,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1511,(R Z4161 u53 53),Z1511,Z1511⟩,(R (R Z2217 u105 105) u123 123),Z2838⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3235 u61 61),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,Z3944,Z1057,Z1057⟩,Z1637,Z2384⟩,⟨⟨Z526,Z3335,Z526,Z526⟩,⟨Z1212,Z4017,Z1212,Z1212⟩,Z1834,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z697 7),Z3615,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1406,Z4103,Z1406,Z1406⟩,(R u71 Z1997 71),Z2729⟩,⟨⟨Z909,Z3861,Z909,Z909⟩,Z1536,(R u106 Z2250 106),Z2861⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2906,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z957,Z3895,Z957,Z957⟩,Z1567,Z2274⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3272,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1105,Z3968,Z1105,Z1105⟩,(R u106 Z1724 106),Z2414⟩,⟨⟨Z590,Z3415,Z590,Z590⟩,⟨(R u90 Z1309 90),Z4040,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1884,Z2633⟩,⟨⟨Z751,Z3716,Z751,Z751⟩,⟨(R (R Z1450 u25 25) u61 61),(R Z4133 u114 114),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2049,Z2781⟩⟩,⟨⟨⟨Z141,Z3096,Z141,Z141⟩,⟨Z990,Z3913,Z990,Z990⟩,Z1587,(R Z2326 u125 125)⟩,⟨⟨(R u90 Z459 90),Z3294,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u71 Z1152 71),Z3986,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1777,Z2434⟩,⟨⟨(R Z628 u69 69),Z3483,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1350,(R Z4072 u53 53),Z1350,Z1350⟩,(R u6 Z1924 6),Z2656⟩,⟨⟨Z791,Z3760,Z791,Z791⟩,⟨(R Z1479 u125 125),(R Z4149 u114 114),(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R u106 Z2169 106) u122 122),Z2813⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3200,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,Z3931,Z1035,Z1035⟩,Z1620,Z2363⟩,⟨⟨Z504,Z3315,Z504,Z504⟩,⟨Z1189,Z4004,Z1189,Z1189⟩,Z1809,Z2468⟩,⟨⟨(R u70 Z670 70),Z3578,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1383,Z4089,Z1383,Z1383⟩,(R u7 Z1967 7),Z2682⟩,⟨⟨(R Z866 u26 26),Z3824,(R Z866 u26 26),(R Z866 u26 26)⟩,⟨Z1516,Z4165,Z1516,Z1516⟩,(R (R Z2222 u105 105) u123 123),Z2843⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3246,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1067 6),Z3950,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1644 1),Z2388⟩,⟨⟨Z537,Z3351,Z537,Z537⟩,⟨(R u121 (R u90 Z1249 90) 121),Z4022,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,Z1841,(R u58 Z2559 58)⟩,⟨⟨Z709,Z3619,Z709,Z709⟩,⟨Z1410,Z4107,Z1410,Z1410⟩,(R u71 Z2003 71),Z2736⟩,⟨⟨Z926,Z3866,Z926,Z926⟩,Z1540,Z2254,Z2875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z2883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z3876,Z935,Z935⟩,Z1547,Z2259⟩,⟨⟨(R u71 Z312 71),(R (R Z3260 u123 123) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1077 6),Z3955,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1676 65),Z2395⟩,⟨⟨Z553,Z3375,Z553,Z553⟩,⟨(R u121 Z1258 121),(R Z4027 u53 53),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1849,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u71 Z723 71),Z3651,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u90 Z1415 90),Z4112,(R u90 Z1415 90),(R u90 Z1415 90)⟩,Z2019,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2911,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z976,Z3900,Z976,Z976⟩,Z1573,Z2291⟩,⟨⟨(R u65 Z399 65),Z3277,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1120 7),Z3973,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1749,Z2420⟩,⟨⟨(R Z602 u5 5),Z3436,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R u90 Z1320 90) u122 122),Z4045,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,Z1895,(R Z2645 u123 123)⟩,⟨⟨Z768,Z3724,Z768,Z768⟩,⟨Z1456,Z4138,Z1456,Z1456⟩,Z2062,Z2793⟩⟩,⟨⟨⟨Z187,(R (R Z3101 u122 122) u123 123),Z187,Z187⟩,⟨Z998,Z3920,Z998,Z998⟩,Z1604,Z2332⟩,⟨⟨Z477,Z3300,Z477,Z477⟩,⟨Z1163,Z3991,Z1163,Z1163⟩,Z1786,Z2446⟩,⟨⟨(R u6 Z635 6),Z3514,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1360,Z4077,Z1360,Z1360⟩,(R u70 Z1941 70),Z2661⟩,⟨⟨(R u65 Z821 65),Z3775,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1485,Z4154,Z1485,Z1485⟩,(R Z2192 u41 41),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3209 u122 122) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1045,Z3936,Z1045,Z1045⟩,Z1628,Z2369⟩,⟨⟨Z513,Z3320,Z513,Z513⟩,⟨Z1196,Z4009,Z1196,Z1196⟩,Z1825,Z2483⟩,⟨⟨(R u70 Z679 70),Z3593,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1394,(R Z4095 u114 114),Z1394,Z1394⟩,(R u7 Z1976 7),Z2693⟩,⟨⟨(R Z894 u114 114),Z3830,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1522,Z2231,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2890,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z945,Z3880,Z945,Z945⟩,Z1553,(R u106 Z2263 106)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3265,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1093 70),Z3961,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1687 u105 105),Z2401⟩,⟨⟨Z574,Z3382,Z574,Z574⟩,⟨(R u90 Z1297 90),Z4031,(R u90 Z1297 90),(R u90 Z1297 90)⟩,(R (R Z1875 u5 5) u53 53),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u71 Z730 71),Z3658,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1419,Z4126,Z1419,Z1419⟩,Z2028,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u58 (R u57 Z2948 57) 58),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z981,Z3904,Z981,Z981⟩,Z1579,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R u65 Z411 65),Z3281,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1130 7),Z3977,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1760,Z2425⟩,⟨⟨Z613,Z3443,Z613,Z613⟩,⟨Z1330,Z4064,Z1330,Z1330⟩,Z1905,Z2649⟩,⟨⟨Z777,Z3742,Z777,Z777⟩,⟨Z1462,(R Z4142 u53 53),Z1462,Z1462⟩,(R u106 Z2158 106),(R Z2802 u114 114)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3158,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1002,Z3924,Z1002,Z1002⟩,Z1611,(R Z2354 u42 42)⟩,⟨⟨Z484,Z3304,Z484,Z484⟩,⟨Z1172,Z3997,Z1172,Z1172⟩,Z1796,Z2459⟩,⟨⟨(R u6 Z648 6),Z3545,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1372 u123 123),Z4082,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1949 70),Z2665⟩,⟨⟨(R u65 Z832 65),Z3786,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R u90 Z1508 90),(R Z4158 u53 53),(R u90 Z1508 90),(R u90 Z1508 90)⟩,(R (R Z2196 u41 41) u59 59),Z2835⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3232 u59 59) u61 61),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1054 u69 69),Z3941,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1634,Z2379⟩,⟨⟨Z522,Z3327,Z522,Z522⟩,⟨Z1204,Z4013,Z1204,Z1204⟩,Z1829,Z2487⟩,⟨⟨(R u7 Z691 7),Z3603,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u90 Z1403 90),Z4099,(R u90 Z1403 90),(R u90 Z1403 90)⟩,(R u71 Z1991 71),(R Z2697 u114 114)⟩,⟨⟨Z903,Z3858,Z903,Z903⟩,Z1531,Z2241,Z2857⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2894,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z951,Z3884,Z951,Z951⟩,Z1564,Z2267⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3269,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1100 70),(R Z3965 u114 114),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1715 u42 42),Z2411⟩,⟨⟨Z579,Z3388,Z579,Z579⟩,⟨(R u90 Z1303 90),Z4036,(R u90 Z1303 90),(R u90 Z1303 90)⟩,Z1880,Z2626⟩,⟨⟨Z745,Z3670,Z745,Z745⟩,⟨Z1428,Z4130,Z1428,Z1428⟩,Z2040,Z2766⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u58 Z3068 58),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z986,Z3910,Z986,Z986⟩,Z1584,Z2317⟩,⟨⟨(R u90 Z450 90),Z3291,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u71 Z1146 71),Z3981,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1773,Z2431⟩,⟨⟨Z622,Z3467,Z622,Z622⟩,⟨(R (R Z1346 u25 25) u59 59),Z4069,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u6 Z1915 6),Z2653⟩,⟨⟨Z787,Z3757,Z787,Z787⟩,⟨(R Z1476 u125 125),Z4146,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z2806⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3182 u61 61),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3928,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1617,(R u106 Z2360 106)⟩,⟨⟨Z495,Z3308,Z495,Z495⟩,⟨Z1181,(R Z4001 u114 114),Z1181,Z1181⟩,Z1803,Z2464⟩,⟨⟨(R u70 Z664 70),Z3574,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1380,Z4086,Z1380,Z1380⟩,Z1958,Z2679⟩,⟨⟨Z840,Z3792,Z840,Z840⟩,⟨(R u90 Z1512 90),Z4162,(R u90 Z1512 90),(R u90 Z1512 90)⟩,(R (R Z2219 u105 105) u123 123),Z2839⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3236 u59 59),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1060 6),Z3945,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1638,Z2385⟩,⟨⟨Z527,Z3337,Z527,Z527⟩,⟨Z1213,Z4018,Z1213,Z1213⟩,Z1835,(R u121 Z2531 121)⟩,⟨⟨(R u7 Z700 7),Z3616,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1407,Z4104,Z1407,Z1407⟩,(R u71 Z1999 71),Z2730⟩,⟨⟨Z911,Z3862,Z911,Z911⟩,Z1537,(R u106 Z2251 106),Z2863⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2907,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z961,Z3896,Z961,Z961⟩,Z1569,Z2276⟩,⟨⟨Z368,Z3273,Z368,Z368⟩,⟨Z1110,(R Z3969 u53 53),Z1110,Z1110⟩,(R u106 Z1730 106),Z2415⟩,⟨⟨Z593,Z3422,Z593,Z593⟩,⟨(R u90 Z1312 90),(R Z4041 u114 114),(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1886,Z2639⟩,⟨⟨Z752,Z3718,Z752,Z752⟩,⟨(R (R Z1451 u25 25) u61 61),Z4134,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2054,Z2782⟩⟩,⟨⟨⟨Z161,Z3097,Z161,Z161⟩,⟨Z993,Z3914,Z993,Z993⟩,Z1593,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u106 Z460 106),Z3295,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u71 Z1153 71),Z3987,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1778,Z2435⟩,⟨⟨(R Z630 u69 69),Z3491,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1351,Z4073,Z1351,Z1351⟩,(R u6 Z1925 6),Z2657⟩,⟨⟨Z792,Z3761,Z792,Z792⟩,⟨(R Z1480 u125 125),(R Z4150 u114 114),(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2170,Z2814⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3204,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1037,Z3932,Z1037,Z1037⟩,Z1622,Z2365⟩,⟨⟨Z506,Z3316,Z506,Z506⟩,⟨Z1190,(R Z4005 u53 53),Z1190,Z1190⟩,Z1820,Z2469⟩,⟨⟨(R u70 Z673 70),Z3579,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1384,Z4090,Z1384,Z1384⟩,(R u7 Z1968 7),Z2683⟩,⟨⟨Z872,Z3825,Z872,Z872⟩,⟨Z1517,Z4166,Z1517,Z1517⟩,Z2223,Z2844⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3247,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1069 6),Z3951,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1647 1),Z2389⟩,⟨⟨Z545,Z3353,Z545,Z545⟩,⟨(R u121 (R u90 Z1251 90) 121),Z4023,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,Z1842,Z2560⟩,⟨⟨(R u71 Z714 71),Z3620,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1411,(R Z4108 u53 53),Z1411,Z1411⟩,(R u71 Z2004 71),Z2738⟩,⟨⟨Z928,Z3868,Z928,Z928⟩,Z1541,Z2255,Z2878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223197 ok2223197)
